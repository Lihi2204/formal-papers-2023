module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12809.Defs
public import Papers.arxiv_2308_12809.RacahAlgebra
public import Papers.arxiv_2308_12809.RacahRelations
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.LeadingTerm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Cartan Centralizer in `U(sl₃)`: Generators, PBW Filtration, and Hilbert–Poincaré Series

This module formalizes the Cartan centralizer `Z = { x ∈ U(sl₃) | [x, H₁] = [x, H₂] = 0 }` over
arbitrary fields `K` of characteristic zero:
- Subalgebra `cartanCentralizer K` and centrality of `H₁, H₂, C₂, C₃` in `Z`,
- Explicit quadratic and cubic generator identities in terms of `J, J̄, K, H₁, H₂, C₂, C₃`,
  including a counterexample to the printed sign `- H₁` in the cubic sum formula and its repair,
- Diagonal action of `ad(H₁)` and `ad(H₂)` on the Chevalley PBW basis and the exact zero-weight
  characterization of `Z`,
- Exact dimension of the PBW-filtered pieces `cartanCentralizerFilt K n`, explicit degree-preserving
  bijection between zero-weight PBW exponents and `basis-Zc` tuples, generation of `Z` by
  `{J, J̄, K, H₁, H₂, C₂, C₃}`, and the Hilbert–Poincaré series identity.
-/

namespace Papers.arxiv_2308_12809

open scoped BigOperators
open TauCeti.UniversalEnvelopingAlgebra

public section
noncomputable section

/-! ### Cartan Centralizer `Z` -/

/-- The centralizer of the Cartan subalgebra `{H₁, H₂}` inside `U(sl₃(K))`. -/
def cartanCentralizer (K : Type*) [Field K] [CharZero K] : Subalgebra K (Usl3 K) where
  carrier := { x : Usl3 K | x * uH1 K = uH1 K * x ∧ x * uH2 K = uH2 K * x }
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · calc a * b * uH1 K = a * (b * uH1 K) := mul_assoc _ _ _
        _ = a * (uH1 K * b) := by rw [hb.1]
        _ = a * uH1 K * b := (mul_assoc _ _ _).symm
        _ = uH1 K * a * b := by rw [ha.1]
        _ = uH1 K * (a * b) := mul_assoc _ _ _
    · calc a * b * uH2 K = a * (b * uH2 K) := mul_assoc _ _ _
        _ = a * (uH2 K * b) := by rw [hb.2]
        _ = a * uH2 K * b := (mul_assoc _ _ _).symm
        _ = uH2 K * a * b := by rw [ha.2]
        _ = uH2 K * (a * b) := mul_assoc _ _ _
  one_mem' := ⟨by simp, by simp⟩
  add_mem' {a b} ha hb := ⟨by rw [add_mul, mul_add, ha.1, hb.1],
    by rw [add_mul, mul_add, ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  algebraMap_mem' r := ⟨Algebra.commutes r (uH1 K), Algebra.commutes r (uH2 K)⟩

@[simp] theorem mem_cartanCentralizer_iff (K : Type*) [Field K] [CharZero K] {x : Usl3 K} :
    x ∈ cartanCentralizer K ↔ x * uH1 K = uH1 K * x ∧ x * uH2 K = uH2 K * x := by rfl

private lemma comm_of_mem_racah_list (K : Type*) [Field K] [CharZero K]
    {x : Usl3 K}
    (hx : x ∈ [uh K, uy K, uH1 K, uH2 K, uC2 K, uC3 K,
      racahA K, racahBPlus K, racahBMinus K, racahGamma K]) :
    x ∈ cartanCentralizer K := by
  have hcomm := (racah_central_elements_comm K).2
  exact ⟨(hcomm x hx (uH1 K) (by simp)).eq, (hcomm x hx (uH2 K) (by simp)).eq⟩

theorem uH1_mem_cartanCentralizer (K : Type*) [Field K] [CharZero K] :
    uH1 K ∈ cartanCentralizer K := comm_of_mem_racah_list K (by simp)

theorem uH2_mem_cartanCentralizer (K : Type*) [Field K] [CharZero K] :
    uH2 K ∈ cartanCentralizer K := comm_of_mem_racah_list K (by simp)

theorem uC2_mem_cartanCentralizer (K : Type*) [Field K] [CharZero K] :
    uC2 K ∈ cartanCentralizer K := comm_of_mem_racah_list K (by simp)

theorem uC3_mem_cartanCentralizer (K : Type*) [Field K] [CharZero K] :
    uC3 K ∈ cartanCentralizer K := comm_of_mem_racah_list K (by simp)

theorem uJ_mem_cartanCentralizer (K : Type*) [Field K] [CharZero K] :
    uJ K ∈ cartanCentralizer K := by
  have hc := (racah_central_elements_comm K).1
  exact ⟨(hc (uH1 K) (by simp)).1.symm.eq, (hc (uH2 K) (by simp)).1.symm.eq⟩

theorem uJbar_mem_cartanCentralizer (K : Type*) [Field K] [CharZero K] :
    uJbar K ∈ cartanCentralizer K := by
  have hc := (racah_central_elements_comm K).1
  exact ⟨(hc (uH1 K) (by simp)).2.1.symm.eq, (hc (uH2 K) (by simp)).2.1.symm.eq⟩

theorem uK_mem_cartanCentralizer (K : Type*) [Field K] [CharZero K] :
    uK K ∈ cartanCentralizer K := by
  have hc := (racah_central_elements_comm K).1
  exact ⟨(hc (uH1 K) (by simp)).2.2.symm.eq, (hc (uH2 K) (by simp)).2.2.symm.eq⟩

/-- Relation `y = (1/3)(2 H₁ + H₂)` expressing `uy` in terms of `uH1` and `uH2`. -/
theorem uy_eq_uH1_uH2 (K : Type*) [Field K] [CharZero K] :
    uy K = (3 : K)⁻¹ • ((2 : K) • uH1 K + uH2 K) := by
  rw [uy_def, uH1_def, uH2_def, smul_add, smul_smul, smul_smul, smul_smul]
  have h2 : (3 : K)⁻¹ * 2 * (2 : K)⁻¹ = (6 : K)⁻¹ * 2 := by ring
  have h6 : (3 : K)⁻¹ * (2 : K)⁻¹ = (6 : K)⁻¹ := by norm_num
  rw [h2, h6, mul_smul, ← smul_add]
  congr 1; simp only [Algebra.smul_def, map_ofNat]; noncomm_ring

theorem uH1_mem_center_cartanCentralizer (K : Type*) [Field K] [CharZero K] :
    (⟨uH1 K, uH1_mem_cartanCentralizer K⟩ : cartanCentralizer K) ∈
      Subalgebra.center K (cartanCentralizer K) := by
  rw [Subalgebra.mem_center_iff]
  intro y; apply Subtype.ext; exact y.2.1

theorem uH2_mem_center_cartanCentralizer (K : Type*) [Field K] [CharZero K] :
    (⟨uH2 K, uH2_mem_cartanCentralizer K⟩ : cartanCentralizer K) ∈
      Subalgebra.center K (cartanCentralizer K) := by
  rw [Subalgebra.mem_center_iff]
  intro y; apply Subtype.ext; exact y.2.2

theorem uC2_mem_center_cartanCentralizer (K : Type*) [Field K] [CharZero K] :
    (⟨uC2 K, uC2_mem_cartanCentralizer K⟩ : cartanCentralizer K) ∈
      Subalgebra.center K (cartanCentralizer K) := by
  rw [Subalgebra.mem_center_iff]
  intro y; apply Subtype.ext
  exact (Subalgebra.mem_center_iff.mp (uC2_mem_center K)) y.1

theorem uC3_mem_center_cartanCentralizer (K : Type*) [Field K] [CharZero K] :
    (⟨uC3 K, uC3_mem_cartanCentralizer K⟩ : cartanCentralizer K) ∈
      Subalgebra.center K (cartanCentralizer K) := by
  rw [Subalgebra.mem_center_iff]
  intro y; apply Subtype.ext
  exact (Subalgebra.mem_center_iff.mp (uC3_mem_center K)) y.1

/-! ### Explicit Generator Identities and Cubic Sum Counterexample/Repair -/

/-- Repaired right-hand side of the cubic sum `e₃₁e₁₂e₂₃ + e₃₂e₂₁e₁₃` (with `+ H₁`). -/
def cubic_sum_rhs (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  (3 : K)⁻¹ • uC3 K - (2 : K) • (uJ K * (uH1 K + uH2 K + 1)) - (2 : K) • (uJbar K * uH1 K) +
    (3 : K)⁻¹ • (uC2 K * ((2 : K) • uH1 K + uH2 K)) +
    ((2 : K) / 27) • ((uH2 K + (2 : K) • uH1 K) *
      ((11 : K) • uH1 K ^ 2 + (11 : K) • (uH1 K * uH2 K) - (4 : K) • uH2 K ^ 2)) -
    ((2 : K) / 3) • ((2 : K) • (uH1 K * uH2 K) - uH1 K ^ 2 +
      (2 : K) • uH2 K ^ 2 + (2 : K) • uH2 K + uH1 K)

theorem cubic_sum_rhs_def (K : Type*) [Field K] [CharZero K] :
    cubic_sum_rhs K =
      (3 : K)⁻¹ • uC3 K - (2 : K) • (uJ K * (uH1 K + uH2 K + 1)) - (2 : K) • (uJbar K * uH1 K) +
      (3 : K)⁻¹ • (uC2 K * ((2 : K) • uH1 K + uH2 K)) +
      ((2 : K) / 27) • ((uH2 K + (2 : K) • uH1 K) *
        ((11 : K) • uH1 K ^ 2 + (11 : K) • (uH1 K * uH2 K) - (4 : K) • uH2 K ^ 2)) -
      ((2 : K) / 3) • ((2 : K) • (uH1 K * uH2 K) - uH1 K ^ 2 +
        (2 : K) • uH2 K ^ 2 + (2 : K) • uH2 K + uH1 K) := by rfl

/-- Paper's printed right-hand side of the cubic sum (with `- H₁` in the final term). -/
def cubic_sum_paper_rhs (K : Type*) [Field K] [CharZero K] : Usl3 K :=
  (3 : K)⁻¹ • uC3 K - (2 : K) • (uJ K * (uH1 K + uH2 K + 1)) - (2 : K) • (uJbar K * uH1 K) +
    (3 : K)⁻¹ • (uC2 K * ((2 : K) • uH1 K + uH2 K)) +
    ((2 : K) / 27) • ((uH2 K + (2 : K) • uH1 K) *
      ((11 : K) • uH1 K ^ 2 + (11 : K) • (uH1 K * uH2 K) - (4 : K) • uH2 K ^ 2)) -
    ((2 : K) / 3) • ((2 : K) • (uH1 K * uH2 K) - uH1 K ^ 2 +
      (2 : K) • uH2 K ^ 2 + (2 : K) • uH2 K - uH1 K)

theorem cubic_sum_paper_rhs_def (K : Type*) [Field K] [CharZero K] :
    cubic_sum_paper_rhs K =
      (3 : K)⁻¹ • uC3 K - (2 : K) • (uJ K * (uH1 K + uH2 K + 1)) - (2 : K) • (uJbar K * uH1 K) +
      (3 : K)⁻¹ • (uC2 K * ((2 : K) • uH1 K + uH2 K)) +
      ((2 : K) / 27) • ((uH2 K + (2 : K) • uH1 K) *
        ((11 : K) • uH1 K ^ 2 + (11 : K) • (uH1 K * uH2 K) - (4 : K) • uH2 K ^ 2)) -
      ((2 : K) / 3) • ((2 : K) • (uH1 K * uH2 K) - uH1 K ^ 2 +
        (2 : K) • uH2 K ^ 2 + (2 : K) • uH2 K - uH1 K) := by rfl

private def sc1 : ScaledPBW := ([([], 1)], 1)
private def scChev (i : Fin 8) : ScaledPBW := ([([i], 1)], 1)
private def scH1 : ScaledPBW := scaledSmulRat 1 2 (scChev 0)
private def scH2 : ScaledPBW := scaledSmulRat 1 2 (scChev 1)
private def scJ : ScaledPBW :=
  scaledAdd (scaledSmulRat 1 4 (scaledAdd (scaledMul (scChev 0) (scChev 0))
    (scaledSmulRat 2 1 (scChev 0)))) (scaledMul (scChev 2) (scChev 3))
private def scH13 : ScaledPBW := scaledAdd (scChev 0) (scChev 1)
private def scJbar : ScaledPBW :=
  scaledAdd (scaledSmulRat 1 4 (scaledAdd (scaledMul scH13 scH13)
    (scaledSmulRat 2 1 scH13))) (scaledMul (scChev 6) (scChev 7))
private def scSum3 (f : Fin 3 → ScaledPBW) : ScaledPBW :=
  scaledAdd (f 0) (scaledAdd (f 1) (f 2))
private def scC2 : ScaledPBW :=
  scSum3 fun i => scSum3 fun j => scaledMul (scaledUE i j) (scaledUE j i)
private def scC3 : ScaledPBW :=
  scSum3 fun i => scSum3 fun j => scSum3 fun k =>
    scaledMul (scaledMul (scaledUE i j) (scaledUE j k)) (scaledUE k i)

private lemma evalScaled_sc1 (K : Type*) [Field K] [CharZero K] :
    evalScaled K sc1 = 1 := evalScaled_one K

private lemma evalScaled_scH1 (K : Type*) [Field K] [CharZero K] :
    evalScaled K scH1 = uH1 K := by
  rw [scH1, evalScaled_scaledSmulRat, scChev, evalScaled_uChev, uH1_def, uChev_def,
    sl3Chevalley_def]
  simp [uE_def]

private lemma evalScaled_scH2 (K : Type*) [Field K] [CharZero K] :
    evalScaled K scH2 = uH2 K := by
  rw [scH2, evalScaled_scaledSmulRat, scChev, evalScaled_uChev, uH2_def, uChev_def,
    sl3Chevalley_def]
  simp [uE_def]

private lemma evalScaled_scJ (K : Type*) [Field K] [CharZero K] :
    evalScaled K scJ = uJ K := by
  simp only [scJ, evalScaled_scaledAdd, evalScaled_scaledSmulRat, evalScaled_scaledMul,
    scChev, evalScaled_uChev, PNat.val_ofNat, Nat.cast_ofNat, Nat.cast_one,
    Int.cast_one, Int.cast_ofNat, one_div, div_one, uJ_def, uH_def, sq, uChev_def,
    sl3Chevalley_def, Matrix.cons_val_zero, Matrix.cons_val, map_sub, ← uE_def]

private lemma evalScaled_scH13 (K : Type*) [Field K] [CharZero K] :
    evalScaled K scH13 = uE K 0 0 - uE K 2 2 := by
  simp only [scH13, evalScaled_scaledAdd, scChev, evalScaled_uChev, uChev_def, sl3Chevalley_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, ← uE_def]
  abel

private lemma evalScaled_scJbar (K : Type*) [Field K] [CharZero K] :
    evalScaled K scJbar = uJbar K := by
  simp only [scJbar, evalScaled_scaledAdd, evalScaled_scaledSmulRat, evalScaled_scaledMul,
    evalScaled_scH13, scChev, evalScaled_uChev, PNat.val_ofNat, Nat.cast_ofNat,
    Nat.cast_one, Int.cast_one, Int.cast_ofNat, one_div, div_one, uJbar_def, sq, uChev_def,
    sl3Chevalley_def, Matrix.cons_val, ← uE_def]

private lemma evalScaled_scSum3 (K : Type*) [Field K] [CharZero K] (f : Fin 3 → ScaledPBW) :
    evalScaled K (scSum3 f) = ∑ i : Fin 3, evalScaled K (f i) := by
  simp only [scSum3, evalScaled_scaledAdd, Fin.sum_univ_three, add_assoc]

private lemma evalScaled_scC2 (K : Type*) [Field K] [CharZero K] :
    evalScaled K scC2 = uC2 K := by
  simp only [scC2, evalScaled_scSum3, evalScaled_scaledMul, evalScaled_scaledUE, uC2_def]

private lemma evalScaled_scC3 (K : Type*) [Field K] [CharZero K] :
    evalScaled K scC3 = uC3 K := by
  simp only [scC3, evalScaled_scSum3, evalScaled_scaledMul, evalScaled_scaledUE, uC3_def]

/-- Quadratic generator identity `e₂₁ e₁₂ = J - H₁ (H₁ + 1)`. -/
theorem uE_21_12_eq (K : Type*) [Field K] [CharZero K] :
    uE K 1 0 * uE K 0 1 = uJ K - uH1 K * (uH1 K + 1) := by
  let lhs : ScaledPBW := scaledMul (scaledUE 1 0) (scaledUE 0 1)
  let rhs : ScaledPBW := scaledSub scJ (scaledMul scH1 (scaledAdd scH1 sc1))
  have hl : evalScaled K lhs = uE K 1 0 * uE K 0 1 := by
    simp only [lhs, evalScaled_scaledMul, evalScaled_scaledUE]
  have hr : evalScaled K rhs = uJ K - uH1 K * (uH1 K + 1) := by
    simp only [rhs, evalScaled_scaledSub, evalScaled_scaledMul, evalScaled_scaledAdd,
      evalScaled_scJ, evalScaled_scH1, evalScaled_sc1]
  rw [← hl, ← hr]
  exact evalScaled_eq_of_eq K (by decide)

/-- Quadratic generator identity `e₃₁ e₁₃ = J̄ - (H₁ + H₂) (H₁ + H₂ + 1)`. -/
theorem uE_31_13_eq (K : Type*) [Field K] [CharZero K] :
    uE K 2 0 * uE K 0 2 = uJbar K - (uH1 K + uH2 K) * (uH1 K + uH2 K + 1) := by
  let h12 : ScaledPBW := scaledAdd scH1 scH2
  let lhs : ScaledPBW := scaledMul (scaledUE 2 0) (scaledUE 0 2)
  let rhs : ScaledPBW := scaledSub scJbar (scaledMul h12 (scaledAdd h12 sc1))
  have hl : evalScaled K lhs = uE K 2 0 * uE K 0 2 := by
    simp only [lhs, evalScaled_scaledMul, evalScaled_scaledUE]
  have hr : evalScaled K rhs = uJbar K - (uH1 K + uH2 K) * (uH1 K + uH2 K + 1) := by
    simp only [rhs, h12, evalScaled_scaledSub, evalScaled_scaledMul, evalScaled_scaledAdd,
      evalScaled_scJbar, evalScaled_scH1, evalScaled_scH2, evalScaled_sc1]
  rw [← hl, ← hr]
  exact evalScaled_eq_of_eq K (by decide)

/-- Quadratic generator identity for `e₃₂ e₂₃`. -/
theorem uE_32_23_eq (K : Type*) [Field K] [CharZero K] :
    uE K 2 1 * uE K 1 2 = (2 : K)⁻¹ • uC2 K - uJ K - uJbar K - uH2 K +
      (3 : K)⁻¹ • ((2 : K) • (uH1 K * uH2 K) + (2 : K) • uH1 K ^ 2 - uH2 K ^ 2) := by
  let lhs : ScaledPBW := scaledMul (scaledUE 2 1) (scaledUE 1 2)
  let rhs : ScaledPBW :=
    scaledAdd
      (scaledSub (scaledSub (scaledSub (scaledSmulRat 1 2 scC2) scJ) scJbar) scH2)
      (scaledSmulRat 1 3 (scaledSub
        (scaledAdd (scaledSmulRat 2 1 (scaledMul scH1 scH2))
          (scaledSmulRat 2 1 (scaledMul scH1 scH1)))
        (scaledMul scH2 scH2)))
  have hl : evalScaled K lhs = uE K 2 1 * uE K 1 2 := by
    simp only [lhs, evalScaled_scaledMul, evalScaled_scaledUE]
  have hr : evalScaled K rhs = (2 : K)⁻¹ • uC2 K - uJ K - uJbar K - uH2 K +
      (3 : K)⁻¹ • ((2 : K) • (uH1 K * uH2 K) + (2 : K) • uH1 K ^ 2 - uH2 K ^ 2) := by
    simp only [rhs, evalScaled_scaledAdd, evalScaled_scaledSub, evalScaled_scaledMul,
      evalScaled_scaledSmulRat, evalScaled_scC2, evalScaled_scJ, evalScaled_scJbar,
      evalScaled_scH1, evalScaled_scH2, PNat.val_ofNat, Nat.cast_ofNat,
      Nat.cast_one, Int.cast_one, Int.cast_ofNat, one_div, div_one, sq]
  rw [← hl, ← hr]
  exact evalScaled_eq_of_eq K (by decide)

private def scCubicLHS : ScaledPBW :=
  scaledAdd (scaledMul (scaledMul (scaledUE 2 0) (scaledUE 0 1)) (scaledUE 1 2))
    (scaledMul (scaledMul (scaledUE 2 1) (scaledUE 1 0)) (scaledUE 0 2))

private def scCubicRHS : ScaledPBW :=
  let h1sq := scaledMul scH1 scH1
  let h2sq := scaledMul scH2 scH2
  let h1h2 := scaledMul scH1 scH2
  scaledSub
    (scaledAdd
      (scaledAdd
        (scaledSub
          (scaledSub (scaledSmulRat 1 3 scC3)
            (scaledSmulRat 2 1 (scaledMul scJ (scaledAdd (scaledAdd scH1 scH2) sc1))))
          (scaledSmulRat 2 1 (scaledMul scJbar scH1)))
        (scaledSmulRat 1 3 (scaledMul scC2 (scaledAdd (scaledSmulRat 2 1 scH1) scH2))))
      (scaledSmulRat 2 27
        (scaledMul (scaledAdd scH2 (scaledSmulRat 2 1 scH1))
          (scaledSub (scaledAdd (scaledSmulRat 11 1 h1sq) (scaledSmulRat 11 1 h1h2))
            (scaledSmulRat 4 1 h2sq)))))
    (scaledSmulRat 2 3
      (scaledAdd (scaledAdd (scaledAdd (scaledSub (scaledSmulRat 2 1 h1h2) h1sq)
        (scaledSmulRat 2 1 h2sq)) (scaledSmulRat 2 1 scH2)) scH1))

/-- Repaired cubic sum identity `e₃₁ e₁₂ e₂₃ + e₃₂ e₂₁ e₁₃ = cubic_sum_rhs K`. -/
theorem cubic_sum_eq (K : Type*) [Field K] [CharZero K] :
    uE K 2 0 * uE K 0 1 * uE K 1 2 + uE K 2 1 * uE K 1 0 * uE K 0 2 = cubic_sum_rhs K := by
  have hl : evalScaled K scCubicLHS =
      uE K 2 0 * uE K 0 1 * uE K 1 2 + uE K 2 1 * uE K 1 0 * uE K 0 2 := by
    simp only [scCubicLHS, evalScaled_scaledAdd, evalScaled_scaledMul, evalScaled_scaledUE]
  have hr : evalScaled K scCubicRHS = cubic_sum_rhs K := by
    simp only [scCubicRHS, cubic_sum_rhs_def, evalScaled_scaledAdd, evalScaled_scaledSub,
      evalScaled_scaledMul, evalScaled_scaledSmulRat, evalScaled_scC2, evalScaled_scC3,
      evalScaled_scJ, evalScaled_scJbar, evalScaled_scH1, evalScaled_scH2, evalScaled_sc1,
      PNat.val_ofNat, Nat.cast_ofNat, Nat.cast_one, Int.cast_one, Int.cast_ofNat,
      one_div, div_one, sq]
  rw [← hl, ← hr]
  exact evalScaled_eq_of_eq K (by decide)

/-- Exact discrepancy `-(4/3) H₁` between the true cubic sum and the paper's printed formula. -/
theorem cubic_sum_paper_diff (K : Type*) [Field K] [CharZero K] :
    (uE K 2 0 * uE K 0 1 * uE K 1 2 + uE K 2 1 * uE K 1 0 * uE K 0 2) -
      cubic_sum_paper_rhs K = -((4 : K) / 3) • uH1 K := by
  rw [cubic_sum_eq, cubic_sum_rhs_def, cubic_sum_paper_rhs_def]
  have hsub : ∀ (a b c : Usl3 K), (a - b) - (a - c) = c - b := fun a b c => by abel
  rw [hsub, ← smul_sub]
  have hinner : ∀ (x y : Usl3 K), (x - y) - (x + y) = (-2 : K) • y := fun x y => by
    rw [neg_smul, two_smul]; abel
  rw [hinner, smul_smul]
  congr 1; ring

/-- Counterexample showing the paper's printed cubic sum formula (with `- H₁`) is false. -/
theorem cubic_sum_paper_counterexample :
    uE ℝ 2 0 * uE ℝ 0 1 * uE ℝ 1 2 + uE ℝ 2 1 * uE ℝ 1 0 * uE ℝ 0 2 ≠
      cubic_sum_paper_rhs ℝ := by
  intro h
  have h0 : -((4 : ℝ) / 3) • uH1 ℝ = 0 := by rw [← cubic_sum_paper_diff ℝ, h, sub_self]
  have hH1 : uH1 ℝ = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have hchev : uChev ℝ 0 = (chevalleyBasis ℝ).pbwBasis (Finsupp.single 0 1) := by
    rw [Module.Basis.pbwBasis_single, pow_one, uChev_def, chevalleyBasis_apply]
  have hH1' : uH1 ℝ = (2 : ℝ)⁻¹ • (chevalleyBasis ℝ).pbwBasis (Finsupp.single 0 1) := by
    rw [← hchev, uH1_def, uChev_def, sl3Chevalley_def]; simp [uE_def]
  rw [hH1'] at hH1
  exact (chevalleyBasis ℝ).pbwBasis.ne_zero (Finsupp.single 0 1)
    ((smul_eq_zero.mp hH1).resolve_left (by norm_num))

/-! ### Diagonal Action of `ad(H₁), ad(H₂)` and Zero-Weight PBW Characterization -/

private def wtH1 (K : Type*) [Field K] : Fin 8 → K :=
  ![0, 0, -1, 1, (2 : K)⁻¹, -(2 : K)⁻¹, -(2 : K)⁻¹, (2 : K)⁻¹]

private def wtH2 (K : Type*) [Field K] : Fin 8 → K :=
  ![0, 0, (2 : K)⁻¹, -(2 : K)⁻¹, -1, 1, -(2 : K)⁻¹, (2 : K)⁻¹]

private lemma ad_scaled_chev (K : Type*) [Field K] [CharZero K]
    (sh : ScaledPBW) (h : Usl3 K) (hh : evalScaled K sh = h) (i : Fin 8) (p : ℤ) (q : ℕ+)
    (heq : evalScaled K (scaledSub (scaledMul sh (scChev i)) (scaledMul (scChev i) sh)) =
      evalScaled K (scaledSmulRat p q (scChev i))) :
    h * uChev K i - uChev K i * h = ((p : K) / (q : K)) • uChev K i := by
  simp only [evalScaled_scaledSub, evalScaled_scaledMul, evalScaled_scaledSmulRat, hh,
    scChev, evalScaled_uChev] at heq
  exact heq

private lemma ad_uH1_uChev (K : Type*) [Field K] [CharZero K] (i : Fin 8) :
    uH1 K * uChev K i - uChev K i * uH1 K = wtH1 K i • uChev K i := by
  fin_cases i
  · simpa [wtH1] using ad_scaled_chev K scH1 (uH1 K) (evalScaled_scH1 K) 0 0 1
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH1] using ad_scaled_chev K scH1 (uH1 K) (evalScaled_scH1 K) 1 0 1
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH1] using ad_scaled_chev K scH1 (uH1 K) (evalScaled_scH1 K) 2 (-1) 1
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH1] using ad_scaled_chev K scH1 (uH1 K) (evalScaled_scH1 K) 3 1 1
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH1, one_div] using ad_scaled_chev K scH1 (uH1 K) (evalScaled_scH1 K) 4 1 2
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH1, neg_div, one_div] using ad_scaled_chev K scH1 (uH1 K) (evalScaled_scH1 K) 5 (-1) 2
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH1, neg_div, one_div] using ad_scaled_chev K scH1 (uH1 K) (evalScaled_scH1 K) 6 (-1) 2
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH1, one_div] using ad_scaled_chev K scH1 (uH1 K) (evalScaled_scH1 K) 7 1 2
      (evalScaled_eq_of_eq K (by decide))

private lemma ad_uH2_uChev (K : Type*) [Field K] [CharZero K] (i : Fin 8) :
    uH2 K * uChev K i - uChev K i * uH2 K = wtH2 K i • uChev K i := by
  fin_cases i
  · simpa [wtH2] using ad_scaled_chev K scH2 (uH2 K) (evalScaled_scH2 K) 0 0 1
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH2] using ad_scaled_chev K scH2 (uH2 K) (evalScaled_scH2 K) 1 0 1
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH2, one_div] using ad_scaled_chev K scH2 (uH2 K) (evalScaled_scH2 K) 2 1 2
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH2, neg_div, one_div] using ad_scaled_chev K scH2 (uH2 K) (evalScaled_scH2 K) 3 (-1) 2
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH2] using ad_scaled_chev K scH2 (uH2 K) (evalScaled_scH2 K) 4 (-1) 1
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH2] using ad_scaled_chev K scH2 (uH2 K) (evalScaled_scH2 K) 5 1 1
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH2, neg_div, one_div] using ad_scaled_chev K scH2 (uH2 K) (evalScaled_scH2 K) 6 (-1) 2
      (evalScaled_eq_of_eq K (by decide))
  · simpa [wtH2, one_div] using ad_scaled_chev K scH2 (uH2 K) (evalScaled_scH2 K) 7 1 2
      (evalScaled_eq_of_eq K (by decide))

private lemma comm_pow_of_comm_eq_smul {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {h x : A} {c : K} (hx : h * x - x * h = c • x) (n : ℕ) :
    h * x ^ n - x ^ n * h = ((n : K) * c) • x ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    have hsplit : h * x ^ k * x - x ^ k * x * h =
        (h * x ^ k - x ^ k * h) * x + x ^ k * (h * x - x * h) := by noncomm_ring
    rw [hsplit, ih, hx, smul_mul_assoc, mul_smul_comm, ← add_smul]
    congr 1; push_cast; ring

private lemma comm_list_prod_of_eigenvectors {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {h : A} {ι : Type*} (l : List ι) (f : ι → A) (w : ι → K)
    (hf : ∀ i, h * f i - f i * h = w i • f i) :
    h * (l.map f).prod - (l.map f).prod * h = (l.map w).sum • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hsplit : h * (f a * (t.map f).prod) - f a * (t.map f).prod * h =
        (h * f a - f a * h) * (t.map f).prod +
          f a * (h * (t.map f).prod - (t.map f).prod * h) := by noncomm_ring
    rw [hsplit, hf a, ih, smul_mul_assoc, mul_smul_comm, ← add_smul]

private lemma pbwBasis_eq_finRange_prod (K : Type*) [Field K] [CharZero K] (m : Fin 8 →₀ ℕ) :
    (chevalleyBasis K).pbwBasis m = ((List.finRange 8).map fun i => uChev K i ^ m i).prod := by
  have h1 := Module.Basis.pbwBasis_eq_prod_pow_fin (chevalleyBasis K) (fun i => m i)
  have h2 : Finsupp.equivFunOnFinite.symm (fun i => m i) = m :=
    Finsupp.equivFunOnFinite.symm_apply_apply m
  rw [h2] at h1
  rw [h1]; congr 1; apply List.map_congr_left
  intro i _; rw [chevalleyBasis_apply, uChev_def]

/-- Eigenvalue of `ad(H₁)` on the Chevalley PBW basis vector indexed by `m`. -/
theorem ad_uH1_pbwBasis (K : Type*) [Field K] [CharZero K] (m : Fin 8 →₀ ℕ) :
    uH1 K * (chevalleyBasis K).pbwBasis m - (chevalleyBasis K).pbwBasis m * uH1 K =
      ((((m 3 : ℤ) - m 2 : ℤ) : K) + (((m 4 : ℤ) - m 5 : ℤ) : K) / 2 +
        (((m 7 : ℤ) - m 6 : ℤ) : K) / 2) • (chevalleyBasis K).pbwBasis m := by
  rw [pbwBasis_eq_finRange_prod,
    comm_list_prod_of_eigenvectors (List.finRange 8) (fun i => uChev K i ^ m i)
      (fun i => (m i : K) * wtH1 K i)
      (fun i => comm_pow_of_comm_eq_smul (ad_uH1_uChev K i) (m i))]
  congr 1
  simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, wtH1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  push_cast; ring

/-- Eigenvalue of `ad(H₂)` on the Chevalley PBW basis vector indexed by `m`. -/
theorem ad_uH2_pbwBasis (K : Type*) [Field K] [CharZero K] (m : Fin 8 →₀ ℕ) :
    uH2 K * (chevalleyBasis K).pbwBasis m - (chevalleyBasis K).pbwBasis m * uH2 K =
      ((((m 2 : ℤ) - m 3 : ℤ) : K) / 2 + (((m 5 : ℤ) - m 4 : ℤ) : K) +
        (((m 7 : ℤ) - m 6 : ℤ) : K) / 2) • (chevalleyBasis K).pbwBasis m := by
  rw [pbwBasis_eq_finRange_prod,
    comm_list_prod_of_eigenvectors (List.finRange 8) (fun i => uChev K i ^ m i)
      (fun i => (m i : K) * wtH2 K i)
      (fun i => comm_pow_of_comm_eq_smul (ad_uH2_uChev K i) (m i))]
  congr 1
  simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, wtH2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  push_cast; ring

private lemma zero_weight_arith (K : Type*) [Field K] [CharZero K] (m : Fin 8 → ℕ) :
    ((((m 3 : ℤ) - m 2 : ℤ) : K) + (((m 4 : ℤ) - m 5 : ℤ) : K) / 2 +
        (((m 7 : ℤ) - m 6 : ℤ) : K) / 2 = 0 ∧
      (((m 2 : ℤ) - m 3 : ℤ) : K) / 2 + (((m 5 : ℤ) - m 4 : ℤ) : K) +
        (((m 7 : ℤ) - m 6 : ℤ) : K) / 2 = 0) ↔
    (m 3 : ℤ) - m 2 = (m 5 : ℤ) - m 4 ∧ (m 5 : ℤ) - m 4 = (m 6 : ℤ) - m 7 := by
  constructor
  · rintro ⟨h1, h2⟩
    push_cast at h1 h2
    have h1' : ((2 * ((m 3 : ℤ) - m 2) + ((m 4 : ℤ) - m 5) + ((m 7 : ℤ) - m 6) : ℤ) : K) = 0 := by
      push_cast
      calc 2 * ((m 3 : K) - m 2) + ((m 4 : K) - m 5) + ((m 7 : K) - m 6)
          = 2 * (((m 3 : K) - m 2) + ((m 4 : K) - m 5) / 2 + ((m 7 : K) - m 6) / 2) := by ring
        _ = 0 := by rw [h1, mul_zero]
    have h2' : ((((m 2 : ℤ) - m 3) + 2 * ((m 5 : ℤ) - m 4) + ((m 7 : ℤ) - m 6) : ℤ) : K) = 0 := by
      push_cast
      calc ((m 2 : K) - m 3) + 2 * ((m 5 : K) - m 4) + ((m 7 : K) - m 6)
          = 2 * (((m 2 : K) - m 3) / 2 + ((m 5 : K) - m 4) + ((m 7 : K) - m 6) / 2) := by ring
        _ = 0 := by rw [h2, mul_zero]
    have z1 := Int.cast_eq_zero.mp h1'
    have z2 := Int.cast_eq_zero.mp h2'
    omega
  · rintro ⟨h1, h2⟩
    have h1' : ((m 3 : ℤ) - m 2 : K) = (m 5 : ℤ) - m 4 := by exact_mod_cast h1
    have h2' : ((m 5 : ℤ) - m 4 : K) = (m 6 : ℤ) - m 7 := by exact_mod_cast h2
    push_cast at h1' h2' ⊢
    constructor
    · calc ((m 3 : K) - m 2) + ((m 4 : K) - m 5) / 2 + ((m 7 : K) - m 6) / 2
          = ((m 3 : K) - m 2) - ((m 5 : K) - m 4) / 2 - ((m 6 : K) - m 7) / 2 := by ring
        _ = 0 := by rw [h1', h2']; ring
    · calc ((m 2 : K) - m 3) / 2 + ((m 5 : K) - m 4) + ((m 7 : K) - m 6) / 2
          = -((m 3 : K) - m 2) / 2 + ((m 5 : K) - m 4) - ((m 6 : K) - m 7) / 2 := by ring
        _ = 0 := by rw [h1', h2']; ring

private def adMap (K : Type*) [Field K] (h : Usl3 K) : Usl3 K →ₗ[K] Usl3 K where
  toFun x := h * x - x * h
  map_add' x y := by noncomm_ring
  map_smul' c x := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

private lemma adMap_repr_apply (K : Type*) [Field K] [CharZero K]
    (h : Usl3 K) (ev : (Fin 8 →₀ ℕ) → K)
    (hev : ∀ m, h * (chevalleyBasis K).pbwBasis m - (chevalleyBasis K).pbwBasis m * h =
      ev m • (chevalleyBasis K).pbwBasis m)
    (x : Usl3 K) (m : Fin 8 →₀ ℕ) :
    (chevalleyBasis K).pbwBasis.repr (h * x - x * h) m =
      ev m * (chevalleyBasis K).pbwBasis.repr x m := by
  change (chevalleyBasis K).pbwBasis.repr (adMap K h x) m = _
  have hx : x = ∑ k ∈ ((chevalleyBasis K).pbwBasis.repr x).support,
      ((chevalleyBasis K).pbwBasis.repr x k) • (chevalleyBasis K).pbwBasis k := by
    conv_lhs => rw [← Module.Basis.linearCombination_repr (chevalleyBasis K).pbwBasis x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  conv_lhs => rw [hx]
  rw [map_sum, map_sum, finsupp_finset_sum_apply]
  have hterm : ∀ k, (chevalleyBasis K).pbwBasis.repr
      (adMap K h (((chevalleyBasis K).pbwBasis.repr x k) • (chevalleyBasis K).pbwBasis k)) m =
      if k = m then (chevalleyBasis K).pbwBasis.repr x m * ev m else 0 := by
    intro k
    rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    change _ * (chevalleyBasis K).pbwBasis.repr
      (h * (chevalleyBasis K).pbwBasis k - (chevalleyBasis K).pbwBasis k * h) m = _
    rw [hev k, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with hkm
    · subst hkm; simp
    · simp
  simp_rw [hterm]
  by_cases hm : m ∈ ((chevalleyBasis K).pbwBasis.repr x).support
  · rw [Finset.sum_eq_single m]
    · simp [mul_comm]
    · intro k _ hkm; simp [hkm]
    · intro h'; exact absurd hm h'
  · rw [Finsupp.notMem_support_iff.mp hm, mul_zero]
    exact Finset.sum_eq_zero fun k hk => by
      have hkm : k ≠ m := fun he => hm (he ▸ hk)
      simp [hkm]

private lemma comm_iff_ev_zero (K : Type*) [Field K] [CharZero K]
    (h : Usl3 K) (ev : (Fin 8 →₀ ℕ) → K)
    (hev : ∀ m, h * (chevalleyBasis K).pbwBasis m - (chevalleyBasis K).pbwBasis m * h =
      ev m • (chevalleyBasis K).pbwBasis m)
    (x : Usl3 K) :
    x * h = h * x ↔ ∀ m ∈ ((chevalleyBasis K).pbwBasis.repr x).support, ev m = 0 := by
  rw [eq_comm, ← sub_eq_zero,
    ← (chevalleyBasis K).pbwBasis.repr.map_eq_zero_iff, Finsupp.ext_iff]
  constructor
  · intro hh m hm
    have := hh m
    rw [Finsupp.coe_zero, Pi.zero_apply, adMap_repr_apply K h ev hev] at this
    exact (mul_eq_zero.mp this).resolve_right (Finsupp.mem_support_iff.mp hm)
  · intro hh m
    rw [Finsupp.coe_zero, Pi.zero_apply, adMap_repr_apply K h ev hev]
    by_cases hm : m ∈ ((chevalleyBasis K).pbwBasis.repr x).support
    · rw [hh m hm, zero_mul]
    · rw [Finsupp.notMem_support_iff.mp hm, mul_zero]

/-- Zero-weight PBW characterization of the Cartan centralizer `cartanCentralizer K`. -/
theorem mem_cartanCentralizer_iff_pbw (K : Type*) [Field K] [CharZero K] {x : Usl3 K} :
    x ∈ cartanCentralizer K ↔
      ∀ m ∈ ((chevalleyBasis K).pbwBasis.repr x).support,
        (m 3 : ℤ) - m 2 = (m 5 : ℤ) - m 4 ∧ (m 5 : ℤ) - m 4 = (m 6 : ℤ) - m 7 := by
  let ev1 : (Fin 8 →₀ ℕ) → K := fun m =>
    (((m 3 : ℤ) - m 2 : ℤ) : K) + (((m 4 : ℤ) - m 5 : ℤ) : K) / 2 +
      (((m 7 : ℤ) - m 6 : ℤ) : K) / 2
  let ev2 : (Fin 8 →₀ ℕ) → K := fun m =>
    (((m 2 : ℤ) - m 3 : ℤ) : K) / 2 + (((m 5 : ℤ) - m 4 : ℤ) : K) +
      (((m 7 : ℤ) - m 6 : ℤ) : K) / 2
  rw [mem_cartanCentralizer_iff,
    comm_iff_ev_zero K (uH1 K) ev1 (ad_uH1_pbwBasis K) x,
    comm_iff_ev_zero K (uH2 K) ev2 (ad_uH2_pbwBasis K) x]
  constructor
  · rintro ⟨ha, hb⟩ m hm
    exact (zero_weight_arith K (fun i => m i)).mp ⟨ha m hm, hb m hm⟩
  · intro h
    refine ⟨fun m hm => ((zero_weight_arith K (fun i => m i)).mpr (h m hm)).1,
      fun m hm => ((zero_weight_arith K (fun i => m i)).mpr (h m hm)).2⟩

/-! ### Filtered Centralizer, Exact Dimensions, Bijection with `basis-Zc`, and HP Series -/

/-- The `n`-th PBW-filtered subspace `Z ∩ F_n U(sl₃)` of the Cartan centralizer. -/
def cartanCentralizerFilt (K : Type*) [Field K] [CharZero K] (n : ℕ) : Submodule K (Usl3 K) :=
  (cartanCentralizer K).toSubmodule ⊓ pbwFiltration K (Sl3 K) n

@[simp] theorem mem_cartanCentralizerFilt_iff (K : Type*) [Field K] [CharZero K]
    {n : ℕ} {x : Usl3 K} :
    x ∈ cartanCentralizerFilt K n ↔
      x ∈ cartanCentralizer K ∧ x ∈ pbwFiltration K (Sl3 K) n := by rfl

/-- Predicate characterizing zero-weight Chevalley PBW exponents `m : Fin 8 → ℕ`. -/
def IsZeroWeight (m : Fin 8 → ℕ) : Prop :=
  (m 3 : ℤ) - m 2 = (m 5 : ℤ) - m 4 ∧ (m 5 : ℤ) - m 4 = (m 6 : ℤ) - m 7

@[simp] theorem isZeroWeight_iff (m : Fin 8 → ℕ) :
    IsZeroWeight m ↔
      (m 3 : ℤ) - m 2 = (m 5 : ℤ) - m 4 ∧ (m 5 : ℤ) - m 4 = (m 6 : ℤ) - m 7 := by rfl

instance instDecidablePredIsZeroWeight : DecidablePred IsZeroWeight :=
  fun m => inferInstanceAs (Decidable ((m 3 : ℤ) - m 2 = (m 5 : ℤ) - m 4 ∧
    (m 5 : ℤ) - m 4 = (m 6 : ℤ) - m 7))

/-- Index type `(a, b, c, d, i, j, k)` for `basis-Zc` monomials
`H₁^a H₂^b C₂^c C₃^d J^i J̄^j K^k`. -/
abbrev BasisZcIdx := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool

/-- Weighted degree `a + b + 2(c + i + j) + 3(d + k)` of a `basis-Zc` index tuple. -/
def basisZcWeight (t : BasisZcIdx) : ℕ :=
  t.1 + t.2.1 + 2 * (t.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1) +
    3 * (t.2.2.2.1 + t.2.2.2.2.2.2.toNat)

@[simp] theorem basisZcWeight_apply (a b c d i j : ℕ) (k : Bool) :
    basisZcWeight (a, b, c, d, i, j, k) =
      a + b + 2 * (c + i + j) + 3 * (d + k.toNat) := by rfl

instance instFintypeZeroWeightEq (n : ℕ) :
    Fintype { m : Fin 8 → ℕ // (∑ i, m i) = n ∧ IsZeroWeight m } :=
  Fintype.ofInjective
    (fun x : { m : Fin 8 → ℕ // (∑ i, m i) = n ∧ IsZeroWeight m } =>
      fun i : Fin 8 => (⟨x.1 i, Nat.lt_succ_of_le (by
        have hle : x.1 i ≤ ∑ r : Fin 8, x.1 r :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega)⟩ : Fin (n + 1)))
    (fun x y h => Subtype.ext <| funext fun i => by
      have := congrFun h i
      exact congrArg Fin.val this)

instance instFintypeZeroWeightLe (n : ℕ) :
    Fintype { m : Fin 8 → ℕ // (∑ i, m i) ≤ n ∧ IsZeroWeight m } :=
  Fintype.ofInjective
    (fun x : { m : Fin 8 → ℕ // (∑ i, m i) ≤ n ∧ IsZeroWeight m } =>
      fun i : Fin 8 => (⟨x.1 i, Nat.lt_succ_of_le (by
        have hle : x.1 i ≤ ∑ r : Fin 8, x.1 r :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega)⟩ : Fin (n + 1)))
    (fun x y h => Subtype.ext <| funext fun i => by
      have := congrFun h i
      exact congrArg Fin.val this)

instance instFintypeBasisZcEq (n : ℕ) :
    Fintype { t : BasisZcIdx // basisZcWeight t = n } :=
  Fintype.ofInjective
    (fun x : { t : BasisZcIdx // basisZcWeight t = n } =>
      ((⟨x.1.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       (⟨x.1.2.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       (⟨x.1.2.2.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       (⟨x.1.2.2.2.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       (⟨x.1.2.2.2.2.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       (⟨x.1.2.2.2.2.2.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       x.1.2.2.2.2.2.2))
    (fun x y h => by
      rcases x with ⟨⟨a1, b1, c1, d1, i1, j1, k1⟩, hx⟩
      rcases y with ⟨⟨a2, b2, c2, d2, i2, j2, k2⟩, hy⟩
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl)

instance instFintypeBasisZcLe (n : ℕ) :
    Fintype { t : BasisZcIdx // basisZcWeight t ≤ n } :=
  Fintype.ofInjective
    (fun x : { t : BasisZcIdx // basisZcWeight t ≤ n } =>
      ((⟨x.1.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       (⟨x.1.2.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       (⟨x.1.2.2.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       (⟨x.1.2.2.2.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       (⟨x.1.2.2.2.2.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       (⟨x.1.2.2.2.2.2.1, by have := x.2; simp [basisZcWeight] at this; omega⟩ : Fin (n + 1)),
       x.1.2.2.2.2.2.2))
    (fun x y h => by
      rcases x with ⟨⟨a1, b1, c1, d1, i1, j1, k1⟩, hx⟩
      rcases y with ⟨⟨a2, b2, c2, d2, i2, j2, k2⟩, hy⟩
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl)

/-- Dimension of the `n`-th associated-graded piece of `cartanCentralizer`. -/
def centralizerGradedDim (n : ℕ) : ℕ :=
  Fintype.card { m : Fin 8 → ℕ // (∑ i, m i) = n ∧ IsZeroWeight m }
theorem centralizerGradedDim_def (n : ℕ) :
    centralizerGradedDim n = Fintype.card { m : Fin 8 → ℕ // (∑ i, m i) = n ∧ IsZeroWeight m } := by
  rfl

/-- Dimension of the `n`-th PBW-filtered piece `cartanCentralizerFilt K n`. -/
def centralizerFiltDim (n : ℕ) : ℕ := ∑ d ∈ Finset.range (n + 1), centralizerGradedDim d
theorem centralizerFiltDim_def (n : ℕ) :
    centralizerFiltDim n = ∑ d ∈ Finset.range (n + 1), centralizerGradedDim d := by rfl

/-- Explicit degree-preserving bijection between zero-weight PBW exponents and `basis-Zc` tuples. -/
def zeroWeightEquivBasisZc (n : ℕ) :
    { m : Fin 8 → ℕ // (∑ i, m i) = n ∧ IsZeroWeight m } ≃
      { t : BasisZcIdx // basisZcWeight t = n } where
  toFun := fun ⟨m, hsum0, hzw⟩ =>
    ⟨(m 0, m 1, min (m 2) (m 3),
      if m 2 ≤ m 3 then m 3 - m 2 else m 2 - m 3 - 1,
      min (m 4) (m 5), min (m 6) (m 7), decide (m 3 < m 2)), by
      have hsum : m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 = n := by
        simpa [Fin.sum_univ_eight, add_assoc] using hsum0
      have ⟨hzw1, hzw2⟩ := (isZeroWeight_iff m).mp hzw
      simp only [basisZcWeight_apply]
      by_cases h23 : m 2 ≤ m 3
      · have hlt : ¬(m 3 < m 2) := by omega
        simp only [h23, ↓reduceIte, hlt, decide_false, Bool.toNat_false]
        rw [min_eq_left h23, min_eq_left (by omega : m 4 ≤ m 5),
          min_eq_right (by omega : m 7 ≤ m 6)]
        omega
      · have hlt : m 3 < m 2 := by omega
        simp only [h23, ↓reduceIte, hlt, decide_true, Bool.toNat_true]
        rw [min_eq_right (by omega : m 3 ≤ m 2), min_eq_right (by omega : m 5 ≤ m 4),
          min_eq_left (by omega : m 6 ≤ m 7)]
        omega⟩
  invFun := fun ⟨(a, b, c, d, i, j, k), hw⟩ =>
    let m : Fin 8 → ℕ :=
      if k then ![a, b, c + d + 1, c, i + d + 1, i, j, j + d + 1]
      else ![a, b, c, c + d, i, i + d, j + d, j]
    ⟨m, by
      simp only [basisZcWeight_apply] at hw
      cases k <;>
      · simp only [m, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_eight,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, isZeroWeight_iff,
          Bool.toNat_false, Bool.toNat_true] at hw ⊢
        refine ⟨by omega, by omega, by omega⟩⟩
  left_inv := fun ⟨m, _, hzw⟩ => by
    apply Subtype.ext; ext r
    have ⟨hzw1, hzw2⟩ := (isZeroWeight_iff m).mp hzw
    by_cases h23 : m 2 ≤ m 3
    · have hlt : ¬(m 3 < m 2) := by omega
      simp only [h23, ↓reduceIte, hlt, decide_false, Bool.false_eq_true]
      fin_cases r <;> simp <;> omega
    · have hlt : m 3 < m 2 := by omega
      simp only [h23, ↓reduceIte, hlt, decide_true]
      fin_cases r <;> simp <;> omega
  right_inv := fun ⟨(a, b, c, d, i, j, k), _⟩ => by
    apply Subtype.ext
    cases k
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Prod.mk.injEq]
      refine ⟨trivial, trivial, min_eq_left (by omega), ?_,
        min_eq_left (by omega), min_eq_right (by omega), by simp [show ¬(c + d < c) by omega]⟩
      simp [show c ≤ c + d by omega]
    · simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Prod.mk.injEq]
      refine ⟨trivial, trivial, min_eq_right (by omega), ?_,
        min_eq_right (by omega), min_eq_left (by omega), by simp [show c < c + d + 1 by omega]⟩
      simp [show ¬(c + d + 1 ≤ c) by omega]; omega

theorem zeroWeightEquivBasisZc_apply (n : ℕ)
    (x : { m : Fin 8 → ℕ // (∑ i, m i) = n ∧ IsZeroWeight m }) :
    (zeroWeightEquivBasisZc n x).1 =
      (x.1 0, x.1 1, min (x.1 2) (x.1 3),
        if x.1 2 ≤ x.1 3 then x.1 3 - x.1 2 else x.1 2 - x.1 3 - 1,
        min (x.1 4) (x.1 5), min (x.1 6) (x.1 7), decide (x.1 3 < x.1 2)) := by rfl
theorem zeroWeightEquivBasisZc_symm_apply (n : ℕ) (a b c d i j : ℕ) (k : Bool)
    (hw : basisZcWeight (a, b, c, d, i, j, k) = n) :
    ((zeroWeightEquivBasisZc n).symm ⟨(a, b, c, d, i, j, k), hw⟩).1 =
      if k then ![a, b, c + d + 1, c, i + d + 1, i, j, j + d + 1]
      else ![a, b, c, c + d, i, i + d, j + d, j] := by rfl

theorem card_zeroWeightLe_eq_centralizerFiltDim (n : ℕ) :
    Fintype.card { m : Fin 8 → ℕ // (∑ i, m i) ≤ n ∧ IsZeroWeight m } =
      centralizerFiltDim n := by
  have e : { m : Fin 8 → ℕ // (∑ i, m i) ≤ n ∧ IsZeroWeight m } ≃
      Σ d : Fin (n + 1), { m : Fin 8 → ℕ // (∑ i, m i) = d.1 ∧ IsZeroWeight m } :=
    { toFun := fun x => ⟨⟨∑ i, x.1 i, Nat.lt_succ_of_le x.2.1⟩, ⟨x.1, rfl, x.2.2⟩⟩
      invFun := fun y => ⟨y.2.1, le_trans (le_of_eq y.2.2.1) (Nat.le_of_lt_succ y.1.2), y.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, hm, _⟩⟩ => by cases hm; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Fin.sum_univ_eq_sum_range
    (fun d => Fintype.card { m : Fin 8 → ℕ // (∑ i, m i) = d ∧ IsZeroWeight m }) (n + 1)]
  rfl

theorem card_basisZcWeight_le (n : ℕ) :
    Fintype.card { t : BasisZcIdx // basisZcWeight t ≤ n } = centralizerFiltDim n := by
  have e : { t : BasisZcIdx // basisZcWeight t ≤ n } ≃
      Σ d : Fin (n + 1), { t : BasisZcIdx // basisZcWeight t = d.1 } :=
    { toFun := fun x => ⟨⟨basisZcWeight x.1, Nat.lt_succ_of_le x.2⟩, ⟨x.1, rfl⟩⟩
      invFun := fun y => ⟨y.2.1, le_trans (le_of_eq y.2.2) (Nat.le_of_lt_succ y.1.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, ht⟩⟩ => by cases ht; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun d => Fintype.card { t : BasisZcIdx // basisZcWeight t = d })
      (n + 1)]
  exact Finset.sum_congr rfl fun d _ => (Fintype.card_congr (zeroWeightEquivBasisZc d)).symm

private lemma eq_of_mem_support_single {ι K : Type*} [Zero K] {a b : ι} {c : K}
    (h : a ∈ (Finsupp.single b c).support) : a = b := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h
  by_contra hne; exact h (ite_eq_right_iff.mpr fun h' => absurd h'.symm hne)

/-- Exact `K`-dimension of `cartanCentralizerFilt K n`. -/
theorem finrank_cartanCentralizerFilt (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Module.finrank K (cartanCentralizerFilt K n) = centralizerFiltDim n := by
  let I := { m : Fin 8 → ℕ // (∑ i, m i) ≤ n ∧ IsZeroWeight m }
  let toFinsupp : I → (Fin 8 →₀ ℕ) := fun x => Finsupp.equivFunOnFinite.symm x.1
  have hmem : ∀ x : I, (chevalleyBasis K).pbwBasis (toFinsupp x) ∈ cartanCentralizerFilt K n := by
    intro x
    rw [mem_cartanCentralizerFilt_iff, mem_cartanCentralizer_iff_pbw,
      Module.Basis.mem_pbwFiltration_iff_pbwBasis_repr (chevalleyBasis K)]
    simp only [Module.Basis.repr_self]
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · obtain rfl := eq_of_mem_support_single hm; exact (isZeroWeight_iff _).mp x.2.2
    · obtain rfl := eq_of_mem_support_single hm
      have hdeg : (toFinsupp x).degree = ∑ i : Fin 8, x.1 i := by rw [Finsupp.degree_eq_sum]; rfl
      rw [hdeg]; exact x.2.1
  let v : I → cartanCentralizerFilt K n :=
    fun x => ⟨(chevalleyBasis K).pbwBasis (toFinsupp x), hmem x⟩
  have hli : LinearIndependent K v := by
    have hinj : Function.Injective toFinsupp :=
      Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective
    exact LinearIndependent.of_comp (cartanCentralizerFilt K n).subtype
      ((chevalleyBasis K).pbwBasis.linearIndependent.comp toFinsupp hinj)
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨u, hu⟩ _
    have huZ := (mem_cartanCentralizer_iff_pbw K).mp hu.1
    have huF := (Module.Basis.mem_pbwFiltration_iff_pbwBasis_repr (chevalleyBasis K)).mp hu.2
    have hrepr : u = ∑ m ∈ ((chevalleyBasis K).pbwBasis.repr u).support,
        ((chevalleyBasis K).pbwBasis.repr u m) • (chevalleyBasis K).pbwBasis m := by
      conv_lhs => rw [← Module.Basis.linearCombination_repr (chevalleyBasis K).pbwBasis u]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hy : (⟨u, hu⟩ : cartanCentralizerFilt K n) =
        ∑ m ∈ ((chevalleyBasis K).pbwBasis.repr u).support.attach,
          ((chevalleyBasis K).pbwBasis.repr u m.1) •
            v ⟨fun i => m.1 i, by
              have hdeg : ∑ i : Fin 8, m.1 i = m.1.degree := (Finsupp.degree_eq_sum m.1).symm
              exact ⟨hdeg ▸ huF m.1 m.2, (isZeroWeight_iff _).mpr (huZ m.1 m.2)⟩⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      conv_lhs => rw [hrepr, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [v, toFinsupp]
      congr 2
      exact (Finsupp.equivFunOnFinite.symm_apply_apply m.1).symm
    rw [hy]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan),
    card_zeroWeightLe_eq_centralizerFiltDim]

/-! ### Hilbert–Poincaré Series of `Z` (`HPZ`) -/

/-- Hilbert–Poincaré series `F_Z(t) = ∑_n dim(gr_n Z) t^n` in `ℚ⟦X⟧`. -/
def centralizerHP : PowerSeries ℚ := PowerSeries.mk fun n => (centralizerGradedDim n : ℚ)
theorem centralizerHP_def :
    centralizerHP = PowerSeries.mk fun n => (centralizerGradedDim n : ℚ) := by rfl
@[simp] theorem coeff_centralizerHP (n : ℕ) :
    PowerSeries.coeff n centralizerHP = (centralizerGradedDim n : ℚ) := by
  rw [centralizerHP_def, PowerSeries.coeff_mk]
theorem sum_coeff_centralizerHP_eq_finrank (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d centralizerHP =
      (Module.finrank K (cartanCentralizerFilt K n) : ℚ) := by
  simp [coeff_centralizerHP, finrank_cartanCentralizerFilt, centralizerFiltDim_def]
theorem coeff_centralizerHP_zero (K : Type*) [Field K] [CharZero K] :
    PowerSeries.coeff 0 centralizerHP = (Module.finrank K (cartanCentralizerFilt K 0) : ℚ) := by
  simpa using sum_coeff_centralizerHP_eq_finrank K 0
theorem coeff_centralizerHP_succ (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    PowerSeries.coeff (n + 1) centralizerHP =
      (Module.finrank K (cartanCentralizerFilt K (n + 1)) : ℚ) -
        (Module.finrank K (cartanCentralizerFilt K n) : ℚ) := by
  rw [← sum_coeff_centralizerHP_eq_finrank K (n + 1), ← sum_coeff_centralizerHP_eq_finrank K n,
    Finset.sum_range_succ, add_sub_cancel_left]

private def geomSeries (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if k ∣ n then 1 else 0

private lemma geomSeries_mul_one_sub {k : ℕ} (hk : 0 < k) :
    geomSeries k * (1 - PowerSeries.X ^ k) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  simp only [geomSeries, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0; simp [show ¬(k ≤ 0) by omega]
  · simp only [hn0, ↓reduceIte]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]
      have hdvd : (k ∣ n - k) ↔ (k ∣ n) := by
        constructor
        · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hkn]⟩
        · rintro ⟨q, hq⟩
          have hq1 : 1 ≤ q := by
            by_contra h0; push Not at h0
            have : q = 0 := by omega
            subst this; simp at hq; omega
          exact ⟨q - 1, by zify [hkn, hq1] at hq ⊢; linarith⟩
      by_cases h : k ∣ n <;> simp [h, hdvd.mpr, hdvd]
    · have hnd : ¬(k ∣ n) := fun hd => hkn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)
      simp [hkn, hnd]

private lemma coeff_mul_geomSeries (f : PowerSeries ℚ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    PowerSeries.coeff n (f * geomSeries k) =
      ∑ r ∈ Finset.range (n / k + 1), PowerSeries.coeff (n - k * r) f := by
  rw [PowerSeries.coeff_mul]
  have h1 : ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 (geomSeries k) =
      ∑ p ∈ (Finset.antidiagonal n).filter (fun p => k ∣ p.2), PowerSeries.coeff p.1 f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [geomSeries, PowerSeries.coeff_mk]
    split_ifs <;> simp
  rw [h1]
  refine Finset.sum_bij (fun p _ => p.2 / k) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by omega)
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := by
      rw [← Nat.mul_div_cancel' hp₁.2, ← Nat.mul_div_cancel' hp₂.2, heq]
    ext <;> omega
  · intro r hr
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    have hkr : k * r ≤ n := le_trans (Nat.mul_le_mul_left k hr) (Nat.mul_div_le n k)
    refine ⟨(n - k * r, k * r), ?_, Nat.mul_div_cancel_left r hk⟩
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    exact ⟨by omega, dvd_mul_right k r⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    have hmul : k * (p.2 / k) = p.2 := Nat.mul_div_cancel' hp.2
    have hp1 : p.1 = n - k * (p.2 / k) := by omega
    rw [hp1]

private def weightedProdEquiv {α : Type} (w : α → ℕ) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    { p : α × ℕ // w p.1 + k * p.2 = m } ≃
      Σ r : Fin (m / k + 1), { x : α // w x = m - k * r.1 } where
  toFun := fun ⟨⟨x, r⟩, h⟩ =>
    ⟨⟨r, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hk).mpr
      (by dsimp only at h; rw [mul_comm]; omega))⟩,
      ⟨x, by dsimp only at h ⊢; omega⟩⟩
  invFun := fun ⟨⟨r, hr⟩, ⟨x, hx⟩⟩ =>
    ⟨⟨x, r⟩, by
      dsimp only at hx ⊢
      have hkr : k * r ≤ m :=
        le_trans (Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp hr)) (Nat.mul_div_le m k)
      omega⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

private lemma coeff_mul_geomSeries_eq_card {α : Type} (w : α → ℕ)
    [∀ m, Fintype { x : α // w x = m }] (f : PowerSeries ℚ)
    (hf : ∀ m, PowerSeries.coeff m f = (Fintype.card { x : α // w x = m } : ℚ))
    {k : ℕ} (hk : 0 < k) (m : ℕ) [Fintype { p : α × ℕ // w p.1 + k * p.2 = m }] :
    PowerSeries.coeff m (f * geomSeries k) =
      (Fintype.card { p : α × ℕ // w p.1 + k * p.2 = m } : ℚ) := by
  rw [coeff_mul_geomSeries f hk m]
  simp_rw [hf]
  rw [← Nat.cast_sum]
  congr 1
  rw [Fintype.card_congr (weightedProdEquiv w hk m), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun r => Fintype.card { x : α // w x = m - k * r })]

private lemma coeff_mul_one_add_X_cube_eq_card {α : Type} (w : α → ℕ)
    [∀ m, Fintype { x : α // w x = m }] (f : PowerSeries ℚ)
    (hf : ∀ m, PowerSeries.coeff m f = (Fintype.card { x : α // w x = m } : ℚ))
    (m : ℕ) [Fintype { p : α × Bool // w p.1 + 3 * p.2.toNat = m }] :
    PowerSeries.coeff m (f * (1 + PowerSeries.X ^ 3)) =
      (Fintype.card { p : α × Bool // w p.1 + 3 * p.2.toNat = m } : ℚ) := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow', hf m]
  have hcard : Fintype.card { p : α × Bool // w p.1 + 3 * p.2.toNat = m } =
      Fintype.card { x : α // w x = m } +
        (if 3 ≤ m then Fintype.card { x : α // w x = m - 3 } else 0) := by
    by_cases hm : 3 ≤ m
    · simp only [hm, ↓reduceIte]
      have e : { p : α × Bool // w p.1 + 3 * p.2.toNat = m } ≃
          { x : α // w x = m } ⊕ { x : α // w x = m - 3 } :=
        { toFun := fun ⟨⟨x, b⟩, h⟩ => match b, h with
            | false, h => Sum.inl ⟨x, by simpa using h⟩
            | true, h => Sum.inr ⟨x, by simp at h; omega⟩
          invFun := fun s => match s with
            | Sum.inl ⟨x, hx⟩ => ⟨⟨x, false⟩, by simpa using hx⟩
            | Sum.inr ⟨x, hx⟩ => ⟨⟨x, true⟩, by simp; omega⟩
          left_inv := fun ⟨⟨_, b⟩, _⟩ => by cases b <;> rfl
          right_inv := fun s => by cases s <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum]
    · simp only [hm, ↓reduceIte, add_zero]
      have e : { p : α × Bool // w p.1 + 3 * p.2.toNat = m } ≃ { x : α // w x = m } :=
        { toFun := fun ⟨⟨x, b⟩, h⟩ =>
            ⟨x, by cases b with | false => simpa using h | true => simp at h; omega⟩
          invFun := fun ⟨x, hx⟩ => ⟨⟨x, false⟩, by simpa using hx⟩
          left_inv := fun ⟨⟨_, b⟩, h⟩ => by
            cases b with | false => rfl | true => simp at h; omega
          right_inv := fun ⟨_, _⟩ => rfl }
      exact Fintype.card_congr e
  rw [hcard, Nat.cast_add]; congr 1
  by_cases hm : 3 ≤ m <;> simp [hm, hf]

private lemma centralizerHP_eq_prod :
    centralizerHP =
      geomSeries 1 * geomSeries 1 * geomSeries 2 * geomSeries 2 * geomSeries 2 *
        geomSeries 3 * (1 + PowerSeries.X ^ 3) := by
  let w0 : Unit → ℕ := fun _ => 0
  let w1 : (Unit × ℕ) → ℕ := fun p => w0 p.1 + 1 * p.2
  let w2 : ((Unit × ℕ) × ℕ) → ℕ := fun p => w1 p.1 + 1 * p.2
  let w3 : (((Unit × ℕ) × ℕ) × ℕ) → ℕ := fun p => w2 p.1 + 2 * p.2
  let w4 : ((((Unit × ℕ) × ℕ) × ℕ) × ℕ) → ℕ := fun p => w3 p.1 + 2 * p.2
  let w5 : (((((Unit × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) → ℕ := fun p => w4 p.1 + 2 * p.2
  let w6 : ((((((Unit × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) → ℕ := fun p => w5 p.1 + 3 * p.2
  let w7 : (((((((Unit × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × Bool) → ℕ :=
    fun p => w6 p.1 + 3 * p.2.toNat
  let _ : ∀ m, Fintype { x : Unit // w0 x = m } := fun m => inferInstance
  let _ : ∀ m, Fintype { x // w1 x = m } := fun m =>
    Fintype.ofEquiv _ (weightedProdEquiv w0 (k := 1) (by omega) m).symm
  let _ : ∀ m, Fintype { x // w2 x = m } := fun m =>
    Fintype.ofEquiv _ (weightedProdEquiv w1 (k := 1) (by omega) m).symm
  let _ : ∀ m, Fintype { x // w3 x = m } := fun m =>
    Fintype.ofEquiv _ (weightedProdEquiv w2 (k := 2) (by omega) m).symm
  let _ : ∀ m, Fintype { x // w4 x = m } := fun m =>
    Fintype.ofEquiv _ (weightedProdEquiv w3 (k := 2) (by omega) m).symm
  let _ : ∀ m, Fintype { x // w5 x = m } := fun m =>
    Fintype.ofEquiv _ (weightedProdEquiv w4 (k := 2) (by omega) m).symm
  let _ : ∀ m, Fintype { x // w6 x = m } := fun m =>
    Fintype.ofEquiv _ (weightedProdEquiv w5 (k := 3) (by omega) m).symm
  have e7 : ∀ m, { p // w7 p = m } ≃ { t : BasisZcIdx // basisZcWeight t = m } := fun m =>
    { toFun := fun ⟨p, h⟩ =>
        ⟨(p.1.1.1.1.1.1.2, p.1.1.1.1.1.2, p.1.1.1.1.2, p.1.2,
          p.1.1.1.2, p.1.1.2, p.2), by
          simp only [w7, w6, w5, w4, w3, w2, w1, w0, basisZcWeight_apply] at h ⊢; omega⟩
      invFun := fun ⟨(a, b, c, d, i, j, k), h⟩ =>
        ⟨((((((((), a), b), c), i), j), d), k), by
          simp only [w7, w6, w5, w4, w3, w2, w1, w0, basisZcWeight_apply] at h ⊢; omega⟩
      left_inv := fun ⟨p, _⟩ => by
        rcases p with ⟨⟨⟨⟨⟨⟨⟨⟨⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩; rfl
      right_inv := fun ⟨(_, _, _, _, _, _, _), _⟩ => rfl }
  let _ : ∀ m, Fintype { x // w7 x = m } := fun m => Fintype.ofEquiv _ (e7 m).symm
  have h0 : ∀ m, PowerSeries.coeff m (1 : PowerSeries ℚ) =
      (Fintype.card { x : Unit // w0 x = m } : ℚ) := fun m => by
    rw [PowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm; simp [w0]
    · simp only [hm, ↓reduceIte]
      have _ : IsEmpty { x : Unit // w0 x = m } := ⟨fun ⟨_, h⟩ => hm h.symm⟩
      simp
  have h1 : ∀ m, PowerSeries.coeff m (geomSeries 1) =
      (Fintype.card { x // w1 x = m } : ℚ) := fun m => by
    simpa only [one_mul] using coeff_mul_geomSeries_eq_card w0 1 h0 (k := 1) (by omega) m
  have h2 := fun m => coeff_mul_geomSeries_eq_card w1 _ h1 (k := 1) (by omega) m
  have h3 := fun m => coeff_mul_geomSeries_eq_card w2 _ h2 (k := 2) (by omega) m
  have h4 := fun m => coeff_mul_geomSeries_eq_card w3 _ h3 (k := 2) (by omega) m
  have h5 := fun m => coeff_mul_geomSeries_eq_card w4 _ h4 (k := 2) (by omega) m
  have h6 := fun m => coeff_mul_geomSeries_eq_card w5 _ h5 (k := 3) (by omega) m
  have h7 := fun m => coeff_mul_one_add_X_cube_eq_card w6 _ h6 m
  ext n
  rw [centralizerHP, PowerSeries.coeff_mk, h7 n, Fintype.card_congr (e7 n),
    ← Fintype.card_congr (zeroWeightEquivBasisZc n)]
  rfl

/-- Hilbert–Poincaré series identity for the Cartan centralizer `Z`. -/
theorem prop_centralizer_hilbertPoincare :
    centralizerHP * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ 3 *
      (1 - PowerSeries.X ^ 3) = 1 + PowerSeries.X ^ 3 := by
  rw [centralizerHP_eq_prod]
  have h1 : geomSeries 1 * (1 - PowerSeries.X) = 1 := by
    simpa [pow_one] using geomSeries_mul_one_sub (k := 1) (by omega)
  have h2 : geomSeries 2 * (1 - PowerSeries.X ^ 2) = 1 :=
    geomSeries_mul_one_sub (k := 2) (by omega)
  have h3 : geomSeries 3 * (1 - PowerSeries.X ^ 3) = 1 :=
    geomSeries_mul_one_sub (k := 3) (by omega)
  calc geomSeries 1 * geomSeries 1 * geomSeries 2 * geomSeries 2 * geomSeries 2 *
        geomSeries 3 * (1 + PowerSeries.X ^ 3) * (1 - PowerSeries.X) ^ 2 *
        (1 - PowerSeries.X ^ 2) ^ 3 * (1 - PowerSeries.X ^ 3)
      = (geomSeries 1 * (1 - PowerSeries.X)) ^ 2 *
        (geomSeries 2 * (1 - PowerSeries.X ^ 2)) ^ 3 *
        (geomSeries 3 * (1 - PowerSeries.X ^ 3)) * (1 + PowerSeries.X ^ 3) := by ring
    _ = 1 + PowerSeries.X ^ 3 := by rw [h1, h2, h3]; ring

/-! ### Filtered Generation and Proposition `generatorsZ` -/

/-- Weighted degrees `(2, 2, 3, 1, 1, 2, 3)` of the 7 generators `(J, J̄, K, H₁, H₂, C₂, C₃)`. -/
def racahGenWeight : Fin 7 → ℕ := ![2, 2, 3, 1, 1, 2, 3]

theorem racahGenWeight_def : racahGenWeight = ![2, 2, 3, 1, 1, 2, 3] := by rfl

/-- The 7 generators `(J, J̄, K, H₁, H₂, C₂, C₃)` of `cartanCentralizer K`. -/
def racahGenVal (K : Type*) [Field K] [CharZero K] : Fin 7 → Usl3 K :=
  ![uJ K, uJbar K, uK K, uH1 K, uH2 K, uC2 K, uC3 K]

theorem racahGenVal_def (K : Type*) [Field K] [CharZero K] :
    racahGenVal K = ![uJ K, uJbar K, uK K, uH1 K, uH2 K, uC2 K, uC3 K] := by rfl

/-- Span of products of the 7 generators of total weighted degree at most `n`. -/
def genWordSpan (K : Type*) [Field K] [CharZero K] (n : ℕ) : Submodule K (Usl3 K) :=
  Submodule.span K
    { x : Usl3 K | ∃ w : List (Fin 7), (w.map racahGenWeight).sum ≤ n ∧
      x = (w.map (racahGenVal K)).prod }

theorem genWordSpan_def (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    genWordSpan K n = Submodule.span K
      { x : Usl3 K | ∃ w : List (Fin 7), (w.map racahGenWeight).sum ≤ n ∧
        x = (w.map (racahGenVal K)).prod } := by rfl

private lemma genWordSpan_mono (K : Type*) [Field K] [CharZero K] {m n : ℕ} (h : m ≤ n) :
    genWordSpan K m ≤ genWordSpan K n := by
  apply Submodule.span_mono
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, le_trans hw h, rfl⟩

private lemma one_mem_genWordSpan (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (1 : Usl3 K) ∈ genWordSpan K n :=
  Submodule.subset_span ⟨[], by simp, by simp⟩

private lemma gen_mem_genWordSpan (K : Type*) [Field K] [CharZero K]
    (i : Fin 7) {n : ℕ} (hi : racahGenWeight i ≤ n) :
    racahGenVal K i ∈ genWordSpan K n :=
  Submodule.subset_span ⟨[i], by simpa using hi, by simp⟩

private lemma mul_mem_genWordSpan (K : Type*) [Field K] [CharZero K]
    {m n : ℕ} {x y : Usl3 K} (hx : x ∈ genWordSpan K m) (hy : y ∈ genWordSpan K n) :
    x * y ∈ genWordSpan K (m + n) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro a ⟨w₁, hw₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro b ⟨w₂, hw₂, rfl⟩
      refine Submodule.subset_span ⟨w₁ ++ w₂, ?_, ?_⟩
      · simp only [List.map_append, List.sum_append]; omega
      · simp only [List.map_append, List.prod_append]
    · simp only [mul_zero]; exact Submodule.zero_mem _
    · intro b₁ b₂ _ _ hb₁ hb₂; rw [mul_add]; exact Submodule.add_mem _ hb₁ hb₂
    · intro c b _ hb; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  · simp only [zero_mul]; exact Submodule.zero_mem _
  · intro a₁ a₂ _ _ ha₁ ha₂; rw [add_mul]; exact Submodule.add_mem _ ha₁ ha₂
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

private lemma pow_mem_genWordSpan (K : Type*) [Field K] [CharZero K]
    {d : ℕ} {x : Usl3 K} (hx : x ∈ genWordSpan K d) (k : ℕ) :
    x ^ k ∈ genWordSpan K (k * d) := by
  induction k with
  | zero => simp only [pow_zero, zero_mul]; exact one_mem_genWordSpan K 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_genWordSpan K ih hx

private lemma uH1_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uH1 K ∈ genWordSpan K 1 := gen_mem_genWordSpan K 3 (by decide)

private lemma uH2_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uH2 K ∈ genWordSpan K 1 := gen_mem_genWordSpan K 4 (by decide)

private lemma uJ_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uJ K ∈ genWordSpan K 2 := gen_mem_genWordSpan K 0 (by decide)

private lemma uJbar_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uJbar K ∈ genWordSpan K 2 := gen_mem_genWordSpan K 1 (by decide)

private lemma uC2_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uC2 K ∈ genWordSpan K 2 := gen_mem_genWordSpan K 5 (by decide)

private lemma uK_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uK K ∈ genWordSpan K 3 := gen_mem_genWordSpan K 2 (by decide)

private lemma uC3_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uC3 K ∈ genWordSpan K 3 := gen_mem_genWordSpan K 6 (by decide)

private lemma uE_21_12_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uE K 1 0 * uE K 0 1 ∈ genWordSpan K 2 := by
  rw [uE_21_12_eq]
  exact Submodule.sub_mem _ (uJ_mem_genWordSpan K)
    (mul_mem_genWordSpan K (uH1_mem_genWordSpan K)
      (Submodule.add_mem _ (uH1_mem_genWordSpan K) (one_mem_genWordSpan K 1)))

private lemma uE_31_13_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uE K 2 0 * uE K 0 2 ∈ genWordSpan K 2 := by
  rw [uE_31_13_eq]
  have h12 : uH1 K + uH2 K ∈ genWordSpan K 1 :=
    Submodule.add_mem _ (uH1_mem_genWordSpan K) (uH2_mem_genWordSpan K)
  exact Submodule.sub_mem _ (uJbar_mem_genWordSpan K)
    (mul_mem_genWordSpan K h12 (Submodule.add_mem _ h12 (one_mem_genWordSpan K 1)))

private lemma uE_32_23_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uE K 2 1 * uE K 1 2 ∈ genWordSpan K 2 := by
  rw [uE_32_23_eq]
  have h1 := uH1_mem_genWordSpan K
  have h2 := uH2_mem_genWordSpan K
  have h1sq : uH1 K ^ 2 ∈ genWordSpan K 2 := by
    simpa [sq] using mul_mem_genWordSpan K h1 h1
  have h2sq : uH2 K ^ 2 ∈ genWordSpan K 2 := by
    simpa [sq] using mul_mem_genWordSpan K h2 h2
  have h12 : uH1 K * uH2 K ∈ genWordSpan K 2 := mul_mem_genWordSpan K h1 h2
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (uC2_mem_genWordSpan K)) (uJ_mem_genWordSpan K))
    (uJbar_mem_genWordSpan K)) (genWordSpan_mono K (by omega) h2)) ?_
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ h12) (Submodule.smul_mem _ _ h1sq)) h2sq)

private lemma cubic_sum_mem_of_filt {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (F : ℕ → Submodule K A)
    (hmono : ∀ {m n}, m ≤ n → F m ≤ F n)
    (hone : (1 : A) ∈ F 1)
    (hmul : ∀ {m n} {x y : A}, x ∈ F m → y ∈ F n → x * y ∈ F (m + n))
    {h1 h2 j jb c2 c3 : A}
    (hh1 : h1 ∈ F 1) (hh2 : h2 ∈ F 1) (hj : j ∈ F 2)
    (hjb : jb ∈ F 2) (hc2 : c2 ∈ F 2) (hc3 : c3 ∈ F 3) :
    (3 : K)⁻¹ • c3 - (2 : K) • (j * (h1 + h2 + 1)) - (2 : K) • (jb * h1) +
      (3 : K)⁻¹ • (c2 * ((2 : K) • h1 + h2)) +
      ((2 : K) / 27) • ((h2 + (2 : K) • h1) *
        ((11 : K) • h1 ^ 2 + (11 : K) • (h1 * h2) - (4 : K) • h2 ^ 2)) -
      ((2 : K) / 3) • ((2 : K) • (h1 * h2) - h1 ^ 2 +
        (2 : K) • h2 ^ 2 + (2 : K) • h2 + h1) ∈ F 3 := by
  have h1sq : h1 ^ 2 ∈ F 2 := by simpa [sq] using hmul hh1 hh1
  have h2sq : h2 ^ 2 ∈ F 2 := by simpa [sq] using hmul hh2 hh2
  have h12 : h1 * h2 ∈ F 2 := hmul hh1 hh2
  have s0 : (3 : K)⁻¹ • c3 ∈ F 3 := (F 3).smul_mem _ hc3
  have s1 : (2 : K) • (j * (h1 + h2 + 1)) ∈ F 3 :=
    (F 3).smul_mem _ (hmul hj ((F 1).add_mem ((F 1).add_mem hh1 hh2) hone))
  have s2 : (2 : K) • (jb * h1) ∈ F 3 := (F 3).smul_mem _ (hmul hjb hh1)
  have s3 : (3 : K)⁻¹ • (c2 * ((2 : K) • h1 + h2)) ∈ F 3 :=
    (F 3).smul_mem _ (hmul hc2 ((F 1).add_mem ((F 1).smul_mem _ hh1) hh2))
  have s4a : h2 + (2 : K) • h1 ∈ F 1 := (F 1).add_mem hh2 ((F 1).smul_mem _ hh1)
  have s4b : (11 : K) • h1 ^ 2 + (11 : K) • (h1 * h2) - (4 : K) • h2 ^ 2 ∈ F 2 :=
    (F 2).sub_mem ((F 2).add_mem ((F 2).smul_mem _ h1sq) ((F 2).smul_mem _ h12))
      ((F 2).smul_mem _ h2sq)
  have s4 : ((2 : K) / 27) • ((h2 + (2 : K) • h1) *
      ((11 : K) • h1 ^ 2 + (11 : K) • (h1 * h2) - (4 : K) • h2 ^ 2)) ∈ F 3 :=
    (F 3).smul_mem _ (hmul s4a s4b)
  have s5 : ((2 : K) / 3) • ((2 : K) • (h1 * h2) - h1 ^ 2 +
      (2 : K) • h2 ^ 2 + (2 : K) • h2 + h1) ∈ F 3 :=
    (F 3).smul_mem _ ((F 3).add_mem ((F 3).add_mem ((F 3).add_mem
      ((F 3).sub_mem ((F 3).smul_mem _ (hmono (by omega) h12)) (hmono (by omega) h1sq))
      ((F 3).smul_mem _ (hmono (by omega) h2sq)))
      ((F 3).smul_mem _ (hmono (by omega) hh2))) (hmono (by omega) hh1))
  exact (F 3).sub_mem ((F 3).add_mem ((F 3).add_mem
    ((F 3).sub_mem ((F 3).sub_mem s0 s1) s2) s3) s4) s5

private lemma cubic_sum_rhs_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    cubic_sum_rhs K ∈ genWordSpan K 3 := by
  rw [cubic_sum_rhs_def]
  exact cubic_sum_mem_of_filt (genWordSpan K) (fun h => genWordSpan_mono K h)
    (one_mem_genWordSpan K 1) (fun hx hy => mul_mem_genWordSpan K hx hy)
    (uH1_mem_genWordSpan K) (uH2_mem_genWordSpan K) (uJ_mem_genWordSpan K)
    (uJbar_mem_genWordSpan K) (uC2_mem_genWordSpan K) (uC3_mem_genWordSpan K)

private lemma triple_pos_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uE K 2 0 * uE K 0 1 * uE K 1 2 ∈ genWordSpan K 3 := by
  have heq : uE K 2 0 * uE K 0 1 * uE K 1 2 = (2 : K)⁻¹ • (uK K + cubic_sum_rhs K) := by
    rw [uK_eq_triple K, ← cubic_sum_eq K]
    have hadd : uE K 2 0 * uE K 0 1 * uE K 1 2 - uE K 2 1 * uE K 1 0 * uE K 0 2 +
        (uE K 2 0 * uE K 0 1 * uE K 1 2 + uE K 2 1 * uE K 1 0 * uE K 0 2) =
        (2 : K) • (uE K 2 0 * uE K 0 1 * uE K 1 2) := by rw [two_smul]; noncomm_ring
    rw [hadd, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (uK_mem_genWordSpan K)
    (cubic_sum_rhs_mem_genWordSpan K))

private lemma triple_neg_mem_genWordSpan (K : Type*) [Field K] [CharZero K] :
    uE K 2 1 * uE K 1 0 * uE K 0 2 ∈ genWordSpan K 3 := by
  have heq : uE K 2 1 * uE K 1 0 * uE K 0 2 = (2 : K)⁻¹ • (cubic_sum_rhs K - uK K) := by
    rw [uK_eq_triple K, ← cubic_sum_eq K]
    have hsub : uE K 2 0 * uE K 0 1 * uE K 1 2 + uE K 2 1 * uE K 1 0 * uE K 0 2 -
        (uE K 2 0 * uE K 0 1 * uE K 1 2 - uE K 2 1 * uE K 1 0 * uE K 0 2) =
        (2 : K) • (uE K 2 1 * uE K 1 0 * uE K 0 2) := by rw [two_smul]; noncomm_ring
    rw [hsub, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (cubic_sum_rhs_mem_genWordSpan K)
    (uK_mem_genWordSpan K))

private lemma genWordSpan_le_subalgebra (K : Type*) [Field K] [CharZero K]
    (A : Subalgebra K (Usl3 K)) (hgen : ∀ i : Fin 7, racahGenVal K i ∈ A) (n : ℕ) :
    genWordSpan K n ≤ A.toSubmodule := by
  rw [genWordSpan, Submodule.span_le]
  rintro x ⟨w, _, rfl⟩
  change (w.map (racahGenVal K)).prod ∈ A
  have hprod : ∀ l : List (Fin 7), (l.map (racahGenVal K)).prod ∈ A := fun l => by
    induction l with
    | nil => exact A.one_mem
    | cons a t ih => simp only [List.map_cons, List.prod_cons]; exact A.mul_mem (hgen a) ih
  exact hprod w

private lemma genWordSpan_le_cartanCentralizer (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    genWordSpan K n ≤ (cartanCentralizer K).toSubmodule :=
  genWordSpan_le_subalgebra K (cartanCentralizer K) (fun i => by
    fin_cases i
    · exact uJ_mem_cartanCentralizer K
    · exact uJbar_mem_cartanCentralizer K
    · exact uK_mem_cartanCentralizer K
    · exact uH1_mem_cartanCentralizer K
    · exact uH2_mem_cartanCentralizer K
    · exact uC2_mem_cartanCentralizer K
    · exact uC3_mem_cartanCentralizer K) n

private lemma pbwMonomial_replicate (K : Type*) [Field K] [CharZero K]
    (l : List (Fin 8)) (k : ℕ) :
    pbwMonomial K (Sl3 K) (chevalleyBasis K) (List.replicate k l).flatten =
      (pbwMonomial K (Sl3 K) (chevalleyBasis K) l) ^ k := by
  induction k with
  | zero => simp [pbwMonomial_nil]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, pbwMonomial_append, ih, pow_succ']

/-- Filtered generation: `cartanCentralizerFilt K n` is spanned by generator words
of weight at most `n`. -/
theorem cartanCentralizerFilt_le_genWordSpan (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    cartanCentralizerFilt K n ≤ genWordSpan K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    have hxZ := (mem_cartanCentralizer_iff_pbw K).mp hx.1
    have hxF := (Module.Basis.mem_pbwFiltration_iff_pbwBasis_repr (chevalleyBasis K)).mp hx.2
    have hrepr : x = ∑ m ∈ ((chevalleyBasis K).pbwBasis.repr x).support,
        ((chevalleyBasis K).pbwBasis.repr x m) • (chevalleyBasis K).pbwBasis m := by
      conv_lhs => rw [← Module.Basis.linearCombination_repr (chevalleyBasis K).pbwBasis x]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hrepr]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    have hzw : IsZeroWeight (fun i => m i) := (isZeroWeight_iff _).mpr (hxZ m hm)
    have hdeg : m.degree ≤ n := hxF m hm
    by_cases hlt : m.degree < n
    · have hm_filt : (chevalleyBasis K).pbwBasis m ∈ cartanCentralizerFilt K m.degree := by
        rw [mem_cartanCentralizerFilt_iff, mem_cartanCentralizer_iff_pbw,
          Module.Basis.mem_pbwFiltration_iff_pbwBasis_repr (chevalleyBasis K)]
        simp only [Module.Basis.repr_self]
        refine ⟨fun k hk => ?_, fun k hk => ?_⟩
        · obtain rfl := eq_of_mem_support_single hk; exact (isZeroWeight_iff _).mp hzw
        · obtain rfl := eq_of_mem_support_single hk; exact le_rfl
      exact genWordSpan_mono K (le_of_lt hlt) (ih m.degree hlt hm_filt)
    · have hdeq : m.degree = n := le_antisymm hdeg (Nat.le_of_not_lt hlt)
      let a := m 0
      let b := m 1
      let i := min (m 2) (m 3)
      let j := min (m 4) (m 5)
      let k := min (m 6) (m 7)
      let l := if m 2 ≤ m 3 then m 3 - m 2 else m 2 - m 3
      let qWord : List (Fin 8) := if m 2 ≤ m 3 then [6, 3, 5] else [4, 2, 7]
      let w : List (Fin 8) :=
        List.replicate a 0 ++ List.replicate b 1 ++
        (List.replicate i [2, 3]).flatten ++
        (List.replicate j [4, 5]).flatten ++
        (List.replicate k [6, 7]).flatten ++
        (List.replicate l qWord).flatten
      let p : Usl3 K := pbwMonomial K (Sl3 K) (chevalleyBasis K) w
      have hw_perm : (m.toMultiset.sort (· ≤ ·)).Perm w := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
        ext r
        rw [Finsupp.count_toMultiset, Multiset.coe_count]
        have hcount_flat : ∀ (c : ℕ) (ls : List (Fin 8)),
            (List.replicate c ls).flatten.count r = c * ls.count r := fun c ls => by
          induction c with
          | zero => simp
          | succ c ihc =>
            rw [List.replicate_succ, List.flatten_cons, List.count_append, ihc, Nat.succ_mul]
            omega
        simp only [w, List.count_append, List.count_replicate, hcount_flat]
        have ⟨hzw1, hzw2⟩ := (isZeroWeight_iff _).mp hzw
        by_cases h23 : m 2 ≤ m 3
        · simp only [qWord, l, h23, ↓reduceIte]
          fin_cases r <;> simp [a, b, i, j, k] <;> omega
        · simp only [qWord, l, h23, ↓reduceIte]
          fin_cases r <;> simp [a, b, i, j, k] <;> omega
      have hp_mem : p ∈ genWordSpan K n := by
        have hsum_deg : a + b + 2 * i + 2 * j + 2 * k + 3 * l = n := by
          have hm8 : m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 = n := by
            rw [← hdeq, Finsupp.degree_eq_sum, Fin.sum_univ_eight]
          have ⟨hzw1, hzw2⟩ := (isZeroWeight_iff _).mp hzw
          dsimp only [a, b, i, j, k, l] at *
          by_cases h23 : m 2 ≤ m 3 <;> simp only [h23, ↓reduceIte] <;> omega
        have hp_eq : p =
            (uChev K 0) ^ a * (uChev K 1) ^ b *
            (uE K 1 0 * uE K 0 1) ^ i *
            (uE K 2 1 * uE K 1 2) ^ j *
            (uE K 2 0 * uE K 0 2) ^ k *
            (pbwMonomial K (Sl3 K) (chevalleyBasis K) qWord) ^ l := by
          simp only [p, w, pbwMonomial_append, pbwMonomial_replicate]
          have hrep : ∀ (r : Fin 8) (c : ℕ),
              pbwMonomial K (Sl3 K) (chevalleyBasis K) (List.replicate c r) =
                (uChev K r) ^ c := fun r c => by
            induction c with
            | zero => simp [pbwMonomial_nil]
            | succ c ihc =>
              rw [List.replicate_succ, pbwMonomial_cons, ihc, pow_succ',
                chevalleyBasis_apply, uChev_def]
          have hpair : ∀ (r s : Fin 8),
              pbwMonomial K (Sl3 K) (chevalleyBasis K) [r, s] = uChev K r * uChev K s :=
            fun r s => by simp [pbwMonomial_cons, pbwMonomial_nil, chevalleyBasis_apply, uChev_def]
          rw [hrep 0 a, hrep 1 b, hpair 2 3, hpair 4 5, hpair 6 7]
          have h23e : uChev K 2 = uE K 1 0 ∧ uChev K 3 = uE K 0 1 ∧
              uChev K 4 = uE K 2 1 ∧ uChev K 5 = uE K 1 2 ∧
              uChev K 6 = uE K 2 0 ∧ uChev K 7 = uE K 0 2 := by
            simp [uChev_def, sl3Chevalley_def, uE_def]
          rcases h23e with ⟨e2, e3, e4, e5, e6, e7⟩
          rw [e2, e3, e4, e5, e6, e7]
        rw [hp_eq]
        have h0 : uChev K 0 ∈ genWordSpan K 1 := by
          have : uChev K 0 = (2 : K) • uH1 K := by
            rw [uH1_def, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul,
              uChev_def, sl3Chevalley_def]; simp [uE_def]
          rw [this]; exact Submodule.smul_mem _ _ (uH1_mem_genWordSpan K)
        have h1 : uChev K 1 ∈ genWordSpan K 1 := by
          have : uChev K 1 = (2 : K) • uH2 K := by
            rw [uH2_def, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul,
              uChev_def, sl3Chevalley_def]; simp [uE_def]
          rw [this]; exact Submodule.smul_mem _ _ (uH2_mem_genWordSpan K)
        have hq : pbwMonomial K (Sl3 K) (chevalleyBasis K) qWord ∈ genWordSpan K 3 := by
          by_cases h23 : m 2 ≤ m 3
          · simp only [qWord, h23, ↓reduceIte, pbwMonomial_cons, pbwMonomial_nil, mul_one,
              chevalleyBasis_apply, ← uChev_def]
            have h635 : uChev K 6 * (uChev K 3 * uChev K 5) = uE K 2 0 * uE K 0 1 * uE K 1 2 := by
              simp [uChev_def, sl3Chevalley_def, uE_def, mul_assoc]
            rw [h635]; exact triple_pos_mem_genWordSpan K
          · simp only [qWord, h23, ↓reduceIte, pbwMonomial_cons, pbwMonomial_nil, mul_one,
              chevalleyBasis_apply, ← uChev_def]
            have h427 : uChev K 4 * (uChev K 2 * uChev K 7) = uE K 2 1 * uE K 1 0 * uE K 0 2 := by
              simp [uChev_def, sl3Chevalley_def, uE_def, mul_assoc]
            rw [h427]; exact triple_neg_mem_genWordSpan K
        have hprod_mem := mul_mem_genWordSpan K (mul_mem_genWordSpan K (mul_mem_genWordSpan K
          (mul_mem_genWordSpan K (mul_mem_genWordSpan K
            (pow_mem_genWordSpan K h0 a) (pow_mem_genWordSpan K h1 b))
            (pow_mem_genWordSpan K (uE_21_12_mem_genWordSpan K) i))
            (pow_mem_genWordSpan K (uE_32_23_mem_genWordSpan K) j))
            (pow_mem_genWordSpan K (uE_31_13_mem_genWordSpan K) k))
            (pow_mem_genWordSpan K hq l)
        exact (show a * 1 + b * 1 + i * 2 + j * 2 + k * 2 + l * 3 = n by omega) ▸ hprod_mem
      have hdiff_prev : (chevalleyBasis K).pbwBasis m - p ∈ pbwFiltrationPrevious K (Sl3 K) n := by
        rw [Module.Basis.pbwBasis_apply]
        have hlen : (m.toMultiset.sort (· ≤ ·)).length = n := by
          rw [Multiset.length_sort, Finsupp.card_toMultiset]
          exact hdeq
        rw [← hlen]
        exact pbwMonomial_sub_pbwMonomial_mem_pbwFiltrationPrevious_of_perm
          K (Sl3 K) (chevalleyBasis K) hw_perm
      cases n with
      | zero =>
        rw [pbwFiltrationPrevious_zero, Submodule.mem_bot, sub_eq_zero] at hdiff_prev
        rw [hdiff_prev]; exact hp_mem
      | succ d =>
        rw [pbwFiltrationPrevious_succ] at hdiff_prev
        have hdiffZ : (chevalleyBasis K).pbwBasis m - p ∈ cartanCentralizer K := by
          refine (cartanCentralizer K).sub_mem ?_ (genWordSpan_le_cartanCentralizer K (d + 1)
            hp_mem)
          rw [mem_cartanCentralizer_iff_pbw]
          simp only [Module.Basis.repr_self]
          intro r hr; obtain rfl := eq_of_mem_support_single hr; exact (isZeroWeight_iff _).mp hzw
        have hdiff_span : (chevalleyBasis K).pbwBasis m - p ∈ genWordSpan K d :=
          ih d (Nat.lt_succ_self d) ⟨hdiffZ, hdiff_prev⟩
        rw [show (chevalleyBasis K).pbwBasis m = ((chevalleyBasis K).pbwBasis m - p) + p by abel]
        exact Submodule.add_mem _ (genWordSpan_mono K (Nat.le_succ d) hdiff_span) hp_mem

/-- Proposition: the Cartan centralizer `Z` is generated as a `K`-algebra by
`{J, J̄, K, H₁, H₂, C₂, C₃}`. -/
theorem prop_centralizer_generators (K : Type*) [Field K] [CharZero K] :
    Algebra.adjoin K {uJ K, uJbar K, uK K, uH1 K, uH2 K, uC2 K, uC3 K} =
      cartanCentralizer K := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact uJ_mem_cartanCentralizer K
    · exact uJbar_mem_cartanCentralizer K
    · exact uK_mem_cartanCentralizer K
    · exact uH1_mem_cartanCentralizer K
    · exact uH2_mem_cartanCentralizer K
    · exact uC2_mem_cartanCentralizer K
    · exact uC3_mem_cartanCentralizer K
  · intro x hx
    obtain ⟨n, hn⟩ := exists_mem_pbwFiltration (R := K) (L := Sl3 K) x
    let A := Algebra.adjoin K {uJ K, uJbar K, uK K, uH1 K, uH2 K, uC2 K, uC3 K}
    exact genWordSpan_le_subalgebra K A (fun i => by
      fin_cases i <;> exact Algebra.subset_adjoin (by simp [racahGenVal])) n
      (cartanCentralizerFilt_le_genWordSpan K n ⟨hx, hn⟩)

end
end
end Papers.arxiv_2308_12809
