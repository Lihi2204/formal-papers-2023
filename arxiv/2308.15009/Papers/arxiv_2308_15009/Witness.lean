module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Grierson, Konstantinos Chalkias,
   William J Buchanan, Leandros Maglaras, "Double Public Key Signing Function Oracle Attack on
   EdDSA Software Implementations", arXiv:2308.15009, https://arxiv.org/abs/2308.15009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15009.TwistedEdwards
public import Papers.arxiv_2308_15009.Countermeasures
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Non-Degenerate Twisted Edwards Witnesses

This module constructs an explicit, non-degenerate complete twisted Edwards curve
`E_{-1, 2}(𝔽_37)` of exact cardinality `40 = 8 * 5` (matching Ed25519's curve parameter `a = -1`
and cofactor `c = 8`, with prime subgroup order `ℓ = 5`) and proves unconditional joint-hypothesis
non-vacuity witnesses for every headline theorem across `TwistedEdwards`, `GroupStructure`,
`EdDSA`, `Attack`, and `Countermeasures`.

## Main definitions

* `witnessCurve`: the complete twisted Edwards curve `-x^2 + y^2 = 1 + 2 x^2 y^2` over `ZMod 37`.
* `witnessG`, `witnessT`: base point `(8, 10)` of order `5` and torsion generator `(17, 9)` of
  order `8` on `witnessCurve`.
* `witnessDecomp`: explicit `GroupDecomposition witnessCurve.Point 5 8`.
* `witnessConfig`: concrete `EdDSAConfig witnessCurve.Point Bool Bool` over `witnessCurve`.

## Main results

* `witness_natCard`, `witness_addOrderOf_G`, `witness_addOrderOf_T`: exact group order `40` and
  exact point orders `5` and `8`.
* `witness_verify_sign`: Algorithm 1 signatures pass Algorithm 2 on `witnessConfig`.
* `witness_doublePk_attack`: end-to-end 2-query scalar recovery and arbitrary-message forgery on
  `witnessConfig`.
* `witness_doublePkEufCma_eq_one`, `witness_doublePkSufCma_eq_one`: formal `CslibFrontier`
  EUF-CMA and SUF-CMA winning probability `1` on `witnessConfig`.
* `witness_smallOrder_sbs_attack`: small-order key `witnessT` forges on arbitrary messages under
  `verifyEqCofactored` while Algorithm 2 rejects it.
* `witness_mixedOrder_cofactorless_disagreement`, `witness_badOrder_cofactor_fails`: mixed-order
  key `witnessG + witnessT` witnesses cofactorless disagreement and faulty cofactor-reduction
  failure.
* `witness_countermeasures_correct_and_equiv`: Countermeasures 1 and 2 are correct and yield
  identical EUF-CMA and SUF-CMA experiment distributions.
-/

public section

namespace Papers.arxiv_2308_15009

open Cslib Cslib.Crypto Cslib.Crypto.Signature

/-- Primality of `37`, equipping `ZMod 37` with its `Field` instance. -/
local instance instFactPrime37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩

/-- Primality of `5`, equipping `ZMod 5` with its `Field` instance. -/
local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private lemma isSquare_neg_one_37 : IsSquare (-1 : ZMod 37) :=
  ⟨6, by decide⟩

private lemma not_isSquare_two_37 : ¬ IsSquare (2 : ZMod 37) := by
  rintro ⟨r, hr⟩
  have h : ∀ x : ZMod 37, x * x ≠ 2 := by decide
  exact h r hr.symm

/-- Concrete complete twisted Edwards curve `E_{-1, 2}(𝔽_37)` (`-x^2 + y^2 = 1 + 2 x^2 y^2`),
sharing `a = -1` and cofactor `c = 8` with Ed25519 and having `40 = 8 * 5` rational points. -/
def witnessCurve : CompleteTwistedEdwards (ZMod 37) where
  a := -1
  d := 2
  a_ne_zero := by decide
  d_ne_zero := by decide
  a_ne_d := by decide
  isSquare_a := isSquare_neg_one_37
  not_isSquare_d := not_isSquare_two_37

private lemma witnessCurve_a : witnessCurve.a = -1 := rfl
private lemma witnessCurve_d : witnessCurve.d = 2 := rfl

private def mkWitnessPt (x y : ZMod 37)
    (heq : (-1 : ZMod 37) * x ^ 2 + y ^ 2 = 1 + 2 * x ^ 2 * y ^ 2) :
    witnessCurve.Point :=
  ⟨⟨x, y, heq⟩⟩

/-- Order-`5` base point `G = (8, 10)` on `E_{-1, 2}(𝔽_37)`. -/
def witnessG : witnessCurve.Point :=
  mkWitnessPt 8 10 (by decide)

/-- Order-`8` torsion generator `T = (17, 9)` on `E_{-1, 2}(𝔽_37)`. -/
def witnessT : witnessCurve.Point :=
  mkWitnessPt 17 9 (by decide)

private lemma witnessG_x : witnessG.val.x = 8 := rfl
private lemma witnessG_y : witnessG.val.y = 10 := rfl
private lemma witnessT_x : witnessT.val.x = 17 := rfl
private lemma witnessT_y : witnessT.val.y = 9 := rfl

private lemma witnessG_ne_zero : witnessG ≠ 0 := by
  intro h
  have hx := congrArg (fun P : witnessCurve.Point ↦ P.val.x) h
  simp only [witnessG_x, CompleteTwistedEdwards.zero_x] at hx
  exact absurd hx (by decide)

private lemma two_smul_witnessG_xy :
    ((2 : ℕ) • witnessG).val.x = 25 ∧ ((2 : ℕ) • witnessG).val.y = 30 := by
  rw [two_nsmul]
  constructor <;>
    simp only [CompleteTwistedEdwards.add_x, CompleteTwistedEdwards.add_y,
      witnessCurve_a, witnessCurve_d, witnessG_x, witnessG_y] <;>
    rw [div_eq_iff (by decide)] <;>
    decide

private lemma three_smul_witnessG_xy :
    ((3 : ℕ) • witnessG).val.x = 12 ∧ ((3 : ℕ) • witnessG).val.y = 30 := by
  rw [show (3 : ℕ) • witnessG = (2 : ℕ) • witnessG + witnessG by rw [succ_nsmul]]
  constructor <;>
    simp only [CompleteTwistedEdwards.add_x, CompleteTwistedEdwards.add_y,
      witnessCurve_a, witnessCurve_d, witnessG_x, witnessG_y,
      two_smul_witnessG_xy.1, two_smul_witnessG_xy.2] <;>
    rw [div_eq_iff (by decide)] <;>
    decide

private lemma four_smul_witnessG_xy :
    ((4 : ℕ) • witnessG).val.x = 29 ∧ ((4 : ℕ) • witnessG).val.y = 10 := by
  rw [show (4 : ℕ) • witnessG = (3 : ℕ) • witnessG + witnessG by rw [succ_nsmul]]
  constructor <;>
    simp only [CompleteTwistedEdwards.add_x, CompleteTwistedEdwards.add_y,
      witnessCurve_a, witnessCurve_d, witnessG_x, witnessG_y,
      three_smul_witnessG_xy.1, three_smul_witnessG_xy.2] <;>
    rw [div_eq_iff (by decide)] <;>
    decide

/-- `5 • witnessG = 0`. -/
theorem five_smul_witnessG : (5 : ℕ) • witnessG = 0 := by
  rw [show (5 : ℕ) • witnessG = (4 : ℕ) • witnessG + witnessG by rw [succ_nsmul]]
  apply CompleteTwistedEdwards.Point.ext
  apply TwistedEdwardsCurve.Point.ext
  · simp only [CompleteTwistedEdwards.add_x, CompleteTwistedEdwards.zero_x,
      witnessCurve_d, witnessG_x, witnessG_y,
      four_smul_witnessG_xy.1, four_smul_witnessG_xy.2]
    rw [div_eq_iff (by decide)]
    decide
  · simp only [CompleteTwistedEdwards.add_y, CompleteTwistedEdwards.zero_y,
      witnessCurve_a, witnessCurve_d, witnessG_x, witnessG_y,
      four_smul_witnessG_xy.1, four_smul_witnessG_xy.2]
    rw [div_eq_iff (by decide)]
    decide

private lemma two_smul_witnessT_xy :
    ((2 : ℕ) • witnessT).val.x = 6 ∧ ((2 : ℕ) • witnessT).val.y = 0 := by
  rw [two_nsmul]
  constructor <;>
    simp only [CompleteTwistedEdwards.add_x, CompleteTwistedEdwards.add_y,
      witnessCurve_a, witnessCurve_d, witnessT_x, witnessT_y] <;>
    rw [div_eq_iff (by decide)] <;>
    decide

private lemma four_smul_witnessT_xy :
    ((4 : ℕ) • witnessT).val.x = 0 ∧ ((4 : ℕ) • witnessT).val.y = 36 := by
  rw [show (4 : ℕ) • witnessT = (2 : ℕ) • witnessT + (2 : ℕ) • witnessT by
    rw [← two_nsmul, ← mul_nsmul]]
  constructor <;>
    simp only [CompleteTwistedEdwards.add_x, CompleteTwistedEdwards.add_y,
      witnessCurve_a, witnessCurve_d,
      two_smul_witnessT_xy.1, two_smul_witnessT_xy.2] <;>
    rw [div_eq_iff (by decide)] <;>
    decide

private lemma four_smul_witnessT_ne_zero : (4 : ℕ) • witnessT ≠ 0 := by
  intro h
  have hy := congrArg (fun P : witnessCurve.Point ↦ P.val.y) h
  simp only [four_smul_witnessT_xy.2, CompleteTwistedEdwards.zero_y] at hy
  exact absurd hy (by decide)

/-- `8 • witnessT = 0`. -/
theorem eight_smul_witnessT : (8 : ℕ) • witnessT = 0 := by
  rw [show (8 : ℕ) • witnessT = (4 : ℕ) • witnessT + (4 : ℕ) • witnessT by
    rw [← two_nsmul, ← mul_nsmul]]
  apply CompleteTwistedEdwards.Point.ext
  apply TwistedEdwardsCurve.Point.ext
  · simp only [CompleteTwistedEdwards.add_x, CompleteTwistedEdwards.zero_x,
      witnessCurve_d, four_smul_witnessT_xy.1, four_smul_witnessT_xy.2]
    rw [div_eq_iff (by decide)]
    decide
  · simp only [CompleteTwistedEdwards.add_y, CompleteTwistedEdwards.zero_y,
      witnessCurve_a, witnessCurve_d,
      four_smul_witnessT_xy.1, four_smul_witnessT_xy.2]
    rw [div_eq_iff (by decide)]
    decide

/-- Exact additive order of `witnessG` is `5`. -/
theorem witness_addOrderOf_G : addOrderOf witnessG = 5 := by
  have hdvd : addOrderOf witnessG ∣ 5 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr five_smul_witnessG
  rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ hdvd with h1 | h5
  · exfalso
    have h0 := addOrderOf_nsmul_eq_zero witnessG
    rw [h1, one_nsmul] at h0
    exact witnessG_ne_zero h0
  · exact h5

/-- Exact additive order of `witnessT` is `8`. -/
theorem witness_addOrderOf_T : addOrderOf witnessT = 8 := by
  have hdvd : addOrderOf witnessT ∣ 8 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr eight_smul_witnessT
  have hnot4 : ¬ addOrderOf witnessT ∣ 4 := by
    intro h4
    exact four_smul_witnessT_ne_zero (addOrderOf_dvd_iff_nsmul_eq_zero.mp h4)
  have hle : addOrderOf witnessT ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < addOrderOf witnessT := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  interval_cases h : addOrderOf witnessT <;> simp_all

private def witnessHom : ZMod 5 × ZMod 8 →+ witnessCurve.Point where
  toFun p := p.1.val • witnessG + p.2.val • witnessT
  map_zero' := by simp
  map_add' p q := by
    have hg : (p.1 + q.1).val • witnessG = p.1.val • witnessG + q.1.val • witnessG := by
      have hdiv := (Nat.div_add_mod (p.1.val + q.1.val) 5).symm
      rw [ZMod.val_add, ← add_nsmul]
      conv_rhs =>
        rw [hdiv, add_nsmul, mul_comm, mul_nsmul', five_smul_witnessG, smul_zero, zero_add]
    have ht : (p.2 + q.2).val • witnessT = p.2.val • witnessT + q.2.val • witnessT := by
      have hdiv := (Nat.div_add_mod (p.2.val + q.2.val) 8).symm
      rw [ZMod.val_add, ← add_nsmul]
      conv_rhs =>
        rw [hdiv, add_nsmul, mul_comm, mul_nsmul', eight_smul_witnessT, smul_zero, zero_add]
    simp only [Prod.fst_add, Prod.snd_add, hg, ht]
    abel

private lemma witnessHom_injective : Function.Injective witnessHom := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨g, t⟩ hgt
  have hgt' : g.val • witnessG + t.val • witnessT = 0 := hgt
  have hg8 : (8 * g.val) • witnessG = 0 := by
    have h8 := congrArg (fun P : witnessCurve.Point ↦ (8 : ℕ) • P) hgt'
    simp only [smul_add, smul_zero] at h8
    have ht8 : (8 : ℕ) • (t.val • witnessT) = 0 := by
      rw [← mul_nsmul', mul_comm, mul_nsmul', eight_smul_witnessT, smul_zero]
    rw [ht8, add_zero, ← mul_nsmul'] at h8
    exact h8
  have h5dvd : 5 ∣ 8 * g.val := by
    have hord : addOrderOf witnessG ∣ 8 * g.val :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hg8
    rwa [witness_addOrderOf_G] at hord
  have h5g : 5 ∣ g.val := (by decide : Nat.Coprime 5 8).dvd_of_dvd_mul_left h5dvd
  have hg0 : g.val = 0 := Nat.eq_zero_of_dvd_of_lt h5g g.val_lt
  have hg_eq : g = 0 := by
    apply ZMod.val_injective
    simpa [ZMod.val_zero] using hg0
  have ht0_smul : t.val • witnessT = 0 := by
    simpa [hg0, zero_nsmul, zero_add] using hgt'
  have h8t : 8 ∣ t.val := by
    have hord : addOrderOf witnessT ∣ t.val :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht0_smul
    rwa [witness_addOrderOf_T] at hord
  have ht0 : t.val = 0 := Nat.eq_zero_of_dvd_of_lt h8t t.val_lt
  have ht_eq : t = 0 := by
    apply ZMod.val_injective
    simpa [ZMod.val_zero] using ht0
  exact Prod.ext hg_eq ht_eq

private def witnessY0 (x : ZMod 37) : Option (ZMod 37) :=
  match x.val with
  | 0 => some 1 | 4 => some 3 | 5 => some 2 | 6 => some 0
  | 7 => some 17 | 8 => some 10 | 9 => some 5 | 12 => some 7
  | 14 => some 11 | 17 => some 9 | 18 => some 13 | 19 => some 13
  | 20 => some 9 | 23 => some 11 | 25 => some 7 | 28 => some 5
  | 29 => some 10 | 30 => some 17 | 31 => some 0 | 32 => some 2
  | 33 => some 3 | _ => none

private lemma witnessDenom_ne_zero (x : ZMod 37) : (1 : ZMod 37) - 2 * x ^ 2 ≠ 0 := by
  revert x; decide

private def witnessY0Check (x : ZMod 37) : Bool :=
  match witnessY0 x with
  | some y₀ => decide ((1 - 2 * x ^ 2) * y₀ ^ 2 = 1 + x ^ 2)
  | none => decide ((1 + x ^ 2) ^ 18 = -((1 - 2 * x ^ 2) ^ 18))

private lemma witnessY0Check_eq_true (x : ZMod 37) : witnessY0Check x = true := by
  revert x; decide

private def witnessCoordFinset : Finset (ZMod 37 × ZMod 37) :=
  Finset.univ.biUnion fun x : ZMod 37 ↦
    match witnessY0 x with
    | none => ∅
    | some y₀ => {(x, y₀), (x, -y₀)}

private lemma witnessCoordFinset_card : witnessCoordFinset.card = 40 := by decide

private lemma mem_witnessCoordFinset (P : witnessCurve.Point) :
    (P.val.x, P.val.y) ∈ witnessCoordFinset := by
  have heq : (1 - 2 * P.val.x ^ 2) * P.val.y ^ 2 = 1 + P.val.x ^ 2 := by
    have hP : witnessCurve.a * P.val.x ^ 2 + P.val.y ^ 2 =
        1 + witnessCurve.d * P.val.x ^ 2 * P.val.y ^ 2 := P.val.eq
    rw [witnessCurve_a, witnessCurve_d] at hP
    linear_combination hP
  have hden := witnessDenom_ne_zero P.val.x
  have hchk := witnessY0Check_eq_true P.val.x
  unfold witnessY0Check at hchk
  cases hy0 : witnessY0 P.val.x with
  | none =>
    rw [hy0, decide_eq_true_eq] at hchk
    have h18 : (1 - 2 * P.val.x ^ 2) ^ 18 * P.val.y ^ 36 = -((1 - 2 * P.val.x ^ 2) ^ 18) := by
      have hpow := congrArg (fun z : ZMod 37 ↦ z ^ 18) heq
      rw [mul_pow, ← pow_mul] at hpow
      exact hpow.trans hchk
    have hden18 : (1 - 2 * P.val.x ^ 2) ^ 18 ≠ 0 := pow_ne_zero 18 hden
    exfalso
    by_cases hy : P.val.y = 0
    · rw [hy, zero_pow (by norm_num), mul_zero] at h18
      exact hden18 (neg_eq_zero.mp h18.symm)
    · rw [ZMod.pow_card_sub_one_eq_one hy, mul_one] at h18
      have h2 : (2 : ZMod 37) * (1 - 2 * P.val.x ^ 2) ^ 18 = 0 := by linear_combination h18
      rcases mul_eq_zero.mp h2 with h20 | hd0
      · exact absurd h20 (by decide)
      · exact hden18 hd0
  | some y₀ =>
    rw [hy0, decide_eq_true_eq] at hchk
    have hsq : P.val.y ^ 2 = y₀ ^ 2 :=
      mul_left_cancel₀ hden (heq.trans hchk.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;>
      exact Finset.mem_biUnion.mpr ⟨P.val.x, Finset.mem_univ _, by simp [hy0, h]⟩

private lemma witnessHom_bijective : Function.Bijective witnessHom := by
  have hcoordInj : Function.Injective
      (fun P : witnessCurve.Point ↦
        (⟨(P.val.x, P.val.y), mem_witnessCoordFinset P⟩ : witnessCoordFinset)) := by
    intro P Q hPQ
    have hpair := congrArg Subtype.val hPQ
    rcases Prod.mk.inj hpair with ⟨hx, hy⟩
    exact CompleteTwistedEdwards.Point.ext (TwistedEdwardsCurve.Point.ext hx hy)
  have hfin : Finite witnessCurve.Point := Finite.of_injective _ hcoordInj
  let _ : Fintype witnessCurve.Point := Fintype.ofFinite witnessCurve.Point
  have hle : Fintype.card witnessCurve.Point ≤ 40 := by
    calc Fintype.card witnessCurve.Point
      _ ≤ Fintype.card witnessCoordFinset := Fintype.card_le_of_injective _ hcoordInj
      _ = witnessCoordFinset.card := Fintype.card_coe _
      _ = 40 := witnessCoordFinset_card
  have hge : 40 ≤ Fintype.card witnessCurve.Point := by
    calc 40 = Fintype.card (ZMod 5 × ZMod 8) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card]
      _ ≤ Fintype.card witnessCurve.Point := Fintype.card_le_of_injective _ witnessHom_injective
  have hcard : Fintype.card (ZMod 5 × ZMod 8) = Fintype.card witnessCurve.Point := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    omega
  exact (Fintype.bijective_iff_injective_and_card witnessHom).mpr ⟨witnessHom_injective, hcard⟩

/-- Explicit `GroupDecomposition` `E_{-1, 2}(𝔽_37) ≃+ ZMod 5 × ZMod 8`. -/
noncomputable def witnessDecomp : GroupDecomposition witnessCurve.Point 5 8 :=
  ⟨(AddEquiv.ofBijective witnessHom witnessHom_bijective).symm⟩

/-- `witnessDecomp.basePoint` is literally `witnessG = (8, 10)`. -/
theorem witnessDecomp_basePoint : witnessDecomp.basePoint = witnessG := by
  apply witnessDecomp.equiv.injective
  rw [GroupDecomposition.equiv_basePoint]
  have hG : witnessG = witnessHom (1, 0) := by
    simp [witnessHom, ZMod.val_one]
  rw [hG]
  exact ((AddEquiv.ofBijective witnessHom witnessHom_bijective).symm_apply_apply (1, 0)).symm

/-- `witnessDecomp.torsionGen` is literally `witnessT = (17, 9)`. -/
theorem witnessDecomp_torsionGen : witnessDecomp.torsionGen = witnessT := by
  apply witnessDecomp.equiv.injective
  rw [GroupDecomposition.equiv_torsionGen]
  have h1 : (1 : ZMod 8).val = 1 := by decide
  have hT : witnessT = witnessHom (0, 1) := by
    simp [witnessHom, h1]
  rw [hT]
  exact ((AddEquiv.ofBijective witnessHom witnessHom_bijective).symm_apply_apply (0, 1)).symm

/-- Exact group cardinality `|E_{-1, 2}(𝔽_37)| = 40 = 8 * 5`. -/
theorem witness_natCard : Nat.card witnessCurve.Point = 40 := by
  simpa using witnessDecomp.natCard_eq

/-- Concrete non-degenerate `EdDSAConfig` over `E_{-1, 2}(𝔽_37)` with `ℓ = 5`, `c = 8`,
`G = (8, 10)`, `b = 8`, and coordinate-based challenge hash. -/
def witnessConfig : EdDSAConfig witnessCurve.Point Bool Bool where
  ℓ := 5
  order_pos := by norm_num
  c := 8
  cofactor_pos := by norm_num
  basePoint := witnessG
  order_smul_basePoint := five_smul_witnessG
  keyBits := 8
  hashKey sk i := sk && decide (i.val = 3)
  hashNonce _ m := if m then 3 else 2
  hashChal R pk m := R.val.x.val + pk.val.x.val + if m then 1 else 0

/-- Primality of `witnessConfig.ℓ = 5`. -/
local instance instFactPrimeWitnessOrder : Fact witnessConfig.ℓ.Prime :=
  ⟨by change Nat.Prime 5; norm_num⟩

private lemma witnessConfig_secretScalar_false :
    witnessConfig.secretScalar false = 128 := by
  rw [EdDSAConfig.secretScalar_eq_clampScalar]
  have hfn : witnessConfig.hashKey false = fun _ ↦ false := rfl
  rw [hfn, clampScalar_const_false]
  rfl

private lemma witnessConfig_secretScalar_true :
    witnessConfig.secretScalar true = 136 := by
  rw [EdDSAConfig.secretScalar_eq_clampScalar]
  have hfn : witnessConfig.hashKey true = fun i ↦ decide (i.val = 3) := by
    funext i
    simp [witnessConfig]
  rw [hfn, clampScalar_single_bit (k := 3) (by norm_num) (by change 3 ≤ 8 - 3; norm_num)]
  rfl

private lemma witnessConfig_pk_false_eq :
    witnessConfig.derivePublicKey false = (3 : ℕ) • witnessG := by
  rw [witnessConfig.derivePublicKey_eq_smul, witnessConfig_secretScalar_false,
    ← witnessConfig.mod_order_smul_basePoint 128]
  rfl

private lemma witnessConfig_pk_true_eq :
    witnessConfig.derivePublicKey true = witnessG := by
  rw [witnessConfig.derivePublicKey_eq_smul, witnessConfig_secretScalar_true,
    ← witnessConfig.mod_order_smul_basePoint 136]
  have h1 : (136 % witnessConfig.ℓ) • witnessConfig.basePoint = (1 : ℕ) • witnessG := rfl
  rw [h1, one_nsmul]

private lemma witnessConfig_cofactor_smul_pk_ne_zero (sk : Bool) :
    witnessConfig.c • witnessConfig.derivePublicKey sk ≠ 0 := by
  cases sk
  · rw [witnessConfig_pk_false_eq]
    have hbase : witnessG = witnessConfig.basePoint := rfl
    rw [hbase, ← mul_nsmul', ← witnessConfig.mod_order_smul_basePoint (witnessConfig.c * 3)]
    have h4 : ((witnessConfig.c * 3) % witnessConfig.ℓ) • witnessConfig.basePoint =
        (4 : ℕ) • witnessG := rfl
    rw [h4]
    intro h
    have hx := congrArg (fun P : witnessCurve.Point ↦ P.val.x) h
    simp only [four_smul_witnessG_xy.1, CompleteTwistedEdwards.zero_x] at hx
    exact absurd hx (by decide)
  · rw [witnessConfig_pk_true_eq]
    have hbase : witnessG = witnessConfig.basePoint := rfl
    rw [hbase, ← witnessConfig.mod_order_smul_basePoint witnessConfig.c]
    have h3 : (witnessConfig.c % witnessConfig.ℓ) • witnessConfig.basePoint =
        (3 : ℕ) • witnessG := rfl
    rw [h3]
    intro h
    have hx := congrArg (fun P : witnessCurve.Point ↦ P.val.x) h
    simp only [three_smul_witnessG_xy.1, CompleteTwistedEdwards.zero_x] at hx
    exact absurd hx (by decide)

/-- Unconditional witness of Algorithm 1 + Algorithm 2 completeness
(`EdDSAConfig.verify_sign_eq_true`) on `E_{-1, 2}(𝔽_37)`. -/
theorem witness_verify_sign (sk m : Bool) :
    witnessConfig.verify m
      (witnessConfig.sign m sk (witnessConfig.derivePublicKey sk))
      (witnessConfig.derivePublicKey sk) = true :=
  witnessConfig.verify_sign_eq_true m sk (witnessConfig_cofactor_smul_pk_ne_zero sk)

private lemma witness_challenge_ne :
    (witnessConfig.challenge
        (witnessConfig.signingOracle false false (witnessConfig.derivePublicKey false)).R
        (witnessConfig.derivePublicKey false) false : ZMod witnessConfig.ℓ) ≠
      (witnessConfig.challenge
        (witnessConfig.signingOracle false false (witnessConfig.derivePublicKey false)).R
        witnessG false : ZMod witnessConfig.ℓ) := by
  have hR :
      (witnessConfig.signingOracle false false (witnessConfig.derivePublicKey false)).R =
        (2 : ℕ) • witnessG := by
    rw [EdDSAConfig.signingOracle_R, EdDSAConfig.nonceScalar_eq_mod]
    rfl
  rw [hR, witnessConfig_pk_false_eq,
    EdDSAConfig.challenge_eq_hashChal, EdDSAConfig.challenge_eq_hashChal]
  have h1 : witnessConfig.hashChal ((2 : ℕ) • witnessG) ((3 : ℕ) • witnessG) false =
      ((2 : ℕ) • witnessG).val.x.val + ((3 : ℕ) • witnessG).val.x.val + 0 := rfl
  have h2 : witnessConfig.hashChal ((2 : ℕ) • witnessG) witnessG false =
      ((2 : ℕ) • witnessG).val.x.val + witnessG.val.x.val + 0 := rfl
  rw [h1, h2, two_smul_witnessG_xy.1, three_smul_witnessG_xy.1, witnessG_x]
  change ((25 + 12 + 0 : ℕ) : ZMod 5) ≠ ((25 + 8 + 0 : ℕ) : ZMod 5)
  decide

/-- Unconditional non-degenerate witness of the end-to-end Double Public Key Signing Function
Oracle Attack (`EdDSAConfig.doublePkAttack_forges_arbitrary_message`) on `E_{-1, 2}(𝔽_37)`,
recovering `s mod 5 = 3` and forging a valid signature on the fresh message `true`. -/
theorem witness_doublePk_attack :
    recoverScalar witnessConfig.ℓ
        (witnessConfig.signingOracle false false (witnessConfig.derivePublicKey false)).S
        (witnessConfig.signingOracle false false witnessG).S
        (witnessConfig.challenge
          (witnessConfig.signingOracle false false (witnessConfig.derivePublicKey false)).R
          (witnessConfig.derivePublicKey false) false)
        (witnessConfig.challenge
          (witnessConfig.signingOracle false false (witnessConfig.derivePublicKey false)).R
          witnessG false) =
        (witnessConfig.secretScalar false : ZMod witnessConfig.ℓ) ∧
      witnessConfig.verify true
        (witnessConfig.forgeSignature
          (recoverScalar witnessConfig.ℓ
            (witnessConfig.signingOracle false false (witnessConfig.derivePublicKey false)).S
            (witnessConfig.signingOracle false false witnessG).S
            (witnessConfig.challenge
              (witnessConfig.signingOracle false false (witnessConfig.derivePublicKey false)).R
              (witnessConfig.derivePublicKey false) false)
            (witnessConfig.challenge
              (witnessConfig.signingOracle false false (witnessConfig.derivePublicKey false)).R
              witnessG false))
          (witnessConfig.derivePublicKey false) 4 true)
        (witnessConfig.derivePublicKey false) = true :=
  witnessConfig.doublePkAttack_forges_arbitrary_message false false
    (witnessConfig.derivePublicKey false) witnessG
    (witnessConfig_cofactor_smul_pk_ne_zero false) witness_challenge_ne 4 true

/-- Unconditional witness of formal `CslibFrontier` EUF-CMA break with probability `1`
(`EdDSAConfig.succProbability_doublePkEufCma_eq_one`) on `E_{-1, 2}(𝔽_37)`. -/
theorem witness_doublePkEufCma_eq_one :
    Experiment.succProbability
      (witnessConfig.doublePkEufCmaExperiment
        (pure (witnessConfig.derivePublicKey false, false))
        (witnessConfig.doublePkForger false
          (witnessConfig.derivePublicKey false) witnessG true 4)) = 1 := by
  refine witnessConfig.succProbability_doublePkEufCma_eq_one
    (pure (witnessConfig.derivePublicKey false, false))
    false (witnessConfig.derivePublicKey false) witnessG true 4 (by decide) ?_
  intro keys hkeys
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
  subst hkeys
  exact ⟨rfl, witnessConfig_cofactor_smul_pk_ne_zero false, witness_challenge_ne⟩

/-- Unconditional witness of formal `CslibFrontier` SUF-CMA break with probability `1`
(`EdDSAConfig.succProbability_doublePkSufCma_eq_one`) on `E_{-1, 2}(𝔽_37)`. -/
theorem witness_doublePkSufCma_eq_one :
    Experiment.succProbability
      (witnessConfig.doublePkSufCmaExperiment
        (pure (witnessConfig.derivePublicKey false, false))
        (witnessConfig.doublePkForger false
          (witnessConfig.derivePublicKey false) witnessG true 4)) = 1 := by
  refine witnessConfig.succProbability_doublePkSufCma_eq_one
    (pure (witnessConfig.derivePublicKey false, false))
    false (witnessConfig.derivePublicKey false) witnessG true 4 (by decide) ?_
  intro keys hkeys
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
  subst hkeys
  exact ⟨rfl, witnessConfig_cofactor_smul_pk_ne_zero false, witness_challenge_ne⟩

/-- Unconditional witness of the small-order public key SBS forgery (`verifyEqCofactored` holds on
both messages `false` and `true`) and Algorithm 2's rejection (`verify = false`) for `witnessT`. -/
theorem witness_smallOrder_sbs_attack :
    witnessConfig.verifyEqCofactored false ⟨witnessG, 1⟩ witnessT ∧
      witnessConfig.verifyEqCofactored true ⟨witnessG, 1⟩ witnessT ∧
      witnessConfig.verify false ⟨witnessG, 1⟩ witnessT = false := by
  have h1 : (1 : ℕ) • witnessConfig.basePoint = witnessG := one_nsmul witnessG
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h1] using
      witnessConfig.smallOrder_verifyEqCofactored_any_message eight_smul_witnessT 1 false
  · simpa only [h1] using
      witnessConfig.smallOrder_verifyEqCofactored_any_message eight_smul_witnessT 1 true
  · exact witnessConfig.verify_eq_false_of_smallOrder eight_smul_witnessT false ⟨witnessG, 1⟩

private lemma witnessG_add_T_x : (witnessG + witnessT).val.x = 7 := by
  simp only [CompleteTwistedEdwards.add_x, witnessCurve_d,
    witnessG_x, witnessG_y, witnessT_x, witnessT_y]
  rw [div_eq_iff (by decide)]
  decide

/-- Unconditional witness of cofactorless verification disagreement on the mixed-order public key
`witnessG + witnessT` (`EdDSAConfig.verifyEqCofactorless_disagree_of_mixedOrder`). -/
theorem witness_mixedOrder_cofactorless_disagreement :
    ¬ (witnessConfig.verifyEqCofactorlessRaw false ⟨witnessG, 1⟩ (witnessG + witnessT) ∧
      witnessConfig.verifyEqCofactorlessReduced false ⟨witnessG, 1⟩ (witnessG + witnessT)) := by
  let D : GroupDecomposition witnessCurve.Point witnessConfig.ℓ witnessConfig.c := witnessDecomp
  apply witnessConfig.verifyEqCofactorless_disagree_of_mixedOrder D
  have ht : D.torsionCoord (witnessG + witnessT) = 1 := by
    change witnessDecomp.torsionCoord (witnessG + witnessT) = 1
    rw [← witnessDecomp_basePoint, ← witnessDecomp_torsionGen]
    simp
  have hchal : witnessConfig.challenge witnessG (witnessG + witnessT) false = 15 := by
    rw [EdDSAConfig.challenge_eq_hashChal]
    have h : witnessConfig.hashChal witnessG (witnessG + witnessT) false =
        witnessG.val.x.val + (witnessG + witnessT).val.x.val + 0 := rfl
    rw [h, witnessG_x, witnessG_add_T_x]
    decide
  change ((witnessConfig.challenge witnessG (witnessG + witnessT) false : ZMod witnessConfig.c) -
      ((witnessConfig.challenge witnessG (witnessG + witnessT) false % witnessConfig.ℓ : ℕ) :
        ZMod witnessConfig.c)) * D.torsionCoord (witnessG + witnessT) ≠ 0
  rw [ht, mul_one, hchal]
  change ((15 : ℕ) : ZMod 8) - ((15 % 5 : ℕ) : ZMod 8) ≠ 0
  decide

/-- Unconditional witness that reducing `c * H` modulo `ℓ` before scalar multiplication fails to
clear the `8`-torsion perturbation `witnessT`
(`EdDSAConfig.verifyEqCofactoredBadOrder_fails_clear`). -/
theorem witness_badOrder_cofactor_fails :
    ((witnessConfig.c * witnessConfig.challenge witnessG witnessG true) % witnessConfig.ℓ) •
        (witnessG + witnessT) ≠
      ((witnessConfig.c * witnessConfig.challenge witnessG witnessG true) % witnessConfig.ℓ) •
        witnessG := by
  apply witnessConfig.verifyEqCofactoredBadOrder_fails_clear (sig := ⟨witnessG, 1⟩)
  have hchal : witnessConfig.challenge witnessG witnessG true = 17 := by
    rw [EdDSAConfig.challenge_eq_hashChal]
    have h : witnessConfig.hashChal witnessG witnessG true =
        witnessG.val.x.val + witnessG.val.x.val + 1 := rfl
    rw [h, witnessG_x]
    decide
  change ((witnessConfig.c * witnessConfig.challenge witnessG witnessG true) % witnessConfig.ℓ) •
      witnessT ≠ 0
  rw [hchal]
  change ((8 * 17) % 5) • witnessT ≠ 0
  rw [show (8 * 17) % 5 = 1 by decide, one_nsmul]
  intro h
  have hx := congrArg (fun P : witnessCurve.Point ↦ P.val.x) h
  simp only [witnessT_x, CompleteTwistedEdwards.zero_x] at hx
  exact absurd hx (by decide)

/-- Unconditional witness of Countermeasure 1 & 2 correctness and exact EUF-CMA/SUF-CMA
equivalence on `E_{-1, 2}(𝔽_37)`. -/
theorem witness_countermeasures_correct_and_equiv
    (A : Signature.Forger witnessCurve.Point Bool (EdDSASignature witnessCurve.Point)) :
    (witnessConfig.storedSignatureScheme (pure false)).Correct ∧
      (witnessConfig.rederivedSignatureScheme (pure false)).Correct ∧
      ProbComp.eval ((witnessConfig.storedSignatureScheme (pure false)).eufCmaExperiment A) =
        ProbComp.eval
          ((witnessConfig.rederivedSignatureScheme (pure false)).eufCmaExperiment A) ∧
      ProbComp.eval ((witnessConfig.storedSignatureScheme (pure false)).sufCmaExperiment A) =
        ProbComp.eval
          ((witnessConfig.rederivedSignatureScheme (pure false)).sufCmaExperiment A) := by
  have hvalid : ∀ sk ∈ (ProbComp.eval (pure false)).support,
      witnessConfig.c • witnessConfig.derivePublicKey sk ≠ 0 := by
    intro sk _
    exact witnessConfig_cofactor_smul_pk_ne_zero sk
  exact ⟨witnessConfig.storedSignatureScheme_correct (pure false) hvalid,
    witnessConfig.rederivedSignatureScheme_correct (pure false) hvalid,
    witnessConfig.storedSignatureScheme_eufCma_eq_rederived (pure false) A,
    witnessConfig.storedSignatureScheme_sufCma_eq_rederived (pure false) A⟩

end Papers.arxiv_2308_15009
