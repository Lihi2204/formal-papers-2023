module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor McSpirit, Ken Ono, "Hypergeometry
   and the AGM over Finite Fields", arXiv:2302.10387, https://arxiv.org/abs/2302.10387v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2302_10387.Defs
public import Papers.arxiv_2302_10387.Hypergeometric
import PaperLib.NumberTheory.ClassFieldHecke.DeuringReduction
import PaperLib.NumberTheory.ClassFieldHecke.SupersingularMass
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_10387.JellyfishGraph
import Papers.arxiv_2302_10387.LegendreCurves
import Papers.arxiv_2302_10387.LegendreLambdas
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.NumberTheory.BinaryQuadraticForm.Content

/-!
# Standing-Hypothesis Non-Vacuity and Compiled-Source Counterexamples

This module establishes standing-hypothesis non-vacuity over `ZMod 7`, `ZMod 23`, and
`GaloisField 7 3` (`q = 343`), together with compiling counterexamples over genuine carriers for all
five discrepancies documented in `README.md#formalization-notes`:

1. **Equations (1.4)–(1.5) and L175**: at `q = 11` with `(a₁, b₁) = (1, 3)` and
   `agmStep (1, 3) = (2, 6)`, the unnormalized character sum equals `4` at both pairs, so the
   `1 / (2a)` normalization breaks AGM invariance (`2 ≠ 1` in `ZMod 11`) while Eq. (1.5) has a
   sign discrepancy (`4 ≠ -4` in `ℂ`).
2. **Equation (1.6)**: at `q = 11, λ = 3`, `a₃(11) = -4 ≠ 4 = -11 * {}_2F_1(φ, φ; ε | 3)_{11}`
   (missing the factor `φ(-1) = -1` for `q ≡ 3 (mod 4)`).
3. **Lemma 3.7 (`lem: lambdas`)**: at `q = 23, t = 0, j = 19`, `L_{\mathbb{F}_{23}}(0, 19) = 4`
   rather than `2`.
4. **Lemma 3.5 (`lem: supersingular`)**: fails both for primes with `h(-q) > 1`
   (`M_{\mathbb{F}_{23}}(0) = 2 ≠ 3 = h(-23)`) and for odd prime powers `q = p^r` with `r ≥ 3`
   (`M_{\mathbb{F}_{343}}(0) = 1 ≠ 7 = h(-343)`).
5. **Theorem 1.1(2) (`thm: classnumber`)**: at `q = 7^3 = 343`, using `h(-343) = 7` yields
   `367 ≠ 343`, whereas replacing `h(-343)` by `h(-7) = 1` yields `343`.

All computations over `GaloisField 7 3` are purely algebraic, using `GaloisField.card`,
`SupersingularMass.isSupersingular_j_pow_sq`, and descent to `ZMod 7`.

## Source correspondence

* `arXiv:2302.10387`, `Hyper_Jelly_Draft.tex`: Equations (1.4)–(1.6) (lines 150–188),
  Theorem 1.1(2) (lines 242–254), Lemma 3.5 (lines 426–433), and Lemma 3.7 (lines 452–468).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_10387

open TauCeti TauCeti.BurnsideMass TauCeti.SupersingularMass WeierstrassCurve

local instance instFactPrime7_cx : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrime11_cx : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrime23_cx : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ### 1. Standing-Hypothesis Non-Vacuity -/

private theorem zmod_card_eq (p : ℕ) : Nat.card (ZMod p) = p :=
  Nat.card_zmod p

private theorem gf343_card : Nat.card (GaloisField 7 3) = 343 := by
  rw [GaloisField.card 7 3 (by decide : 3 ≠ 0)]
  norm_num

private theorem gf343_ringChar : ringChar (GaloisField 7 3) = 7 :=
  ringChar.eq (GaloisField 7 3) 7

/-- Standing hypotheses hold over `ZMod 7` (`q = 7`), witnessed by `(4, 2)`. -/
theorem nonvacuity_zmod7 :
    Finite (ZMod 7) ∧ Nat.card (ZMod 7) % 4 = 3 ∧ Nat.card (ZMod 7) % 8 = 7 ∧
      ringChar (ZMod 7) ≠ 2 ∧ ringChar (ZMod 7) ≠ 3 ∧ Nonempty (AdmissiblePair (ZMod 7)) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zmod_card_eq]
  · rw [zmod_card_eq]
  · rw [ZMod.ringChar_zmod_n]; decide
  · rw [ZMod.ringChar_zmod_n]; decide
  · exact ⟨⟨4, 2, by decide, by decide, by decide, by decide, ⟨1, by decide⟩⟩⟩

/-- Standing hypotheses hold over `ZMod 23` (`q = 23`), witnessed by `(1, 2)`. -/
theorem nonvacuity_zmod23 :
    Finite (ZMod 23) ∧ Nat.card (ZMod 23) % 4 = 3 ∧ Nat.card (ZMod 23) % 8 = 7 ∧
      ringChar (ZMod 23) ≠ 2 ∧ ringChar (ZMod 23) ≠ 3 ∧ Nonempty (AdmissiblePair (ZMod 23)) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zmod_card_eq]
  · rw [zmod_card_eq]
  · rw [ZMod.ringChar_zmod_n]; decide
  · rw [ZMod.ringChar_zmod_n]; decide
  · exact ⟨⟨1, 2, by decide, by decide, by decide, by decide, ⟨5, by decide⟩⟩⟩

/-- Standing hypotheses hold over `GaloisField 7 3` (`q = 343`), witnessed via `ZMod 7`
embedding of `(4, 2)`. -/
theorem nonvacuity_gf343 :
    Finite (GaloisField 7 3) ∧ Nat.card (GaloisField 7 3) % 4 = 3 ∧
      Nat.card (GaloisField 7 3) % 8 = 7 ∧ ringChar (GaloisField 7 3) ≠ 2 ∧
      ringChar (GaloisField 7 3) ≠ 3 ∧ Nonempty (AdmissiblePair (GaloisField 7 3)) := by
  let ι : ZMod 7 →+* GaloisField 7 3 := algebraMap (ZMod 7) (GaloisField 7 3)
  have hinj : Function.Injective ι := ι.injective
  have hne4 : ι 4 ≠ 0 := fun h ↦ by
    have : (4 : ZMod 7) = 0 := hinj (h.trans (map_zero ι).symm)
    exact absurd this (by decide)
  have hne2 : ι 2 ≠ 0 := fun h ↦ by
    have : (2 : ZMod 7) = 0 := hinj (h.trans (map_zero ι).symm)
    exact absurd this (by decide)
  have hne42 : ι 4 ≠ ι 2 := fun h ↦ absurd (hinj h) (by decide)
  have hne4neg2 : ι 4 ≠ -ι 2 := fun h ↦ by
    have h' : ι 4 = ι (-2) := by rwa [map_neg]
    exact absurd (hinj h') (by decide)
  have hsq : IsSquare (ι 4 * ι 2) := by
    refine ⟨1, ?_⟩
    rw [← map_mul, show (4 * 2 : ZMod 7) = 1 by decide, map_one, mul_one]
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ⟨⟨ι 4, ι 2, hne4, hne2, hne42, hne4neg2, hsq⟩⟩⟩
  · rw [gf343_card]
  · rw [gf343_card]
  · rw [gf343_ringChar]; decide
  · rw [gf343_ringChar]; decide

/-! ### 2. Computable `ZMod p` and Binary Quadratic Form Helpers -/

private theorem quadraticChar_zmod_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    quadraticChar (ZMod p) a =
      if a = 0 then 0 else if a ^ (p / 2) = 1 then 1 else -1 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hrc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    rw [ite_eq_right_iff.mpr (fun h ↦ (ha h).elim)]
    rw [quadraticChar_apply, quadraticCharFun_eq_pow_of_char_ne_two hrc ha, ZMod.card]

private theorem isSquare_zmod_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    IsSquare a ↔ a = 0 ∨ a ^ (p / 2) = 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hrc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    rw [FiniteField.isSquare_iff hrc ha, ZMod.card]
    exact ⟨Or.inr, fun h ↦ h.resolve_left ha⟩

private def weierstrassEqCard (p : ℕ) [NeZero p] (W : WeierstrassCurve (ZMod p)) : ℕ :=
  (Finset.univ.filter fun q : ZMod p × ZMod p ↦
    q.2 ^ 2 + W.a₁ * q.1 * q.2 + W.a₃ * q.2 =
      q.1 ^ 3 + W.a₂ * q.1 ^ 2 + W.a₄ * q.1 + W.a₆).card

private theorem frobeniusTrace_zmod_eq (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve (ZMod p)) :
    W.frobeniusTrace = (p : ℤ) + 1 - ((weierstrassEqCard p W : ℤ) + 1) := by
  classical
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def, zmod_card_eq]
  have hcard : Nat.card { q : ZMod p × ZMod p // W.toAffine.Equation q.1 q.2 } =
      weierstrassEqCard p W := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext q
    rw [Finset.mem_filter, Finset.mem_filter, WeierstrassCurve.Affine.equation_iff]
  rw [hcard]
  push_cast
  rfl

private def fastReducedPairs (D s : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) s ×ˢ Finset.Icc (-(s : ℤ)) s).filter fun p ↦
    (p.2 ^ 2 + D) % (4 * p.1) = 0 ∧
      |p.2| ≤ p.1 ∧ p.1 ≤ (p.2 ^ 2 + D) / (4 * p.1) ∧
        (|p.2| = p.1 ∨ p.1 = (p.2 ^ 2 + D) / (4 * p.1) → 0 ≤ p.2)

private def pairToForm (D : ℕ) : ℤ × ℤ ↪ BinaryQuadraticForm ℤ where
  toFun p := ⟨p.1, p.2, (p.2 ^ 2 + D) / (4 * p.1)⟩
  inj' _ _ h := Prod.ext (congrArg BinaryQuadraticForm.a h) (congrArg BinaryQuadraticForm.b h)

private theorem reducedForms_eq_map_fastReducedPairs {D s : ℕ} (hD : D ≠ 0)
    (hs : D / 3 < (s + 1) ^ 2) :
    reducedForms D = (fastReducedPairs D s).map (pairToForm D) := by
  ext ⟨a, b, c⟩
  rw [mem_reducedForms hD, Finset.mem_map]
  constructor
  · rintro ⟨hdisc, hred⟩
    have hnonneg : 0 ≤ a := (abs_nonneg b).trans hred.1
    rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc
    have ha_pos : 0 < a := by
      rcases eq_or_lt_of_le hnonneg with rfl | hpos
      · have : b = 0 := by simpa using hred.1
        subst this
        norm_num at hdisc
        omega
      · exact hpos
    have hbb : b ^ 2 ≤ a ^ 2 := by
      have hab : |b| ≤ a := hred.1
      nlinarith [sq_abs b, abs_nonneg b]
    have hac : a ^ 2 ≤ a * c := by
      have hle : a ≤ c := hred.2.1
      nlinarith
    have h3a2 : 3 * a ^ 2 ≤ (D : ℤ) := by nlinarith
    lift a to ℕ using ha_pos.le with aN
    have haN_pos : 0 < aN := by exact_mod_cast ha_pos
    have haN_sq : aN ^ 2 ≤ D / 3 := by
      have : 3 * aN ^ 2 ≤ D := by exact_mod_cast h3a2
      omega
    have haN_le : aN ≤ s := by
      by_contra hgt
      have hle : s + 1 ≤ aN := by omega
      have hsq : (s + 1) ^ 2 ≤ aN ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    have ha_le : (aN : ℤ) ≤ s := by exact_mod_cast haN_le
    have hb_le : |b| ≤ (s : ℤ) := hred.1.trans ha_le
    have h4ac : 4 * (aN : ℤ) * c = b ^ 2 + (D : ℤ) := by linarith
    have h4a0 : (4 * (aN : ℤ)) ≠ 0 := by omega
    have hmod : (b ^ 2 + (D : ℤ)) % (4 * (aN : ℤ)) = 0 := by
      rw [← h4ac, Int.mul_emod_right]
    have hdiv : (b ^ 2 + (D : ℤ)) / (4 * (aN : ℤ)) = c := by
      rw [← h4ac, Int.mul_ediv_cancel_left c h4a0]
    refine ⟨((aN : ℤ), b), ?_, ?_⟩
    · simp only [fastReducedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by exact_mod_cast haN_pos, ha_le⟩, abs_le.mp hb_le⟩, hmod, hred.1, ?_, ?_⟩
      · simpa [hdiv] using hred.2.1
      · simpa [hdiv] using hred.2.2
    · change (⟨(aN : ℤ), b, (b ^ 2 + (D : ℤ)) / (4 * (aN : ℤ))⟩ : BinaryQuadraticForm ℤ) =
        ⟨(aN : ℤ), b, c⟩
      rw [hdiv]
  · rintro ⟨⟨a', b'⟩, hp, hEq⟩
    simp only [fastReducedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨ha1, _⟩, ⟨_, _⟩⟩, hmod, hba, hac, hbdry⟩ := hp
    have hmul : 4 * a' * ((b' ^ 2 + (D : ℤ)) / (4 * a')) = b' ^ 2 + (D : ℤ) :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)
    have ha' : a' = a := congrArg BinaryQuadraticForm.a hEq
    have hb' : b' = b := congrArg BinaryQuadraticForm.b hEq
    have hc' : (b' ^ 2 + (D : ℤ)) / (4 * a') = c := congrArg BinaryQuadraticForm.c hEq
    rw [← ha', ← hb', ← hc']
    refine ⟨?_, ⟨hba, hac, hbdry⟩⟩
    rw [BinaryQuadraticForm.discrim_def, discrim]
    linarith

private theorem quadClassNumber_eq_fast {D s : ℕ} (hD : D ≠ 0) (hs : D / 3 < (s + 1) ^ 2) :
    quadClassNumber D =
      ((fastReducedPairs D s).filter fun p ↦
        Int.gcd p.1 (Int.gcd p.2 ((p.2 ^ 2 + D) / (4 * p.1))) = 1).card := by
  have hprim : primitiveReducedForms D =
      (reducedForms D).filter fun f ↦ Int.gcd f.a (Int.gcd f.b f.c) = 1 := by
    ext f
    rw [TauCeti.mem_primitiveReducedForms hD, Finset.mem_filter, TauCeti.mem_reducedForms hD,
      TauCeti.BinaryQuadraticForm.isPrimitive_iff, TauCeti.BinaryQuadraticForm.content_def]
    exact and_assoc.symm
  rw [quadClassNumber_def, hprim, reducedForms_eq_map_fastReducedPairs hD hs,
    Finset.filter_map, Finset.card_map]
  rfl

private theorem six_mul_hurwitzClassNumber_eq_fast {D s : ℕ} (hD : D ≠ 0)
    (hs : D / 3 < (s + 1) ^ 2) :
    (6 : ℚ) * TauCeti.hurwitzClassNumber D =
      ((∑ p ∈ fastReducedPairs D s,
        if p.2 = 0 ∧ p.1 = (p.2 ^ 2 + D) / (4 * p.1) then 3
        else if p.1 = p.2 ∧ p.2 = (p.2 ^ 2 + D) / (4 * p.1) then 2 else 6 : ℕ) : ℚ) := by
  rw [TauCeti.hurwitzClassNumber_of_ne_zero hD, reducedForms_eq_map_fastReducedPairs hD hs,
    Finset.sum_map, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : p.1 ≠ 0 := by
    simp only [fastReducedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    omega
  have hmk : (pairToForm D) p = ⟨p.1, p.2, (p.2 ^ 2 + D) / (4 * p.1)⟩ := rfl
  rw [hmk]
  by_cases h₁ : p.2 = 0 ∧ p.1 = (p.2 ^ 2 + D) / (4 * p.1)
  · have hform : (⟨p.1, p.2, (p.2 ^ 2 + (D : ℤ)) / (4 * p.1)⟩ : BinaryQuadraticForm ℤ) =
        ⟨p.1, 0, p.1⟩ := by
      rw [← h₁.2, h₁.1]
    rw [hform, TauCeti.reducedFormWeight_self_zero_self]
    split_ifs
    norm_num
  · by_cases h₂ : p.1 = p.2 ∧ p.2 = (p.2 ^ 2 + D) / (4 * p.1)
    · have hform : (⟨p.1, p.2, (p.2 ^ 2 + (D : ℤ)) / (4 * p.1)⟩ : BinaryQuadraticForm ℤ) =
          ⟨p.1, p.1, p.1⟩ := by
        rw [← h₂.2, ← h₂.1]
      rw [hform, TauCeti.reducedFormWeight_self_self_self hp1]
      split_ifs
      norm_num
    · rw [TauCeti.reducedFormWeight_eq_one h₁ h₂]
      split_ifs
      norm_num

/-! ### 3. Discrepancy 1: Equations (1.4)–(1.5) and L175 at `q = 11` -/

/-- `-1` is not a square in `ZMod 11`. -/
theorem not_isSquare_neg_one_zmod11 : ¬ IsSquare (-1 : ZMod 11) := by
  apply not_isSquare_neg_one_of_card_mod_four
  rw [zmod_card_eq]

/-- Admissible pair `(1, 3)` in `ZMod 11` (`1 * 3 = 3 = 5^2`). -/
def zmod11Pair13 : AdmissiblePair (ZMod 11) :=
  ⟨1, 3, by decide, by decide, by decide, by decide, ⟨5, by decide⟩⟩

@[simp]
theorem zmod11Pair13_a : zmod11Pair13.a = 1 := by rfl

@[simp]
theorem zmod11Pair13_b : zmod11Pair13.b = 3 := by rfl

/-- Admissible pair `(2, 6)` in `ZMod 11` (`2 * 6 = 1 = 1^2`). -/
def zmod11Pair26 : AdmissiblePair (ZMod 11) :=
  ⟨2, 6, by decide, by decide, by decide, by decide, ⟨1, by decide⟩⟩

@[simp]
theorem zmod11Pair26_a : zmod11Pair26.a = 2 := by rfl

@[simp]
theorem zmod11Pair26_b : zmod11Pair26.b = 6 := by rfl

/-- `agmStep (1, 3) = (2, 6)` in `ZMod 11`. -/
theorem agmStep_zmod11Pair13 :
    agmStep not_isSquare_neg_one_zmod11 zmod11Pair13 = zmod11Pair26 := by
  rw [agmStep_eq_iff, zmod11Pair26_a, zmod11Pair26_b, zmod11Pair13_a, zmod11Pair13_b]
  refine ⟨?_, by decide⟩
  rw [eq_div_iff (by decide : (2 : ZMod 11) ≠ 0)]
  decide

/-- **Discrepancy 1 (`Eq. (1.4)–(1.5)` & `L175`) at `q = 11`**:
For `v₁ = (1, 3)` and `v₂ = agmStep v₁ = (2, 6)` in `ZMod 11`, the unnormalized character sums
both equal `4`, so dividing by `2a` in `ZMod 11` breaks AGM invariance (`2 ≠ 1`), while in `ℂ`
the unnormalized sum `4` differs in sign from `11 * {}_2F_1(φ, φ; ε | 1 - λ₁)_{11} = -4`. -/
theorem discrepancy1_eq14_15_l175_zmod11 :
    let v₁ := zmod11Pair13
    let v₂ := agmStep not_isSquare_neg_one_zmod11 v₁
    let S₁ : ℤ :=
      ∑ x : ZMod 11, quadraticChar (ZMod 11) (x * (x - 1) * (x - (1 - v₁.legendreParam)))
    let S₂ : ℤ :=
      ∑ x : ZMod 11, quadraticChar (ZMod 11) (x * (x - 1) * (x - (1 - v₂.legendreParam)))
    let φ : MulChar (ZMod 11) ℂ := (quadraticChar (ZMod 11)).ringHomComp (Int.castRingHom ℂ)
    v₂.a = 2 ∧ v₂.b = 6 ∧ S₁ = 4 ∧ S₂ = 4 ∧
      (2 * v₁.a)⁻¹ * (S₁ : ZMod 11) = 2 ∧ (2 * v₂.a)⁻¹ * (S₂ : ZMod 11) = 1 ∧
      (2 * v₁.a)⁻¹ * (S₁ : ZMod 11) ≠ (2 * v₂.a)⁻¹ * (S₂ : ZMod 11) ∧
      (S₁ : ℂ) = 4 ∧ (11 : ℂ) * greene2F1 φ φ 1 (1 - v₁.legendreParam) = -4 ∧
      (S₁ : ℂ) ≠ (11 : ℂ) * greene2F1 φ φ 1 (1 - v₁.legendreParam) := by
  intro v₁ v₂ S₁ S₂ φ
  have hv₂ : v₂ = zmod11Pair26 := agmStep_zmod11Pair13
  have hva : v₂.a = 2 := by rw [hv₂, zmod11Pair26_a]
  have hvb : v₂.b = 6 := by rw [hv₂, zmod11Pair26_b]
  have hlam₁ : 1 - v₁.legendreParam = 3 := by
    rw [AdmissiblePair.legendreParam_def]
    simp only [v₁, zmod11Pair13_a, zmod11Pair13_b]
    have hdiv : (3 : ZMod 11) ^ 2 / 1 ^ 2 = -2 := by
      rw [div_eq_iff (by decide : (1 : ZMod 11) ^ 2 ≠ 0)]
      decide
    rw [hdiv]
    decide
  have hlam₂ : 1 - v₂.legendreParam = 3 := by
    rw [AdmissiblePair.legendreParam_def, hva, hvb]
    have hdiv : (6 : ZMod 11) ^ 2 / 2 ^ 2 = -2 := by
      rw [div_eq_iff (by decide : (2 : ZMod 11) ^ 2 ≠ 0)]
      decide
    rw [hdiv]
    decide
  have hsum3 :
      ∑ x : ZMod 11, quadraticChar (ZMod 11) (x * (x - 1) * (x - 3)) = 4 := by
    simp_rw [quadraticChar_zmod_eq (p := 11) (by decide)]
    decide
  have hS₁ : S₁ = 4 := by dsimp only [S₁]; rw [hlam₁]; exact hsum3
  have hS₂ : S₂ = 4 := by dsimp only [S₂]; rw [hlam₂]; exact hsum3
  have hI₁ : (2 * v₁.a)⁻¹ * (S₁ : ZMod 11) = 2 := by
    rw [hS₁]; simp only [v₁, zmod11Pair13_a]
    exact (inv_mul_eq_iff_eq_mul₀ (by decide : (2 * (1 : ZMod 11)) ≠ 0)).mpr (by decide)
  have hI₂ : (2 * v₂.a)⁻¹ * (S₂ : ZMod 11) = 1 := by
    rw [hS₂, hva]
    exact (inv_mul_eq_iff_eq_mul₀ (by decide : (2 * (2 : ZMod 11)) ≠ 0)).mpr (by decide)
  have hIne : (2 * v₁.a)⁻¹ * (S₁ : ZMod 11) ≠ (2 * v₂.a)⁻¹ * (S₂ : ZMod 11) := by
    rw [hI₁, hI₂]; decide
  have hrc11 : ringChar (ZMod 11) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have htr3 : (legendreCurve (3 : ZMod 11)).frobeniusTrace = -4 := by
    rw [legendreCurve_frobeniusTrace_eq_neg_sum_quadraticChar hrc11, hsum3]
  have h2f1 : (11 : ℂ) * greene2F1 φ φ 1 (1 - v₁.legendreParam) = -4 := by
    rw [hlam₁]
    have h := legendreCurve_frobeniusTrace_eq_greene2F1_of_card_mod_four
      (F := ZMod 11) (by rw [ZMod.card]) (by decide : (3 : ZMod 11) ≠ 0)
      (by decide : (3 : ZMod 11) ≠ 1)
    dsimp only at h
    rw [ZMod.card] at h
    change ((legendreCurve (3 : ZMod 11)).frobeniusTrace : ℂ) =
      (11 : ℂ) * greene2F1 φ φ 1 (3 : ZMod 11) at h
    rw [← h, htr3]
    norm_num
  have hS₁C : (S₁ : ℂ) = 4 := by rw [hS₁]; norm_num
  have hCne : (S₁ : ℂ) ≠ (11 : ℂ) * greene2F1 φ φ 1 (1 - v₁.legendreParam) := by
    rw [hS₁C, h2f1]; norm_num
  exact ⟨hva, hvb, hS₁, hS₂, hI₁, hI₂, hIne, hS₁C, h2f1, hCne⟩

/-! ### 4. Discrepancy 2: Equation (1.6) at `q = 11, λ = 3` -/

/-- **Discrepancy 2 (`Eq. (1.6)`) at `q = 11, λ = 3`**:
`a₃(11) = -4` whereas `-11 * {}_2F_1(φ, φ; ε | 3)_{11} = 4`, refuting the sign in Eq. (1.6). -/
theorem discrepancy2_eq16_zmod11 :
    let φ : MulChar (ZMod 11) ℂ := (quadraticChar (ZMod 11)).ringHomComp (Int.castRingHom ℂ)
    ((legendreCurve (3 : ZMod 11)).frobeniusTrace : ℂ) = -4 ∧
      -((11 : ℂ) * greene2F1 φ φ 1 (3 : ZMod 11)) = 4 ∧
      ((legendreCurve (3 : ZMod 11)).frobeniusTrace : ℂ) ≠
        -((11 : ℂ) * greene2F1 φ φ 1 (3 : ZMod 11)) := by
  intro φ
  have hrc11 : ringChar (ZMod 11) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hsum3 :
      ∑ x : ZMod 11, quadraticChar (ZMod 11) (x * (x - 1) * (x - 3)) = 4 := by
    simp_rw [quadraticChar_zmod_eq (p := 11) (by decide)]
    decide
  have htr : ((legendreCurve (3 : ZMod 11)).frobeniusTrace : ℂ) = -4 := by
    rw [legendreCurve_frobeniusTrace_eq_neg_sum_quadraticChar hrc11, hsum3]
    norm_num
  have h := legendreCurve_frobeniusTrace_eq_greene2F1_of_card_mod_four
    (F := ZMod 11) (by rw [ZMod.card]) (by decide : (3 : ZMod 11) ≠ 0)
    (by decide : (3 : ZMod 11) ≠ 1)
  dsimp only at h
  rw [ZMod.card] at h
  change ((legendreCurve (3 : ZMod 11)).frobeniusTrace : ℂ) =
    (11 : ℂ) * greene2F1 φ φ 1 (3 : ZMod 11) at h
  have hneg : -((11 : ℂ) * greene2F1 φ φ 1 (3 : ZMod 11)) = 4 := by
    rw [← h, htr]; norm_num
  refine ⟨htr, hneg, ?_⟩
  rw [htr, hneg]
  norm_num

/-! ### 5. Discrepancy 3: Lemma 3.7 (`lem: lambdas`) at `q = 23, t = 0, j = 19` -/

private theorem legendreCurve_three_zmod23_trace :
    (legendreCurve (3 : ZMod 23)).frobeniusTrace = 0 := by
  have hrc23 : ringChar (ZMod 23) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  rw [legendreCurve_frobeniusTrace_eq_neg_sum_quadraticChar hrc23]
  simp_rw [quadraticChar_zmod_eq (p := 23) (by decide)]
  decide

private theorem legendreCurve_three_zmod23_j
    (inst : (legendreCurve (3 : ZMod 23)).IsElliptic) :
    (legendreCurve (3 : ZMod 23)).j = 19 := by
  rw [@legendreCurve_j _ _ (3 : ZMod 23) inst]
  rw [div_eq_iff (by decide : (3 : ZMod 23) ^ 2 * (3 - 1) ^ 2 ≠ 0)]
  decide

/-- **Discrepancy 3 (Lemma 3.7 `lem: lambdas`) at `q = 23, t = 0, j = 19`**:
`L_{\mathbb{F}_{23}}(0, 19) = 4 ≠ 2`, witnessed by `λ = 3 = 7^2 ∈ \mathbb{F}_{23}^{\times 2}`. -/
theorem discrepancy3_lemma37_zmod23 (h2 : (2 : ZMod 23) ≠ 0) :
    lambdaCount (ZMod 23) h2 0 (19 : ZMod 23) = 4 ∧
      lambdaCount (ZMod 23) h2 0 (19 : ZMod 23) ≠ 2 := by
  have hq : Nat.card (ZMod 23) % 4 = 3 := by rw [zmod_card_eq]
  have h3 : (3 : ZMod 23) ≠ 0 := by decide
  have hj1728 : (19 : ZMod 23) ≠ 1728 := by decide
  have hne : lambdaCount (ZMod 23) (two_ne_zero_of_card_mod_four hq) 0 (19 : ZMod 23) ≠ 0 := by
    rw [lambdaCount_def]
    apply Nat.ne_of_gt
    rw [Set.ncard_pos]
    refine ⟨3, ?_⟩
    rw [mem_agmLambdas]
    let inst : (legendreCurve (3 : ZMod 23)).IsElliptic :=
      isElliptic_legendreCurve (two_ne_zero_of_card_mod_four hq) (by decide) (by decide)
    exact ⟨⟨7, by decide⟩, by decide, by decide, legendreCurve_three_zmod23_trace,
      legendreCurve_three_zmod23_j inst⟩
  have h4 := lambdaCount_zero_eq_four_of_ne_1728 hq h3 hne hj1728
  refine ⟨h4, ?_⟩
  rw [h4]
  decide

/-! ### 6. Discrepancy 4: Lemma 3.5 (`lem: supersingular`) at `q = 23` and `q = 343` -/

private theorem zmod23_trace_zero_j_eq (h2 : (2 : ZMod 23) ≠ 0) :
    ∀ (lam : ZMod 23) (_ : IsSquare lam) (h0 : lam ≠ 0) (h1 : lam ≠ 1),
      let _ := isElliptic_legendreCurve h2 h0 h1
      (legendreCurve lam).frobeniusTrace = 0 →
        (legendreCurve lam).j = 19 ∨ (legendreCurve lam).j = 1728 := by
  have hrc23 : ringChar (ZMod 23) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  intro lam hsq h0 h1 inst htr
  rw [isSquare_zmod_iff (p := 23) (by decide)] at hsq
  rw [legendreCurve_frobeniusTrace_eq_neg_sum_quadraticChar hrc23] at htr
  simp_rw [quadraticChar_zmod_eq (p := 23) (by decide)] at htr
  rw [@legendreCurve_j _ _ lam inst]
  have hd : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 (sub_ne_zero.mpr h1))
  rw [div_eq_iff hd, div_eq_iff hd]
  have hall : ∀ x : ZMod 23, x = 0 ∨ x ^ (23 / 2) = 1 → x ≠ 0 → x ≠ 1 →
      -∑ y : ZMod 23, (if y * (y - 1) * (y - x) = 0 then (0 : ℤ)
        else if (y * (y - 1) * (y - x)) ^ (23 / 2) = 1 then 1 else -1) = 0 →
      256 * (x ^ 2 - x + 1) ^ 3 = 19 * (x ^ 2 * (x - 1) ^ 2) ∨
        256 * (x ^ 2 - x + 1) ^ 3 = 1728 * (x ^ 2 * (x - 1) ^ 2) := by
    decide
  exact hall lam hsq h0 h1 htr

/-- **Discrepancy 4a (Lemma 3.5 `lem: supersingular`, prime case) at `q = 23`**:
`M_{\mathbb{F}_{23}}(0) = 2 ≠ 3 = h(-23)`. -/
theorem discrepancy4_lemma35_zmod23 (h2 : (2 : ZMod 23) ≠ 0) :
    traceJCount (ZMod 23) h2 0 = 2 ∧ quadClassNumber 23 = 3 ∧
      traceJCount (ZMod 23) h2 0 ≠ quadClassNumber 23 := by
  have hq8 : Nat.card (ZMod 23) % 8 = 7 := by rw [zmod_card_eq]
  have h3 : (3 : ZMod 23) ≠ 0 := by decide
  have hset : agmJInvariants (ZMod 23) h2 0 = {19, 1728} := by
    ext j
    simp only [mem_agmJInvariants, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨lam, hsq, h0, h1, htr, rfl⟩
      exact zmod23_trace_zero_j_eq h2 lam hsq h0 h1 htr
    · rintro (rfl | rfl)
      · let inst : (legendreCurve (3 : ZMod 23)).IsElliptic :=
          isElliptic_legendreCurve h2 (by decide) (by decide)
        exact ⟨3, ⟨7, by decide⟩, by decide, by decide, legendreCurve_three_zmod23_trace,
          legendreCurve_three_zmod23_j inst⟩
      · obtain ⟨h2mem, _, ⟨hj2, htr2⟩, _⟩ :=
          two_and_inv_two_mem_squareParams_of_mod_eight hq8 h3
        exact ⟨2, (mem_squareParams.mp h2mem).1, (mem_squareParams.mp h2mem).2.1,
          (mem_squareParams.mp h2mem).2.2, htr2, hj2⟩
  have hM : traceJCount (ZMod 23) h2 0 = 2 := by
    rw [traceJCount_def, hset, Set.ncard_pair (by decide : (19 : ZMod 23) ≠ 1728)]
  have hh : quadClassNumber 23 = 3 := by
    rw [quadClassNumber_eq_fast (s := 2) (by decide : 23 ≠ 0) (by decide)]
    decide
  refine ⟨hM, hh, ?_⟩
  rw [hM, hh]
  decide

private theorem zmod7_ofJ_frobeniusTrace_zero_eq (j₀ : ZMod 7)
    (htr : (WeierstrassCurve.ofJ j₀).frobeniusTrace = 0) : j₀ = 1728 := by
  rw [frobeniusTrace_zmod_eq] at htr
  have hcard : weierstrassEqCard 7 (WeierstrassCurve.ofJ j₀) = 7 := by omega
  have hall : ∀ x : ZMod 7, weierstrassEqCard 7 (WeierstrassCurve.ofJ x) = 7 → x = 1728 := by
    decide +kernel
  exact hall j₀ hcard

private theorem gf343_j_eq_1728_of_frobeniusTrace_zero (W : WeierstrassCurve (GaloisField 7 3))
    [W.IsElliptic] (htr : W.frobeniusTrace = 0) : W.j = 1728 := by
  let _ : Fintype (GaloisField 7 3) := Fintype.ofFinite (GaloisField 7 3)
  have hss : W.IsSupersingular 7 :=
    (WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace 7 W).mpr
      (by rw [htr]; exact dvd_zero _)
  have hj49 : W.j ^ 49 = W.j := by
    simpa [show (7 ^ 2 : ℕ) = 49 by norm_num] using
      SupersingularMass.isSupersingular_j_pow_sq (p := 7) W hss
  have hj343 : W.j ^ 343 = W.j := by
    have hcard : Fintype.card (GaloisField 7 3) = 343 := by
      rw [← Nat.card_eq_fintype_card, gf343_card]
    simpa [hcard] using FiniteField.pow_card W.j
  have hj7 : W.j ^ Nat.card (ZMod 7) = W.j := by
    rw [zmod_card_eq]
    calc W.j ^ 7 = (W.j ^ 49) ^ 7 := by rw [hj49]
      _ = W.j ^ (49 * 7) := by rw [← pow_mul]
      _ = W.j ^ 343 := by norm_num
      _ = W.j := hj343
  obtain ⟨j₀, hj₀⟩ := DeuringReduction.mem_range_algebraMap_of_pow_card_eq hj7
  let W₀ : WeierstrassCurve (ZMod 7) := WeierstrassCurve.ofJ j₀
  have hW₀_j : W₀.j = j₀ := WeierstrassCurve.ofJ_j j₀
  have hbc_ell : (W₀.baseChange (GaloisField 7 3)).IsElliptic :=
    inferInstanceAs (W₀.map _).IsElliptic
  have hbc_j : (W₀.baseChange (GaloisField 7 3)).j = W.j := by
    change (W₀.map (algebraMap (ZMod 7) (GaloisField 7 3))).j = W.j
    rw [WeierstrassCurve.map_j, hW₀_j, hj₀]
  have hbc_ss : (W₀.baseChange (GaloisField 7 3)).IsSupersingular 7 :=
    (isSupersingular_iff_of_j_eq hbc_j).mpr hss
  have hW₀_ss : W₀.IsSupersingular 7 :=
    (WeierstrassCurve.isSupersingular_baseChange_iff (GaloisField 7 3)).mp hbc_ss
  have hW₀_tr : W₀.frobeniusTrace = 0 :=
    (WeierstrassCurve.isSupersingular_iff_frobeniusTrace_eq_zero 7 W₀ (zmod_card_eq 7)
      (by decide)).mp hW₀_ss
  have hj₀_eq : j₀ = (1728 : ZMod 7) := zmod7_ofJ_frobeniusTrace_zero_eq j₀ hW₀_tr
  calc W.j = algebraMap (ZMod 7) (GaloisField 7 3) j₀ := hj₀.symm
    _ = algebraMap (ZMod 7) (GaloisField 7 3) 1728 := by rw [hj₀_eq]
    _ = 1728 := map_ofNat (algebraMap (ZMod 7) (GaloisField 7 3)) 1728

/-- **Discrepancy 4b (Lemma 3.5 `lem: supersingular`, prime-power case) at `q = 343 = 7^3`**:
`M_{\mathbb{F}_{343}}(0) = 1 ≠ 7 = h(-343)`. -/
theorem discrepancy4_lemma35_gf343 (h2 : (2 : GaloisField 7 3) ≠ 0) :
    traceJCount (GaloisField 7 3) h2 0 = 1 ∧ quadClassNumber 343 = 7 ∧
      traceJCount (GaloisField 7 3) h2 0 ≠ quadClassNumber 343 := by
  have hq8 : Nat.card (GaloisField 7 3) % 8 = 7 := by rw [gf343_card]
  have h3 : (3 : GaloisField 7 3) ≠ 0 := by
    intro h
    have hd : 7 ∣ 3 := (CharP.cast_eq_zero_iff (GaloisField 7 3) 7 3).mp (by norm_cast)
    omega
  have hset : agmJInvariants (GaloisField 7 3) h2 0 = {1728} := by
    ext j
    simp only [mem_agmJInvariants, Set.mem_singleton_iff]
    constructor
    · rintro ⟨lam, _, h0, h1, htr, rfl⟩
      let _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2 h0 h1
      exact gf343_j_eq_1728_of_frobeniusTrace_zero (legendreCurve lam) htr
    · rintro rfl
      obtain ⟨h2mem, _, ⟨hj2, htr2⟩, _⟩ :=
        two_and_inv_two_mem_squareParams_of_mod_eight hq8 h3
      exact ⟨2, (mem_squareParams.mp h2mem).1, (mem_squareParams.mp h2mem).2.1,
        (mem_squareParams.mp h2mem).2.2, htr2, hj2⟩
  have hM : traceJCount (GaloisField 7 3) h2 0 = 1 := by
    rw [traceJCount_def, hset, Set.ncard_singleton]
  have hh : quadClassNumber 343 = 7 := by
    rw [quadClassNumber_eq_fast (s := 10) (by decide : 343 ≠ 0) (by decide)]
    decide
  refine ⟨hM, hh, ?_⟩
  rw [hM, hh]
  decide

/-! ### 7. Discrepancy 5: Theorem 1.1(2) (`thm: classnumber`) at `q = 343 = 7^3` -/

/-- The ordinary trace range `|t| ≤ 2√343` with `(t, 343) = 1` and `t ≡ 343 + 1 (mod 8)`
appearing in Theorem 1.1(2) at `q = 343`. -/
def gf343OrdinaryTraceSet : Finset ℤ :=
  (Finset.Icc (-37 : ℤ) 37).filter fun t ↦
    t ^ 2 ≤ 4 * 343 ∧ (t - (343 + 1)) % 8 = 0 ∧ Int.gcd t 343 = 1

theorem gf343OrdinaryTraceSet_def :
    gf343OrdinaryTraceSet =
      (Finset.Icc (-37 : ℤ) 37).filter fun t ↦
        t ^ 2 ≤ 4 * 343 ∧ (t - (343 + 1)) % 8 = 0 ∧ Int.gcd t 343 = 1 := by
  rfl

@[simp]
theorem mem_gf343OrdinaryTraceSet_iff (t : ℤ) :
    t ∈ gf343OrdinaryTraceSet ↔
      t ^ 2 ≤ 4 * 343 ∧ (t - (343 + 1)) % 8 = 0 ∧ Int.gcd t 343 = 1 := by
  rw [gf343OrdinaryTraceSet_def, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    have hsq : t ^ 2 < 38 ^ 2 := lt_of_le_of_lt h.1 (by norm_num)
    have habs : |t| < 38 := by
      have := sq_lt_sq.mp (by simpa using hsq : t ^ 2 < (38 : ℤ) ^ 2)
      simpa using this
    obtain ⟨_, _⟩ := abs_lt.mp habs
    omega

private theorem gf343OrdinaryTraceSet_eq :
    gf343OrdinaryTraceSet = {-32, -24, -16, -8, 8, 16, 24, 32} := by
  decide

private theorem hurwitz_eq_of_six_mul {D s : ℕ} (hD : D ≠ 0) (hs : D / 3 < (s + 1) ^ 2)
    (v : ℕ)
    (hv : (∑ p ∈ fastReducedPairs D s,
      if p.2 = 0 ∧ p.1 = (p.2 ^ 2 + D) / (4 * p.1) then 3
      else if p.1 = p.2 ∧ p.2 = (p.2 ^ 2 + D) / (4 * p.1) then 2 else 6 : ℕ) = 6 * v) :
    TauCeti.hurwitzClassNumber D = (v : ℚ) := by
  apply mul_left_cancel₀ (by norm_num : (6 : ℚ) ≠ 0)
  rw [six_mul_hurwitzClassNumber_eq_fast hD hs, hv]
  push_cast
  ring

private theorem hurwitz_sum_gf343_eq :
    ∑ t ∈ gf343OrdinaryTraceSet, TauCeti.hurwitzClassNumber (((4 * 343 - t ^ 2) / 4).toNat) =
      84 := by
  rw [gf343OrdinaryTraceSet_eq]
  have h1 : TauCeti.hurwitzClassNumber 87 = 6 :=
    hurwitz_eq_of_six_mul (s := 5) (by decide : 87 ≠ 0) (by decide) 6 (by decide)
  have h2 : TauCeti.hurwitzClassNumber 199 = 9 :=
    hurwitz_eq_of_six_mul (s := 8) (by decide : 199 ≠ 0) (by decide) 9 (by decide)
  have h3 : TauCeti.hurwitzClassNumber 279 = 15 :=
    hurwitz_eq_of_six_mul (s := 9) (by decide : 279 ≠ 0) (by decide) 15 (by decide)
  have h4 : TauCeti.hurwitzClassNumber 327 = 12 :=
    hurwitz_eq_of_six_mul (s := 10) (by decide : 327 ≠ 0) (by decide) 12 (by decide)
  simp [h1, h2, h3, h4]
  norm_num

/-- **Discrepancy 5 (Theorem 1.1(2) `thm: classnumber`) at `q = 7^3 = 343`**:
At `F = GaloisField 7 3`, `#(squareParams F) = 170` and `3 + 2 * #(squareParams F) = 343`,
yet the literal Theorem 1.1(2) formula with `h(-q) = h(-343) = 7` evaluates to `367 ≠ 343`,
whereas replacing `h(-343)` by `h(-7) = 1` evaluates to `343`, matching `4 * M_{F}(0) = 4`. -/
theorem discrepancy5_theorem11_gf343 (h2 : (2 : GaloisField 7 3) ≠ 0) :
    (squareParams (GaloisField 7 3)).ncard = 170 ∧
      3 + 2 * (squareParams (GaloisField 7 3)).ncard = Nat.card (GaloisField 7 3) ∧
      3 + 4 * ((quadClassNumber 343 : ℚ) +
        ∑ t ∈ gf343OrdinaryTraceSet,
          TauCeti.hurwitzClassNumber (((4 * 343 - t ^ 2) / 4).toNat)) = 367 ∧
      (367 : ℚ) ≠ (Nat.card (GaloisField 7 3) : ℚ) ∧
      3 + 4 * ((quadClassNumber 7 : ℚ) +
        ∑ t ∈ gf343OrdinaryTraceSet,
          TauCeti.hurwitzClassNumber (((4 * 343 - t ^ 2) / 4).toNat)) =
        (Nat.card (GaloisField 7 3) : ℚ) ∧
      4 * traceJCount (GaloisField 7 3) h2 0 = 4 * quadClassNumber 7 ∧
      4 * traceJCount (GaloisField 7 3) h2 0 ≠ 4 * quadClassNumber 343 := by
  have hsp : (squareParams (GaloisField 7 3)).ncard = 170 := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card (SquareParam (GaloisField 7 3)) = 170
    rw [squareParam_card (by rw [gf343_card]), gf343_card]
  have hh343 : quadClassNumber 343 = 7 := (discrepancy4_lemma35_gf343 h2).2.1
  have hh7 : quadClassNumber 7 = 1 := by
    rw [quadClassNumber_eq_fast (s := 1) (by decide : 7 ≠ 0) (by decide)]
    decide
  have hM : traceJCount (GaloisField 7 3) h2 0 = 1 := (discrepancy4_lemma35_gf343 h2).1
  refine ⟨hsp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp, gf343_card]
  · rw [hh343, hurwitz_sum_gf343_eq]; norm_num
  · rw [gf343_card]; norm_num
  · rw [hh7, hurwitz_sum_gf343_eq, gf343_card]; norm_num
  · rw [hM, hh7]
  · rw [hM, hh343]; decide

end Papers.arxiv_2302_10387
