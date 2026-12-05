module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Athaide, Emma Cardwell, Christina
   Thompson, "Class Number Formulas for Certain Biquadratic Fields", arXiv:2309.04066,
   https://arxiv.org/abs/2309.04066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2309_04066.MainTheorems
public import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.ClassNumber.Minkowski
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# Counterexamples for Verified Source Discrepancies

Genuine-carrier counterexamples for the three verified discrepancies in `arXiv:2309.04066v1`.

## Main declarations

- Erratum 1 (`F₅`, `K₅₇`, `thetaGen₅`, `thetaGen₅_sq`, `adjoin_thetaGen₅_eq_top`, `embF₅`,
  `embF₅_thetaGen₅_pos`, `hd1_5`, `hdsf_5`, `classNumber_F5_eq_one`, `legendreSym_seven_five`,
  `yK₅₇`, `yK₅₇_sq`, `adjoin_yK₅₇_eq_top`): `exists_norm_neg_one_F5`, `unitSignIndex_F5_eq_four`,
  `fundPosUnit_F5_eq`, `fundPosUnit_coords_F5`, `isMulGenQuotSpanP_F5_seven`,
  `classNumber_K57_eq_one`, `erratum1_prop24_ne_classNumber`, `erratum1_thm11_ne_classNumber`,
  `erratum1_thm12_ne_classNumber` (all unguarded RHS values equal `2 ≠ 1 = h_{K₅₇}`).
- Erratum 2: `trace_pow_zero_ne_trace_one` (for every standing `F`, `Tr(ε_F)^0 = 1 ≠ 2 = Tr(1)`),
  `erratum2_F5`, `erratum2_bernoulliSum_ne_on_F5`.
- Erratum 3 (`F₄₇`, `K₄₇₇`, `thetaGen₄₇`, `thetaGen₄₇_sq`, `adjoin_thetaGen₄₇_eq_top`, `embF₄₇`,
  `embF₄₇_thetaGen₄₇_pos`, `hd1_47`, `hdsf_47`, `legendreSym_seven_fortySeven`, `yK₄₇₇`,
  `yK₄₇₇_sq`, `adjoin_yK₄₇₇_eq_top`, `thetaF_F47_eq`, `no_norm_neg_one_F47`,
  `classNumber_F47_eq_one`): `fundUnitFortySeven`, `coe_fundUnitFortySeven`, `fundPosUnit_F47_eq`,
  `fundPosUnit_coords_F47`, `epsModOrder_F47_seven`, `invPBasePeriod_F47_seven`, `r₀_F47`,
  `erratum3_lemma47_counterexample` (`|C_{r₀}| = 2 ≠ 14 = ℓ_{F₄₇,7}`),
  `isMulGenQuotSpanP_F47_seven`, and `erratum3_thm12_ne_classNumber` (`litRHS - h_{K₄₇₇} = 4110`).
-/

public section

namespace Papers.arxiv_2309_04066

open Polynomial NumberField Module
open scoped NumberField nonZeroDivisors

/-- `Fact (Nat.Prime 7)`. -/
local instance instFactPrimeSevenCE : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 0. Shared quadratic and biquadratic field helpers -/

section Helpers

private lemma not_isSquare_prime {p : ℕ} (hp : p.Prime) : ¬ IsSquare (p : ℤ) :=
  (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).not_isSquare

private noncomputable def quadRealEmb (d : ℤ) (hd : 0 ≤ d) :
    QuadraticAlgebra ℚ (d : ℚ) 0 →+* ℝ :=
  (QuadraticAlgebra.lift (⟨Real.sqrt (d : ℝ), by
    simp [Algebra.smul_def, Real.mul_self_sqrt (by exact_mod_cast hd : (0 : ℝ) ≤ d)]⟩ :
    {u : ℝ // u * u = ((d : ℤ) : ℚ) • 1 + (0 : ℚ) • u})).toRingHom

private lemma quadRealEmb_integralSqrt {d : ℤ} [Fact (¬ IsSquare d)] (hd : 0 ≤ d) :
    quadRealEmb d hd ((NumberField.integralSqrt
        (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := d)) :
          𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) : QuadraticAlgebra ℚ (d : ℚ) 0) =
      Real.sqrt (d : ℝ) := by
  rw [RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]; simp [quadRealEmb]

private lemma irreducible_X_sq_add_nat {F : Type*} [Field F] (ι : F →+* ℝ) {p : ℕ}
    (hp : 0 < p) : Irreducible (X ^ 2 + C (p : F)) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [show (X ^ 2 + C (p : F) : F[X]).natDegree = 2 by compute_degree!]; decide)
    fun x hx ↦ ?_
  rw [Polynomial.IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hx
  have h1 := congrArg ι hx; simp only [map_add, map_pow, map_natCast, map_zero] at h1
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp; nlinarith [sq_nonneg (ι x)]

private lemma adjoinRootNumberField {F : Type*} [Field F] [NumberField F]
    (f : F[X]) [hf : Fact (Irreducible f)] : NumberField (AdjoinRoot f) :=
  have _ : Module.Finite F (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.out.ne_zero).finite
  have _ : Module.Finite ℚ (AdjoinRoot f) := Module.Finite.trans F (AdjoinRoot f)
  NumberField.of_module_finite ℚ (AdjoinRoot f)

private lemma adjoinRoot_sq_neg_seven {F : Type*} [Field F] :
    (AdjoinRoot.root (X ^ 2 + C (7 : F))) ^ 2 = -(7 : AdjoinRoot (X ^ 2 + C (7 : F))) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + C (7 : F))
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at h
  rw [map_ofNat (AdjoinRoot.of _) 7] at h; exact eq_neg_of_add_eq_zero_left h

private lemma legendreSym_seven_neg_one {d : ℤ} (h : ∀ z : ZMod 7, z * z ≠ (d : ZMod 7)) :
    legendreSym 7 d = -1 := (legendreSym.eq_neg_one_iff 7).mpr fun ⟨x, hx⟩ ↦ h x hx.symm

private lemma not_mem_span_seven_of_nat_lt_seven {F : Type*} [Field F] [NumberField F]
    {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) {k : ℕ} (hk0 : 0 < k) (hk7 : k < 7) :
    (k : 𝓞 F) ∉ Ideal.span {(7 : 𝓞 F)} := fun hk ↦ by
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hk)
  rw [show Ideal.absNorm (Ideal.span {(7 : 𝓞 F)}) = 7 ^ 2 by
      simpa using absNorm_span_p hd1 hdsf hθd hFgen 7, absNorm_span_p hd1 hdsf hθd hFgen k]
    at hdvd
  nlinarith [Nat.le_of_dvd (pow_pos hk0 2) hdvd]

private lemma fractIoc_div_nat (p : ℕ) (hp : 0 < p) (A : ℤ) :
    fractIoc ((A : ℚ) / p) = (((A - 1) % p + 1 : ℤ) : ℚ) / p := by
  rw [fractIoc_eq_iff]; have hpZ : (0 : ℤ) < p := Int.natCast_pos.mpr hp
  have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have h1 := Int.emod_nonneg (A - 1) hpZ.ne'; have h2 := Int.emod_lt_of_pos (A - 1) hpZ
  have hdiv : (((A - 1) % (p : ℤ) : ℤ) : ℚ) + (p : ℚ) * (((A - 1) / (p : ℤ) : ℤ) : ℚ) =
      (A : ℚ) - 1 := by exact_mod_cast Int.emod_add_mul_ediv (A - 1) p
  refine ⟨⟨div_pos (by exact_mod_cast (by omega : 0 < (A - 1) % (p : ℤ) + 1)) hpQ,
      (div_le_one hpQ).mpr (by exact_mod_cast (by omega : (A - 1) % (p : ℤ) + 1 ≤ p))⟩,
    (A - 1) / (p : ℤ), by push_cast at hdiv ⊢; field_simp; linarith⟩

private lemma fract_div_nat (p : ℕ) (hp : 0 < p) (B : ℤ) :
    Int.fract ((B : ℚ) / p) = ((B % (p : ℤ) : ℤ) : ℚ) / p := by
  rw [Int.fract_eq_iff]; have hpZ : (0 : ℤ) < p := Int.natCast_pos.mpr hp
  have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have hdiv : ((B % (p : ℤ) : ℤ) : ℚ) + (p : ℚ) * ((B / (p : ℤ) : ℤ) : ℚ) = (B : ℚ) := by
    exact_mod_cast Int.emod_add_mul_ediv B p
  refine ⟨div_nonneg (by exact_mod_cast Int.emod_nonneg B hpZ.ne') hpQ.le,
    (div_lt_one hpQ).mpr (by exact_mod_cast Int.emod_lt_of_pos B hpZ), B / (p : ℤ),
    by field_simp; linarith⟩

private lemma int_emod_eq_nat_emod {a : ℤ} {n m : ℕ}
    (h : ∃ k : ℤ, a = (n : ℤ) + (m : ℤ) * k) : a % (m : ℤ) = ((n % m : ℕ) : ℤ) := by
  obtain ⟨k, rfl⟩ := h; rw [Int.add_mul_emod_self_left, Int.natCast_emod]

private lemma orderOf_eq_48_of_dvd_and_ne {G : Type*} [Monoid G] (x : G)
    (h48 : x ^ 48 = 1) (h24 : x ^ 24 ≠ 1) (h16 : x ^ 16 ≠ 1) : orderOf x = 48 := by
  have hdvd := orderOf_dvd_of_pow_eq_one h48
  rcases (by decide : ∀ k ≤ 48, k ∣ 48 → k = 48 ∨ k ∣ 24 ∨ k ∣ 16) (orderOf x)
      (Nat.le_of_dvd (by norm_num) hdvd) hdvd with h | h | h
  exacts [h, absurd (orderOf_dvd_iff_pow_eq_one.mp h) h24,
    absurd (orderOf_dvd_iff_pow_eq_one.mp h) h16]

private lemma fundPosUnit_eq_of_lt_sq {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (hι : 0 < ι (θd : F))
    {u : (𝓞 F)ˣ} (hpos : NumberField.IsTotallyPositive ((u : 𝓞 F) : F))
    (hu1 : 1 < ι ((u : 𝓞 F) : F))
    (hu_lt : ι ((u : 𝓞 F) : F) ≤ (if d % 4 = 1 then ι (θd : F) else 2 * ι (θd : F)) ^ 2) :
    fundPosUnit hd1 hdsf hθd hFgen ι = u := by
  let ε := fundPosUnit hd1 hdsf hθd hFgen ι
  let L : ℝ := if d % 4 = 1 then ι (θd : F) else 2 * ι (θd : F)
  have hL0 : 0 < L := by dsimp only [L]; split_ifs <;> linarith
  have ht1 : (1 : ℝ) ≤ fundPosUnitCoordT hd1 hdsf hθd hFgen ι := by
    exact_mod_cast fundPosUnit_im_pos hd1 hdsf hθd hFgen ι hι
  have hε1 := one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι
  have hconj_pos : 0 < conjRealEmb hd1 hdsf hθd hFgen ι ((ε : 𝓞 F) : F) := by
    rw [conjRealEmb_fundPosUnit]; exact inv_pos.mpr (zero_lt_one.trans hε1)
  have hdiff : ι ((ε : 𝓞 F) : F) - conjRealEmb hd1 hdsf hθd hFgen ι ((ε : 𝓞 F) : F) =
      (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℝ) * L := by
    have hεF := congrArg (algebraMap (𝓞 F) F) (fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι)
    simp only [map_add, map_mul, map_intCast, ← RingOfIntegers.coe_eq_algebraMap, coe_thetaF]
      at hεF
    rw [hεF]; dsimp only [L]; split_ifs <;>
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, map_intCast,
        conjRealEmb_gen] <;> ring
  have hL : L < ι ((ε : 𝓞 F) : F) := by nlinarith
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    ((zpowers_fundPosUnit_eq hd1 hdsf hθd hFgen ι).symm ▸ mem_posUnitsSubgroup.mpr hpos)
  have hpowR : (ι ((ε : 𝓞 F) : F)) ^ k = ι ((u : 𝓞 F) : F) := by
    have hcoe : (((ε ^ k : (𝓞 F)ˣ) : 𝓞 F) : F) = ((ε : 𝓞 F) : F) ^ k := by
      change ((Units.map (algebraMap (𝓞 F) F).toMonoidHom (ε ^ k) : Fˣ) : F) = _
      rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl
    have h1 := congrArg (fun z : (𝓞 F)ˣ ↦ ι ((z : 𝓞 F) : F)) hk
    dsimp only [ε] at h1 ⊢; rwa [hcoe, map_zpow₀] at h1
  rcases lt_trichotomy k 1 with hk0 | rfl | hk2
  · linarith [zpow_le_one_of_nonpos₀ hε1.le (by omega : k ≤ 0)]
  · rw [← hk, zpow_one]
  · have h2 := (zpow_le_zpow_iff_right₀ hε1).mpr (by omega : (2 : ℤ) ≤ k)
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast] at h2; nlinarith

private lemma fundPosUnit_coords_of_eq {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) {s₀ t₀ : ℤ}
    (hε : (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) =
      (s₀ : 𝓞 F) + (t₀ : 𝓞 F) * thetaF hd1 hdsf hθd) :
    fundPosUnitCoordS hd1 hdsf hθd hFgen ι = s₀ ∧
      fundPosUnitCoordT hd1 hdsf hθd hFgen ι = t₀ ∧
      Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
        (2 * s₀ + (if d % 4 = 1 then t₀ else 0) : ℤ) := by
  have hq : algebraMap ℚ F (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) +
        algebraMap ℚ F (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) *
          (thetaF hd1 hdsf hθd : F) =
      algebraMap ℚ F (s₀ : ℚ) + algebraMap ℚ F (t₀ : ℚ) * (thetaF hd1 hdsf hθd : F) := by
    simpa [RingOfIntegers.coe_eq_algebraMap, eq_ratCast] using congrArg (algebraMap (𝓞 F) F)
      ((fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι).symm.trans hε)
  obtain ⟨hs, ht⟩ := eq_of_thetaF_rat_coords_eq hd1 hdsf hθd hFgen ι hq
  refine ⟨by exact_mod_cast hs, by exact_mod_cast ht, ?_⟩
  rw [← Algebra.coe_trace_int, trFundPosUnit_eq hd1 hdsf hθd hFgen ι,
    show fundPosUnitCoordS hd1 hdsf hθd hFgen ι = s₀ by exact_mod_cast hs,
    show fundPosUnitCoordT hd1 hdsf hθd hFgen ι = t₀ by exact_mod_cast ht,
    trThetaF_eq hd1 hdsf hθd hFgen]; split_ifs <;> push_cast <;> ring

private abbrev QA47 (p : ℕ) : Type :=
  QuadraticAlgebra (ZMod p) (Int.castRingHom (ZMod p) 47) (Int.castRingHom (ZMod p) 0)

private lemma qa_mul_47 (p : ℕ) (a b c d : ZMod p) : (⟨a, b⟩ : QA47 p) * ⟨c, d⟩ =
    ⟨a * c + (Int.castRingHom (ZMod p) 47) * b * d, a * d + b * c⟩ := by ext <;> simp

private lemma zmod35_ndiv_47 :
    (∀ a b : ZMod 3, (a ≠ 0 ∨ b ≠ 0) → a ^ 2 - (Int.castRingHom (ZMod 3) 47) * b ^ 2 ≠ 0) ∧
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → a ^ 2 - (Int.castRingHom (ZMod 5) 47) * b ^ 2 ≠ 0) := by
  decide

private lemma qa7_pow_add {u : QA47 7} {m n k : ℕ} {a b c d x y : ZMod 7} (hk : m + n = k)
    (hm : u ^ m = ⟨a, b⟩) (hn : u ^ n = ⟨c, d⟩)
    (hxy : a * c + 5 * b * d = x ∧ a * d + b * c = y) : u ^ k = ⟨x, y⟩ := by
  subst hk; rw [pow_add, hm, hn, qa_mul_47]
  have h47 : Int.castRingHom (ZMod 7) 47 = 5 := by decide
  ext <;> simp [h47, hxy.1, hxy.2]

private lemma zmod7_rho_powers :
    let u : QA47 7 := ⟨1, 1⟩
    u ^ 48 = 1 ∧ u ^ 24 ≠ 1 ∧ u ^ 16 ≠ 1 ∧
      ∀ c : ZMod 7, c ≠ 0 → ∃ k : ℕ, (⟨0, c⟩ : QA47 7) = u ^ (2 * k) := by
  intro u
  have h1 : u ^ 1 = ⟨1, 1⟩ := pow_one u
  have h2 : u ^ 2 = ⟨6, 2⟩ := qa7_pow_add rfl h1 h1 (by decide)
  have h4 : u ^ 4 = ⟨0, 3⟩ := qa7_pow_add rfl h2 h2 (by decide)
  have h8 : u ^ 8 = ⟨3, 0⟩ := qa7_pow_add rfl h4 h4 (by decide)
  have h16 : u ^ 16 = ⟨2, 0⟩ := qa7_pow_add rfl h8 h8 (by decide)
  have h20 : u ^ 20 = ⟨0, 6⟩ := qa7_pow_add rfl h16 h4 (by decide)
  have h24 : u ^ 24 = ⟨6, 0⟩ := qa7_pow_add rfl h8 h16 (by decide)
  have h48 : u ^ 48 = ⟨1, 0⟩ := qa7_pow_add rfl h24 h24 (by decide)
  refine ⟨h48.trans (by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]),
    fun h ↦ (by decide : (6 : ZMod 7) ≠ 1)
      (by simpa [QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re (h24.symm.trans h)),
    fun h ↦ (by decide : (2 : ZMod 7) ≠ 1)
      (by simpa [QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re (h16.symm.trans h)),
    fun c hc ↦ ?_⟩
  rcases (by revert c hc; decide :
      c ≠ 0 → c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) hc with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨22, (qa7_pow_add rfl h24 h20 (by decide)).symm⟩
  · exact ⟨6, (qa7_pow_add rfl h8 h4 (by decide)).symm⟩
  · exact ⟨2, h4.symm⟩
  · exact ⟨14, (qa7_pow_add rfl h24 h4 (by decide)).symm⟩
  · exact ⟨18, (qa7_pow_add rfl h16 h20 (by decide)).symm⟩
  · exact ⟨10, h20.symm⟩

end Helpers

/-! ### 1. Erratum 1: Unit of norm `-1` (`F₅ = ℚ(√5)`, `K₅₇ = F₅(√(-7))`) -/

section Erratum1

/-- Real quadratic field `F₅ = ℚ(√5)`. -/
abbrev F₅ : Type := QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0
/-- `5 : ℤ` is not a square. -/
scoped instance instFactNotIsSquareFive : Fact (¬ IsSquare (5 : ℤ)) :=
  ⟨not_isSquare_prime Nat.prime_five⟩
/-- `X ^ 2 + 7` is irreducible over `F₅`. -/
scoped instance instFactIrred57 : Fact (Irreducible (X ^ 2 + C (7 : F₅))) :=
  ⟨irreducible_X_sq_add_nat (quadRealEmb 5 (by norm_num)) (by norm_num)⟩
/-- Imaginary quadratic extension `K₅₇ = F₅(√(-7))`. -/
abbrev K₅₇ : Type := AdjoinRoot (X ^ 2 + C (7 : F₅))
/-- `K₅₇` is a number field. -/
scoped instance instNumberFieldK57 : NumberField K₅₇ := adjoinRootNumberField _
/-- Canonical algebraic integer `θd = √5 ∈ 𝓞 F₅`. -/
noncomputable def thetaGen₅ : 𝓞 F₅ :=
  NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 5))
/-- `(thetaGen₅ : F₅) ^ 2 = 5`. -/
theorem thetaGen₅_sq : (thetaGen₅ : F₅) ^ 2 = ((5 : ℤ) : F₅) := by
  simpa [thetaGen₅, RingOfIntegers.coe_eq_algebraMap] using
    QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 5)
/-- `thetaGen₅` generates `F₅` over `ℚ`. -/
theorem adjoin_thetaGen₅_eq_top : Algebra.adjoin ℚ {(thetaGen₅ : F₅)} = ⊤ :=
  QuadraticAlgebra.adjoin_integralSqrt_omega
/-- Distinguished real embedding `ι₅ : F₅ →+* ℝ` sending `√5 ↦ Real.sqrt 5 > 0`. -/
noncomputable def embF₅ : F₅ →+* ℝ := quadRealEmb 5 (by norm_num)
/-- `0 < embF₅ thetaGen₅`. -/
theorem embF₅_thetaGen₅_pos : 0 < embF₅ (thetaGen₅ : F₅) := by
  rw [embF₅, thetaGen₅, quadRealEmb_integralSqrt]; exact Real.sqrt_pos.mpr (by norm_num)
/-- Standing hypothesis `h_{F₅} = 1`. -/
theorem classNumber_F5_eq_one : NumberField.classNumber F₅ = 1 :=
  QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine (d := 5)
    (by norm_num) (by norm_num)
/-- Standing hypothesis `legendreSym 7 5 = -1`. -/
theorem legendreSym_seven_five : legendreSym 7 5 = -1 := legendreSym_seven_neg_one (by decide)
/-- Canonical generator `yK₅₇ = √(-7) ∈ K₅₇`. -/
noncomputable def yK₅₇ : K₅₇ := AdjoinRoot.root (X ^ 2 + C (7 : F₅))
/-- `yK₅₇ ^ 2 = -7`. -/
theorem yK₅₇_sq : yK₅₇ ^ 2 = -(7 : K₅₇) := adjoinRoot_sq_neg_seven
/-- `K₅₇ = F₅(yK₅₇)`. -/
theorem adjoin_yK₅₇_eq_top : Algebra.adjoin F₅ {yK₅₇} = ⊤ := by
  simpa [yK₅₇] using (AdjoinRoot.powerBasis instFactIrred57.out.ne_zero).adjoin_gen_eq_top
/-- `1 < (5 : ℤ)`. -/
theorem hd1_5 : (1 : ℤ) < 5 := by norm_num
/-- `5 : ℤ` is squarefree. -/
theorem hdsf_5 : Squarefree (5 : ℤ) := Int.squarefree_natAbs.mp Nat.prime_five.squarefree

local notation "θ₅" => thetaF hd1_5 hdsf_5 thetaGen₅_sq
local notation "seqX₅" => seqX hd1_5 hdsf_5 thetaGen₅_sq 2 1
local notation "seqY₅" => seqY hd1_5 hdsf_5 thetaGen₅_sq 2 1
local notation "QF₅" => quadFormF F₅ hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅
local notation "sX₅" => subSeqX hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ 7 2 1
local notation "sY₅" => subSeqY hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ 7 2 1

private lemma thetaF_F5_sq_eq :
    trThetaF hd1_5 hdsf_5 thetaGen₅_sq = 1 ∧ normThetaF hd1_5 hdsf_5 thetaGen₅_sq = -1 ∧
      θ₅ ^ 2 = θ₅ + 1 := by
  have htr : trThetaF hd1_5 hdsf_5 thetaGen₅_sq = 1 := by
    rw [trThetaF_eq _ _ _ adjoin_thetaGen₅_eq_top]; norm_num
  have hnm : normThetaF hd1_5 hdsf_5 thetaGen₅_sq = -1 := by
    rw [normThetaF_eq _ _ _ adjoin_thetaGen₅_eq_top]; norm_num
  have hsq := thetaF_sq hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top
  rw [htr, hnm] at hsq; exact ⟨htr, hnm, by simpa [sub_neg_eq_add] using hsq⟩

/-- `θ₅ = (1 + √5) / 2` is a unit of `𝓞 F₅` of integer norm `-1`. -/
theorem exists_norm_neg_one_F5 : ∃ u : (𝓞 F₅)ˣ, Algebra.norm ℤ (u : 𝓞 F₅) = -1 := by
  obtain ⟨_, hnm, hsq⟩ := thetaF_F5_sq_eq
  refine ⟨⟨θ₅, θ₅ - 1, by linear_combination hsq, by linear_combination hsq⟩, ?_⟩
  change Algebra.norm ℤ θ₅ = -1; rw [← normThetaF_def]; exact hnm

/-- Unit sign index `[𝒪_{F₅}ˣ : 𝒪_{F₅}^{×,+}] = 4 ≠ 2`. -/
theorem unitSignIndex_F5_eq_four : unitSignIndex F₅ = 4 :=
  unitSignIndex_eq_four_of_exists_norm_neg_one hd1_5 hdsf_5 thetaGen₅_sq
    adjoin_thetaGen₅_eq_top embF₅ exists_norm_neg_one_F5

/-- Fundamental totally positive unit `ε_{F₅} = 1 + θ₅ = (3 + √5) / 2`. -/
theorem fundPosUnit_F5_eq :
    (fundPosUnit hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ : 𝓞 F₅) =
      1 + thetaF hd1_5 hdsf_5 thetaGen₅_sq := by
  obtain ⟨_, _, hsq⟩ := thetaF_F5_sq_eq
  let u2 : (𝓞 F₅)ˣ := ⟨θ₅, θ₅ - 1, by linear_combination hsq, by linear_combination hsq⟩ ^ 2
  have hu2 : (u2 : 𝓞 F₅) = 1 + θ₅ := by change θ₅ ^ 2 = 1 + θ₅; rw [hsq, add_comm]
  have h5 : (5 : ℤ) % 4 = 1 := by decide
  have hθ : (θ₅ : F₅) = (1 + (thetaGen₅ : F₅)) / 2 := by
    rw [coe_thetaF, ite_eq_left_iff.mpr fun h ↦ absurd h5 h]
  have hs5 : embF₅ (thetaGen₅ : F₅) = Real.sqrt 5 := by
    rw [embF₅, thetaGen₅, quadRealEmb_integralSqrt]; norm_num
  have hu2F : ((u2 : 𝓞 F₅) : F₅) = 1 + (θ₅ : F₅) := by rw [hu2]; push_cast; rfl
  have hemb : embF₅ ((u2 : 𝓞 F₅) : F₅) = (3 + Real.sqrt 5) / 2 := by
    rw [hu2F, hθ]; simp [map_ofNat, hs5]; ring
  have hconj : conjRealEmb hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅
      ((u2 : 𝓞 F₅) : F₅) = (3 - Real.sqrt 5) / 2 := by
    rw [hu2F, hθ]; simp [map_ofNat, conjRealEmb_gen, hs5]; ring
  have hlt3 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [fundPosUnit_eq_of_lt_sq hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅
    embF₅_thetaGen₅_pos (by
      rw [isTotallyPositive_iff_pos_and_pos hd1_5 hdsf_5 thetaGen₅_sq
        adjoin_thetaGen₅_eq_top embF₅, hemb, hconj]
      exact ⟨by linarith [Real.sqrt_nonneg 5], by linarith⟩)
    (by rw [hemb]; linarith [Real.sqrt_nonneg 5]) (by
      rw [hemb, ite_eq_left_iff.mpr fun h ↦ absurd h5 h, hs5, Real.sq_sqrt (by norm_num)]
      linarith), hu2]

/-- `fundPosUnitCoordS`, `fundPosUnitCoordT`, and trace for `F₅`: `s = 1`, `t = 1`, `tr = 3`. -/
theorem fundPosUnit_coords_F5 :
    fundPosUnitCoordS hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ = 1 ∧
      fundPosUnitCoordT hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ = 1 ∧
      Algebra.trace ℚ F₅ ((fundPosUnit hd1_5 hdsf_5 thetaGen₅_sq
        adjoin_thetaGen₅_eq_top embF₅ : 𝓞 F₅) : F₅) = 3 := by
  have h := fundPosUnit_coords_of_eq hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅
    (s₀ := 1) (t₀ := 1) (by simpa using fundPosUnit_F5_eq)
  exact ⟨h.1, h.2.1, by rw [h.2.2]; norm_num⟩

/-- `ρ = 2 + θ₅` generates `(𝒪_{F₅} / 7 𝒪_{F₅})ˣ`. -/
theorem isMulGenQuotSpanP_F5_seven : IsMulGenQuotSpanP hd1_5 hdsf_5 thetaGen₅_sq 7 2 1 := by
  refine isMulGenQuotSpanP_of_orderOf_eq hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top
    (by norm_num) legendreSym_seven_five ?_
  obtain ⟨_, _, hsq⟩ := thetaF_F5_sq_eq
  let q7 := Ideal.Quotient.mk (Ideal.span {((7 : ℕ) : 𝓞 F₅)})
  let ρ := rhoElem hd1_5 hdsf_5 thetaGen₅_sq 2 1
  have h2 : (2 + θ₅) ^ 2 = 5 + 5 * θ₅ := by linear_combination hsq
  have h4 : (2 + θ₅) ^ 4 = 50 + 75 * θ₅ := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2]; linear_combination 25 * hsq
  have hx8 : (q7 ρ) ^ 8 = 5 := by
    rw [← map_pow, ← map_ofNat q7 5, Ideal.Quotient.eq,
      show ρ ^ 8 - 5 = 7 * ((1160 : 𝓞 F₅) + 1875 * θ₅) by
        rw [show ρ = 2 + θ₅ by simp [ρ, rhoElem_def], show (8 : ℕ) = 4 + 4 by rfl, pow_add, h4]
        linear_combination 5625 * hsq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hx48 : (q7 ρ) ^ 48 = 1 := by
    rw [show (48 : ℕ) = 8 * 6 by rfl, pow_mul, hx8, ← map_ofNat q7 5, ← map_pow, ← map_one q7,
      Ideal.Quotient.eq, show (5 : 𝓞 F₅) ^ 6 - 1 = 7 * 2232 by norm_num]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hnot : ∀ m k q : ℕ, 0 < k → k < 7 → (5 : 𝓞 F₅) ^ m - 1 = 7 * q + k →
      (q7 ρ) ^ (8 * m) ≠ 1 := fun m k q hk0 hk7 hdec h ↦ by
    rw [pow_mul, hx8, ← map_ofNat q7 5, ← map_pow, ← map_one q7, Ideal.Quotient.eq, hdec] at h
    exact not_mem_span_seven_of_nat_lt_seven hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top
      hk0 hk7 (by rw [show (k : 𝓞 F₅) = (7 * q + k : 𝓞 F₅) - 7 * q by ring]
                  exact sub_mem h (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
  rw [show (7 ^ 2 - 1 : ℕ) = 48 by norm_num]
  exact orderOf_eq_48_of_dvd_and_ne (q7 ρ) hx48
    (hnot 3 5 17 (by norm_num) (by norm_num) (by norm_num))
    (hnot 2 3 3 (by norm_num) (by norm_num) (by norm_num))

private def modSeq57 : ℕ → ℕ × ℕ
  | 0 => (0, 0) | 1 => (2, 1)
  | m + 2 => let p := modSeq57 (m + 1); ((2 * p.1 + p.2) % 7, (p.1 + 3 * p.2) % 7)

private lemma seq_mod_seven_57 (m : ℕ) :
    seqX₅ m % 7 = ((modSeq57 m).1 : ℤ) ∧ seqY₅ m % 7 = ((modSeq57 m).2 : ℤ) := by
  obtain ⟨htr, hnm, _⟩ := thetaF_F5_sq_eq
  induction m with | zero => simp [modSeq57] | succ m ih => cases m with
  | zero => simp [modSeq57]
  | succ k =>
    obtain ⟨ih1, ih2⟩ := ih
    have hx := Int.emod_add_mul_ediv (seqX₅ (k + 1)) 7; rw [ih1] at hx
    have hy := Int.emod_add_mul_ediv (seqY₅ (k + 1)) 7; rw [ih2] at hy
    rw [seqX_succ _ _ _ 2 1 (Nat.succ_pos k), seqY_succ _ _ _ 2 1 (Nat.succ_pos k), htr, hnm]
    exact ⟨int_emod_eq_nat_emod ⟨2 * (seqX₅ (k + 1) / 7) + seqY₅ (k + 1) / 7,
        by push_cast; linarith⟩,
      int_emod_eq_nat_emod ⟨seqX₅ (k + 1) / 7 + 3 * (seqY₅ (k + 1) / 7), by push_cast; linarith⟩⟩

private def evalInner57 (px py : ℕ) : ℤ :=
  let xm : ℤ := 2 * (((px + 13 - py) % 7 : ℕ) : ℤ) + 2 - 7; let ym : ℤ := 2 * (py : ℤ) - 7
  3 * xm ^ 2 + 4 * xm * ym + 3 * ym ^ 2

private theorem altSum57_eq :
    (∑ m ∈ Finset.Icc 1 (7 ^ 2 - 1),
      ∑ i ∈ Finset.Icc 1
        (fundPosUnitCoordT hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅).natAbs,
        (-1 : ℚ) ^ m * QF₅ (sX₅ i m) (sY₅ i m)) = 1568 := by
  obtain ⟨hs, ht, htr⟩ := fundPosUnit_coords_F5
  rw [ht, show (1 : ℤ).natAbs = 1 from rfl, show (7 ^ 2 - 1 : ℕ) = 48 by norm_num]
  simp_rw [Finset.Icc_self, Finset.sum_singleton]
  have hterm : ∀ m : ℕ, (-1 : ℚ) ^ m * QF₅ (sX₅ 1 m) (sY₅ 1 m) =
      (((-1 : ℤ) ^ m * evalInner57 (modSeq57 m).1 (modSeq57 m).2 : ℤ) : ℚ) := fun m ↦ by
    rw [evalInner57, quadFormF_def, htr, subSeqX_def, subSeqY_def, tildeSubX_def, tildeSubY_def,
      hs, ht, show Int.fract (((1 : ℤ) : ℚ) * ((1 : ℕ) : ℚ) / (1 : ℤ)) = 0 by norm_num,
      show ((seqX₅ m : ℚ) / (7 : ℕ) - (1 : ℤ) * (seqY₅ m : ℚ) / ((1 : ℤ) * (7 : ℕ)) + 1 - 0) =
          ((seqX₅ m - seqY₅ m : ℤ) : ℚ) / (7 : ℕ) + ((1 : ℤ) : ℚ) by push_cast; ring,
      show ((seqY₅ m : ℚ) / ((1 : ℤ) * (7 : ℕ)) + ((1 : ℕ) : ℚ) / (1 : ℤ)) =
          (seqY₅ m : ℚ) / (7 : ℕ) + ((1 : ℤ) : ℚ) by push_cast; ring,
      fractIoc_add_intCast, fractIoc_div_nat 7 (by norm_num), Int.fract_add_intCast,
      fract_div_nat 7 (by norm_num)]
    simp only [Nat.cast_ofNat]; obtain ⟨hm1, hm2⟩ := seq_mod_seven_57 m
    have hx := Int.emod_add_mul_ediv (seqX₅ m) 7; rw [hm1] at hx
    have hy := Int.emod_add_mul_ediv (seqY₅ m) 7; rw [hm2] at hy
    have hbd : (modSeq57 m).1 < 7 ∧ (modSeq57 m).2 < 7 := by
      cases m with | zero => simp [modSeq57] | succ k => cases k <;> simp [modSeq57, Nat.mod_lt]
    have hmod1 : (seqX₅ m - seqY₅ m - 1) % 7 =
        ((((modSeq57 m).1 + 13 - (modSeq57 m).2) % 7 : ℕ) : ℤ) :=
      int_emod_eq_nat_emod ⟨seqX₅ m / 7 - seqY₅ m / 7 - 2, by
        rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; linarith⟩
    rw [hmod1, hm2]; push_cast; ring
  simp_rw [hterm, ← Int.cast_sum]; exact_mod_cast (by decide :
    (∑ m ∈ Finset.Icc 1 48, (-1 : ℤ) ^ m * evalInner57 (modSeq57 m).1 (modSeq57 m).2) = 1568)

/-- True class number `h_{K₅₇} = 1` for `K₅₇ = ℚ(√5, √(-7))`. -/
theorem classNumber_K57_eq_one : NumberField.classNumber K₅₇ = 1 := by
  have hgen := unitSignIndex_mul_classNumber_eq_alternatingSum F₅ K₅₇ hd1_5 hdsf_5
    thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ embF₅_thetaGen₅_pos classNumber_F5_eq_one
    (by norm_num) (by norm_num) legendreSym_seven_five yK₅₇_sq adjoin_yK₅₇_eq_top
    isMulGenQuotSpanP_F5_seven
  rw [unitSignIndex_F5_eq_four, altSum57_eq, fundPosUnit_coords_F5.2.1] at hgen
  have : 4 * NumberField.classNumber K₅₇ = 4 := by
    exact_mod_cast (by rw [hgen]; norm_num : ((4 : ℕ) : ℚ) * NumberField.classNumber K₅₇ = 4)
  omega

/-- **Erratum 1 (Proposition 2.4 discrepancy)**: on `(F₅, K₅₇)`, the unguarded Proposition 2.4
right-hand side evaluates to `2 ≠ 1 = h_{K₅₇}`. -/
theorem erratum1_prop24_ne_classNumber :
    (1 / 2 : ℂ) * ∑ r : shintaniSet F₅ hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ 7,
      heckeCharKF F₅ K₅₇ hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top (by norm_num)
          yK₅₇_sq adjoin_yK₅₇_eq_top (Ideal.span {shintaniMulP (by norm_num) r}) *
        (bernoulliShintaniTerm F₅ hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅
          (shintaniCoord₁ r) (shintaniCoord₂ r) : ℂ) = 2 ∧
      (2 : ℂ) ≠ (NumberField.classNumber K₅₇ : ℂ) := by
  have h := unitSignIndex_mul_classNumber_eq_shintaniSum F₅ K₅₇ hd1_5 hdsf_5 thetaGen₅_sq
    adjoin_thetaGen₅_eq_top embF₅ classNumber_F5_eq_one (by norm_num) (by norm_num)
    legendreSym_seven_five yK₅₇_sq adjoin_yK₅₇_eq_top
  rw [unitSignIndex_F5_eq_four, classNumber_K57_eq_one] at h
  exact ⟨by linear_combination -(1 / 2 : ℂ) * h, by rw [classNumber_K57_eq_one]; norm_num⟩

/-- **Erratum 1 (Theorem 1.1 discrepancy)**: on `(F₅, K₅₇)`, the unguarded Theorem 1.1
right-hand side evaluates to `2 ≠ 1 = h_{K₅₇}`. -/
theorem erratum1_thm11_ne_classNumber :
    (1 / (16 * (fundPosUnitCoordT hd1_5 hdsf_5 thetaGen₅_sq
          adjoin_thetaGen₅_eq_top embF₅ : ℚ) ^ 2 * (7 : ℚ) ^ 2)) *
        ∑ m ∈ Finset.Icc 1 (7 ^ 2 - 1),
          ∑ i ∈ Finset.Icc 1
            (fundPosUnitCoordT hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅).natAbs,
            (-1 : ℚ) ^ m * QF₅ (sX₅ i m) (sY₅ i m) = 2 ∧
      (2 : ℚ) ≠ (NumberField.classNumber K₅₇ : ℚ) :=
  ⟨by rw [altSum57_eq, fundPosUnit_coords_F5.2.1]; norm_num,
    by rw [classNumber_K57_eq_one]; norm_num⟩

/-- **Erratum 1 (Theorem 1.2 discrepancy)**: on `(F₅, K₅₇)`, for any complete Shintani cycle
representative set `L`, the unguarded Theorem 1.2 RHS evaluates to `2 ≠ 1 = h_{K₅₇}`. -/
theorem erratum1_thm12_ne_classNumber
    {L : Finset (shintaniSet F₅ hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ 7)}
    (hL : IsShintaniCycleReps hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ 7 L) :
    (1 / 4 : ℂ) * ∑ i ∈ Finset.Icc 1 (invPBasePeriod hd1_5 hdsf_5 thetaGen₅_sq
        adjoin_thetaGen₅_eq_top embF₅ 7),
      ∑ r ∈ L,
        heckeCharKF F₅ K₅₇ hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top (by norm_num)
            yK₅₇_sq adjoin_yK₅₇_eq_top (Ideal.span {shintaniMulP (by norm_num) r}) *
          (quadFormShintani hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅
            ((fundPosUnitPos hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ ^ i) • r) :
            ℂ) = 2 ∧
      (2 : ℂ) ≠ (NumberField.classNumber K₅₇ : ℂ) := by
  have htAbs : (fundPosUnitCoordT hd1_5 hdsf_5 thetaGen₅_sq
      adjoin_thetaGen₅_eq_top embF₅).natAbs = 1 := by rw [fundPosUnit_coords_F5.2.1]; rfl
  have h := unitSignIndex_mul_classNumber_eq_cyclePeriodSum_of_uniform F₅ K₅₇ hd1_5 hdsf_5
    thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ classNumber_F5_eq_one (by norm_num) (by norm_num)
    legendreSym_seven_five yK₅₇_sq adjoin_yK₅₇_eq_top (fun r hr ↦
      (card_cycle_eq_epsModOrder_of_coordT_natAbs_eq_one hd1_5 hdsf_5 thetaGen₅_sq
        adjoin_thetaGen₅_eq_top embF₅ (by norm_num) legendreSym_seven_five htAbs hr).trans
        (minimalBasePeriod_eq_epsModOrder_of_coordT_natAbs_eq_one hd1_5 hdsf_5 thetaGen₅_sq
          adjoin_thetaGen₅_eq_top embF₅ (by norm_num) legendreSym_seven_five htAbs hr).2.symm) hL
  rw [unitSignIndex_F5_eq_four, classNumber_K57_eq_one] at h
  exact ⟨by linear_combination -(1 / 2 : ℂ) * h, by rw [classNumber_K57_eq_one]; norm_num⟩

end Erratum1

/-! ### 2. Erratum 2: Trace exponent typo `Tr(ε_F)^{l₂ - 1}` vs `Tr(ε_F^{l₂ - 1})` -/

section Erratum2

/-- **Erratum 2 (universal trace-exponent discrepancy)**: for every real quadratic field `F`
satisfying the standing setup, at `l₂ = 1` the paper's `Tr_{F/ℚ}(ε_F) ^ (l₂ - 1)` evaluates
to `1`, whereas the true `Tr_{F/ℚ}(ε_F ^ (l₂ - 1))` evaluates to `2`. -/
theorem trace_pow_zero_ne_trace_one {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    (Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) ^ ((1 : ℤ) - 1) = 1 ∧
      Algebra.trace ℚ F (((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ ((1 : ℤ) - 1)) = 2 ∧
      (Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) ^ ((1 : ℤ) - 1) ≠
        Algebra.trace ℚ F
          (((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ ((1 : ℤ) - 1)) := by
  have h2 : Algebra.trace ℚ F (((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ ((1 : ℤ) - 1)) =
      2 := by
    rw [sub_self, zpow_zero, show (1 : F) = algebraMap ℚ F 1 by simp, Algebra.trace_algebraMap,
      finrank_rat_F_eq_two hd1 hdsf hθd hFgen]; norm_num
  exact ⟨by rw [sub_self, zpow_zero], h2, by rw [h2, sub_self, zpow_zero]; norm_num⟩

/-- Concrete instantiation of Erratum 2 on `F₅ = ℚ(√5)`. -/
theorem erratum2_F5 :
    (Algebra.trace ℚ F₅ ((fundPosUnit hd1_5 hdsf_5 thetaGen₅_sq
        adjoin_thetaGen₅_eq_top embF₅ : 𝓞 F₅) : F₅)) ^ ((1 : ℤ) - 1) ≠
      Algebra.trace ℚ F₅ (((fundPosUnit hd1_5 hdsf_5 thetaGen₅_sq
        adjoin_thetaGen₅_eq_top embF₅ : 𝓞 F₅) : F₅) ^ ((1 : ℤ) - 1)) :=
  (trace_pow_zero_ne_trace_one hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅).2.2

/-- Discrepancy of the full `Fin 3` Bernoulli inner sum when `Tr(ε_F)^{l₂ - 1}` replaces
`Tr(ε_F^{l₂ - 1})`, evaluated at `(r₁, r₂) = (1 / 7, 0)` on `F₅`. -/
theorem erratum2_bernoulliSum_ne_on_F5 :
    (∑ l : Fin 3,
      ((Polynomial.bernoulli (2 - l.1)).eval (1 / 7 : ℚ) / ((2 - l.1).factorial : ℚ)) *
        ((Polynomial.bernoulli l.1).eval (0 : ℚ) / (l.1.factorial : ℚ)) *
        (Algebra.trace ℚ F₅
          ((fundPosUnit hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅ : 𝓞 F₅) : F₅)) ^
            ((l.1 : ℤ) - 1)) ≠
      bernoulliShintaniTerm F₅ hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅
        (1 / 7) 0 := by
  have hb2 : ∀ x : ℚ, (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := fun x ↦ by
    rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Polynomial.eval_add, Polynomial.eval_monomial, Nat.sub_zero, Nat.sub_self,
      show (2 : ℕ) - 1 = 1 by rfl, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two]; ring
  rw [bernoulliShintaniTerm_eq F₅ hd1_5 hdsf_5 thetaGen₅_sq adjoin_thetaGen₅_eq_top embF₅,
    fundPosUnit_coords_F5.2.2, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.sub_self,
    show (2 : ℕ) - 1 = 1 by rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self,
    show (2 : ℤ) - 1 = 1 by rfl, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Polynomial.bernoulli_zero, Polynomial.bernoulli_one, hb2,
    Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; norm_num

end Erratum2

/-! ### 3. Erratum 3: Unequal Shintani cycles when `t > 1` (`F₄₇`, `K₄₇₇`) -/

section Erratum3

/-- Real quadratic field `F₄₇ = ℚ(√47)`. -/
abbrev F₄₇ : Type := QuadraticAlgebra ℚ ((47 : ℤ) : ℚ) 0
/-- `47 : ℤ` is not a square. -/
scoped instance instFactNotIsSquareFortySeven : Fact (¬ IsSquare (47 : ℤ)) :=
  ⟨not_isSquare_prime (by decide)⟩
/-- `X ^ 2 + 7` is irreducible over `F₄₇`. -/
scoped instance instFactIrred477 : Fact (Irreducible (X ^ 2 + C (7 : F₄₇))) :=
  ⟨irreducible_X_sq_add_nat (quadRealEmb 47 (by norm_num)) (by norm_num)⟩
/-- Imaginary quadratic extension `K₄₇₇ = F₄₇(√(-7))`. -/
abbrev K₄₇₇ : Type := AdjoinRoot (X ^ 2 + C (7 : F₄₇))
/-- `K₄₇₇` is a number field. -/
scoped instance instNumberFieldK477 : NumberField K₄₇₇ := adjoinRootNumberField _
/-- Canonical algebraic integer `θ₄₇ = √47 ∈ 𝓞 F₄₇`. -/
noncomputable def thetaGen₄₇ : 𝓞 F₄₇ :=
  NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 47))
/-- `(thetaGen₄₇ : F₄₇) ^ 2 = 47`. -/
theorem thetaGen₄₇_sq : (thetaGen₄₇ : F₄₇) ^ 2 = ((47 : ℤ) : F₄₇) := by
  simpa [thetaGen₄₇, RingOfIntegers.coe_eq_algebraMap] using
    QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 47)
/-- `thetaGen₄₇` generates `F₄₇` over `ℚ`. -/
theorem adjoin_thetaGen₄₇_eq_top : Algebra.adjoin ℚ {(thetaGen₄₇ : F₄₇)} = ⊤ :=
  QuadraticAlgebra.adjoin_integralSqrt_omega
/-- Distinguished real embedding `ι₄₇ : F₄₇ →+* ℝ` sending `√47 ↦ Real.sqrt 47 > 0`. -/
noncomputable def embF₄₇ : F₄₇ →+* ℝ := quadRealEmb 47 (by norm_num)
/-- `0 < embF₄₇ thetaGen₄₇`. -/
theorem embF₄₇_thetaGen₄₇_pos : 0 < embF₄₇ (thetaGen₄₇ : F₄₇) := by
  rw [embF₄₇, thetaGen₄₇, quadRealEmb_integralSqrt]; exact Real.sqrt_pos.mpr (by norm_num)
/-- `1 < (47 : ℤ)`. -/
theorem hd1_47 : (1 : ℤ) < 47 := by norm_num
/-- `47 : ℤ` is squarefree. -/
theorem hdsf_47 : Squarefree (47 : ℤ) :=
  Int.squarefree_natAbs.mp (by decide : Nat.Prime 47).squarefree
/-- Standing hypothesis `legendreSym 7 47 = -1`. -/
theorem legendreSym_seven_fortySeven : legendreSym 7 47 = -1 :=
  legendreSym_seven_neg_one (by decide)
/-- Canonical generator `yK₄₇₇ = √(-7) ∈ K₄₇₇`. -/
noncomputable def yK₄₇₇ : K₄₇₇ := AdjoinRoot.root (X ^ 2 + C (7 : F₄₇))
/-- `yK₄₇₇ ^ 2 = -7`. -/
theorem yK₄₇₇_sq : yK₄₇₇ ^ 2 = -(7 : K₄₇₇) := adjoinRoot_sq_neg_seven
/-- `K₄₇₇ = F₄₇(yK₄₇₇)`. -/
theorem adjoin_yK₄₇₇_eq_top : Algebra.adjoin F₄₇ {yK₄₇₇} = ⊤ := by
  simpa [yK₄₇₇] using (AdjoinRoot.powerBasis instFactIrred477.out.ne_zero).adjoin_gen_eq_top

local notation "R₄₇" =>
  shintaniSet F₄₇ hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7
local notation "ε₄₇" => fundPosUnit hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇
local notation "g₄₇" =>
  fundPosUnitPos hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇
local notation "π₄₇" =>
  shintaniProj hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7
local notation "cyc₄₇" =>
  shintaniCycleFinset hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7

private lemma fortySeven_mod_four_ne_one : (47 : ℤ) % 4 ≠ 1 := by decide
private noncomputable def e₄₇ : 𝓞 F₄₇ ≃ₐ[ℤ] QuadraticAlgebra ℤ 47 0 :=
  QuadraticAlgebra.ringOfIntegersEquiv hdsf_47 fortySeven_mod_four_ne_one

/-- `thetaF` for `F₄₇ = ℚ(√47)` equals `thetaGen₄₇`. -/
theorem thetaF_F47_eq : thetaF hd1_47 hdsf_47 thetaGen₄₇_sq = thetaGen₄₇ :=
  thetaF_eq_gen hd1_47 hdsf_47 thetaGen₄₇_sq fortySeven_mod_four_ne_one

/-- `F₄₇` has no unit of norm `-1`. -/
theorem no_norm_neg_one_F47 : ¬ ∃ u : (𝓞 F₄₇)ˣ, Algebra.norm ℤ (u : 𝓞 F₄₇) = -1 := by
  rintro ⟨u, hu⟩
  exact TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := 47)) adjoin_thetaGen₄₇_eq_top
    hdsf_47 (p := 47) (by decide) dvd_rfl (u : 𝓞 F₄₇)
    (by rw [← Algebra.coe_norm_int, hu]; norm_num)

private noncomputable def modP47 (p : ℕ) : 𝓞 F₄₇ →+* QA47 p :=
  (QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) 47 0).comp e₄₇.toRingHom

private lemma modP47_apply (p : ℕ) (x : 𝓞 F₄₇) :
    modP47 p x = ⟨((e₄₇ x).re : ZMod p), ((e₄₇ x).im : ZMod p)⟩ := by
  ext <;> simp [modP47, QuadraticAlgebra.mapRingHom]

private lemma e47_nat (n : ℕ) : e₄₇ (n : 𝓞 F₄₇) = ⟨(n : ℤ), 0⟩ := by
  rw [map_natCast]; ext <;> simp

private lemma mem_span_nat_iff_modP47_eq_zero {p : ℕ} (x : 𝓞 F₄₇) :
    x ∈ Ideal.span {(p : 𝓞 F₄₇)} ↔ modP47 p x = 0 := by
  rw [modP47_apply, QuadraticAlgebra.ext_iff, Ideal.mem_span_singleton]
  change _ ↔ ((e₄₇ x).re : ZMod p) = 0 ∧ ((e₄₇ x).im : ZMod p) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]; constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨(e₄₇ w).re, by rw [map_mul, e47_nat]; simp⟩,
      ⟨(e₄₇ w).im, by rw [map_mul, e47_nat]; simp⟩⟩
  · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    refine ⟨e₄₇.symm ⟨a', b'⟩, e₄₇.injective ?_⟩
    rw [map_mul, e₄₇.apply_symm_apply, e47_nat]; ext <;> simp [ha', hb']

private lemma mk7_pow_eq_one_iff (x : 𝓞 F₄₇) (n : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {((7 : ℕ) : 𝓞 F₄₇)}) x) ^ n = 1 ↔ (modP47 7 x) ^ n = 1 := by
  rw [← map_pow, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
    mem_span_nat_iff_modP47_eq_zero, map_sub, map_pow, map_one, sub_eq_zero]

private lemma isMaximal_span_three_five_47 (p : ℕ) [hp : Fact p.Prime]
    (hndiv : ∀ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) →
      a ^ 2 - (Int.castRingHom (ZMod p) 47) * b ^ 2 ≠ 0) :
    (Ideal.span {(p : 𝓞 F₄₇)}).IsMaximal := by
  have hp0 := hp.out.pos; have _ : NeZero p := ⟨hp0.ne'⟩; have _ : Fact (1 < p) := ⟨hp.out.one_lt⟩
  refine Ring.DimensionLEOne.maximalOfPrime
    (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact_mod_cast hp0.ne') ⟨fun htop ↦ by
      have h0 := (mem_span_nat_iff_modP47_eq_zero 1).mp (htop ▸ Submodule.mem_top)
      rw [map_one] at h0; exact one_ne_zero (congrArg QuadraticAlgebra.re h0), fun {x y} hxy ↦ ?_⟩
  rw [mem_span_nat_iff_modP47_eq_zero (x * y), map_mul] at hxy
  rw [mem_span_nat_iff_modP47_eq_zero x, mem_span_nat_iff_modP47_eq_zero y]
  by_cases hx : modP47 p x = 0; · exact Or.inl hx
  refine Or.inr ?_; let u := modP47 p x
  have hc : u.re ^ 2 - (Int.castRingHom (ZMod p) 47) * u.im ^ 2 ≠ 0 := hndiv u.re u.im
    (by by_contra h; push Not at h; exact hx (QuadraticAlgebra.ext h.1 h.2))
  have h0 := congrArg ((⟨u.re, -u.im⟩ : QA47 p) * ·) hxy
  rw [← mul_assoc, show (⟨u.re, -u.im⟩ : QA47 p) * u =
      ⟨u.re ^ 2 - (Int.castRingHom (ZMod p) 47) * u.im ^ 2, 0⟩ by
        rw [qa_mul_47]; ext <;> simp <;> ring, mul_zero, qa_mul_47] at h0
  exact QuadraticAlgebra.ext
    ((mul_eq_zero.mp (by simpa using congrArg QuadraticAlgebra.re h0)).resolve_left hc)
    ((mul_eq_zero.mp (by simpa using congrArg QuadraticAlgebra.im h0)).resolve_left hc)

/-- Explicit unit `48 + 7 √47 ∈ (𝓞 F₄₇)ˣ`. -/
noncomputable def fundUnitFortySeven : (𝓞 F₄₇)ˣ :=
  Units.map e₄₇.symm.toMonoidHom ⟨⟨48, 7⟩, ⟨48, -7⟩, by ext <;> norm_num, by ext <;> norm_num⟩

/-- Standing hypothesis `h_{F₄₇} = 1`, proved via Minkowski's bound `√188 / 2 < 7`. -/
theorem classNumber_F47_eq_one : NumberField.classNumber F₄₇ = 1 := by
  let _ : IsTotallyReal F₄₇ :=
    isTotallyReal_F hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩; have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hB : (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces F₄₇ *
      ((Nat.factorial (Module.finrank ℚ F₄₇) : ℝ) / (Module.finrank ℚ F₄₇) ^
        (Module.finrank ℚ F₄₇) * Real.sqrt |NumberField.discr F₄₇|) ≤ (69 / 10 : ℝ) := by
    rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F₄₇, pow_zero, one_mul,
      QuadraticAlgebra.finrank_eq_two _ _,
      QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hdsf_47 fortySeven_mod_four_ne_one]
    norm_num; have hs : Real.sqrt 188 ≤ 69 / 5 := Real.sqrt_le_iff.mpr (by norm_num); linarith
  have hcl := TauCeti.NumberField.closure_classGroupMk_image_absNorm_le_eq_top F₄₇ hB
  have hmax3 := isMaximal_span_three_five_47 3 zmod35_ndiv_47.1
  have hmax5 := isMaximal_span_three_five_47 5 zmod35_ndiv_47.2
  let π₂ : 𝓞 F₄₇ := e₄₇.symm ⟨7, 1⟩
  have hπ₂_norm : Algebra.norm ℤ π₂ = 2 := by
    rw [show π₂ = e₄₇.symm ⟨7, 1⟩ from rfl, e₄₇, QuadraticAlgebra.norm_ringOfIntegersEquiv_symm]
    norm_num
  have hπ₂_max : (Ideal.span {π₂}).IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (fun h0 ↦ by
      rw [Ideal.span_singleton_eq_bot.mp h0, Algebra.norm_zero] at hπ₂_norm; norm_num at hπ₂_norm)
    (Ideal.isPrime_of_irreducible_absNorm
      (by rw [Ideal.absNorm_span_singleton, hπ₂_norm]; decide))
  have h2_eq : π₂ ^ 2 = 2 * (fundUnitFortySeven : 𝓞 F₄₇) := e₄₇.injective (by
    rw [map_pow, map_mul, show (2 : 𝓞 F₄₇) = ((2 : ℕ) : 𝓞 F₄₇) from rfl, e47_nat,
      show e₄₇ π₂ = ⟨7, 1⟩ from e₄₇.apply_symm_apply _,
      show e₄₇ (fundUnitFortySeven : 𝓞 F₄₇) = ⟨48, 7⟩ from e₄₇.apply_symm_apply _]; decide)
  have hgen_one : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F₄₇),
      (Ideal.absNorm v.asIdeal : ℝ) ≤ 69 / 10 → v.classGroupMk = 1 := fun v hv ↦ by
    have hne1 : v.asIdeal.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
    have hne0 : v.asIdeal.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
    have hlt7 : v.asIdeal.absNorm < 7 := by
      exact_mod_cast (by linarith : (v.asIdeal.absNorm : ℝ) < 7)
    have hm : ∀ {g : 𝓞 F₄₇}, (Ideal.span {g}).IsMaximal →
        g ∈ v.asIdeal → v.asIdeal = Ideal.span {g} := fun hg hgmem ↦
      (hg.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hgmem)).symm
    have h2pr : (2 : 𝓞 F₄₇) ∈ v.asIdeal → v.asIdeal = Ideal.span {π₂} := fun h2 ↦
      hm hπ₂_max (v.isPrime.mem_of_pow_mem 2 (h2_eq ▸ v.asIdeal.mul_mem_right _ h2))
    have hmem : (v.asIdeal.absNorm : 𝓞 F₄₇) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
    obtain ⟨g, hg⟩ : ∃ g : 𝓞 F₄₇, v.asIdeal = Ideal.span {g} := by
      interval_cases hN : v.asIdeal.absNorm <;> try omega
      · exact ⟨π₂, h2pr (by simpa using hmem)⟩
      · exact ⟨3, hm hmax3 (by simpa using hmem)⟩
      · exact ⟨π₂, h2pr (v.isPrime.mem_of_pow_mem 2 (by convert hmem; norm_num))⟩
      · exact ⟨5, hm hmax5 (by simpa using hmem)⟩
      · exact (v.isPrime.mem_or_mem (show (2 : 𝓞 F₄₇) * 3 ∈ v.asIdeal by
          convert hmem; norm_num)).elim (fun h ↦ ⟨π₂, h2pr h⟩) (fun h ↦ ⟨3, hm hmax3 h⟩)
    rw [v.classGroupMk_eq_mk0]; exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨g, hg⟩⟩
  have hbot : Subgroup.closure (IsDedekindDomain.HeightOneSpectrum.classGroupMk ''
      {v | (Ideal.absNorm v.asIdeal : ℝ) ≤ 69 / 10}) = ⊥ :=
    Subgroup.closure_eq_bot_iff.mpr fun _ ⟨v, hv, hc⟩ ↦ hc ▸ hgen_one v hv
  have hm : ∀ x : ClassGroup (𝓞 F₄₇), x = 1 :=
    fun x ↦ Subgroup.mem_bot.mp (by rw [← hbot, hcl]; trivial)
  exact NumberField.classNumber_eq_one_iff.mpr
    (TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mpr
      (subsingleton_iff.mpr fun a b ↦ (hm a).trans (hm b).symm))

private lemma coe_e47_eq (w : 𝓞 F₄₇) :
    (w : F₄₇) = algebraMap ℚ F₄₇ ((e₄₇ w).re : ℚ) +
      algebraMap ℚ F₄₇ ((e₄₇ w).im : ℚ) * (thetaF hd1_47 hdsf_47 thetaGen₄₇_sq : F₄₇) := by
  conv_lhs => rw [show w = e₄₇.symm ⟨(e₄₇ w).re, (e₄₇ w).im⟩ from e₄₇.injective (by simp)]
  rw [e₄₇, QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe, thetaF_F47_eq, thetaGen₄₇,
    RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]; ext <;> simp

/-- Coercion of `fundUnitFortySeven` to `F₄₇` equals `48 + 7 * thetaGen₄₇`. -/
theorem coe_fundUnitFortySeven :
    ((fundUnitFortySeven : 𝓞 F₄₇) : F₄₇) = 48 + 7 * (thetaGen₄₇ : F₄₇) := by
  have h := coe_e47_eq (fundUnitFortySeven : 𝓞 F₄₇)
  rw [show e₄₇ (fundUnitFortySeven : 𝓞 F₄₇) = ⟨48, 7⟩ from e₄₇.apply_symm_apply ⟨48, 7⟩,
    thetaF_F47_eq] at h; rw [h, eq_ratCast]; simp

/-- Fundamental totally positive unit `ε_{F₄₇} = 48 + 7 √47`. -/
theorem fundPosUnit_F47_eq :
    fundPosUnit hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ =
      fundUnitFortySeven := by
  have hs47 : embF₄₇ (thetaGen₄₇ : F₄₇) = Real.sqrt 47 := by
    rw [embF₄₇, thetaGen₄₇, quadRealEmb_integralSqrt]; norm_num
  have hemb : embF₄₇ ((fundUnitFortySeven : 𝓞 F₄₇) : F₄₇) = 48 + 7 * Real.sqrt 47 := by
    rw [coe_fundUnitFortySeven, map_add, map_mul, map_ofNat, map_ofNat, hs47]
  have hconj : conjRealEmb hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇
      ((fundUnitFortySeven : 𝓞 F₄₇) : F₄₇) = 48 - 7 * Real.sqrt 47 := by
    rw [coe_fundUnitFortySeven, map_add, map_mul, map_ofNat, map_ofNat, conjRealEmb_gen, hs47]
    ring
  have hsq47 : Real.sqrt 47 ^ 2 = 47 := Real.sq_sqrt (by norm_num)
  have hlt7 : Real.sqrt 47 < 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine fundPosUnit_eq_of_lt_sq _ _ _ _ _ embF₄₇_thetaGen₄₇_pos (by
      rw [isTotallyPositive_iff_pos_and_pos hd1_47 hdsf_47 thetaGen₄₇_sq
        adjoin_thetaGen₄₇_eq_top embF₄₇, hemb, hconj]
      exact ⟨by linarith [Real.sqrt_nonneg 47], pos_of_mul_pos_left
        (by nlinarith : 0 < (48 - 7 * Real.sqrt 47) * (48 + 7 * Real.sqrt 47))
        (by linarith [Real.sqrt_nonneg 47])⟩)
    (by rw [hemb]; linarith [Real.sqrt_nonneg 47])
    (by rw [ite_eq_right_iff.mpr fun h ↦ absurd h fortySeven_mod_four_ne_one, hemb, hs47]
        nlinarith)

/-- `fundPosUnitCoordS`, `fundPosUnitCoordT`, and trace for `F₄₇`: `s = 48`, `t = 7`,
`tr = 96`. -/
theorem fundPosUnit_coords_F47 :
    fundPosUnitCoordS hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ = 48 ∧
      fundPosUnitCoordT hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ = 7 ∧
      Algebra.trace ℚ F₄₇ ((fundPosUnit hd1_47 hdsf_47 thetaGen₄₇_sq
        adjoin_thetaGen₄₇_eq_top embF₄₇ : 𝓞 F₄₇) : F₄₇) = 96 := by
  have h := fundPosUnit_coords_of_eq hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇
    (s₀ := 48) (t₀ := 7) (RingOfIntegers.coe_injective (by
      rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
        fundPosUnit_F47_eq, coe_fundUnitFortySeven, thetaF_F47_eq]; push_cast; rfl))
  exact ⟨h.1, h.2.1, by
    rw [h.2.2, show (if (47 : ℤ) % 4 = 1 then (7 : ℤ) else 0) = 0 by decide]; norm_num⟩

private lemma e47_thetaGen : e₄₇ thetaGen₄₇ = ⟨0, 1⟩ := by
  apply e₄₇.symm.injective; rw [e₄₇.symm_apply_apply]; apply RingOfIntegers.coe_injective
  rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
    e₄₇, QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe, thetaGen₄₇,
    RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]; ext <;> simp

private lemma e47_fundPosUnit : e₄₇ (ε₄₇ : 𝓞 F₄₇) = ⟨48, 7⟩ :=
  fundPosUnit_F47_eq ▸ e₄₇.apply_symm_apply ⟨48, 7⟩

private lemma modP47_rho_11 :
    modP47 7 (rhoElem hd1_47 hdsf_47 thetaGen₄₇_sq 1 1) = ⟨(1 : ZMod 7), (1 : ZMod 7)⟩ := by
  rw [modP47_apply, rhoElem_def, map_add, map_mul, show ((1 : ℤ) : 𝓞 F₄₇) = 1 from Int.cast_one,
    map_one, one_mul, thetaF_F47_eq, e47_thetaGen]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- On `(F₄₇, p = 7)`, the order of `ε_{F₄₇} mod 7 𝒪_{F₄₇}` is `M = 2`. -/
theorem epsModOrder_F47_seven :
    epsModOrder hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7 = 2 := by
  rw [epsModOrder_def]
  let x := Ideal.Quotient.mk (Ideal.span {((7 : ℕ) : 𝓞 F₄₇)}) (ε₄₇ : 𝓞 F₄₇)
  have hm : modP47 7 (ε₄₇ : 𝓞 F₄₇) = ⟨(48 : ZMod 7), (7 : ZMod 7)⟩ := by
    rw [modP47_apply, e47_fundPosUnit]; rfl
  have hx2 : x ^ 2 = 1 :=
    (mk7_pow_eq_one_iff (ε₄₇ : 𝓞 F₄₇) 2).mpr (by rw [hm, sq, qa_mul_47]; ext <;> decide)
  have hx1 : x ≠ 1 := fun h ↦ by
    have h1 := (mk7_pow_eq_one_iff (ε₄₇ : 𝓞 F₄₇) 1).mp (by simpa [x] using h)
    rw [hm, pow_one] at h1
    exact (by decide : (48 : ZMod 7) ≠ 1) (congrArg QuadraticAlgebra.re h1)
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hx2) with h1 | h2
  exacts [absurd (orderOf_eq_one_iff.mp h1) hx1, h2]

private lemma mem_adjoin_F47_iff_im_dvd (w : 𝓞 F₄₇) :
    (w : F₄₇) ∈ Algebra.adjoin ℤ {((ε₄₇ : 𝓞 F₄₇) : F₄₇)} ↔ 7 ∣ (e₄₇ w).im := by
  have hε : ((ε₄₇ : 𝓞 F₄₇) : F₄₇) = 48 + 7 * (thetaF hd1_47 hdsf_47 thetaGen₄₇_sq : F₄₇) := by
    rw [fundPosUnit_F47_eq, coe_fundUnitFortySeven, thetaF_F47_eq]
  rw [mem_adjoin_fundPosUnit_iff]; constructor
  · rintro ⟨u, v, huv⟩
    have hq : algebraMap ℚ F₄₇ ((e₄₇ w).re : ℚ) + algebraMap ℚ F₄₇ ((e₄₇ w).im : ℚ) *
          (thetaF hd1_47 hdsf_47 thetaGen₄₇_sq : F₄₇) =
        algebraMap ℚ F₄₇ ((u + 48 * v : ℤ) : ℚ) + algebraMap ℚ F₄₇ ((7 * v : ℤ) : ℚ) *
          (thetaF hd1_47 hdsf_47 thetaGen₄₇_sq : F₄₇) := by
      rw [← coe_e47_eq w, huv, hε]; simp only [eq_ratCast]; push_cast; ring
    exact ⟨v, by exact_mod_cast (eq_of_thetaF_rat_coords_eq hd1_47 hdsf_47 thetaGen₄₇_sq
      adjoin_thetaGen₄₇_eq_top embF₄₇ hq).2⟩
  · rintro ⟨v, hv⟩; refine ⟨(e₄₇ w).re - 48 * v, v, ?_⟩
    rw [coe_e47_eq w, hε, hv]; simp only [eq_ratCast]; push_cast; ring

private lemma pow_smul_eq_self_iff_mul_mem_F47 (r : R₄₇) (n : ℕ) :
    (g₄₇ ^ n) • r = r ↔ (((ε₄₇ : 𝓞 F₄₇) : F₄₇) ^ n - 1) * (r : F₄₇) ∈
      Algebra.adjoin ℤ {((ε₄₇ : 𝓞 F₄₇) : F₄₇)} := by
  have h1 := posUnit_smul_sub_mul_mem_adjoin hd1_47 hdsf_47 thetaGen₄₇_sq
    adjoin_thetaGen₄₇_eq_top embF₄₇ 7 (g₄₇ ^ n) r
  rw [show (((g₄₇ ^ n).1 : 𝓞 F₄₇) : F₄₇) = ((ε₄₇ : 𝓞 F₄₇) : F₄₇) ^ n by simp] at h1
  have heq : (g₄₇ ^ n) • r = r ↔ (((g₄₇ ^ n) • r : R₄₇) : F₄₇) - (r : F₄₇) ∈
      Algebra.adjoin ℤ {((ε₄₇ : 𝓞 F₄₇) : F₄₇)} :=
    ⟨fun h ↦ by rw [h, sub_self]; exact zero_mem _, fun h ↦
      (shintaniSetEquivQuotient _ _ _ _ embF₄₇ 7).injective (by
        rw [shintaniSetEquivQuotient_apply, shintaniSetEquivQuotient_apply,
          Submodule.Quotient.eq, mem_adjoinSubmodule_iff]; exact h)⟩
  rw [heq, show (((g₄₇ ^ n) • r : R₄₇) : F₄₇) - (r : F₄₇) =
      ((((g₄₇ ^ n) • r : R₄₇) : F₄₇) - ((ε₄₇ : 𝓞 F₄₇) : F₄₇) ^ n * (r : F₄₇)) +
      (((ε₄₇ : 𝓞 F₄₇) : F₄₇) ^ n - 1) * (r : F₄₇) by ring]
  exact ⟨fun h ↦ by have hs := sub_mem h h1; rwa [add_sub_cancel_left] at hs,
    fun h ↦ add_mem h1 h⟩

private lemma card_cycle_F47_seven {r : R₄₇} (hr : r ∉ LinearMap.ker π₄₇) :
    (cyc₄₇ r).card = if 7 ∣ (e₄₇ (shintaniMulP (by norm_num : 0 < 7) r)).re then 2 else 14 := by
  let z := shintaniMulP (by norm_num : 0 < 7) r
  have hz7 : (7 : F₄₇) * (r : F₄₇) = (z : F₄₇) := (coe_shintaniMulP (by norm_num : 0 < 7) r).symm
  obtain ⟨w₁₄, hw₁₄⟩ := Ideal.mem_span_singleton.mp (by
    rw [mem_span_nat_iff_modP47_eq_zero, map_sub, map_pow, map_one,
      show modP47 49 (ε₄₇ : 𝓞 F₄₇) = ⟨(48 : ZMod 49), (7 : ZMod 49)⟩ by
        rw [modP47_apply, e47_fundPosUnit]; rfl]
    have h2 : (⟨(48 : ZMod 49), 7⟩ : QA47 49) ^ 2 = ⟨1, 35⟩ := by
      rw [sq, qa_mul_47]; ext <;> decide
    have h3 : (⟨(1 : ZMod 49), 35⟩ : QA47 49) ^ 3 = ⟨1, 7⟩ := by
      rw [pow_succ, sq, qa_mul_47, qa_mul_47]; ext <;> decide
    rw [sub_eq_zero, show (14 : ℕ) = 2 * 7 by rfl, pow_mul, show (7 : ℕ) = 3 + 3 + 1 by rfl,
      pow_add, pow_add, pow_one, h2, h3, qa_mul_47, qa_mul_47]; ext <;> decide :
    (ε₄₇ : 𝓞 F₄₇) ^ 14 - 1 ∈ Ideal.span {((49 : ℕ) : 𝓞 F₄₇)})
  have h14_fix : (g₄₇ ^ 14) • r = r := by
    have hwF := congrArg (algebraMap (𝓞 F₄₇) F₄₇) hw₁₄
    simp only [map_sub, map_pow, map_one, map_mul, map_natCast,
      ← RingOfIntegers.coe_eq_algebraMap] at hwF
    rw [pow_smul_eq_self_iff_mul_mem_F47, show (((ε₄₇ : 𝓞 F₄₇) : F₄₇) ^ 14 - 1) * (r : F₄₇) =
        (((7 : 𝓞 F₄₇) * (w₁₄ * z) : 𝓞 F₄₇) : F₄₇) by
          simp only [map_mul, map_ofNat, ← RingOfIntegers.coe_eq_algebraMap]
          rw [hwF, ← hz7]; norm_num; ring,
      mem_adjoin_F47_iff_im_dvd, map_mul, show (7 : 𝓞 F₄₇) = ((7 : ℕ) : 𝓞 F₄₇) from rfl,
      e47_nat, QuadraticAlgebra.im_mul]
    exact ⟨(e₄₇ (w₁₄ * z)).im, by dsimp; ring⟩
  have hdvd14 := (pow_smul_eq_self_iff _ _ _ _ _ 7 r 14).mp h14_fix
  have h2dvd : 2 ∣ (cyc₄₇ r).card := epsModOrder_F47_seven ▸
    epsModOrder_dvd_card_cycle _ _ _ _ _ (by norm_num) legendreSym_seven_fortySeven hr
  have h2iff : (cyc₄₇ r).card = 2 ↔ 7 ∣ (e₄₇ z).re := by
    let w₂ : 𝓞 F₄₇ := e₄₇.symm ⟨658, 96⟩
    have hw₂ : (ε₄₇ : 𝓞 F₄₇) ^ 2 - 1 = 7 * w₂ := e₄₇.injective (by
      rw [map_sub, map_pow, map_one, map_mul, e47_fundPosUnit, e₄₇.apply_symm_apply,
        show (7 : 𝓞 F₄₇) = ((7 : ℕ) : 𝓞 F₄₇) from rfl, e47_nat]; decide)
    have hwF := congrArg (algebraMap (𝓞 F₄₇) F₄₇) hw₂
    simp only [map_sub, map_pow, map_one, map_mul, map_ofNat,
      ← RingOfIntegers.coe_eq_algebraMap] at hwF
    have h2_mem : (g₄₇ ^ 2) • r = r ↔ 7 ∣ (e₄₇ z).re := by
      rw [pow_smul_eq_self_iff_mul_mem_F47,
        show (((ε₄₇ : 𝓞 F₄₇) : F₄₇) ^ 2 - 1) * (r : F₄₇) = ((w₂ * z : 𝓞 F₄₇) : F₄₇) by
          simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap]; rw [hwF, ← hz7]; ring,
        mem_adjoin_F47_iff_im_dvd,
        show (e₄₇ (w₂ * z)).im = 658 * (e₄₇ z).im + 96 * (e₄₇ z).re by
          rw [map_mul, e₄₇.apply_symm_apply]; simp]
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨3 * q - 41 * (e₄₇ z).re - 282 * (e₄₇ z).im, by linarith⟩,
        fun ⟨q, hq⟩ ↦ ⟨13 * (e₄₇ z).re + 5 * q + 94 * (e₄₇ z).im, by linarith⟩⟩
    rw [← h2_mem, pow_smul_eq_self_iff _ _ _ _ _ 7 r 2]
    exact ⟨fun h ↦ h ▸ dvd_rfl, fun h ↦ Nat.dvd_antisymm h h2dvd⟩
  rcases (by decide : ∀ k ≤ 14, 2 ∣ k → k ∣ 14 → k = 2 ∨ k = 14) _
      (Nat.le_of_dvd (by norm_num) hdvd14) h2dvd hdvd14 with h2 | h14
  · rw [h2, ite_eq_left_iff.mpr fun h ↦ absurd (h2iff.mp h2) h]
  · rw [h14, ite_eq_right_iff.mpr fun h ↦ by have := h2iff.mpr h; omega]

/-- On `(F₄₇, p = 7)`, the base-`ε_{F₄₇}` period of `1/7` is `ℓ_{F₄₇, 7} = 14 ≠ 2 = M`. -/
theorem invPBasePeriod_F47_seven :
    invPBasePeriod hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7 = 14 := by
  have hz : shintaniMulP (by norm_num : 0 < 7) (shintaniInvP hd1_47 hdsf_47 thetaGen₄₇_sq
      adjoin_thetaGen₄₇_eq_top embF₄₇ (by norm_num)) = 1 := RingOfIntegers.coe_injective (by
    rw [← RingOfIntegers.coe_eq_algebraMap, coe_shintaniMulP, coe_shintaniInvP]; norm_num)
  have hc := card_cycle_F47_seven (shintaniInvP_notMem_ker hd1_47 hdsf_47 thetaGen₄₇_sq
    adjoin_thetaGen₄₇_eq_top embF₄₇ (by norm_num : 2 ≤ 7))
  rw [hz, map_one, show ((1 : QuadraticAlgebra ℤ 47 0).re : ℤ) = 1 from rfl,
    card_cycle_shintaniInvP_eq_invPBasePeriod _ _ _ _ _ (by norm_num : 2 ≤ 7),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)] at hc; exact hc

private lemma seven_mul_rB47_coe (B : ℕ) :
    (7 : F₄₇) * (algebraMap ℚ F₄₇ ((B : ℚ) / 49) +
        algebraMap ℚ F₄₇ ((B : ℚ) / 49) * ((ε₄₇ : 𝓞 F₄₇) : F₄₇)) =
      ((((7 * B : ℕ) : 𝓞 F₄₇) + (B : 𝓞 F₄₇) * thetaGen₄₇ : 𝓞 F₄₇) : F₄₇) := by
  rw [fundPosUnit_F47_eq, coe_fundUnitFortySeven]; simp only [eq_ratCast, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat, map_add, map_mul, map_ofNat, map_natCast, Nat.cast_mul,
    Nat.cast_ofNat, ← RingOfIntegers.coe_eq_algebraMap]; ring

private noncomputable def rB47 (B : ℕ) (hB1 : 1 ≤ B) (hB48 : B ≤ 48) : R₄₇ :=
  ⟨algebraMap ℚ F₄₇ ((B : ℚ) / 49) + algebraMap ℚ F₄₇ ((B : ℚ) / 49) * ((ε₄₇ : 𝓞 F₄₇) : F₄₇),
    (mem_shintaniSet_iff _ _ _ _ _ 7 _).mpr ⟨(FractionalIdeal.mem_spanSingleton (𝓞 F₄₇)⁰).mpr
      ⟨((7 * B : ℕ) : 𝓞 F₄₇) + (B : 𝓞 F₄₇) * thetaGen₄₇, by
        rw [Algebra.smul_def, ← RingOfIntegers.coe_eq_algebraMap, ← seven_mul_rB47_coe B]
        field_simp; ring⟩,
      (B : ℚ) / 49, (B : ℚ) / 49, ⟨div_pos (by exact_mod_cast hB1) (by norm_num),
        (div_le_one (by norm_num)).mpr (by exact_mod_cast (by omega : B ≤ 49))⟩,
      ⟨div_nonneg (by positivity) (by norm_num),
        (div_lt_one (by norm_num)).mpr (by exact_mod_cast (by omega : B < 49))⟩, rfl⟩⟩

private lemma shintaniCoords_rB47 (B : ℕ) (hB1 : 1 ≤ B) (hB48 : B ≤ 48) :
    shintaniCoord₁ (rB47 B hB1 hB48) = (B : ℚ) / 49 ∧
      shintaniCoord₂ (rB47 B hB1 hB48) = (B : ℚ) / 49 :=
  let h := shintaniCoords_unique (rB47 B hB1 hB48) (q₁ := (B : ℚ) / 49) (q₂ := (B : ℚ) / 49) rfl
  ⟨h.1.symm, h.2.symm⟩

private lemma e47_shintaniMulP_rB47 (B : ℕ) (hB1 : 1 ≤ B) (hB48 : B ≤ 48) :
    e₄₇ (shintaniMulP (by norm_num : 0 < 7) (rB47 B hB1 hB48)) = ⟨7 * (B : ℤ), (B : ℤ)⟩ := by
  rw [show shintaniMulP (by norm_num : 0 < 7) (rB47 B hB1 hB48) =
      ((7 * B : ℕ) : 𝓞 F₄₇) + (B : 𝓞 F₄₇) * thetaGen₄₇ from RingOfIntegers.coe_injective (by
    rw [← RingOfIntegers.coe_eq_algebraMap, coe_shintaniMulP]; exact seven_mul_rB47_coe B),
    map_add, map_mul, e47_nat (7 * B), e47_nat B, e47_thetaGen]; ext <;> dsimp <;> ring

private lemma mem_ker_pi47_iff_dvd (r : R₄₇) : r ∈ LinearMap.ker π₄₇ ↔
    7 ∣ (e₄₇ (shintaniMulP (by norm_num : 0 < 7) r)).re ∧
      7 ∣ (e₄₇ (shintaniMulP (by norm_num : 0 < 7) r)).im := by
  rw [LinearMap.mem_ker, shintaniProj_eq_mk_shintaniMulP, Ideal.Quotient.eq_zero_iff_mem,
    mem_span_nat_iff_modP47_eq_zero, modP47_apply, QuadraticAlgebra.ext_iff]
  change (((e₄₇ _).re : ZMod 7) = 0 ∧ ((e₄₇ _).im : ZMod 7) = 0) ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp

/-- Witness `r₀ = 1/49 + (1/49) ε_{F₄₇} ∈ R_{F₄₇, 7} \ ker(π)` of cycle length `2`. -/
noncomputable def r₀_F47 :
    shintaniSet F₄₇ hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7 :=
  rB47 1 le_rfl (by norm_num)

/-- **Erratum 3 (Lemma 4.7 `same_cycle_length` refutation)**: on `(F₄₇, p = 7)`, all standing
hypotheses including `hnoNeg` hold, yet `r₀_F47 ∉ ker(π)` has cycle length `2 ≠ 14 = ℓ_{F₄₇, 7}`
and `epsModOrder = 2 ≠ 14 = invPBasePeriod`. -/
theorem erratum3_lemma47_counterexample :
    r₀_F47 ∉ LinearMap.ker (shintaniProj hd1_47 hdsf_47 thetaGen₄₇_sq
        adjoin_thetaGen₄₇_eq_top embF₄₇ 7) ∧
      (shintaniCycleFinset hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7
        r₀_F47).card = 2 ∧
      invPBasePeriod hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7 = 14 ∧
      epsModOrder hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7 = 2 ∧
      (shintaniCycleFinset hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7
        r₀_F47).card ≠
        invPBasePeriod hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7 := by
  have he : e₄₇ (shintaniMulP (by norm_num : 0 < 7) r₀_F47) = ⟨7, 1⟩ := by
    simpa [r₀_F47] using e47_shintaniMulP_rB47 1 le_rfl (by norm_num)
  have hnotker : r₀_F47 ∉ LinearMap.ker π₄₇ := fun hk ↦
    (by decide : ¬ 7 ∣ (1 : ℤ)) (by simpa [he] using ((mem_ker_pi47_iff_dvd _).mp hk).2)
  have hcard : (cyc₄₇ r₀_F47).card = 2 := by
    rw [card_cycle_F47_seven hnotker, he, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
  exact ⟨hnotker, hcard, invPBasePeriod_F47_seven, epsModOrder_F47_seven,
    by rw [hcard, invPBasePeriod_F47_seven]; norm_num⟩

/-- `ρ = 1 + θ₄₇` generates `(𝒪_{F₄₇} / 7 𝒪_{F₄₇})ˣ`. -/
theorem isMulGenQuotSpanP_F47_seven : IsMulGenQuotSpanP hd1_47 hdsf_47 thetaGen₄₇_sq 7 1 1 := by
  refine isMulGenQuotSpanP_of_orderOf_eq hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top
    (by norm_num) legendreSym_seven_fortySeven ?_
  let ρ := rhoElem hd1_47 hdsf_47 thetaGen₄₇_sq 1 1
  obtain ⟨h48, h24, h16, _⟩ := zmod7_rho_powers
  change orderOf (Ideal.Quotient.mk (Ideal.span {((7 : ℕ) : 𝓞 F₄₇)}) ρ) = 48
  exact orderOf_eq_48_of_dvd_and_ne _ ((mk7_pow_eq_one_iff ρ 48).mpr (modP47_rho_11.symm ▸ h48))
    (fun h ↦ h24 (modP47_rho_11 ▸ (mk7_pow_eq_one_iff ρ 24).mp h))
    (fun h ↦ h16 (modP47_rho_11 ▸ (mk7_pow_eq_one_iff ρ 16).mp h))

private lemma mem_len2_iff_exists_rB47 (r : R₄₇) :
    (r ∉ LinearMap.ker π₄₇ ∧ (cyc₄₇ r).card = 2) ↔
      ∃ B : ℕ, ∃ hB1 : 1 ≤ B, ∃ hB48 : B ≤ 48, ¬ 7 ∣ B ∧ r = rB47 B hB1 hB48 := by
  constructor
  · rintro ⟨hnotker, hcard⟩; let z := shintaniMulP (by norm_num : 0 < 7) r
    have h7z : 7 ∣ (e₄₇ z).re := by
      have hc := card_cycle_F47_seven hnotker; rw [hcard] at hc
      by_contra hnd; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnd] at hc; norm_num at hc
    obtain ⟨k, hk⟩ := h7z; let b := (e₄₇ z).im
    have hmul : (z : F₄₇) = algebraMap ℚ F₄₇ (7 * (shintaniCoord₁ r + 48 * shintaniCoord₂ r)) +
        algebraMap ℚ F₄₇ (49 * shintaniCoord₂ r) * (thetaF hd1_47 hdsf_47 thetaGen₄₇_sq : F₄₇) :=
      by rw [coe_shintaniMulP, coe_eq_coords r, fundPosUnit_F47_eq, coe_fundUnitFortySeven,
           thetaF_F47_eq]; simp only [eq_ratCast]; push_cast; ring
    obtain ⟨h1, h2⟩ := eq_of_thetaF_rat_coords_eq hd1_47 hdsf_47 thetaGen₄₇_sq
      adjoin_thetaGen₄₇_eq_top embF₄₇ (hmul.symm.trans (coe_e47_eq z))
    have hb_bd : 0 ≤ b ∧ b < 49 :=
      ⟨by exact_mod_cast (h2 ▸ by linarith [shintaniCoord₂_nonneg r] : (0 : ℚ) ≤ b),
        by exact_mod_cast (h2 ▸ by linarith [shintaniCoord₂_lt_one r] : (b : ℚ) < 49)⟩
    have hr1_eq : 49 * shintaniCoord₁ r = ((49 * (k - b) + b : ℤ) : ℚ) := by
      rw [hk] at h1; push_cast at h1 ⊢; linarith
    have h49_bd : 0 < 49 * (k - b) + b ∧ 49 * (k - b) + b ≤ 49 :=
      ⟨by exact_mod_cast (by linarith [shintaniCoord₁_pos r] : (0 : ℚ) < ((_ : ℤ) : ℚ)),
        by exact_mod_cast (by linarith [shintaniCoord₁_le_one r] : ((_ : ℤ) : ℚ) ≤ 49)⟩
    have h7b : ¬ 7 ∣ b := fun hb7 ↦ hnotker ((mem_ker_pi47_iff_dvd r).mpr ⟨⟨k, hk⟩, hb7⟩)
    have hkb : k = b := by have : b ≠ 0 := fun h0 ↦ h7b ⟨0, by omega⟩; omega
    have hb_natQ : (b.natAbs : ℚ) = b := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb_bd.1]
    obtain ⟨hc1, hc2⟩ := shintaniCoords_rB47 b.natAbs (by omega) (by omega)
    refine ⟨b.natAbs, by omega, by omega, fun h7 ↦ h7b (Int.ofNat_dvd_left.mpr h7),
      ext_of_coords_eq (by rw [hc1]; rw [hkb, sub_self, mul_zero, zero_add] at hr1_eq; linarith)
        (by rw [hc2]; linarith)⟩
  · rintro ⟨B, hB1, hB48, hnd, rfl⟩; have he := e47_shintaniMulP_rB47 B hB1 hB48
    have hnk : rB47 B hB1 hB48 ∉ LinearMap.ker π₄₇ := fun hk ↦
      hnd (Int.ofNat_dvd.mp (by simpa [he] using ((mem_ker_pi47_iff_dvd _).mp hk).2))
    exact ⟨hnk, by rw [card_cycle_F47_seven hnk, he, ite_eq_left_iff.mpr fun h ↦
      absurd (dvd_mul_right 7 _) h]⟩

private lemma heckeCharKF_rB47 (B : ℕ) (hB1 : 1 ≤ B) (hB48 : B ≤ 48) (hnd : ¬ 7 ∣ B) :
    heckeCharKF F₄₇ K₄₇₇ hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top (by norm_num)
      yK₄₇₇_sq adjoin_yK₄₇₇_eq_top
      (Ideal.span {shintaniMulP (by norm_num : 0 < 7) (rB47 B hB1 hB48)}) = 1 := by
  have hc : ((B : ℤ) : ZMod 7) ≠ 0 := fun h ↦
    hnd (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (B : ℤ) 7).mp h))
  obtain ⟨k, hk⟩ := zmod7_rho_powers.2.2.2 ((B : ℤ) : ZMod 7) hc
  have hcong : Ideal.Quotient.mk (Ideal.span {(7 : 𝓞 F₄₇)})
        (shintaniMulP (by norm_num : 0 < 7) (rB47 B hB1 hB48)) =
      Ideal.Quotient.mk (Ideal.span {(7 : 𝓞 F₄₇)})
        ((rhoElem hd1_47 hdsf_47 thetaGen₄₇_sq 1 1) ^ (2 * k)) := by
    rw [Ideal.Quotient.eq, show (7 : 𝓞 F₄₇) = ((7 : ℕ) : 𝓞 F₄₇) from rfl,
      mem_span_nat_iff_modP47_eq_zero, map_sub, map_pow, sub_eq_zero, modP47_rho_11,
      modP47_apply, e47_shintaniMulP_rB47 B hB1 hB48,
      show (⟨((7 * (B : ℤ) : ℤ) : ZMod 7), ((B : ℤ) : ZMod 7)⟩ : QA47 7) =
        ⟨0, ((B : ℤ) : ZMod 7)⟩ by ext <;> simp [Int.cast_mul, show (7 : ZMod 7) = 0 by decide],
      hk]
  rw [heckeCharKF_span_eq_neg_one_pow F₄₇ K₄₇₇ hd1_47 hdsf_47 thetaGen₄₇_sq
    adjoin_thetaGen₄₇_eq_top (by norm_num) (by norm_num) legendreSym_seven_fortySeven
    yK₄₇₇_sq adjoin_yK₄₇₇_eq_top isMulGenQuotSpanP_F47_seven
    (isTotallyPositive_shintaniMulP (by norm_num : 0 < 7) (rB47 B hB1 hB48)) hcong,
    (even_two_mul k).neg_one_pow]

private lemma sum_Icc14_of_len2 {r : R₄₇} (hcard : (cyc₄₇ r).card = 2) (Q : R₄₇ → ℂ) :
    ∑ i ∈ Finset.Icc 1 14, Q ((g₄₇ ^ i) • r) =
      7 * ∑ i ∈ Finset.Icc 1 (cyc₄₇ r).card, Q ((g₄₇ ^ i) • r) := by
  have hg2 : (g₄₇ ^ 2) • r = r := (pow_smul_eq_self_iff _ _ _ _ _ 7 r 2).mpr (hcard ▸ dvd_rfl)
  have hg2q : ∀ q, (g₄₇ ^ (2 * q)) • r = r := fun q ↦ by induction q with
    | zero => simp | succ q ih => rw [mul_add, mul_one, add_comm _ 2, pow_add, mul_smul, ih, hg2]
  have hind : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 (2 * n), Q ((g₄₇ ^ i) • r) =
      (n : ℂ) * ∑ i ∈ Finset.Icc 1 2, Q ((g₄₇ ^ i) • r) := fun n ↦ by induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), ih, show Finset.Icc 1 2 = {1, 2} from rfl,
        show (g₄₇ ^ (2 * n + 1 + 1)) • r = (g₄₇ ^ 2) • r by
          rw [show 2 * n + 1 + 1 = 2 + 2 * n by ring, pow_add, mul_smul, hg2q n],
        show (g₄₇ ^ (2 * n + 1)) • r = (g₄₇ ^ 1) • r by
          rw [add_comm (2 * n) 1, pow_add, mul_smul, hg2q n]]; simp; ring
  rw [hcard]; exact_mod_cast hind 7

private def sb47 : Finset ℕ := (Finset.Icc 1 48).filter (fun B ↦ B % 7 ≠ 0)
private lemma sum_sb47 : (∑ B ∈ sb47, 4 * B ^ 2) = 2740 * 49 := by decide

/-- **Erratum 3 (Theorem 1.2 discrepancy on `(F₄₇, K₄₇₇)`)**: for any complete Shintani cycle
representative set `L`, the literal Theorem 1.2 right-hand side exceeds `h_{K₄₇₇}` by `4110`,
and hence does not equal `h_{K₄₇₇}`. -/
theorem erratum3_thm12_ne_classNumber
    {L : Finset (shintaniSet F₄₇ hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7)}
    (hL : IsShintaniCycleReps hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7 L) :
    let litRHS : ℂ := (1 / 4 : ℂ) * ∑ i ∈ Finset.Icc 1 (invPBasePeriod hd1_47 hdsf_47
        thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ 7),
      ∑ r ∈ L,
        heckeCharKF F₄₇ K₄₇₇ hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top (by norm_num)
            yK₄₇₇_sq adjoin_yK₄₇₇_eq_top (Ideal.span {shintaniMulP (by norm_num) r}) *
          (quadFormShintani hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇
            ((fundPosUnitPos hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ ^ i) •
              r) : ℂ)
    litRHS - (NumberField.classNumber K₄₇₇ : ℂ) = 4110 ∧
      litRHS ≠ (NumberField.classNumber K₄₇₇ : ℂ) := by
  intro litRHS
  classical
  let χ : R₄₇ → ℂ := fun r ↦ heckeCharKF F₄₇ K₄₇₇ hd1_47 hdsf_47 thetaGen₄₇_sq
    adjoin_thetaGen₄₇_eq_top (by norm_num) yK₄₇₇_sq adjoin_yK₄₇₇_eq_top
    (Ideal.span {shintaniMulP (by norm_num) r})
  let Q : R₄₇ → ℂ := fun r ↦
    (quadFormShintani hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇ r : ℂ)
  let P : R₄₇ → Prop := fun r ↦ r ∉ LinearMap.ker π₄₇ ∧ (cyc₄₇ r).card = 2
  have horb_χP : ∀ r r', r' ∈ cyc₄₇ r → χ r' = χ r ∧ (P r' ↔ P r) := fun r r' hr' ↦ by
    obtain ⟨u, rfl⟩ := (by simpa [shintaniCycle_def] using hr' :
      r' ∈ MulAction.orbit (posUnitsSubgroup F₄₇) r)
    have horb : cyc₄₇ (u • r) = cyc₄₇ r := by
      ext x; simp only [mem_shintaniCycleFinset, shintaniCycle_def, MulAction.mem_orbit_iff]
      exact ⟨fun ⟨v, hv⟩ ↦ ⟨v * u, by rw [mul_smul, hv]⟩,
        fun ⟨v, hv⟩ ↦ ⟨v * u⁻¹, by rw [mul_smul, inv_smul_smul, hv]⟩⟩
    exact ⟨heckeCharKF_span_posUnit_smul _ _ _ _ _ _ _ (by norm_num) (by norm_num)
        legendreSym_seven_fortySeven _ _ u r (coe_shintaniMulP _ r) (coe_shintaniMulP _ _),
      by simp only [P, posUnit_smul_mem_ker_shintaniProj_iff, horb]⟩
  have htrue : (NumberField.classNumber K₄₇₇ : ℂ) =
      (1 / 4 : ℂ) * ∑ r ∈ L, χ r * ∑ i ∈ Finset.Icc 1 (cyc₄₇ r).card, Q ((g₄₇ ^ i) • r) :=
    classNumber_eq_orbitSum F₄₇ K₄₇₇ hd1_47 hdsf_47 thetaGen₄₇_sq adjoin_thetaGen₄₇_eq_top embF₄₇
      classNumber_F47_eq_one no_norm_neg_one_F47 (by norm_num) (by norm_num)
      legendreSym_seven_fortySeven yK₄₇₇_sq adjoin_yK₄₇₇_eq_top hL
  have hterm_diff : ∀ r ∈ L, χ r * ((∑ i ∈ Finset.Icc 1 14, Q ((g₄₇ ^ i) • r)) -
      (∑ i ∈ Finset.Icc 1 (cyc₄₇ r).card, Q ((g₄₇ ^ i) • r))) =
      6 * if P r then ∑ r' ∈ cyc₄₇ r, χ r' * Q r' else 0 := fun r _ ↦ by
    by_cases hker : r ∈ LinearMap.ker π₄₇
    · dsimp only [χ]; rw [heckeCharKF_shintaniMulP_eq_zero_of_mem_ker _ _ _ _ _ _ _ (by norm_num)
        (by norm_num) legendreSym_seven_fortySeven _ _ hker, zero_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd hker h.1, mul_zero]
    · have hcard := card_cycle_F47_seven hker; split_ifs at hcard with h7
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hker, hcard⟩ h, sum_Icc14_of_len2 hcard Q,
          ← sub_one_mul (α := ℂ) 7 _, show (7 - 1 : ℂ) = 6 by norm_num,
          ← sum_shintaniCycleFinset_eq_sum_Icc _ _ _ _ _ 7 r Q, mul_left_comm (χ r) 6 _,
          Finset.mul_sum]
        exact congrArg (6 * ·) (Finset.sum_congr rfl fun r' hr' ↦ by rw [(horb_χP r r' hr').1])
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega, hcard, sub_self, mul_zero, mul_zero]
  have hdiff_filter : litRHS - (NumberField.classNumber K₄₇₇ : ℂ) =
      (3 / 2 : ℂ) * ∑ r ∈ Finset.univ.filter P, χ r * Q r := by
    have horb_sum : ∑ r ∈ L, (if P r then ∑ r' ∈ cyc₄₇ r, χ r' * Q r' else 0) =
        ∑ r ∈ Finset.univ.filter P, χ r * Q r := by
      rw [Finset.sum_filter, sum_shintaniSet_eq_sum_cycles _ _ _ _ _ 7 hL
        (fun r ↦ if P r then χ r * Q r else 0)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs with hPr
      · exact (Finset.sum_congr rfl fun r' hr' ↦
          ite_eq_left_iff.mpr fun h ↦ absurd ((horb_χP r r' hr').2.mpr hPr) h).symm
      · exact (Finset.sum_eq_zero fun r' hr' ↦
          ite_eq_right_iff.mpr fun h ↦ absurd ((horb_χP r r' hr').2.mp h) hPr).symm
    dsimp only [litRHS]; rw [invPBasePeriod_F47_seven, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]; rw [htrue, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun r hr ↦ (mul_sub (χ r) _ _).symm.trans (hterm_diff r hr),
      ← Finset.mul_sum, ← mul_assoc, show (1 / 4 : ℂ) * 6 = 3 / 2 by norm_num, horb_sum]
  have hmem_sb : ∀ {B}, B ∈ sb47 ↔ (1 ≤ B ∧ B ≤ 48) ∧ ¬ 7 ∣ B := fun {B} ↦ by
    simp [sb47, Finset.mem_Icc, Nat.dvd_iff_mod_eq_zero]
  have hsum_42 : ∑ r ∈ Finset.univ.filter P, χ r * Q r =
      ((∑ B ∈ sb47, (4 * (B : ℚ) ^ 2 / 49) : ℚ) : ℂ) := by
    rw [Rat.cast_sum]; symm
    refine Finset.sum_bij (fun B hB ↦ rB47 B (hmem_sb.mp hB).1.1 (hmem_sb.mp hB).1.2)
      (fun B hB ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_len2_iff_exists_rB47 _).mpr ⟨B, _, _, (hmem_sb.mp hB).2, rfl⟩⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj <| by
        simpa [e47_shintaniMulP_rB47] using
          congrArg (fun r ↦ (e₄₇ (shintaniMulP (by norm_num : 0 < 7) r)).im) h)
      (fun r hr ↦ by
        obtain ⟨B, h1, h2, hnd, rfl⟩ :=
          (mem_len2_iff_exists_rB47 r).mp (Finset.mem_filter.mp hr).2
        exact ⟨B, hmem_sb.mpr ⟨⟨h1, h2⟩, hnd⟩, rfl⟩)
      (fun B hB ↦ by
        obtain ⟨c1, c2⟩ := shintaniCoords_rB47 B _ _
        dsimp only [χ, Q]; rw [heckeCharKF_rB47 B _ _ (hmem_sb.mp hB).2, one_mul,
          quadFormShintani_def, quadFormF_def, fundPosUnit_coords_F47.2.2, c1, c2]
        push_cast; ring)
  have hdiff : litRHS - (NumberField.classNumber K₄₇₇ : ℂ) = 4110 := by
    have hq : (∑ B ∈ sb47, (4 * (B : ℚ) ^ 2 : ℚ)) = 2740 * 49 := by exact_mod_cast sum_sb47
    rw [hdiff_filter, hsum_42, ← Finset.sum_div, hq]; norm_num
  exact ⟨hdiff, fun heq ↦ by rw [heq, sub_self] at hdiff; norm_num at hdiff⟩

end Erratum3

end Papers.arxiv_2309_04066
