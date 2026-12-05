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

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Papers.arxiv_2309_04066.Discriminant
public import Papers.arxiv_2309_04066.ShintaniSet

import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.LSeries.Uncompleted
import PaperLib.NumberTheory.LSeries.DirichletZero
import PaperLib.NumberTheory.LSeries.ShintaniCone.Basic
import PaperLib.NumberTheory.LSeries.ShintaniCone.Continuation
import PaperLib.NumberTheory.LSeries.ShintaniCone.Evaluation
import PaperLib.NumberTheory.LSeries.ShintaniCone.Mellin
import PaperLib.NumberTheory.Multiquadratic.DedekindZeta.Factorization
import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.Basic
import PaperLib.NumberTheory.QuadraticOrder.PellUnits.NarrowPicard
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
import TauCeti.NumberTheory.LFunctions.GammaFactor.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.NarrowClassGroup
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# Simplified Shintani Class Number Formula (`shintani_simplified`)

Formalization of Proposition `shintani_simplified` in Section 2.2 of Elizabeth Athaide, Emma
Cardwell, and Christina Thompson, *Class Number Formulas for Certain Biquadratic Fields*
(arXiv:2309.04066v1, `ATHAIDE_CARDWELL_THOMPSON.tex` lines 283–352).

## Main declarations
- `shintaniMulP`, `coe_shintaniMulP`, `shintaniProj_eq_mk_shintaniMulP`,
  `shintaniMulP_sub_mem_span_p_of_shintaniProj_eq`, `isTotallyPositive_shintaniMulP`,
  `shintaniMulP_mem_span_p_iff_mem_ker`, `heckeCharKF_shintaniMulP_eq_zero_of_mem_ker`,
  `heckeCharKF_shintaniMulP_eq_of_shintaniProj_eq`: canonical integral multiple $p r \in
  \mathcal{O}_F$ for $r \in R_{F,p}$ and its positivity and character invariance.
- `bernoulliShintaniTerm` and expansion lemmas, `unitSignIndex_mul_classNumber_eq_shintaniSum`,
  `unitSignIndex_mul_classNumber_eq_shintaniSum_rat`, `classNumber_eq_shintaniSum`,
  `classNumber_eq_shintaniSum_rat`: degree-$2$ Bernoulli sum and Shintani class number formulas.

## Formalization Notes
- Line 321 uses $[\mathcal{O}_F^\times : \mathcal{O}_F^{\times,+}] = 2$, valid iff $F$ has no unit
  of norm $-1$; `classNumber_eq_shintaniSum` adds `¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ u = -1`.
- Line 286 writes $\mathrm{Tr}_{F/\mathbb{Q}}(\varepsilon_F)^{l_2 - 1}$ for
  $\mathrm{Tr}_{F/\mathbb{Q}}(\varepsilon_F^{l_2 - 1})$ (used in lines 316, 332, 346).
-/

public section

namespace Papers.arxiv_2309_04066

open IntermediateField NumberField Module Topology Filter
open scoped NumberField nonZeroDivisors

/-! ### 1. Integral multiple `p * r ∈ 𝓞 F` for `r ∈ R_{F,p}` -/

section ShintaniMulP
variable {F : Type*} [Field F] [NumberField F] {d : ℤ} {hd1 : 1 < d} {hdsf : Squarefree d}
  {θd : 𝓞 F} {hθd : (θd : F) ^ 2 = (d : F)} {hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤}
  {ι : F →+* ℝ}

private lemma exists_ringOfIntegers_mul_p {p : ℕ} (hp : 0 < p)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : ∃ z : 𝓞 F, (z : F) = (p : F) * (r : F) := by
  obtain ⟨z, hz⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp
    ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p (r : F)).mp r.2).1
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  refine ⟨z, ?_⟩; rw [Algebra.smul_def] at hz; rw [RingOfIntegers.coe_eq_algebraMap, ← hz]
  field_simp

/-- The canonical algebraic integer `p * r ∈ 𝓞 F` for `r ∈ R_{F,p}`. -/
noncomputable def shintaniMulP {p : ℕ} (hp : 0 < p)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) : 𝓞 F :=
  Classical.choose (exists_ringOfIntegers_mul_p hp r)

/-- Coercing `shintaniMulP hp r` to `F` gives `(p : F) * (r : F)`. -/
@[simp]
theorem coe_shintaniMulP {p : ℕ} (hp : 0 < p)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    (shintaniMulP hp r : F) = (p : F) * (r : F) :=
  Classical.choose_spec (exists_ringOfIntegers_mul_p hp r)

/-- `shintaniProj p r` is the residue class of `shintaniMulP hp r` modulo `p 𝓞 F`. -/
theorem shintaniProj_eq_mk_shintaniMulP {p : ℕ} [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    shintaniProj hd1 hdsf hθd hFgen ι p r =
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) (shintaniMulP (NeZero.pos p) r) :=
  shintaniProj_apply hd1 hdsf hθd hFgen ι r (coe_shintaniMulP (NeZero.pos p) r)

/-- Equal `shintaniProj` images imply congruent `shintaniMulP` modulo `p 𝓞 F`. -/
theorem shintaniMulP_sub_mem_span_p_of_shintaniProj_eq {p : ℕ} [NeZero p]
    {r r' : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (h : shintaniProj hd1 hdsf hθd hFgen ι p r = shintaniProj hd1 hdsf hθd hFgen ι p r') :
    shintaniMulP (NeZero.pos p) r - shintaniMulP (NeZero.pos p) r' ∈
      Ideal.span {(p : 𝓞 F)} := by
  rw [shintaniProj_eq_mk_shintaniMulP, shintaniProj_eq_mk_shintaniMulP] at h
  exact Ideal.Quotient.eq.mp h

/-- For `r ∈ R_{F,p}` and `0 < p`, `shintaniMulP hp r = p * r` is totally positive. -/
theorem isTotallyPositive_shintaniMulP {p : ℕ} (hp : 0 < p)
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    NumberField.IsTotallyPositive ((shintaniMulP hp r : 𝓞 F) : F) := by
  rw [isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι, coe_shintaniMulP, coe_eq_coords]
  have hε := (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mp
    (fundPosUnit_isTotallyPositive hd1 hdsf hθd hFgen ι)
  have hr1 : (0 : ℝ) < shintaniCoord₁ r := Rat.cast_pos.mpr (shintaniCoord₁_pos r)
  have hr2 : (0 : ℝ) ≤ shintaniCoord₂ r := Rat.cast_nonneg.mpr (shintaniCoord₂_nonneg r)
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  constructor <;> simp only [map_mul, map_add, map_natCast, eq_ratCast, map_ratCast]
  exacts [mul_pos hpR (add_pos_of_pos_of_nonneg hr1 (mul_nonneg hr2 hε.1.le)),
    mul_pos hpR (add_pos_of_pos_of_nonneg hr1 (mul_nonneg hr2 hε.2.le))]

/-- `shintaniMulP` lies in `p 𝓞 F` iff `r ∈ ker (shintaniProj p)`. -/
theorem shintaniMulP_mem_span_p_iff_mem_ker {p : ℕ} [NeZero p]
    (r : shintaniSet F hd1 hdsf hθd hFgen ι p) :
    shintaniMulP (NeZero.pos p) r ∈ Ideal.span {(p : 𝓞 F)} ↔
      r ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p) := by
  rw [LinearMap.mem_ker, shintaniProj_eq_mk_shintaniMulP, Ideal.Quotient.eq_zero_iff_mem]
end ShintaniMulP
private lemma heckeCharKF_apply_eq_zero_of_dvd_span_p (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {I : Ideal (𝓞 F)} (hdvd : Ideal.span {(p : 𝓞 F)} ∣ I) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK I = 0 := by
  obtain ⟨J, rfl⟩ := hdvd
  rw [map_mul, heckeCharKF_apply_span_p F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK, zero_mul]

/-- `heckeCharKF` vanishes on `(shintaniMulP hp r)` whenever `r ∈ ker (shintaniProj p)`. -/
theorem heckeCharKF_shintaniMulP_eq_zero_of_mem_ker (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    (ι : F →+* ℝ) {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {r : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (hr : r ∈ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
      (Ideal.span {shintaniMulP hp.out.pos r}) = 0 :=
  heckeCharKF_apply_eq_zero_of_dvd_span_p F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
    (Ideal.dvd_span_singleton.mpr ((shintaniMulP_mem_span_p_iff_mem_ker r).mpr hr))

/-- Equal `shintaniProj` images imply equal `heckeCharKF` values on `(shintaniMulP hp r)`. -/
theorem heckeCharKF_shintaniMulP_eq_of_shintaniProj_eq (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    (ι : F →+* ℝ) {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {r r' : shintaniSet F hd1 hdsf hθd hFgen ι p}
    (h : shintaniProj hd1 hdsf hθd hFgen ι p r = shintaniProj hd1 hdsf hθd hFgen ι p r') :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
        (Ideal.span {shintaniMulP hp.out.pos r}) =
      heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
        (Ideal.span {shintaniMulP hp.out.pos r'}) :=
  heckeCharKF_span_eq_of_sub_mem_of_isTotallyPositive F K hd1 hdsf hθd hFgen hp7 hp3 hpinert
    hyK hFK (isTotallyPositive_shintaniMulP hp.out.pos r)
    (isTotallyPositive_shintaniMulP hp.out.pos r')
    (shintaniMulP_sub_mem_span_p_of_shintaniProj_eq h)
/-! ### 2. Bernoulli polynomial sum `bernoulliShintaniTerm` -/
section BernoulliTerm
/-- The degree-`2` Bernoulli polynomial sum `(B₂(r₁)/2!)*Tr(ε_F⁻¹) + 2*B₁(r₁)*B₁(r₂) +
(B₂(r₂)/2!)*Tr(ε_F)` in Shintani's formula (with `Tr(ε_F⁻¹) = Tr(ε_F)` and `Tr(1) = 2`). -/
noncomputable def bernoulliShintaniTerm (F : Type*) [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (r₁ r₂ : ℚ) : ℚ :=
  let trE : ℚ := Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  (Polynomial.bernoulli 2).eval r₁ / 2 * trE +
    2 * (Polynomial.bernoulli 1).eval r₁ * (Polynomial.bernoulli 1).eval r₂ +
    (Polynomial.bernoulli 2).eval r₂ / 2 * trE

/-- Definitional unfolding of `bernoulliShintaniTerm`. -/
theorem bernoulliShintaniTerm_def (F : Type*) [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (r₁ r₂ : ℚ) :
    bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι r₁ r₂ =
      let trE : ℚ := Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
      (Polynomial.bernoulli 2).eval r₁ / 2 * trE +
        2 * (Polynomial.bernoulli 1).eval r₁ * (Polynomial.bernoulli 1).eval r₂ +
        (Polynomial.bernoulli 2).eval r₂ / 2 * trE := (rfl)

/-- Explicit 3-term sum form of `bernoulliShintaniTerm` with `Tr_{F/ℚ}(ε_F^{l₂ - 1})`. -/
theorem bernoulliShintaniTerm_eq_sum_fin (F : Type*) [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (r₁ r₂ : ℚ) :
    bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι r₁ r₂ =
      ∑ l : Fin 3,
        ((Polynomial.bernoulli (2 - l.1)).eval r₁ / ((2 - l.1).factorial : ℚ)) *
          ((Polynomial.bernoulli l.1).eval r₂ / (l.1.factorial : ℚ)) *
          Algebra.trace ℚ F
            (((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ^ ((l.1 : ℤ) - 1)) := by
  let εF : F := ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  have htr_inv : Algebra.trace ℚ F (εF ^ (-1 : ℤ)) = Algebra.trace ℚ F εF :=
    Rat.cast_injective (α := ℝ) <| by
      rw [trace_eq_add_conjRealEmb hd1 hdsf hθd hFgen ι,
        trace_eq_add_conjRealEmb hd1 hdsf hθd hFgen ι, zpow_neg_one, map_inv₀, map_inv₀,
        conjRealEmb_fundPosUnit hd1 hdsf hθd hFgen ι, inv_inv, add_comm]
  have htr_one : Algebra.trace ℚ F (1 : F) = 2 := by
    rw [show (1 : F) = algebraMap ℚ F 1 by simp, Algebra.trace_algebraMap,
      finrank_rat_F_eq_two hd1 hdsf hθd hFgen]; norm_num
  rw [bernoulliShintaniTerm_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.sub_self,
    show (2 : ℕ) - 1 = 1 by rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self,
    show (2 : ℤ) - 1 = 1 by rfl, Polynomial.bernoulli_zero, Polynomial.eval_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, div_one]
  change _ = _ * 1 * Algebra.trace ℚ F (εF ^ (-1 : ℤ)) +
    _ * _ * Algebra.trace ℚ F (εF ^ (0 : ℤ)) + 1 * _ * Algebra.trace ℚ F (εF ^ (1 : ℤ))
  rw [htr_inv, zpow_zero, htr_one, zpow_one]; ring

private lemma eval_bernoulli_two (r : ℚ) :
    (Polynomial.bernoulli 2).eval r = r ^ 2 - r + 1 / 6 := by
  rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Polynomial.eval_add, Polynomial.eval_monomial, Nat.sub_zero, Nat.sub_self,
    show (2 : ℕ) - 1 = 1 by rfl, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    bernoulli_zero, bernoulli_one, bernoulli_two]; ring

/-- Explicit polynomial expansion of `bernoulliShintaniTerm`. -/
theorem bernoulliShintaniTerm_eq (F : Type*) [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (r₁ r₂ : ℚ) :
    bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι r₁ r₂ =
      Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) / 2 *
          (r₁ ^ 2 + r₂ ^ 2 - (r₁ + r₂) + 1 / 3) +
        2 * r₁ * r₂ - (r₁ + r₂) + 1 / 2 := by
  rw [bernoulliShintaniTerm_def, eval_bernoulli_two, eval_bernoulli_two, Polynomial.bernoulli_one]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring

/-- Expression of `bernoulliShintaniTerm` in terms of `quadFormF(2r₁ - 1, 2r₂ - 1)`. -/
theorem bernoulliShintaniTerm_eq_quadForm (F : Type*) [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (r₁ r₂ : ℚ) :
    bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι r₁ r₂ =
      (1 / 8 : ℚ) * quadFormF F hd1 hdsf hθd hFgen ι (2 * r₁ - 1) (2 * r₂ - 1) -
        Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) / 12 := by
  rw [bernoulliShintaniTerm_eq, quadFormF_def]; ring

/-- Boundary shift identity `B(r₁, 1) = B(r₁, 0) + 2 * (r₁ - 1/2)` in `shintani_simplified`. -/
theorem bernoulliShintaniTerm_one_eq_add (F : Type*) [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (r₁ : ℚ) :
    bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι r₁ 1 =
      bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι r₁ 0 + 2 * (r₁ - 1 / 2) := by
  rw [bernoulliShintaniTerm_eq, bernoulliShintaniTerm_eq]; ring
end BernoulliTerm
/-! ### 3. Step A: Special value `L(0, χ_{K/F}) = 2 * h_K` -/
private lemma primArtinCharKF_character_ne_one {F K : Type} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) {p : ℕ}
    [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1)
    {yK : K} (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) :
    (primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).character ≠ 1 := fun h1 ↦ by
  have hfin := congrArg TauCeti.GlobalNumberFields.Modulus.finitePart
    (((primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK
        hFK).conductor_character.symm.trans (congrArg _ h1)).trans
      TauCeti.GlobalNumberFields.RayClassCharacter.conductor_one)
  rw [conductor_primArtinCharKF, abelianConductor_finitePart_eq F K hd1 hdsf hθd hFgen hp7 hp3
    hpinert hyK hFK, TauCeti.GlobalNumberFields.Modulus.one_finitePart] at hfin
  exact (isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert).ne_top hfin
section SpecialValueZero
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions TauCeti.Multiquadratic
open TauCeti.ClassFieldTheory
private lemma classNumber_eq_of_algEquiv {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] (e : F ≃ₐ[ℚ] E) : classNumber F = classNumber E := by
  let eO : 𝓞 F ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv e.toRingEquiv
  have hf : Function.Injective (eO : 𝓞 F →+* 𝓞 E) := eO.injective
  have hg : Function.Injective (eO.symm : 𝓞 E →+* 𝓞 F) := eO.symm.injective
  refine Fintype.card_congr
    { toFun := ClassGroup.map (eO : 𝓞 F →+* 𝓞 E) hf
      invFun := ClassGroup.map (eO.symm : 𝓞 E →+* 𝓞 F) hg
      left_inv := fun c ↦ by
        have hc : (eO.symm : 𝓞 E →+* 𝓞 F).comp (eO : 𝓞 F →+* 𝓞 E) = RingHom.id _ :=
          RingHom.ext eO.symm_apply_apply
        rw [ClassGroup.map_map]; simp only [hc, ClassGroup.map_id]
      right_inv := fun c ↦ by
        have hc : (eO : 𝓞 F →+* 𝓞 E).comp (eO.symm : 𝓞 E →+* 𝓞 F) = RingHom.id _ :=
          RingHom.ext eO.apply_symm_apply
        rw [ClassGroup.map_map]; simp only [hc, ClassGroup.map_id] }
private lemma discr_adjoin_sq_neg_lt_neg_four {K : Type*} [Field K] [NumberField K]
    {m : ℤ} (hm : m < -4) (hmsf : Squarefree m) {z : K} (hz : z ^ 2 = algebraMap ℚ K (m : ℚ)) :
    NumberField.discr ℚ⟮z⟯ < -4 := by
  have hzE : (AdjoinSimple.gen ℚ z : ℚ⟮z⟯) ^ 2 = algebraMap ℤ ℚ⟮z⟯ m :=
    Subtype.ext (by simpa [AdjoinSimple.coe_gen] using hz)
  let θE : 𝓞 ℚ⟮z⟯ := NumberField.integralSqrt hzE
  have hminE := NumberField.minpoly_integralSqrt hzE
    (not_isSquare_of_neg (by exact_mod_cast (by omega : m < 0)))
  have hgenE : Algebra.adjoin ℚ {(θE : ℚ⟮z⟯)} = ⊤ := by
    rw [RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]
    exact (adjoin.powerBasis (IsIntegral.of_pow two_pos
      (by rw [hz]; exact isIntegral_algebraMap))).adjoin_gen_eq_top
  by_cases hm4 : m % 4 = 1
  · rwa [NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hminE hgenE hmsf hm4]
  · rw [NumberField.discr_eq_four_mul_of_mod_four_ne_one hminE hgenE hmsf hm4]; omega
private lemma heckeLFunctionC_primArtinCharKF_zero (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    (hFclass : classNumber F = 1) {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    heckeLFunctionC (primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).character 0 =
      2 * (classNumber K : ℂ) := by
  classical
  let _ := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  let _ := isGalois_rat_K hθd hFgen hyK hFK; let _ := isTotallyComplex_K hp.out.pos hyK
  have hexp := aut_exponent_dvd_two_K hθd hFgen hyK hFK
  have hdegF := finrank_rat_F_eq_two hd1 hdsf hθd hFgen
  let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  let x : K := algebraMap F K (θd : F); let f : F →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ F K
  have hx : x ^ 2 = algebraMap ℚ K (d : ℚ) := by
    change (algebraMap F K (θd : F)) ^ 2 = algebraMap ℚ K (d : ℚ); rw [← map_pow, hθd]; simp
  have hy : yK ^ 2 = algebraMap ℚ K (-(p : ℚ)) := by rw [hyK, map_neg, map_natCast]
  have hxy : (x * yK) ^ 2 = algebraMap ℚ K ((d : ℚ) * -(p : ℚ)) := by
    rw [mul_pow, hx, hy, map_mul]
  have ha : ¬ IsSquare (d : ℚ) := not_isSquare_ratCast hd1 hdsf
  have hb : ¬ IsSquare (-(p : ℚ)) :=
    not_isSquare_of_neg (by exact_mod_cast (by omega : -(p : ℤ) < 0))
  have hab : ¬ IsSquare ((d : ℚ) * -(p : ℚ)) := not_isSquare_of_neg (mul_neg_of_pos_of_neg
    (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast (by omega : -(p : ℤ) < 0)))
  obtain ⟨-, -, hmem_iff, h12, h13, h23⟩ := mem_quadraticSubfields_iff_of_adjoin_pair_eq_top
    hx hy ha hb hab (adjoin_pair_eq_top hFgen hFK)
  have hdeg_x := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hx ha
  have hdeg_y := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hy hb
  have hdeg_xy := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hxy hab
  have hEx_eq : f.fieldRange = ℚ⟮x⟯ := by
    apply eq_of_le_of_finrank_eq
    · rintro _ ⟨a, rfl⟩
      have ha_adj : a ∈ Algebra.adjoin ℚ {(θd : F)} := hFgen ▸ Algebra.mem_top
      change f a ∈ ℚ⟮x⟯
      induction ha_adj using Algebra.adjoin_induction with
      | mem u hu => rw [Set.mem_singleton_iff.mp hu]; exact mem_adjoin_simple_self ℚ x
      | algebraMap r => rw [AlgHom.commutes]; exact ℚ⟮x⟯.algebraMap_mem r
      | add _ _ _ _ hu hv => rw [map_add]; exact ℚ⟮x⟯.add_mem hu hv
      | mul _ _ _ _ hu hv => rw [map_mul]; exact ℚ⟮x⟯.mul_mem hu hv
    · rw [← LinearEquiv.finrank_eq f.equivFieldRange.toLinearEquiv, hdegF, hdeg_x]
  let eF : F ≃ₐ[ℚ] ℚ⟮x⟯ := f.equivFieldRange.trans (equivOfEq hEx_eq)
  have hL_x_eq : ∀ s : ℂ, DirichletCharacter.LFunction (quadFieldChar hdeg_x) s =
      DirichletCharacter.LFunction (quadFieldChar hdegF) s := fun s ↦ by
    have hcongr : ∀ (d₁ d₂ : ℤ) (_ : d₁ = d₂) [NeZero d₁.natAbs] [NeZero d₂.natAbs]
        (h₁ : d₁.IsFundamentalDiscr) (h₂ : d₂.IsFundamentalDiscr),
        DirichletCharacter.LFunction (fundamentalDiscriminantCharCast ℂ d₁ h₁) s =
          DirichletCharacter.LFunction (fundamentalDiscriminantCharCast ℂ d₂ h₂) s := by
      rintro d₁ d₂ rfl _ _ _ _; congr
    rw [quadFieldChar_eq_fundamentalDiscriminantCharCast,
      quadFieldChar_eq_fundamentalDiscriminantCharCast]
    exact hcongr _ _ (NumberField.discr_eq_discr_of_algEquiv _ eF.symm) _ _
  have heq_gt : ∀ s : ℂ, 1 < s.re → heckeLFunctionC ψ.character s =
      DirichletCharacter.LFunction (quadFieldChar hdeg_y) s *
        DirichletCharacter.LFunction (quadFieldChar hdeg_xy) s := fun s hs ↦ by
    have hK_rel := dedekindZeta_eq_dedekindZeta_mul_prod_LSeries (K := F) (L := K) hs
    have herase : (Finset.univ : Finset ((K ≃ₐ[F] K) →* ℂˣ)).erase 1 =
        {galCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK} := by
      ext χ; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
      exact ⟨galCharKF_unique F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK,
        fun h ↦ h ▸ galCharKF_ne_one F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK⟩
    rw [herase, Finset.prod_singleton,
      ← primArtinCharKF_def F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK] at hK_rel
    change NumberField.dedekindZeta K s = NumberField.dedekindZeta F s *
      LSeries (normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s at hK_rel
    rw [← heckeLFunctionC_eq_LSeries ψ.character hs] at hK_rel
    have hK_abs := dedekindZeta_eq_riemannZeta_mul_prod_LFunction hexp hs
    let QSub := {E : IntermediateField ℚ K // finrank ℚ E = 2}
    let E₁ : QSub := ⟨_, hdeg_x⟩; let E₂ : QSub := ⟨_, hdeg_y⟩; let E₃ : QSub := ⟨_, hdeg_xy⟩
    have huniv : (Finset.univ : Finset QSub) = {E₁, E₂, E₃} := by
      ext E; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (hmem_iff E.1).mp ((mem_quadraticSubfields_iff E.1).mpr E.2) with h | h | h
      exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)),
        Or.inr (Or.inr (Subtype.ext h))]
    rw [huniv, Finset.prod_insert (by
        simp [show E₁ ≠ E₂ from fun h ↦ h12 (congrArg Subtype.val h),
          show E₁ ≠ E₃ from fun h ↦ h13 (congrArg Subtype.val h)]),
      Finset.prod_insert (by simp [show E₂ ≠ E₃ from fun h ↦ h23 (congrArg Subtype.val h)]),
      Finset.prod_singleton] at hK_abs
    have hF_zeta : NumberField.dedekindZeta F s =
        riemannZeta s * DirichletCharacter.LFunction (quadFieldChar hdeg_x) s := by
      rw [hL_x_eq s, ← dedekindZetaC_eq_dedekindZeta hs, quadFieldChar_def]
      exact dedekindZetaC_eq_riemannZeta_mul_LFunction hdegF
        (fun h ↦ by rw [h, Complex.one_re] at hs; linarith)
    exact mul_left_cancel₀ (dedekindZeta_ne_zero_of_one_lt_re hs)
      (by rw [← hK_rel, hK_abs, hF_zeta]; ring)
  have hf_an : AnalyticOnNhd ℂ (heckeLFunctionC ψ.character) Set.univ :=
    (differentiable_heckeLFunctionC (primArtinCharKF_character_ne_one hd1 hdsf hθd hFgen hp7 hp3
      hpinert hyK hFK)).differentiableOn.analyticOnNhd isOpen_univ
  have hg_an : AnalyticOnNhd ℂ (fun s ↦ DirichletCharacter.LFunction (quadFieldChar hdeg_y) s *
      DirichletCharacter.LFunction (quadFieldChar hdeg_xy) s) Set.univ :=
    ((DirichletCharacter.differentiable_LFunction (quadFieldChar_ne_one hdeg_y)).mul
      (DirichletCharacter.differentiable_LFunction
        (quadFieldChar_ne_one hdeg_xy))).differentiableOn.analyticOnNhd isOpen_univ
  have h0 := hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) (eventually_of_mem ((isOpen_lt continuous_const
      Complex.continuous_re).mem_nhds (by change (1 : ℝ) < (2 : ℂ).re; norm_num)) heq_gt)
    (Set.mem_univ (0 : ℂ))
  have hp_ndvd : ¬ (p : ℤ) ∣ d := fun hdvd ↦ by
    rw [(legendreSym.eq_zero_iff p d).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hdvd)]
      at hpinert; norm_num at hpinert
  have hp_sq : Squarefree (p : ℤ) := (Nat.prime_iff_prime_int.mp hp.out).squarefree
  have hsf_dp : Squarefree (d * -(p : ℤ)) := by
    have hc :=
      ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hp_ndvd).isRelPrime.symm
    simpa [mul_neg] using (squarefree_mul_iff.mpr ⟨hc, hdsf, hp_sq⟩).neg
  have _ : IsTotallyComplex ℚ⟮yK⟯ := isTotallyComplex_K hp.out.pos
    (yK := AdjoinSimple.gen ℚ yK) (Subtype.ext (by simpa using hyK))
  have _ : IsTotallyComplex ℚ⟮x * yK⟯ := isTotallyComplex_of_sq_ratCast_of_neg
    (x := AdjoinSimple.gen ℚ (x * yK)) (r := (d : ℚ) * -(p : ℚ))
    (Subtype.ext (by simpa using hxy)) (mul_neg_of_pos_of_neg
      (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast (by omega : -(p : ℤ) < 0)))
  have hdy := discr_adjoin_sq_neg_lt_neg_four (m := -(p : ℤ)) (by omega) hp_sq.neg
    (by simpa using hy)
  have hdxy := discr_adjoin_sq_neg_lt_neg_four (m := d * -(p : ℤ)) (by nlinarith) hsf_dp
    (z := x * yK) (by rw [hxy, Int.cast_mul, Int.cast_neg, Int.cast_natCast])
  have hLy : DirichletCharacter.LFunction (quadFieldChar hdeg_y) 0 = classNumber ℚ⟮yK⟯ := by
    rw [quadFieldChar_def]
    exact (classNumber_eq_LFunction_zero_of_isTotallyComplex_of_discr_ne hdeg_y
      (by omega) (by omega)).symm
  have hLxy : DirichletCharacter.LFunction (quadFieldChar hdeg_xy) 0 =
      classNumber ℚ⟮x * yK⟯ := by
    rw [quadFieldChar_def]
    exact (classNumber_eq_LFunction_zero_of_isTotallyComplex_of_discr_ne hdeg_xy
      (by omega) (by omega)).symm
  have hherg := herglotz_classNumber_of_isTotallyComplex_of_torsionOrder_eq_two hexp
    (finrank_rat_K_eq_four hd1 hdsf hθd hFgen hp.out.pos hyK hFK)
    (torsionOrder_K_eq_two hd1 hdsf hθd hFgen hp7 hpinert hyK hFK)
  have hset : quadraticSubfields ℚ K = {ℚ⟮x⟯, ℚ⟮yK⟯, ℚ⟮x * yK⟯} := by ext E; simp [hmem_iff]
  rw [unitIndex_K_eq_one hd1 hdsf hθd hFgen hp7 hpinert hyK hFK, one_mul, hset,
    Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
    Finset.prod_singleton, ← classNumber_eq_of_algEquiv eF, hFclass, one_mul] at hherg
  dsimp only at h0; rw [h0, hLy, hLxy]; exact_mod_cast hherg.symm
end SpecialValueZero
/-! ### 4. Proposition `shintani_simplified` -/
section ShintaniSimplified
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions TauCeti.Multiquadratic
/-- Local classical decidability on `Prop` within `ShintaniSimplified`. -/
noncomputable local instance instPropDecidable (P : Prop) : Decidable P :=
  Classical.propDecidable P
private lemma tendsto_finset_sum_nhds {ι α : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]; exact (h j (by simp)).add (ih fun i hi ↦ h i (by simp [hi]))
private lemma isOpen_rightHalfPlane_sdiff :
    IsOpen ({z : ℂ | 0 < z.re} \ ({1 / 2, 1} : Set ℂ)) :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff
    ((isClosed_singleton.union isClosed_singleton).preimage continuous_id)
private lemma isPreconnected_upperRightHalfPlane_sdiff :
    IsPreconnected ({z : ℂ | 0 < z.re ∧ 0 ≤ z.im} \ ({1 / 2, 1} : Set ℂ)) := by
  have hconv : Convex ℝ ({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)
  refine hconv.isPreconnected.subset_closure
    (fun z ⟨hz1, hz2⟩ ↦ ⟨⟨hz1, hz2.le⟩, fun hm ↦ by
      have him : 0 < z.im := hz2; rcases hm with rfl | rfl <;> norm_num at him⟩) fun z hz ↦ ?_
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n : ℕ ↦ z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I,
    fun n ↦ ⟨by simpa using hz.1.1, ?_⟩, ?_⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have him0 : 0 ≤ z.im := hz.1.2; change 0 < (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]; linarith
  · have ht : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I
    simpa using tendsto_const_nhds.add ht
section OrbitAndCone
variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
  (ι : F →+* ℝ)
private noncomputable def orbitIdeal :
    Quotient (Shintani.orbitSetoid F (fundPosUnit hd1 hdsf hθd hFgen ι)) → (Ideal (𝓞 F))⁰ :=
  Quotient.lift
    (fun α : {α : 𝓞 F // NumberField.IsTotallyPositive (α : F)} ↦
      ⟨Ideal.span {α.1}, mem_nonZeroDivisors_iff_ne_zero.mpr <| by
        rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; intro h0
        have hp := (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mp α.2
        simp [h0] at hp⟩)
    (fun _ _ ⟨k, hk⟩ ↦ Subtype.ext <| by
      dsimp only; rw [← hk, ← Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_eq_top.mpr ((fundPosUnit hd1 hdsf hθd hFgen ι ^ k).isUnit),
        Ideal.top_mul])
private lemma injective_orbitIdeal : Function.Injective (orbitIdeal hd1 hdsf hθd hFgen ι) := by
  intro q₁ q₂ hq; induction q₁ using Quotient.inductionOn with | h α =>
  induction q₂ using Quotient.inductionOn with | h β =>
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (congrArg Subtype.val hq)
  have hα0 : (α.1 : F) ≠ 0 := fun h0 ↦ by
    have hp := (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mp α.2; simp [h0] at hp
  have hu_eq : ((u : 𝓞 F) : F) = (β.1 : F) * (α.1 : F)⁻¹ := by
    have hm : (α.1 : F) * ((u : 𝓞 F) : F) = (β.1 : F) := by exact_mod_cast hu
    rw [← hm, mul_comm (α.1 : F), mul_assoc, mul_inv_cancel₀ hα0, mul_one]
  have hu_pos : u ∈ posUnitsSubgroup F := by
    rw [mem_posUnitsSubgroup, ← RingOfIntegers.coe_eq_algebraMap, hu_eq]; exact β.2.mul α.2.inv
  rw [← zpowers_fundPosUnit_eq hd1 hdsf hθd hFgen ι] at hu_pos
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu_pos
  exact Quotient.sound ⟨k, by rw [mul_comm]; exact hu⟩
private lemma mem_range_orbitIdeal_iff (I : (Ideal (𝓞 F))⁰) :
    I ∈ Set.range (orbitIdeal hd1 hdsf hθd hFgen ι) ↔
      ∃ α : 𝓞 F, NumberField.IsTotallyPositive (α : F) ∧ (I : Ideal (𝓞 F)) = Ideal.span {α} :=
  ⟨by rintro ⟨q, rfl⟩; induction q using Quotient.inductionOn with | h α => exact ⟨α.1, α.2, rfl⟩,
    fun ⟨α, hα, hI⟩ ↦ ⟨Quotient.mk _ ⟨α, hα⟩, Subtype.ext hI.symm⟩⟩
private noncomputable def coneShift₂EquivShintaniZero (p : ℕ) :
    Shintani.coneShift₂ F p ≃
      {r : shintaniSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r = 0} where
  toFun x :=
    let hr := (mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p _).mpr
      ⟨x.2, x.1.1, 0, x.1.2, ⟨le_rfl, zero_lt_one⟩, by simp⟩
    ⟨⟨algebraMap ℚ F x.1.1, hr⟩,
      ((shintaniCoords_unique ⟨_, hr⟩ (q₁ := x.1.1) (q₂ := 0) (by simp)).2).symm⟩
  invFun y := ⟨⟨shintaniCoord₁ y.1, shintaniCoord₁_mem_Ioc y.1⟩, by
    have hcoe := coe_eq_coords y.1; rw [y.2, map_zero, zero_mul, add_zero] at hcoe
    change algebraMap ℚ F (shintaniCoord₁ y.1) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹)
    rw [← hcoe]; exact ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p _).mp y.1.2).1⟩
  left_inv x := Subtype.ext <| Subtype.ext <|
    ((shintaniCoords_unique _ (q₁ := x.1.1) (q₂ := 0) (by simp)).1).symm
  right_inv y := Subtype.ext <| Subtype.ext <| by
    dsimp only; have hc := coe_eq_coords y.1; rw [y.2, map_zero, zero_mul, add_zero] at hc
    exact hc.symm
private noncomputable def coneShift₁EquivSum {p : ℕ} (hp : 0 < p) :
    Shintani.coneShift₁ F (fundPosUnit hd1 hdsf hθd hFgen ι) p ≃
      {r : shintaniSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r ≠ 0} ⊕
        {r : shintaniSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r = 0} where
  toFun x :=
    if hlt : x.1.2.1 < 1 then
      let val : F := algebraMap ℚ F x.1.1.1 +
        algebraMap ℚ F x.1.2.1 * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
      let hr := (mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p _).mpr
        ⟨x.2, x.1.1.1, x.1.2.1, x.1.1.2, ⟨x.1.2.2.1.le, hlt⟩, rfl⟩
      Sum.inl ⟨⟨val, hr⟩,
        (shintaniCoords_unique ⟨val, hr⟩ (q₁ := x.1.1.1) (q₂ := x.1.2.1) rfl).2 ▸ x.1.2.2.1.ne'⟩
    else
      have heq1 : x.1.2.1 = 1 := le_antisymm x.1.2.2.2 (not_lt.mp hlt)
      Sum.inr <| coneShift₂EquivShintaniZero hd1 hdsf hθd hFgen ι p ⟨x.1.1, by
        obtain ⟨β, hβ⟩ := (Shintani.mem_coneShift₁_iff hp x.1).mp x.2
        rw [Shintani.mem_coneShift₂_iff hp, heq1, map_one, one_mul] at *
        refine ⟨β - (p : 𝓞 F) * (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F), ?_⟩
        simp only [map_sub, map_mul, map_natCast, ← RingOfIntegers.coe_eq_algebraMap β, hβ]; ring⟩
  invFun s := match s with
    | Sum.inl y =>
      ⟨(⟨shintaniCoord₁ y.1, shintaniCoord₁_mem_Ioc y.1⟩,
        ⟨shintaniCoord₂ y.1, lt_of_le_of_ne (shintaniCoord₂_nonneg y.1) (Ne.symm y.2),
          (shintaniCoord₂_lt_one y.1).le⟩), by
        change algebraMap ℚ F (shintaniCoord₁ y.1) + algebraMap ℚ F (shintaniCoord₂ y.1) *
          ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) ∈
            FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹)
        rw [← coe_eq_coords y.1]
        exact ((mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p _).mp y.1.2).1⟩
    | Sum.inr y =>
      let x₂ := (coneShift₂EquivShintaniZero hd1 hdsf hθd hFgen ι p).symm y
      ⟨(x₂.1, ⟨1, zero_lt_one, le_rfl⟩), by
        obtain ⟨β, hβ⟩ := (Shintani.mem_coneShift₂_iff hp x₂.1).mp x₂.2
        rw [Shintani.mem_coneShift₁_iff hp]
        refine ⟨β + (p : 𝓞 F) * (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F), ?_⟩
        simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_natCast, map_one,
          one_mul, ← RingOfIntegers.coe_eq_algebraMap β, hβ]; ring⟩
  left_inv x := by
    by_cases hlt : x.1.2.1 < 1
    · simp only [hlt, dite_true]
      exact Subtype.ext (Prod.ext
        (Subtype.ext ((shintaniCoords_unique _ (q₁ := x.1.1.1) (q₂ := x.1.2.1) rfl).1).symm)
        (Subtype.ext ((shintaniCoords_unique _ (q₁ := x.1.1.1) (q₂ := x.1.2.1) rfl).2).symm))
    · simp only [hlt, dite_false, Equiv.symm_apply_apply]
      exact Subtype.ext (Prod.ext (Subtype.ext rfl)
        (Subtype.ext (le_antisymm x.1.2.2.2 (not_lt.mp hlt)).symm))
  right_inv s := by
    rcases s with y | y
    · simp only [shintaniCoord₂_lt_one y.1, dite_true]
      exact congrArg Sum.inl (Subtype.ext (Subtype.ext (coe_eq_coords y.1).symm))
    · simp only [lt_irrefl, dite_false]
      exact congrArg Sum.inr
        ((coneShift₂EquivShintaniZero hd1 hdsf hθd hFgen ι p).apply_symm_apply y)
private noncomputable def coneToOrbitEquiv :
    Shintani.posConeIntegers F ι (conjRealEmb hd1 hdsf hθd hFgen ι)
        (fundPosUnit hd1 hdsf hθd hFgen ι) ⊕
      Shintani.rayConeIntegers F ι (conjRealEmb hd1 hdsf hθd hFgen ι) ≃
      Quotient (Shintani.orbitSetoid F (fundPosUnit hd1 hdsf hθd hFgen ι)) := by
  let ε := fundPosUnit hd1 hdsf hθd hFgen ι; let σ₂ := conjRealEmb hd1 hdsf hθd hFgen ι
  have hε₁ := one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι
  have hshift : ∀ (k : ℤ) (α : 𝓞 F),
      (ι ((((ε ^ k : (𝓞 F)ˣ) : 𝓞 F) * α : 𝓞 F) : F),
       σ₂ ((((ε ^ k : (𝓞 F)ˣ) : 𝓞 F) * α : 𝓞 F) : F)) =
        (ι ((ε : 𝓞 F) : F) ^ k * ι (α : F), ι ((ε : 𝓞 F) : F) ^ (-k) * σ₂ (α : F)) := fun k α ↦ by
    have hcoe : ((((ε ^ k : (𝓞 F)ˣ) : 𝓞 F) : F)) = ((ε : 𝓞 F) : F) ^ k := by
      let g : (𝓞 F)ˣ →* Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom
      change ((g (ε ^ k) : Fˣ) : F) = ((ε : 𝓞 F) : F) ^ k
      rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl
    apply Prod.ext <;> dsimp only <;> rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul,
      ← RingOfIntegers.coe_eq_algebraMap (↑(ε ^ k) : 𝓞 F), hcoe, map_zpow₀]
    rw [conjRealEmb_fundPosUnit, inv_zpow', zpow_neg]
  have hpos_of_mem : ∀ {α : 𝓞 F},
      (ι (α : F), σ₂ (α : F)) ∈ Shintani.posCone (ι ((ε : 𝓞 F) : F)) ∪ Shintani.rayCone →
        NumberField.IsTotallyPositive (α : F) := fun hm ↦
    let h := (Shintani.mem_posCone_union_rayCone_iff hε₁ _).mp hm
    (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mpr ⟨h.1, h.2.1⟩
  refine Equiv.ofBijective (fun x ↦ match x with
    | Sum.inl α => Quotient.mk _ ⟨α.1, hpos_of_mem (Or.inl α.2)⟩
    | Sum.inr α => Quotient.mk _ ⟨α.1, hpos_of_mem (Or.inr α.2)⟩) ⟨fun x y hxy ↦ ?_, fun q ↦ ?_⟩
  · let val : Shintani.posConeIntegers F ι σ₂ ε ⊕ Shintani.rayConeIntegers F ι σ₂ → 𝓞 F :=
      fun z ↦ match z with | Sum.inl α => α.1 | Sum.inr α => α.1
    have hmem_val : ∀ z, (ι (val z : F), σ₂ (val z : F)) ∈
        Shintani.posCone (ι ((ε : 𝓞 F) : F)) ∪ Shintani.rayCone :=
      fun z ↦ match z with | Sum.inl α => Or.inl α.2 | Sum.inr α => Or.inr α.2
    obtain ⟨k, hk⟩ := Quotient.exact
      (show Quotient.mk (Shintani.orbitSetoid F ε) ⟨val x, hpos_of_mem (hmem_val x)⟩ =
          Quotient.mk (Shintani.orbitSetoid F ε) ⟨val y, hpos_of_mem (hmem_val y)⟩ by
        rcases x with _ | _ <;> rcases y with _ | _ <;> exact hxy)
    have hp := (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mp
      (hpos_of_mem (hmem_val x))
    have huniq := (Shintani.existsUnique_zpow_smul_mem_cone
      (p := (ι (val x : F), σ₂ (val x : F))) hε₁ hp.1 hp.2).unique (y₁ := k) (y₂ := 0)
      (by dsimp only; rw [← hshift k (val x), hk]; exact hmem_val y)
      (by dsimp only; simp only [zpow_zero, neg_zero, one_mul]; exact hmem_val x)
    subst huniq; have heq_val : val x = val y := by simpa using hk
    rcases x with α | α <;> rcases y with β | β <;> dsimp only [val] at heq_val
    exacts [congrArg Sum.inl (Subtype.ext heq_val),
      (Set.disjoint_left.mp (Shintani.disjoint_posCone_rayCone hε₁) (heq_val ▸ α.2) β.2).elim,
      (Set.disjoint_left.mp (Shintani.disjoint_posCone_rayCone hε₁) β.2 (heq_val ▸ α.2)).elim,
      congrArg Sum.inr (Subtype.ext heq_val)]
  · induction q using Quotient.inductionOn with | h α =>
    have hp := (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mp α.2
    obtain ⟨k, hk, _⟩ := Shintani.existsUnique_zpow_smul_mem_cone
      (p := (ι (α.1 : F), σ₂ (α.1 : F))) hε₁ hp.1 hp.2
    dsimp only at hk; rw [← hshift k α.1] at hk
    have hsound : ∀ hpos,
        Quotient.mk (Shintani.orbitSetoid F ε) ⟨((ε ^ k : (𝓞 F)ˣ) : 𝓞 F) * α.1, hpos⟩ =
          Quotient.mk (Shintani.orbitSetoid F ε) α := fun _ ↦ Quotient.sound
      ⟨-k, by rw [← mul_assoc, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one, one_mul]⟩
    rcases hk with hk1 | hk2; exacts [⟨Sum.inl ⟨_, hk1⟩, hsound _⟩, ⟨Sum.inr ⟨_, hk2⟩, hsound _⟩]
private lemma inv_absNorm_span_cpow_eq {α : 𝓞 F}
    (hα : NumberField.IsTotallyPositive (α : F)) (s : ℂ) :
    ((Ideal.absNorm (Ideal.span {α}) : ℂ) ^ s)⁻¹ =
      (ι (α : F) : ℂ) ^ (-s) * (conjRealEmb hd1 hdsf hθd hFgen ι (α : F) : ℂ) ^ (-s) := by
  have hp := (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mp hα
  have hnorm_real : ((Algebra.norm ℤ α : ℤ) : ℝ) =
      ι (α : F) * conjRealEmb hd1 hdsf hθd hFgen ι (α : F) := by
    exact_mod_cast (congrArg (fun q : ℚ ↦ (q : ℝ)) (Algebra.coe_norm_int α)).trans
      (norm_eq_mul_conjRealEmb hd1 hdsf hθd hFgen ι (α : F))
  have hnorm_pos : 0 < Algebra.norm ℤ α := by
    exact_mod_cast (hnorm_real.symm ▸ mul_pos hp.1 hp.2 : (0 : ℝ) < (Algebra.norm ℤ α : ℤ))
  have habs_C : (Ideal.absNorm (Ideal.span {α}) : ℂ) =
      ((ι (α : F) * conjRealEmb hd1 hdsf hθd hFgen ι (α : F) : ℝ) : ℂ) := by
    exact_mod_cast (by rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, abs_of_pos hnorm_pos,
      hnorm_real] : ((Ideal.absNorm (Ideal.span {α}) : ℕ) : ℝ) = _)
  rw [← Complex.cpow_neg, habs_C, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hp.1.le hp.2.le]
private lemma emb_mul_conjRealEmb_fundPosUnit :
    ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) *
      conjRealEmb hd1 hdsf hθd hFgen ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) = 1 := by
  rw [conjRealEmb_fundPosUnit]
  exact mul_inv_cancel₀ (zero_lt_one.trans (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι)).ne'
private noncomputable abbrev posConeEquiv {p : ℕ} (hp : 0 < p) :=
  Shintani.posConeIntegersEquiv (finrank_rat_F_eq_two hd1 hdsf hθd hFgen)
    (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι)
    (emb_mul_conjRealEmb_fundPosUnit hd1 hdsf hθd hFgen ι) hp
private noncomputable abbrev rayConeEquiv {p : ℕ} (hp : 0 < p) :=
  Shintani.rayConeIntegersEquiv (finrank_rat_F_eq_two hd1 hdsf hθd hFgen)
    (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι)
    (emb_mul_conjRealEmb_fundPosUnit hd1 hdsf hθd hFgen ι) hp
private def toNarrowIdeal (I : (Ideal (𝓞 F))⁰) : integralIdealsPrimeTo (narrowModulus F) :=
  ⟨I.1, Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr
    ⟨mem_nonZeroDivisors_iff_ne_zero.mp I.2, fun _ hv ↦ by simp [narrowModulus_support] at hv⟩)⟩
private lemma mem_range_orbitIdeal_iff_idealClass_eq_one
    (hFclass : NumberField.classNumber F = 1) (I : (Ideal (𝓞 F))⁰) :
    I ∈ Set.range (orbitIdeal hd1 hdsf hθd hFgen ι) ↔
      idealClass (narrowModulus F) (toNarrowIdeal I) = 1 := by
  have hpir : IsPrincipalIdealRing (𝓞 F) := isPrincipalIdealRing_iff_subsingleton_classGroup.mpr
    (Fintype.card_le_one_iff_subsingleton.mp hFclass.le)
  refine ⟨fun hmem ↦ ?_, fun hcls ↦ ?_⟩
  · obtain ⟨α, hα, hI⟩ := (mem_range_orbitIdeal_iff hd1 hdsf hθd hFgen ι I).mp hmem
    obtain ⟨x, hx_coe, hx_cls⟩ := exists_idealClass_eq_principalRayClass (J := toNarrowIdeal I) hI
    rw [hx_cls, principalRayClass_eq_one_iff]
    exact ⟨1, by rwa [map_one, one_mul, isCongrOne_narrowModulus_iff, hx_coe]⟩
  · let hpr : (I : Ideal (𝓞 F)).IsPrincipal := hpir.principal _
    let β : 𝓞 F := @Submodule.IsPrincipal.generator _ _ _ _ _ (I : Ideal (𝓞 F)) hpr
    have hI : (I : Ideal (𝓞 F)) = Ideal.span {β} :=
      (@Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ (I : Ideal (𝓞 F)) hpr).symm
    obtain ⟨x, hx_coe, hx_cls⟩ := exists_idealClass_eq_principalRayClass (J := toNarrowIdeal I) hI
    rw [hx_cls, principalRayClass_eq_one_iff] at hcls; obtain ⟨u, hu⟩ := hcls
    rw [isCongrOne_narrowModulus_iff] at hu
    refine (mem_range_orbitIdeal_iff hd1 hdsf hθd hFgen ι I).mpr ⟨(u : 𝓞 F) * β, ?_, ?_⟩
    · rwa [show (((u : 𝓞 F) * β : 𝓞 F) : F) =
        (((Units.map (algebraMap (𝓞 F) F).toMonoidHom u * x.1 : Fˣ) : F)) by
          rw [Units.val_mul, hx_coe]; simp [RingOfIntegers.coe_eq_algebraMap]]
    · rw [← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
        Ideal.top_mul, ← hI]
private lemma surjective_orbitIdeal_of_exists_norm_neg_one
    (hFclass : NumberField.classNumber F = 1)
    (hneg : ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1) :
    Function.Surjective (orbitIdeal hd1 hdsf hθd hFgen ι) := by
  obtain ⟨u, hu⟩ := hneg; let _ := Fintype.ofFinite (RayClassGroup (narrowModulus F))
  have hcard := (NumberField.NarrowClassGroup.card_eq_card_classGroup_iff_exists_norm_eq_neg_one
    (minpoly_gen_eq hd1 hdsf hθd) hFgen (by omega)).mpr
      ⟨u, by rw [← Algebra.coe_norm_int]; exact_mod_cast hu⟩
  rw [Nat.card_eq_fintype_card (α := ClassGroup (𝓞 F)), ← NumberField.classNumber, hFclass]
    at hcard
  have hcard_ray : Nat.card (RayClassGroup (narrowModulus F)) = 1 :=
    (Nat.card_congr narrowEquivNarrowClassGroup.toEquiv).trans hcard
  rw [Nat.card_eq_fintype_card] at hcard_ray
  have _ := Fintype.card_le_one_iff_subsingleton.mp hcard_ray.le
  exact fun I ↦ (mem_range_orbitIdeal_iff_idealClass_eq_one hd1 hdsf hθd hFgen ι hFclass I).mpr
    (Subsingleton.elim _ _)
end OrbitAndCone
private abbrev SSet (F : Type*) [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (p : ℕ) :=
  shintaniSet F hd1 hdsf hθd hFgen ι p
section MellinSeries
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {d : ℤ} {hd1 : 1 < d} {hdsf : Squarefree d} {θd : 𝓞 F} {hθd : (θd : F) ^ 2 = (d : F)}
  {hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤} {ι : F →+* ℝ}
private lemma shintaniCoord₁_cast_mem_Ioc {p : ℕ} (r : SSet F hd1 hdsf hθd hFgen ι p) :
    (shintaniCoord₁ r : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨by exact_mod_cast shintaniCoord₁_pos r, by exact_mod_cast shintaniCoord₁_le_one r⟩
private lemma shintaniCoord₂_cast_mem_Ioc {p : ℕ} {r : SSet F hd1 hdsf hθd hFgen ι p}
    (hr : shintaniCoord₂ r ≠ 0) : (shintaniCoord₂ r : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨by exact_mod_cast lt_of_le_of_ne (shintaniCoord₂_nonneg r) hr.symm,
    by exact_mod_cast (shintaniCoord₂_lt_one r).le⟩
private lemma posConeEquiv_coe {p : ℕ} (hp : 0 < p)
    (z : Shintani.coneShift₁ F (fundPosUnit hd1 hdsf hθd hFgen ι) p × (ℕ × ℕ)) :
    ((posConeEquiv hd1 hdsf hθd hFgen ι hp z).1 : F) = (p : F) *
      (algebraMap ℚ F ((z.2.1 : ℚ) + z.1.1.1.1) + algebraMap ℚ F ((z.2.2 : ℚ) + z.1.1.2.1) *
        ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) :=
  Shintani.posConeIntegersEquiv_apply_coe (finrank_rat_F_eq_two hd1 hdsf hθd hFgen)
    (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι)
    (emb_mul_conjRealEmb_fundPosUnit hd1 hdsf hθd hFgen ι) hp z
private lemma rayConeEquiv_coe {p : ℕ} (hp : 0 < p) (z : Shintani.coneShift₂ F p × ℕ) :
    ((rayConeEquiv hd1 hdsf hθd hFgen ι hp z).1 : F) =
      (p : F) * algebraMap ℚ F ((z.2 : ℚ) + z.1.1.1) :=
  Shintani.rayConeIntegersEquiv_apply_coe (finrank_rat_F_eq_two hd1 hdsf hθd hFgen)
    (one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι)
    (emb_mul_conjRealEmb_fundPosUnit hd1 hdsf hθd hFgen ι) hp z
private noncomputable def shintaniWeight {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (r : SSet F hd1 hdsf hθd hFgen ι p) : ℂ :=
  heckeCharKF F K hd1 hdsf hθd hFgen hp hyK hFK (Ideal.span {shintaniMulP hp r})
private noncomputable def posOrbitSeries {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (s : ℂ) : ℂ :=
  ∑' q : Quotient (Shintani.orbitSetoid F (fundPosUnit hd1 hdsf hθd hFgen ι)),
    idealTerm F (primArtinCharKF F K hd1 hdsf hθd hFgen hp hyK
      hFK).character.toUnitaryIdealWeight.toIdealArithmeticFunction s
      (orbitIdeal hd1 hdsf hθd hFgen ι q)
private noncomputable def shintaniMellinSum {p : ℕ} (hp : 0 < p) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) (s : ℂ) : ℂ :=
  let εR := ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  ((p : ℂ) ^ (-2 * s)) *
    ((∑ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r ≠ 0}, shintaniWeight hp hyK hFK
        y.1 * Shintani.coneMellin (shintaniCoord₁ y.1 : ℝ) (shintaniCoord₂ y.1 : ℝ) εR s) +
     (∑ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r = 0}, shintaniWeight hp hyK hFK
        y.1 * (Shintani.coneMellin (shintaniCoord₁ y.1 : ℝ) 1 εR s +
          Shintani.rayMellin (shintaniCoord₁ y.1 : ℝ) s)))
private lemma cone_tsum_eq_coneMellin {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {s : ℂ} (hs : 1 < s.re)
    (x : Shintani.coneShift₁ F (fundPosUnit hd1 hdsf hθd hFgen ι) p)
    (r : SSet F hd1 hdsf hθd hFgen ι p)
    (hsub : ∀ nn : ℕ × ℕ, (posConeEquiv hd1 hdsf hθd hFgen ι hp.out.pos (x, nn)).1 -
      shintaniMulP hp.out.pos r ∈ Ideal.span {(p : 𝓞 F)}) :
    let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
    (∑' nn : ℕ × ℕ, idealTerm F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s
      (orbitIdeal hd1 hdsf hθd hFgen ι (coneToOrbitEquiv hd1 hdsf hθd hFgen ι
        (Sum.inl (posConeEquiv hd1 hdsf hθd hFgen ι hp.out.pos (x, nn)))))) =
      (p : ℂ) ^ (-2 * s) * (shintaniWeight hp.out.pos hyK hFK r * Shintani.coneMellin
        (x.1.1.1 : ℝ) (x.1.2.1 : ℝ) (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) s) := by
  intro ψ; let ε := fundPosUnit hd1 hdsf hθd hFgen ι
  have hε₁ := one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι
  have hε0 : 0 < ι ((ε : 𝓞 F) : F) := zero_lt_one.trans hε₁
  have hp_cpow : (p : ℂ) ^ (-s) * (p : ℂ) ^ (-s) = (p : ℂ) ^ (-2 * s) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]; congr 1; ring
  have hr1_mem : (x.1.1.1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast x.1.1.2.1, by exact_mod_cast x.1.1.2.2⟩
  have hr2_mem : (x.1.2.1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast x.1.2.2.1, by exact_mod_cast x.1.2.2.2⟩
  have hterm : ∀ nn : ℕ × ℕ,
      idealTerm F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s
        (orbitIdeal hd1 hdsf hθd hFgen ι (coneToOrbitEquiv hd1 hdsf hθd hFgen ι
          (Sum.inl (posConeEquiv hd1 hdsf hθd hFgen ι hp.out.pos (x, nn))))) =
      ((p : ℂ) ^ (-2 * s) * shintaniWeight hp.out.pos hyK hFK r) *
        ((((nn.1 : ℝ) + (x.1.1.1 : ℝ) +
            ι ((ε : 𝓞 F) : F) * ((nn.2 : ℝ) + (x.1.2.1 : ℝ)) : ℝ) : ℂ) ^ (-s) *
          (((nn.1 : ℝ) + (x.1.1.1 : ℝ) +
            (ι ((ε : 𝓞 F) : F))⁻¹ * ((nn.2 : ℝ) + (x.1.2.1 : ℝ)) : ℝ) : ℂ) ^ (-s)) := fun nn ↦ by
    let α := posConeEquiv hd1 hdsf hθd hFgen ι hp.out.pos (x, nn)
    have hm := (Shintani.mem_posCone_iff hε₁ _).mp α.2
    have hα_pos := (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mpr ⟨hm.1, hm.2.1⟩
    have hchar : ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
        (orbitIdeal hd1 hdsf hθd hFgen ι (coneToOrbitEquiv hd1 hdsf hθd hFgen ι (Sum.inl α))) =
        shintaniWeight hp.out.pos hyK hFK r := by
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply,
        RayClassCharacter.val_toUnitaryIdealWeight, ← heckeCharKF_def]
      exact heckeCharKF_span_eq_of_sub_mem_of_isTotallyPositive F K hd1 hdsf hθd hFgen hp7 hp3
        hpinert hyK hFK hα_pos (isTotallyPositive_shintaniMulP hp.out.pos r) (hsub nn)
    have hcoe := posConeEquiv_coe (hd1 := hd1) (hdsf := hdsf) (hθd := hθd) (hFgen := hFgen)
      (ι := ι) hp.out.pos (x, nn)
    let u₁ : ℝ := (nn.1 : ℝ) + (x.1.1.1 : ℝ) + ι ((ε : 𝓞 F) : F) * ((nn.2 : ℝ) + (x.1.2.1 : ℝ))
    let u₂ : ℝ :=
      (nn.1 : ℝ) + (x.1.1.1 : ℝ) + (ι ((ε : 𝓞 F) : F))⁻¹ * ((nn.2 : ℝ) + (x.1.2.1 : ℝ))
    have hu₁_pos : 0 < u₁ := by have := hr1_mem.1; have := hr2_mem.1; positivity
    have hu₂_pos : 0 < u₂ := by have := hr1_mem.1; have := hr2_mem.1; positivity
    have hι1 : ι (α.1 : F) = (p : ℝ) * u₁ := by
      have h1 := congrArg ι hcoe; simp only [map_mul, map_add, map_natCast, eq_ratCast,
        map_ratCast] at h1; dsimp only [u₁, ε]; linear_combination h1
    have hι2 : conjRealEmb hd1 hdsf hθd hFgen ι (α.1 : F) = (p : ℝ) * u₂ := by
      have h2 := congrArg (conjRealEmb hd1 hdsf hθd hFgen ι) hcoe
      simp only [map_mul, map_add, map_natCast, eq_ratCast, map_ratCast, conjRealEmb_fundPosUnit]
        at h2; dsimp only [u₂, ε]; linear_combination h2
    rw [idealTerm_def, hchar, div_eq_mul_inv]
    change _ * ((Ideal.absNorm (Ideal.span {α.1}) : ℂ) ^ s)⁻¹ = _
    rw [inv_absNorm_span_cpow_eq hd1 hdsf hθd hFgen ι hα_pos s, hι1, hι2, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) hu₁_pos.le,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) hu₂_pos.le]
    simp only [Complex.ofReal_natCast, ← hp_cpow]; ring
  simp_rw [hterm, tsum_mul_left]
  rw [show (∑' nn : ℕ × ℕ,
      (((nn.1 : ℝ) + (x.1.1.1 : ℝ) +
          ι ((ε : 𝓞 F) : F) * ((nn.2 : ℝ) + (x.1.2.1 : ℝ)) : ℝ) : ℂ) ^ (-s) *
        (((nn.1 : ℝ) + (x.1.1.1 : ℝ) +
          (ι ((ε : 𝓞 F) : F))⁻¹ * ((nn.2 : ℝ) + (x.1.2.1 : ℝ)) : ℝ) : ℂ) ^ (-s)) =
      Shintani.coneMellin (x.1.1.1 : ℝ) (x.1.2.1 : ℝ) (ι ((ε : 𝓞 F) : F)) s by
    rw [← Shintani.coneZeta_eq_coneMellin hr1_mem hr2_mem hε₁ hs, Shintani.coneZeta_def]
    exact tsum_congr fun _ ↦ by push_cast; rfl, mul_assoc]
private lemma ray_tsum_eq_rayMellin {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {s : ℂ} (hs : 1 < s.re)
    (y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r = 0}) :
    let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
    let x₂ := (coneShift₂EquivShintaniZero hd1 hdsf hθd hFgen ι p).symm y
    (∑' n : ℕ, idealTerm F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s
      (orbitIdeal hd1 hdsf hθd hFgen ι (coneToOrbitEquiv hd1 hdsf hθd hFgen ι
        (Sum.inr (rayConeEquiv hd1 hdsf hθd hFgen ι hp.out.pos (x₂, n)))))) = (p : ℂ) ^ (-2 * s) *
      (shintaniWeight hp.out.pos hyK hFK y.1 *
        Shintani.rayMellin (shintaniCoord₁ y.1 : ℝ) s) := by
  intro ψ x₂; have hx1 : x₂.1.1 = shintaniCoord₁ y.1 := rfl
  have hp_cpow : (p : ℂ) ^ (-s) * (p : ℂ) ^ (-s) = (p : ℂ) ^ (-2 * s) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]; congr 1; ring
  have hr1_mem := shintaniCoord₁_cast_mem_Ioc y.1
  have hterm : ∀ n : ℕ,
      idealTerm F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s
        (orbitIdeal hd1 hdsf hθd hFgen ι (coneToOrbitEquiv hd1 hdsf hθd hFgen ι
          (Sum.inr (rayConeEquiv hd1 hdsf hθd hFgen ι hp.out.pos (x₂, n))))) =
      ((p : ℂ) ^ (-2 * s) * shintaniWeight hp.out.pos hyK hFK y.1) *
        (((n : ℝ) + (shintaniCoord₁ y.1 : ℝ) : ℝ) : ℂ) ^ (-2 * s) := fun n ↦ by
    let α := rayConeEquiv hd1 hdsf hθd hFgen ι hp.out.pos (x₂, n)
    have hm1 : 0 < ι (α.1 : F) := α.2.1
    have hm2 : ι (α.1 : F) = conjRealEmb hd1 hdsf hθd hFgen ι (α.1 : F) := α.2.2
    have hα_pos := (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mpr ⟨hm1, hm2 ▸ hm1⟩
    have hcoe : (α.1 : F) = (p : F) * ((n : F) + algebraMap ℚ F (shintaniCoord₁ y.1)) := by
      have hc := rayConeEquiv_coe (hd1 := hd1) (hdsf := hdsf) (hθd := hθd) (hFgen := hFgen)
        (ι := ι) hp.out.pos (x₂, n); rwa [hx1, map_add, map_natCast] at hc
    have hsub : α.1 - shintaniMulP hp.out.pos y.1 ∈ Ideal.span {(p : 𝓞 F)} := by
      rw [Ideal.mem_span_singleton]; refine ⟨(n : 𝓞 F), RingOfIntegers.coe_injective ?_⟩
      have hcy := coe_eq_coords y.1; rw [y.2, map_zero, zero_mul, add_zero] at hcy
      simp only [map_sub, map_mul, map_natCast, ← RingOfIntegers.coe_eq_algebraMap]
      rw [hcoe, coe_shintaniMulP hp.out.pos y.1, hcy]; ring
    have hchar : ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
        (orbitIdeal hd1 hdsf hθd hFgen ι (coneToOrbitEquiv hd1 hdsf hθd hFgen ι (Sum.inr α))) =
        shintaniWeight hp.out.pos hyK hFK y.1 := by
      rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply,
        RayClassCharacter.val_toUnitaryIdealWeight, ← heckeCharKF_def]
      exact heckeCharKF_span_eq_of_sub_mem_of_isTotallyPositive F K hd1 hdsf hθd hFgen hp7 hp3
        hpinert hyK hFK hα_pos (isTotallyPositive_shintaniMulP hp.out.pos y.1) hsub
    let u : ℝ := (n : ℝ) + (shintaniCoord₁ y.1 : ℝ)
    have hu_pos : 0 < u := by have := hr1_mem.1; positivity
    have hu_cpow : (u : ℂ) ^ (-s) * (u : ℂ) ^ (-s) = (u : ℂ) ^ (-2 * s) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu_pos.ne')]; congr 1; ring
    have hι1 : ι (α.1 : F) = (p : ℝ) * u := by
      simpa only [map_mul, map_add, map_natCast, eq_ratCast, map_ratCast] using congrArg ι hcoe
    rw [idealTerm_def, hchar, div_eq_mul_inv]
    change _ * ((Ideal.absNorm (Ideal.span {α.1}) : ℂ) ^ s)⁻¹ = _
    rw [inv_absNorm_span_cpow_eq hd1 hdsf hθd hFgen ι hα_pos s, hι1, hm2.symm.trans hι1,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) hu_pos.le]
    dsimp only [u] at hu_cpow; simp only [Complex.ofReal_natCast, ← hp_cpow, ← hu_cpow]; ring
  simp_rw [hterm, tsum_mul_left]
  rw [show (∑' n : ℕ, (((n : ℝ) + (shintaniCoord₁ y.1 : ℝ) : ℝ) : ℂ) ^ (-2 * s)) =
      Shintani.rayMellin (shintaniCoord₁ y.1 : ℝ) s by
    rw [← Shintani.rayZeta_eq_rayMellin hr1_mem (by linarith : 1 / 2 < s.re),
      Shintani.rayZeta_def]
    exact tsum_congr fun _ ↦ by push_cast; rfl, mul_assoc]
private lemma posOrbitSeries_eq_shintaniMellinSum {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {s : ℂ} (hs : 1 < s.re) :
    posOrbitSeries (hd1 := hd1) (hdsf := hdsf) (hθd := hθd) (hFgen := hFgen) (ι := ι)
      hp.out.pos hyK hFK s = shintaniMellinSum (hd1 := hd1) (hdsf := hdsf) (hθd := hθd)
        (hFgen := hFgen) (ι := ι) hp.out.pos hyK hFK s := by
  let ε := fundPosUnit hd1 hdsf hθd hFgen ι
  let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  let term := idealTerm F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s
  let eSplit : (Shintani.coneShift₁ F ε p × (ℕ × ℕ)) ⊕ (Shintani.coneShift₂ F p × ℕ) ≃
      Quotient (Shintani.orbitSetoid F ε) :=
    (Equiv.sumCongr (posConeEquiv hd1 hdsf hθd hFgen ι hp.out.pos)
      (rayConeEquiv hd1 hdsf hθd hFgen ι hp.out.pos)).trans
      (coneToOrbitEquiv hd1 hdsf hθd hFgen ι)
  let fSplit := fun z ↦ term (orbitIdeal hd1 hdsf hθd hFgen ι (eSplit z))
  have hsum_split : Summable fSplit :=
    ((summable_idealTerm_of_unitary_of_one_lt_re _ hs).comp_injective
      (injective_orbitIdeal hd1 hdsf hθd hFgen ι)).comp_injective eSplit.injective
  have hpos_eq : posOrbitSeries (hd1 := hd1) (hdsf := hdsf) (hθd := hθd) (hFgen := hFgen)
        (ι := ι) hp.out.pos hyK hFK s =
      (∑' z : Shintani.coneShift₁ F ε p × (ℕ × ℕ), fSplit (Sum.inl z)) +
        (∑' z : Shintani.coneShift₂ F p × ℕ, fSplit (Sum.inr z)) := by
    rw [posOrbitSeries, ← eSplit.tsum_eq]
    exact Summable.tsum_sum (hsum_split.comp_injective Sum.inl_injective)
      (hsum_split.comp_injective Sum.inr_injective)
  let e₁ := (Equiv.sumProdDistrib _ _ (ℕ × ℕ)).symm.trans
    ((coneShift₁EquivSum hd1 hdsf hθd hFgen ι hp.out.pos).symm.prodCongr (Equiv.refl (ℕ × ℕ)))
  let e₂ := (coneShift₂EquivShintaniZero hd1 hdsf hθd hFgen ι p).symm.prodCongr (Equiv.refl ℕ)
  have hsum_inl : Summable (fun w ↦ fSplit (Sum.inl (e₁ w))) :=
    (hsum_split.comp_injective Sum.inl_injective).comp_injective e₁.injective
  have hsum_1a : Summable (fun q : _ × (ℕ × ℕ) ↦ fSplit (Sum.inl (e₁ (Sum.inl q)))) :=
    hsum_inl.comp_injective Sum.inl_injective
  have hsum_1b : Summable (fun q : _ × (ℕ × ℕ) ↦ fSplit (Sum.inl (e₁ (Sum.inr q)))) :=
    hsum_inl.comp_injective Sum.inr_injective
  have hsum_inr : Summable (fun w ↦ fSplit (Sum.inr (e₂ w))) :=
    (hsum_split.comp_injective Sum.inr_injective).comp_injective e₂.injective
  have htsum_1 : (∑' z : Shintani.coneShift₁ F ε p × (ℕ × ℕ), fSplit (Sum.inl z)) =
      (∑ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r ≠ 0},
        ∑' nn : ℕ × ℕ, fSplit (Sum.inl (e₁ (Sum.inl (y, nn))))) +
      (∑ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r = 0},
        ∑' nn : ℕ × ℕ, fSplit (Sum.inl (e₁ (Sum.inr (y, nn))))) := by
    rw [← e₁.tsum_eq, Summable.tsum_sum (hsum_inl.comp_injective Sum.inl_injective)
      (hsum_inl.comp_injective Sum.inr_injective)]
    exact congrArg₂ (· + ·) (hsum_1a.tsum_prod.trans (tsum_fintype _))
      (hsum_1b.tsum_prod.trans (tsum_fintype _))
  have htsum_2 : (∑' z : Shintani.coneShift₂ F p × ℕ, fSplit (Sum.inr z)) =
      ∑ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r = 0},
        ∑' n : ℕ, fSplit (Sum.inr (e₂ (y, n))) := by
    rw [← e₂.tsum_eq, hsum_inr.tsum_prod, tsum_fintype]
  have h1_left : ∀ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r ≠ 0},
      (∑' nn : ℕ × ℕ, fSplit (Sum.inl (e₁ (Sum.inl (y, nn))))) = (p : ℂ) ^ (-2 * s) *
        (shintaniWeight hp.out.pos hyK hFK y.1 * Shintani.coneMellin (shintaniCoord₁ y.1 : ℝ)
          (shintaniCoord₂ y.1 : ℝ) (ι ((ε : 𝓞 F) : F)) s) := fun y ↦ by
    let x := (coneShift₁EquivSum hd1 hdsf hθd hFgen ι hp.out.pos).symm (Sum.inl y)
    have hx1 : x.1.1.1 = shintaniCoord₁ y.1 := rfl; have hx2 : x.1.2.1 = shintaniCoord₂ y.1 := rfl
    exact cone_tsum_eq_coneMellin hp7 hp3 hpinert hyK hFK hs x y.1 fun nn ↦ by
      rw [Ideal.mem_span_singleton]
      refine ⟨(nn.1 : 𝓞 F) + (nn.2 : 𝓞 F) * (ε : 𝓞 F), RingOfIntegers.coe_injective ?_⟩
      have hcoe := posConeEquiv_coe (hd1 := hd1) (hdsf := hdsf) (hθd := hθd) (hFgen := hFgen)
        (ι := ι) hp.out.pos (x, nn)
      rw [hx1, hx2, map_add, map_natCast, map_add, map_natCast] at hcoe
      simp only [map_sub, map_mul, map_add, map_natCast, ← RingOfIntegers.coe_eq_algebraMap]
      rw [hcoe, coe_shintaniMulP hp.out.pos y.1, coe_eq_coords y.1]; ring
  have h1_right : ∀ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r = 0},
      (∑' nn : ℕ × ℕ, fSplit (Sum.inl (e₁ (Sum.inr (y, nn))))) = (p : ℂ) ^ (-2 * s) *
        (shintaniWeight hp.out.pos hyK hFK y.1 * Shintani.coneMellin (shintaniCoord₁ y.1 : ℝ) 1
          (ι ((ε : 𝓞 F) : F)) s) := fun y ↦ by
    let x := (coneShift₁EquivSum hd1 hdsf hθd hFgen ι hp.out.pos).symm (Sum.inr y)
    have hx1 : x.1.1.1 = shintaniCoord₁ y.1 := rfl; have hx2 : x.1.2.1 = 1 := rfl
    have hc := cone_tsum_eq_coneMellin (hd1 := hd1) (hdsf := hdsf) (hθd := hθd) (hFgen := hFgen)
      (ι := ι) hp7 hp3 hpinert hyK hFK hs x y.1 fun nn ↦ by
      rw [Ideal.mem_span_singleton]
      refine ⟨(nn.1 : 𝓞 F) + ((nn.2 : 𝓞 F) + 1) * (ε : 𝓞 F), RingOfIntegers.coe_injective ?_⟩
      have hcoe := posConeEquiv_coe (hd1 := hd1) (hdsf := hdsf) (hθd := hθd) (hFgen := hFgen)
        (ι := ι) hp.out.pos (x, nn)
      rw [hx1, hx2, map_add, map_natCast, map_add, map_natCast, map_one] at hcoe
      have hcy := coe_eq_coords y.1; rw [y.2, map_zero, zero_mul, add_zero] at hcy
      simp only [map_sub, map_mul, map_add, map_natCast, map_one,
        ← RingOfIntegers.coe_eq_algebraMap]
      rw [hcoe, coe_shintaniMulP hp.out.pos y.1, hcy]; ring
    dsimp only at hc; rwa [hx1, hx2, Rat.cast_one] at hc
  have h2_eval : ∀ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r = 0},
      (∑' n : ℕ, fSplit (Sum.inr (e₂ (y, n)))) = (p : ℂ) ^ (-2 * s) *
        (shintaniWeight hp.out.pos hyK hFK y.1 * Shintani.rayMellin (shintaniCoord₁ y.1 : ℝ) s) :=
    fun y ↦ ray_tsum_eq_rayMellin (hd1 := hd1) (hdsf := hdsf) (hθd := hθd) (hFgen := hFgen)
      (ι := ι) hp7 hp3 hpinert hyK hFK hs y
  rw [hpos_eq, htsum_1, htsum_2, shintaniMellinSum]
  simp_rw [h1_left, h1_right, h2_eval, ← Finset.mul_sum]
  rw [← mul_add, ← mul_add, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring))
private lemma analyticOnNhd_shintaniMellinSum {p : ℕ} (hp : 0 < p) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) :
    AnalyticOnNhd ℂ (shintaniMellinSum (hd1 := hd1) (hdsf := hdsf) (hθd := hθd) (hFgen := hFgen)
      (ι := ι) hp hyK hFK) ({z : ℂ | 0 < z.re} \ ({1 / 2, 1} : Set ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ ({1 / 2, 1} : Set ℂ)
  have hε₁ := one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι
  have hp_diff : DifferentiableOn ℂ (fun s : ℂ ↦ (p : ℂ) ^ (-2 * s)) U := fun _ _ ↦
    ((differentiableAt_id.const_mul (-2 : ℂ)).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hp.ne'))).differentiableWithinAt
  have hsum1 : DifferentiableOn ℂ
      (fun s : ℂ ↦ ∑ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r ≠ 0},
        shintaniWeight hp hyK hFK y.1 * Shintani.coneMellin (shintaniCoord₁ y.1 : ℝ)
          (shintaniCoord₂ y.1 : ℝ) (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) s) U :=
    DifferentiableOn.fun_sum fun y _ ↦ (Shintani.differentiableOn_coneMellin
      (shintaniCoord₁_cast_mem_Ioc y.1) (shintaniCoord₂_cast_mem_Ioc y.2) hε₁).const_mul _
  have hsum2 : DifferentiableOn ℂ
      (fun s : ℂ ↦ ∑ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r = 0},
        shintaniWeight hp hyK hFK y.1 * (Shintani.coneMellin (shintaniCoord₁ y.1 : ℝ) 1
          (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) s +
            Shintani.rayMellin (shintaniCoord₁ y.1 : ℝ) s)) U :=
    DifferentiableOn.fun_sum fun y _ ↦ ((Shintani.differentiableOn_coneMellin
      (shintaniCoord₁_cast_mem_Ioc y.1) ⟨zero_lt_one, le_rfl⟩ hε₁).add
        (Shintani.differentiableOn_rayMellin (shintaniCoord₁_cast_mem_Ioc y.1))).const_mul _
  exact (hp_diff.mul (hsum1.add hsum2)).analyticOnNhd isOpen_rightHalfPlane_sdiff
private lemma tendsto_shintaniMellinSum_zero {p : ℕ} (hp : 0 < p) {yK : K}
    (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) :
    Tendsto (fun t : ℝ ↦ shintaniMellinSum (hd1 := hd1) (hdsf := hdsf) (hθd := hθd)
      (hFgen := hFgen) (ι := ι) hp hyK hFK (t : ℂ)) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℂ) * ∑ r : SSet F hd1 hdsf hθd hFgen ι p, shintaniWeight hp hyK hFK r *
        (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
          (shintaniCoord₁ r) (shintaniCoord₂ r) : ℂ))) := by
  let ε := fundPosUnit hd1 hdsf hθd hFgen ι
  have hε₁ := one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι
  have htr : ((Algebra.trace ℚ F ((ε : 𝓞 F) : F) : ℚ) : ℂ) =
      (ι ((ε : 𝓞 F) : F) : ℂ) + ((ι ((ε : 𝓞 F) : F))⁻¹ : ℝ) := by
    have htrR := trace_eq_add_conjRealEmb hd1 hdsf hθd hFgen ι ((ε : 𝓞 F) : F)
    rw [conjRealEmb_fundPosUnit hd1 hdsf hθd hFgen ι] at htrR; exact_mod_cast htrR
  have hcone_lim_eq : ∀ r₁ r₂ : ℚ,
      (((bernoulliFun 2 (r₁ : ℝ) : ℂ) + bernoulliFun 2 (r₂ : ℝ)) / 4 *
          ((ι ((ε : 𝓞 F) : F) : ℂ) + ((ι ((ε : 𝓞 F) : F))⁻¹ : ℝ)) +
        (bernoulliFun 1 (r₁ : ℝ) : ℂ) * bernoulliFun 1 (r₂ : ℝ)) =
        (1 / 2 : ℂ) * (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι r₁ r₂ : ℂ) := fun r₁ r₂ ↦ by
    rw [bernoulliFun_two, bernoulliFun_two, bernoulliFun_one, bernoulliFun_one,
      bernoulliShintaniTerm_eq, ← htr]; push_cast; ring
  have ht_p : Tendsto (fun t : ℝ ↦ (p : ℂ) ^ (-2 * (t : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    have hcC : ContinuousAt (fun z : ℂ ↦ (p : ℂ) ^ (-2 * z)) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]; exact ((differentiableAt_id.const_mul (-2 : ℂ)).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr hp.ne'))).continuousAt
    have hc : ContinuousAt (fun t : ℝ ↦ (p : ℂ) ^ (-2 * (t : ℂ))) 0 :=
      ContinuousAt.comp (f := Complex.ofReal) hcC Complex.continuous_ofReal.continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  let g : SSet F hd1 hdsf hθd hFgen ι p → ℂ := fun r ↦ shintaniWeight hp hyK hFK r *
    ((1 / 2 : ℂ) * (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
      (shintaniCoord₁ r) (shintaniCoord₂ r) : ℂ))
  have ht_sum1 : Tendsto
      (fun t : ℝ ↦ ∑ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r ≠ 0},
        shintaniWeight hp hyK hFK y.1 * Shintani.coneMellin (shintaniCoord₁ y.1 : ℝ)
          (shintaniCoord₂ y.1 : ℝ) (ι ((ε : 𝓞 F) : F)) (t : ℂ)) (𝓝[>] 0)
      (𝓝 (∑ y : {r // shintaniCoord₂ r ≠ 0}, g y.1)) :=
    tendsto_finset_sum_nhds fun y _ ↦ Tendsto.const_mul _ <| hcone_lim_eq _ _ ▸
      Shintani.tendsto_coneMellin_zero (shintaniCoord₁_cast_mem_Ioc y.1)
        (shintaniCoord₂_cast_mem_Ioc y.2) hε₁
  have ht_sum2 : Tendsto
      (fun t : ℝ ↦ ∑ y : {r : SSet F hd1 hdsf hθd hFgen ι p // shintaniCoord₂ r = 0},
        shintaniWeight hp hyK hFK y.1 * (Shintani.coneMellin (shintaniCoord₁ y.1 : ℝ) 1
          (ι ((ε : 𝓞 F) : F)) (t : ℂ) + Shintani.rayMellin (shintaniCoord₁ y.1 : ℝ) (t : ℂ)))
      (𝓝[>] 0) (𝓝 (∑ y : {r // shintaniCoord₂ r = 0}, g y.1)) :=
    tendsto_finset_sum_nhds fun y _ ↦ Tendsto.const_mul _ <| by
      have hc := Shintani.tendsto_coneMellin_zero (shintaniCoord₁_cast_mem_Ioc y.1)
        ⟨zero_lt_one, le_rfl⟩ hε₁
      have h1eq : (1 : ℝ) = ((1 : ℚ) : ℝ) := by norm_num
      rw [h1eq, hcone_lim_eq (shintaniCoord₁ y.1) 1, ← h1eq] at hc
      have hsum := hc.add (Shintani.tendsto_rayMellin_zero (shintaniCoord₁_cast_mem_Ioc y.1))
      rwa [show (1 / 2 : ℂ) * (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ y.1) 1 : ℂ) + -(bernoulliFun 1 (shintaniCoord₁ y.1 : ℝ) : ℂ) =
          (1 / 2 : ℂ) * (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ y.1) (shintaniCoord₂ y.1) : ℂ) by
        rw [y.2, bernoulliShintaniTerm_one_eq_add, bernoulliFun_one]; push_cast; ring] at hsum
  have htarget : (1 : ℂ) * ((∑ y : {r // shintaniCoord₂ r ≠ 0}, g y.1) +
        (∑ y : {r // shintaniCoord₂ r = 0}, g y.1)) =
      (1 / 2 : ℂ) * ∑ r : SSet F hd1 hdsf hθd hFgen ι p, shintaniWeight hp hyK hFK r *
        (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
          (shintaniCoord₁ r) (shintaniCoord₂ r) : ℂ) := by
    have hsplit : ∑ r : SSet F hd1 hdsf hθd hFgen ι p, g r =
        (∑ y : {r // shintaniCoord₂ r = 0}, g y.1) +
          (∑ y : {r // shintaniCoord₂ r ≠ 0}, g y.1) := by
      rw [← (Equiv.sumCompl (fun r : SSet F hd1 hdsf hθd hFgen ι p ↦
        shintaniCoord₂ r = 0)).sum_comp g, Fintype.sum_sum_type]; rfl
    rw [one_mul, add_comm, ← hsplit, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [g]; ring
  exact htarget ▸ ht_p.mul (ht_sum1.add ht_sum2)
private lemma heckeLFunctionC_eq_tsum_idealTerm {𝔪 : Modulus F} (χ : RayClassCharacter 𝔪)
    {s : ℂ} (hs : 1 < s.re) : heckeLFunctionC χ s = ∑' I : (Ideal (𝓞 F))⁰,
      idealTerm F χ.toUnitaryIdealWeight.toIdealArithmeticFunction s I := by
  rw [heckeLFunctionC_eq_LSeries χ hs,
    LSeries_normCoeff F (summable_idealTerm_of_unitary_of_one_lt_re _ hs)]
private lemma posOrbitSeries_eq_heckeLFunctionC_of_exists_norm_neg_one
    (hFclass : classNumber F = 1) (hneg : ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤)
    {s : ℂ} (hs : 1 < s.re) : posOrbitSeries (hd1 := hd1) (hdsf := hdsf) (hθd := hθd)
      (hFgen := hFgen) (ι := ι) hp hyK hFK s =
        heckeLFunctionC (primArtinCharKF F K hd1 hdsf hθd hFgen hp hyK hFK).character s := by
  rw [posOrbitSeries, heckeLFunctionC_eq_tsum_idealTerm _ hs]
  exact (Equiv.ofBijective (orbitIdeal hd1 hdsf hθd hFgen ι)
    ⟨injective_orbitIdeal hd1 hdsf hθd hFgen ι,
      surjective_orbitIdeal_of_exists_norm_neg_one hd1 hdsf hθd hFgen ι hFclass hneg⟩).tsum_eq _
private lemma mul_eq_one_of_card_four {G : Type*} [CommGroup G] [Finite G]
    (hcard : Nat.card G = 4) (hexp : ∀ g : G, g ^ 2 = 1) {g₀ : G} (hg₀ : g₀ ≠ 1)
    {φ₁ φ₂ : G →* ℂˣ} (hφ₁ : φ₁ ≠ 1) (hφ₂ : φ₂ ≠ 1) (h₁ : φ₁ g₀ = 1) (h₂ : φ₂ g₀ = 1) :
    φ₁ * φ₂ = 1 := by
  have hexp' : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hexp
  have hmem_iff : ∀ {H : Subgroup G}, H.index = 2 → g₀ ∈ H → ∀ g, g ∈ H ↔ g = 1 ∨ g = g₀ := by
    intro H hidx hg₀H g; have hmul := Subgroup.index_mul_card H; rw [hidx, hcard] at hmul
    let _ : Fintype H := Fintype.ofFinite H
    have huniv : ({⟨1, H.one_mem⟩, ⟨g₀, hg₀H⟩} : Finset H) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [Finset.card_pair (fun h ↦ hg₀ (congrArg Subtype.val h).symm),
          ← Nat.card_eq_fintype_card]; omega)
    refine ⟨fun hg ↦ ?_, fun h ↦ by rcases h with rfl | rfl; exacts [H.one_mem, hg₀H]⟩
    have hm : (⟨g, hg⟩ : H) ∈ ({⟨1, H.one_mem⟩, ⟨g₀, hg₀H⟩} : Finset H) :=
      huniv.symm ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hm with h | h
    exacts [Or.inl (congrArg Subtype.val h),
      Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h))]
  have hidx₁ := (ker_index_eq_two_iff_ne_one hexp' φ₁).mpr hφ₁
  have hidx₂ := (ker_index_eq_two_iff_ne_one hexp' φ₂).mpr hφ₂
  ext g; rw [MonoidHom.mul_apply, MonoidHom.one_apply]
  by_cases hg : g ∈ φ₁.ker
  · rw [MonoidHom.mem_ker.mp hg,
      MonoidHom.mem_ker.mp ((hmem_iff hidx₂ h₂ g).mpr ((hmem_iff hidx₁ h₁ g).mp hg)), mul_one]
  · rw [eq_charOfIndexTwo_of_ne_one hexp' hφ₁, eq_charOfIndexTwo_of_ne_one hexp' hφ₂,
      charOfIndexTwo_apply_of_notMem hidx₁ hg, charOfIndexTwo_apply_of_notMem hidx₂
        (fun h ↦ hg ((hmem_iff hidx₁ h₁ g).mpr ((hmem_iff hidx₂ h₂ g).mp h)))]; simp
private lemma exists_twist_posOrbitSeries_eq_of_not_exists_norm_neg_one
    (hFclass : classNumber F = 1) (hnoNeg : ¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1)
    {yK : K} (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) :
    let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
    ∃ χ' : RayClassCharacter ψ.conductor, χ' ≠ 1 ∧ heckeLFunctionC χ' 0 = 0 ∧
      ∀ {s : ℂ}, 1 < s.re → posOrbitSeries (hd1 := hd1) (hdsf := hdsf) (hθd := hθd)
        (hFgen := hFgen) (ι := ι) hp.out.pos hyK hFK s =
          (1 / 2 : ℂ) * (heckeLFunctionC ψ.character s + heckeLFunctionC χ' s) := by
  intro ψ; let n₀ := narrowModulus F; let 𝔪 := ψ.conductor
  let _ := isTotallyReal_F hd1 hdsf hθd hFgen
  have hfin_m : 𝔪.finitePart = Ideal.span {(p : 𝓞 F)} := by
    dsimp only [𝔪, ψ]; rw [conductor_primArtinCharKF]
    exact abelianConductor_finitePart_eq F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  have hinf_m : 𝔪.infinitePart = Finset.univ := by
    dsimp only [𝔪, ψ]; rw [conductor_primArtinCharKF]
    exact abelianConductor_infinitePart_eq F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hnarrow : n₀ ∣ 𝔪 := Modulus.dvd_iff.mpr
    ⟨by rw [narrowModulus_finitePart, ← Ideal.one_eq_top]; exact one_dvd _,
      hinf_m ▸ Finset.subset_univ _⟩
  have hbot_n₀ : (⊥ : Subgroup (RayClassGroup n₀)).index = 2 := by
    open TauCeti.NumberField in
    have hc := NarrowClassGroup.card_eq_two_mul_card_classGroup_of_forall_norm_ne_neg_one
      (minpoly_gen_eq hd1 hdsf hθd) hFgen (by omega) fun u hu ↦
        hnoNeg ⟨u, by exact_mod_cast (Algebra.coe_norm_int (u : 𝓞 F)).trans hu⟩
    rw [Nat.card_eq_fintype_card (α := ClassGroup (𝓞 F)), ← NumberField.classNumber, hFclass,
      mul_one] at hc
    rw [Subgroup.index_bot]; exact (Nat.card_congr narrowEquivNarrowClassGroup.toEquiv).trans hc
  let ω : RayClassCharacter n₀ := charOfIndexTwo hbot_n₀
  let χ' : RayClassCharacter 𝔪 := ω.induced hnarrow * ψ.character
  have hχ'_ne : χ' ≠ 1 := fun h1 ↦ by
    have hm := congrArg ((ω⁻¹).induced hnarrow * ·) h1; dsimp only [χ'] at hm
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, mul_one] at hm
    have hdvd := (RayClassCharacter.conductor_dvd_iff hnarrow).mpr ⟨ω⁻¹, hm.symm⟩
    rw [ψ.conductor_character] at hdvd; have hfin_dvd := (Modulus.dvd_iff.mp hdvd).1
    rw [hfin_m, narrowModulus_finitePart, Ideal.dvd_iff_le, top_le_iff] at hfin_dvd
    exact (isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert).ne_top hfin_dvd
  refine ⟨χ', hχ'_ne, ?_, fun {s} hs ↦ ?_⟩
  · have hnr : InfinitePlace.nrRealPlaces F = 2 := by
      have hr := InfinitePlace.card_add_two_mul_card_eq_rank F
      rw [IsTotallyReal.nrComplexPlaces_eq_zero F, finrank_rat_F_eq_two hd1 hdsf hθd hFgen] at hr
      omega
    have hcard_G : Nat.card (𝔪.infinitePart → ℤˣ) = 4 := by
      have hc : Fintype.card 𝔪.infinitePart = 2 := by
        rw [Fintype.card_coe, hinf_m, Finset.card_univ]; exact hnr
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, hc, show Fintype.card ℤˣ = 2 by decide]
      norm_num
    have hexp_G : ∀ g : 𝔪.infinitePart → ℤˣ, g ^ 2 = 1 := fun g ↦ by
      ext w; rcases Int.units_eq_one_or (g w) with h | h <;> simp [Pi.pow_apply, h]
    let w₀ : InfinitePlace F := (inferInstance : Nonempty (InfinitePlace F)).some
    let rw₀ : 𝔪.infinitePart := ⟨⟨w₀, IsTotallyReal.isReal w₀⟩, hinf_m ▸ Finset.mem_univ _⟩
    let g₀ : 𝔪.infinitePart → ℤˣ := fun _ ↦ -1
    have hg₀_ne : g₀ ≠ 1 := fun h ↦ by
      have hw := congrFun h rw₀; dsimp [g₀] at hw; exact absurd hw (by decide)
    let ι_inf : (𝔪.infinitePart → ℤˣ) →* RayClassGroup 𝔪 :=
      (residueSignRayClass 𝔪).comp (MonoidHom.inr _ _)
    let φ₁ := (ω.induced hnarrow).comp ι_inf; let φ₂ := ψ.character.comp ι_inf
    have _ : Subsingleton (𝓞 F ⧸ n₀.finitePart)ˣ :=
      have _ : Subsingleton (𝓞 F ⧸ n₀.finitePart) :=
        Ideal.Quotient.subsingleton_iff.mpr narrowModulus_finitePart
      ⟨fun _ _ ↦ Units.ext (Subsingleton.elim _ _)⟩
    have hφ₁_eval : ∀ s : 𝔪.infinitePart → ℤˣ, φ₁ s =
        ω (residueSignRayClass n₀ (1, fun w ↦ s ⟨w.1, hinf_m ▸ Finset.mem_univ _⟩)) := fun s ↦ by
      change (ω.induced hnarrow) (residueSignRayClass 𝔪 (1, s)) = _
      rw [RayClassCharacter.induced_apply, classMap_residueSignRayClass]
      congr 2; exact Prod.ext (Subsingleton.elim _ _) rfl
    have hφ₁_ne : φ₁ ≠ 1 := fun h1 ↦ charOfIndexTwo_ne_one hbot_n₀ <| by
      have _ : Subsingleton (ClassGroup (𝓞 F)) :=
        Fintype.card_le_one_iff_subsingleton.mp hFclass.le
      refine DFunLike.ext _ _ fun c ↦ ?_
      obtain ⟨⟨u, s'⟩, rfl⟩ : c ∈ (residueSignRayClass n₀).range := by
        rw [range_residueSignRayClass, MonoidHom.mem_ker]; exact Subsingleton.elim _ _
      rw [Subsingleton.elim u 1]
      let s : 𝔪.infinitePart → ℤˣ := fun w ↦ s' ⟨w.1, mem_narrowModulus_infinitePart w.1⟩
      have hs_eq : (fun w : n₀.infinitePart ↦ s ⟨w.1, hinf_m ▸ Finset.mem_univ _⟩) = s' :=
        funext fun _ ↦ rfl
      rw [← hs_eq, ← hφ₁_eval s, h1, MonoidHom.one_apply, MonoidHom.one_apply]
    have hφ₁_g₀ : φ₁ g₀ = 1 := by
      rw [hφ₁_eval]
      have hker : (unitsResidueSignHom n₀) (-1) ∈ (residueSignRayClass n₀).ker := by
        rw [ker_residueSignRayClass]; exact ⟨-1, rfl⟩
      rw [unitsResidueSignHom_neg_one, MonoidHom.mem_ker,
        Subsingleton.elim (-1 : (𝓞 F ⧸ n₀.finitePart)ˣ) 1] at hker
      change ω (residueSignRayClass n₀ (1, fun _ ↦ -1)) = 1; rw [hker, map_one]
    let 𝔫 : Modulus F := ⟨𝔪.finitePart, 𝔪.finitePart_ne_bot, ∅⟩
    have h𝔫_dvd : 𝔫 ∣ 𝔪 := Modulus.dvd_iff.mpr ⟨dvd_rfl, Finset.empty_subset _⟩
    have hφ₂_ne : φ₂ ≠ 1 := fun h1 ↦ by
      have hdvd := (RayClassCharacter.conductor_dvd_iff h𝔫_dvd).mpr
        ((RayClassCharacter.exists_induced_eq_iff_of_finitePart_eq h𝔫_dvd rfl ψ.character).mpr
          fun s _ ↦ by simpa [φ₂, ι_inf] using congrArg (fun f ↦ f s) h1)
      rw [ψ.conductor_character] at hdvd
      exact Finset.notMem_empty rw₀.1 ((Modulus.dvd_iff.mp hdvd).2 rw₀.2)
    have hφ₂_g₀ : φ₂ g₀ = 1 := by
      have hgal_inv := galCharKF_unique F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
        (inv_ne_one.mpr (galCharKF_ne_one F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK))
      have hψ_inv : ψ⁻¹ = ψ := by
        let _ := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
        rw [show ψ = primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK from rfl,
          primArtinCharKF_def, ← TauCeti.ClassFieldTheory.primitiveArtinCharacter_inv, hgal_inv]
      have hchar_inv : ψ.character⁻¹ = ψ.character := by
        rw [← PrimitiveRayClassCharacter.character_inv]
        have hinj := (PrimitiveRayClassCharacter.induced_character_inj
          (Modulus.dvd_refl ψ⁻¹.conductor) (Modulus.dvd_refl ψ.conductor)).mpr hψ_inv
        rwa [RayClassCharacter.induced_refl, RayClassCharacter.induced_refl] at hinj
      have hsq_one : ∀ c, ψ.character c * ψ.character c = 1 := fun c ↦ by
        have hm : (ψ.character⁻¹ * ψ.character) c = 1 := by rw [inv_mul_cancel]; rfl
        rwa [hchar_inv] at hm
      have hleg := legendreSym.eq_pow p d; rw [hpinert] at hleg
      obtain ⟨k, hk⟩ : (p : ℤ) ∣ d ^ (p / 2) + 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; rw [← hleg]; ring)
      have hθ_sq : θd ^ 2 = (d : 𝓞 F) := RingOfIntegers.coe_injective (by simpa using hθd)
      have hmem_p : (θd ^ (p / 2)) ^ 2 + 1 ∈ 𝔪.finitePart := by
        rw [hfin_m, Ideal.mem_span_singleton]; refine ⟨(k : 𝓞 F), ?_⟩
        rw [← pow_mul, mul_comm, pow_mul, hθ_sq, ← Int.cast_pow, ← Int.cast_one, ← Int.cast_add,
          hk, Int.cast_mul, Int.cast_natCast]
      let a : 𝓞 F ⧸ 𝔪.finitePart := Ideal.Quotient.mk 𝔪.finitePart (θd ^ (p / 2))
      have ha_sq : a ^ 2 + 1 = 0 := by
        rw [← map_pow, ← map_one (Ideal.Quotient.mk _), ← map_add]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem_p
      have ha2 : a * a = -1 := eq_neg_of_add_eq_zero_left (by rwa [sq] at ha_sq)
      let uq : (𝓞 F ⧸ 𝔪.finitePart)ˣ :=
        ⟨a, -a, by rw [mul_neg, ha2, neg_neg], by rw [neg_mul, ha2, neg_neg]⟩
      have hker_m : residueSignRayClass 𝔪 (-1, g₀) = 1 := by
        have hm : (unitsResidueSignHom 𝔪) (-1) ∈ (residueSignRayClass 𝔪).ker := by
          rw [ker_residueSignRayClass]; exact ⟨-1, rfl⟩
        rwa [unitsResidueSignHom_neg_one, MonoidHom.mem_ker] at hm
      have hval := congrArg (ψ.character ∘ residueSignRayClass 𝔪)
        (show ((uq, (1 : 𝔪.infinitePart → ℤˣ)) * (uq, 1)) * (1, g₀) = (-1, g₀) by
          ext <;> simp [show uq * uq = -1 from Units.ext ha2])
      simp only [Function.comp_apply, map_mul, hker_m, map_one, hsq_one, one_mul] at hval
      exact hval
    have hmul_one := mul_eq_one_of_card_four hcard_G hexp_G hg₀_ne hφ₁_ne hφ₂_ne hφ₁_g₀ hφ₂_g₀
    let ψ' := PrimitiveRayClassCharacter.of χ'
    have hcond_dvd : ψ'.conductor ∣ 𝔫 := by
      rw [PrimitiveRayClassCharacter.conductor_of]
      exact (RayClassCharacter.conductor_dvd_iff h𝔫_dvd).mpr
        ((RayClassCharacter.exists_induced_eq_iff_of_finitePart_eq h𝔫_dvd rfl χ').mpr fun s _ ↦ by
          simpa [χ', φ₁, φ₂, ι_inf] using congrArg (fun f ↦ f s) hmul_one)
    have hψ'_ne : ψ' ≠ 1 := fun h1 ↦ by
      obtain ⟨_, hind⟩ := PrimitiveRayClassCharacter.of_eq_iff.mp h1
      rw [PrimitiveRayClassCharacter.character_one, map_one] at hind; exact hχ'_ne hind.symm
    have hpol0 : (rayClassLFunctionData ψ').polarOrder 0 = 0 := by
      rw [rayClassLFunctionData_polarOrder, ite_eq_right_iff.mpr fun h ↦ absurd h hψ'_ne]; rfl
    have hinvG : (rayClassLFunctionData ψ').invGammaFactor 0 = 0 := by
      rw [AnalyticLFunctionData.invGammaFactor_eq_zero_iff_exists]
      refine Or.inl ⟨0, ?_, 0, by norm_num⟩
      rw [rayClassLFunctionData_gammaR,
        Finset.subset_empty.mp (Modulus.dvd_iff.mp hcond_dvd).2, Finset.card_empty, hnr]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have hLψ'_zero : heckeLFunctionC ψ'.character 0 = 0 := by
      rw [← rayClassLFunctionData_lFunction_eq_heckeLFunctionC,
        PaperLib.LSeries.HasMeromorphicContinuation.lFunction_apply_of_polarOrder_eq_zero
          (rayClassLFunctionData_hasMeromorphicContinuation ψ') hpol0,
        hinvG, mul_zero, zero_mul]
    have ht2 : Tendsto (fun z ↦ heckeLFunctionC ψ'.character z * ψ'.character.eulerCorrection 𝔪 z)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa [hLψ'_zero] using (((differentiable_heckeLFunctionC
            (PrimitiveRayClassCharacter.character_eq_one_iff.not.mpr hψ'_ne)).continuous.tendsto
          0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).mul
        (((ψ'.character.differentiable_eulerCorrection 𝔪).continuous.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ)))
    exact tendsto_nhds_unique (((differentiable_heckeLFunctionC
        hχ'_ne).continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      (ht2.congr' (heckeLFunctionC_eventuallyEq_primitive χ' 0).symm)
  · let a := idealTerm F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s
    let b := idealTerm F χ'.toUnitaryIdealWeight.toIdealArithmeticFunction s
    let eInj := Equiv.ofInjective (orbitIdeal hd1 hdsf hθd hFgen ι)
      (injective_orbitIdeal hd1 hdsf hθd hFgen ι)
    have horb : posOrbitSeries (hd1 := hd1) (hdsf := hdsf) (hθd := hθd) (hFgen := hFgen)
        (ι := ι) hp.out.pos hyK hFK s = ∑' x : Set.range (orbitIdeal hd1 hdsf hθd hFgen ι),
          a x.1 := eInj.tsum_eq (fun x ↦ a x.1)
    rw [horb, tsum_subtype (Set.range (orbitIdeal hd1 hdsf hθd hFgen ι)) a,
      heckeLFunctionC_eq_tsum_idealTerm ψ.character hs, heckeLFunctionC_eq_tsum_idealTerm χ' hs,
      ← (summable_idealTerm_of_unitary_of_one_lt_re _ hs).tsum_add
        (summable_idealTerm_of_unitary_of_one_lt_re _ hs), ← tsum_mul_left]
    refine tsum_congr fun I ↦ ?_
    rw [Set.indicator_apply]; dsimp only [a, b]
    simp_rw [idealTerm_def, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      RayClassCharacter.val_toUnitaryIdealWeight]
    open RayClassCharacter in
    by_cases hIp : (I : Ideal (𝓞 F)).IsPrimeTo ↑𝔪.support
    · rw [show χ' = ω.induced hnarrow * ψ.character from rfl, toMultiplicativeIdealWeight_mul,
        MultiplicativeIdealWeight.mul_apply,
        toMultiplicativeIdealWeight_apply_of_isPrimeTo (ω.induced hnarrow) hIp, onIdeals_induced,
        show integralIdealsPrimeToInclusion hnarrow _ = toNarrowIdeal I from
          Subtype.ext (coe_integralIdealsPrimeToInclusion hnarrow _), onIdeals_apply]
      split_ifs with hmem
      · rw [(mem_range_orbitIdeal_iff_idealClass_eq_one hd1 hdsf hθd hFgen ι hFclass I).mp hmem,
          map_one, Units.val_one]; ring
      · have hcls : idealClass n₀ (toNarrowIdeal I) ≠ 1 := fun hc ↦ hmem
          ((mem_range_orbitIdeal_iff_idealClass_eq_one hd1 hdsf hθd hFgen ι hFclass I).mpr hc)
        rw [charOfIndexTwo_apply_of_notMem hbot_n₀ (by simp [hcls]), Units.val_neg, Units.val_one]
        ring
    · rw [toMultiplicativeIdealWeight_apply_of_not_isPrimeTo ψ.character hIp,
        toMultiplicativeIdealWeight_apply_of_not_isPrimeTo χ' hIp]; split_ifs <;> simp
private lemma shintaniSum_eq_two_mul_apply_zero {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hp3 : p % 4 = 3) (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {L : ℂ → ℂ} (hL_diff : Differentiable ℂ L)
    (hL_eq : ∀ {s : ℂ}, 1 < s.re → posOrbitSeries (hd1 := hd1) (hdsf := hdsf) (hθd := hθd)
      (hFgen := hFgen) (ι := ι) hp.out.pos hyK hFK s = L s) :
    2 * L 0 = ∑ r : SSet F hd1 hdsf hθd hFgen ι p, shintaniWeight hp.out.pos hyK hFK r *
      (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
        (shintaniCoord₁ r) (shintaniCoord₂ r) : ℂ) := by
  let V : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 ≤ z.im} \ ({1 / 2, 1} : Set ℂ)
  let M := shintaniMellinSum (hd1 := hd1) (hdsf := hdsf) (hθd := hθd) (hFgen := hFgen) (ι := ι)
    hp.out.pos hyK hFK
  have hM_an : AnalyticOnNhd ℂ M V :=
    (analyticOnNhd_shintaniMellinSum hp.out.pos hyK hFK).mono fun _ hz ↦ ⟨hz.1.1, hz.2⟩
  have hL_an : AnalyticOnNhd ℂ L V :=
    (hL_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ V)
  have h2V : (2 : ℂ) ∈ V := ⟨⟨by norm_num, by norm_num⟩, by simp; norm_num⟩
  have heqV := hM_an.eqOn_of_preconnected_of_eventuallyEq hL_an
    isPreconnected_upperRightHalfPlane_sdiff h2V
    (eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by change (1 : ℝ) < (2 : ℂ).re; norm_num))
      fun _ hs ↦ (posOrbitSeries_eq_shintaniMellinSum hp7 hp3 hpinert hyK hFK hs).symm.trans
        (hL_eq hs))
  have hc : ContinuousAt (fun t : ℝ ↦ L (t : ℂ)) 0 := ContinuousAt.comp (f := Complex.ofReal)
    (hL_diff.continuous.continuousAt (x := ((0 : ℝ) : ℂ))) Complex.continuous_ofReal.continuousAt
  have hlim := tendsto_nhds_unique (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_shintaniMellinSum_zero hp.out.pos hyK hFK).congr'
      (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun t ht ↦
        heqV ⟨⟨by simpa using ht.1, by simp⟩, fun hm ↦ by
          rcases hm with hm | hm <;> have hre := congrArg Complex.re hm <;> norm_num at hre <;>
            linarith [ht.2]⟩))
  linear_combination 2 * hlim
end MellinSeries
/-- General Shintani class number formula for a real quadratic field `F` with `h_F = 1` and
`K = F(√(-p))` (`7 ≤ p`, `p ≡ 3 (mod 4)`, `(d/p) = -1`), with or without norm-`-1` units. -/
theorem unitSignIndex_mul_classNumber_eq_shintaniSum (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    (ι : F →+* ℝ) (hFclass : NumberField.classNumber F = 1)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    (unitSignIndex F : ℂ) * (NumberField.classNumber K : ℂ) =
      ∑ r : shintaniSet F hd1 hdsf hθd hFgen ι p,
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r}) *
          (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ r) (shintaniCoord₂ r) : ℂ) := by
  have hψ_ne := primArtinCharKF_character_ne_one hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  have hL0 := heckeLFunctionC_primArtinCharKF_zero F K hd1 hdsf hθd hFgen hFclass hp7 hp3 hpinert
    hyK hFK
  change _ = ∑ r : shintaniSet F hd1 hdsf hθd hFgen ι p, shintaniWeight hp.out.pos hyK hFK r *
    (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι (shintaniCoord₁ r) (shintaniCoord₂ r) : ℂ)
  by_cases hneg : ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1
  · rw [unitSignIndex_eq_four_of_exists_norm_neg_one hd1 hdsf hθd hFgen ι hneg, Nat.cast_ofNat,
      ← shintaniSum_eq_two_mul_apply_zero hp7 hp3 hpinert hyK hFK
        (differentiable_heckeLFunctionC hψ_ne) (fun hs ↦
          posOrbitSeries_eq_heckeLFunctionC_of_exists_norm_neg_one hFclass hneg hp.out.pos hyK
            hFK hs), hL0]; ring
  · obtain ⟨χ', hχ'_ne, hχ'0, hseries⟩ :=
      exists_twist_posOrbitSeries_eq_of_not_exists_norm_neg_one (hd1 := hd1) (hdsf := hdsf)
        (hθd := hθd) (hFgen := hFgen) (ι := ι) hFclass hneg hp7 hp3 hpinert hyK hFK
    have hdiff : Differentiable ℂ (fun s ↦ (1 / 2 : ℂ) *
        (heckeLFunctionC (primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).character s +
          heckeLFunctionC χ' s)) :=
      ((differentiable_heckeLFunctionC hψ_ne).add
        (differentiable_heckeLFunctionC hχ'_ne)).const_mul _
    rw [(unitSignIndex_eq_two_iff_not_exists_norm_neg_one hd1 hdsf hθd hFgen ι).mpr hneg,
      Nat.cast_ofNat, ← shintaniSum_eq_two_mul_apply_zero hp7 hp3 hpinert hyK hFK hdiff
        (fun hs ↦ hseries hs), hL0, hχ'0]; ring
/-- Rational form of `unitSignIndex_mul_classNumber_eq_shintaniSum`. -/
theorem unitSignIndex_mul_classNumber_eq_shintaniSum_rat (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    (ι : F →+* ℝ) (hFclass : NumberField.classNumber F = 1)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    (unitSignIndex F : ℚ) * (NumberField.classNumber K : ℚ) =
      ∑ r : shintaniSet F hd1 hdsf hθd hFgen ι p,
        (if Ideal.span {(p : 𝓞 F)} ∣ Ideal.span {shintaniMulP hp.out.pos r} then (0 : ℚ)
         else if heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
             (Ideal.span {shintaniMulP hp.out.pos r}) = 1 then 1 else -1) *
          bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ r) (shintaniCoord₂ r) := by
  classical
  have hre := congrArg Complex.re (unitSignIndex_mul_classNumber_eq_shintaniSum F K hd1 hdsf hθd
    hFgen ι hFclass hp7 hp3 hpinert hyK hFK)
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_re, Complex.natCast_im,
    Complex.natCast_im, mul_zero, sub_zero, Complex.re_sum] at hre
  apply Rat.cast_injective (α := ℝ); push_cast; rw [hre]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, mul_zero, sub_zero]; congr 1
  split_ifs with hdvd h1
  · rw [Rat.cast_zero, heckeCharKF_apply_eq_zero_of_dvd_span_p F K hd1 hdsf hθd hFgen hp7 hp3
      hpinert hyK hFK hdvd, Complex.zero_re]
  · simp [h1]
  · have hne0 : Ideal.span {shintaniMulP hp.out.pos r} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; intro h0
      have hp := (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mp
        (isTotallyPositive_shintaniMulP hp.out.pos r); simp [h0] at hp
    rcases heckeCharKF_apply_eq_one_or_neg_one F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
        hne0 hdvd with h1' | hm1
    exacts [absurd h1' h1, by simp [hm1]]
/-- **Proposition `shintani_simplified`**: simplified Shintani class number formula for a real
quadratic field `F` with `h_F = 1` and no unit of norm `-1`, and `K = F(√(-p))` with `7 ≤ p`,
`p ≡ 3 (mod 4)`, and `(d/p) = -1`. -/
theorem classNumber_eq_shintaniSum (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    (ι : F →+* ℝ) (hFclass : NumberField.classNumber F = 1)
    (hnoNeg : ¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    (NumberField.classNumber K : ℂ) =
      (1 / 2 : ℂ) * ∑ r : shintaniSet F hd1 hdsf hθd hFgen ι p,
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
            (Ideal.span {shintaniMulP hp.out.pos r}) *
          (bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ r) (shintaniCoord₂ r) : ℂ) := by
  have hgen := unitSignIndex_mul_classNumber_eq_shintaniSum F K hd1 hdsf hθd hFgen ι hFclass hp7
    hp3 hpinert hyK hFK
  rw [(unitSignIndex_eq_two_iff_not_exists_norm_neg_one hd1 hdsf hθd hFgen ι).mpr hnoNeg,
    Nat.cast_ofNat] at hgen; linear_combination (1 / 2 : ℂ) * hgen
/-- Rational form of Proposition `shintani_simplified` taking real parts. -/
theorem classNumber_eq_shintaniSum_rat (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    (ι : F →+* ℝ) (hFclass : NumberField.classNumber F = 1)
    (hnoNeg : ¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    (NumberField.classNumber K : ℚ) =
      (1 / 2 : ℚ) * ∑ r : shintaniSet F hd1 hdsf hθd hFgen ι p,
        (if Ideal.span {(p : 𝓞 F)} ∣ Ideal.span {shintaniMulP hp.out.pos r} then (0 : ℚ)
         else if heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
             (Ideal.span {shintaniMulP hp.out.pos r}) = 1 then 1 else -1) *
          bernoulliShintaniTerm F hd1 hdsf hθd hFgen ι
            (shintaniCoord₁ r) (shintaniCoord₂ r) := by
  have hgen := unitSignIndex_mul_classNumber_eq_shintaniSum_rat F K hd1 hdsf hθd hFgen ι hFclass
    hp7 hp3 hpinert hyK hFK
  rw [(unitSignIndex_eq_two_iff_not_exists_norm_neg_one hd1 hdsf hθd hFgen ι).mpr hnoNeg,
    Nat.cast_ofNat] at hgen; linear_combination (1 / 2 : ℚ) * hgen
end ShintaniSimplified
end Papers.arxiv_2309_04066
