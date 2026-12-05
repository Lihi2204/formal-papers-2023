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

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import Papers.arxiv_2309_04066.Defs
public import Papers.arxiv_2309_04066.Units
public import TauCeti.RingTheory.DedekindDomain.Discriminant.Basic

import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.NumberField.Discriminant.Ramification
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.RingTheory.DedekindDomain.Different.Monogenic

/-!
# Relative Discriminant `pof`, Regulator Identity, and Hecke Character $\chi_{K/F}$

Formalization of Lemmas `pof` and `regulator_lemma`, the conductor of $K / F$, and the quadratic
Hecke character $\chi_{K/F}$ in Section 2.1 of Elizabeth Athaide, Emma Cardwell, and Christina
Thompson, *Class Number Formulas for Certain Biquadratic Fields* (arXiv:2309.04066v1).

## Main declarations

- `halfGenKF`, `coe_halfGenKF`, `basisHalfGenKF`, `basisHalfGenKF_apply`, `basisHalfGenKF_zero`,
  `basisHalfGenKF_one`, `adjoin_halfGenKF_eq_top`: the integral $\mathcal{O}_F$-basis
  $\{1, \frac{1 + \sqrt{-p}}{2}\}$ of $\mathcal{O}_K$.
- `relDiscr_eq_span_p` (`pof`), `abelianConductor_finitePart_eq`,
  `abelianConductor_infinitePart_eq`: $\mathfrak{D}_{K/F} = p \mathcal{O}_F$ and the finite and
  infinite parts of `abelianConductor F K`.
- `regulator_eq_two_mul_regulator` (`regulator_lemma`): $R_K = 2 R_F$.
- `galCharKF`, `galCharKF_def`, `galCharKF_ne_one`, `galCharKF_ker`, `galCharKF_injective`,
  `galCharKF_apply_eq_one_iff`, `galCharKF_apply_of_ne_one`, `galCharKF_unique`: the unique
  nontrivial character of $\mathrm{Gal}(K / F)$.
- `primArtinCharKF`, `primArtinCharKF_def`, `conductor_primArtinCharKF`, `heckeCharKF`,
  `heckeCharKF_def`, `heckeCharKF_apply_span_p`, `heckeCharKF_apply_eq_zero_of_ramified`,
  `heckeCharKF_apply_eq_one_of_splits`, `heckeCharKF_apply_eq_neg_one_of_inert`,
  `heckeCharKF_apply_prime`, `heckeCharKF_apply_eq_one_or_neg_one`, `heckeCharKF_span_unit_mul`,
  `heckeCharKF_span_singleton_mul_unit`, `heckeCharKF_span_eq_of_sub_mem_of_isTotallyPositive`:
  the primitive Hecke character $\chi_{K/F}$, its prime evaluation, Remark `mult_ideal_by_unit`,
  and ray-class invariance on totally positive elements congruent modulo $p \mathcal{O}_F$.

## Source correspondence

- Section 2.1 (`pof`, `regulator_lemma`, `χ_{K/F}`, Remark `mult_ideal_by_unit`) of
  `ATHAIDE_CARDWELL_THOMPSON.tex`.

## Formalization Notes

- Line 277 states Remark `mult_ideal_by_unit` with $u \in K$ and $\mathfrak{a} \subset
  \mathcal{O}_K$ rather than $u \in \mathcal{O}_F^\times$ and $\mathfrak{a} \subset
  \mathcal{O}_F$; `heckeCharKF_span_unit_mul` and `heckeCharKF_span_singleton_mul_unit` prove the
  corrected statement for $u \in \mathcal{O}_F^\times$ and ideals of $\mathcal{O}_F$.
-/

public section

namespace Papers.arxiv_2309_04066

open IntermediateField Polynomial NumberField Module
open scoped NumberField

/-! ### 1. Integral basis of `𝓞 K`, relative discriminant `pof`, and conductor -/

section RelDiscriminant

private lemma halfGenKF_isIntegral {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp3 : p % 4 = 3)
    {yK : K} (hyK : yK ^ 2 = -(p : K)) :
    IsIntegral ℤ ((1 + yK) / 2) :=
  TauCeti.isIntegral_one_add_div_two_of_sq_eq (x := yK) (d := -(p : ℤ))
    (by rw [hyK]; simp) (by omega)

/-- The half-integer algebraic integer `(1 + √(-p)) / 2 ∈ 𝓞 K` when `p ≡ 3 (mod 4)`. -/
noncomputable def halfGenKF {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp3 : p % 4 = 3)
    {yK : K} (hyK : yK ^ 2 = -(p : K)) : 𝓞 K :=
  ⟨(1 + yK) / 2, halfGenKF_isIntegral hp3 hyK⟩

/-- Coercing `halfGenKF` to `K` gives `(1 + yK) / 2`. -/
@[simp]
theorem coe_halfGenKF {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp3 : p % 4 = 3)
    {yK : K} (hyK : yK ^ 2 = -(p : K)) :
    (halfGenKF hp3 hyK : K) = (1 + yK) / 2 :=
  (rfl)

private lemma linearIndependent_one_halfGenKF {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) (hp3 : p % 4 = 3) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    LinearIndependent (𝓞 F) ![1, halfGenKF hp3 hyK] := by
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  have hgK : algebraMap F K (g 0 : F) + algebraMap F K (g 1 : F) * ((1 + yK) / 2) = 0 := by
    have := congrArg (algebraMap (𝓞 K) K) hg
    simpa [Fin.sum_univ_two, Algebra.smul_def, coe_halfGenKF,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
      IsScalarTower.algebraMap_apply (𝓞 F) F K] using this
  let τ := conjKF hd1 hdsf hθd hFgen hp hyK hFK
  have hτK : algebraMap F K (g 0 : F) + algebraMap F K (g 1 : F) * ((1 - yK) / 2) = 0 := by
    have := congrArg τ hgK
    simpa [τ, map_add, map_mul, map_div₀, map_one, map_ofNat, AlgEquiv.commutes,
      sub_eq_add_neg] using this
  have hdiff : algebraMap F K (g 1 : F) * yK = 0 := by
    linear_combination hgK - hτK
  have hy0 : yK ≠ 0 := fun h0 ↦ yK_notMem_range hd1 hdsf hθd hFgen hp hyK ⟨0, by simp [h0]⟩
  have hg1F : (g 1 : F) = 0 :=
    (algebraMap F K).injective (by rw [map_zero]; exact (mul_eq_zero.mp hdiff).resolve_right hy0)
  have hg1 : g 1 = 0 := RingOfIntegers.coe_injective hg1F
  have hg0F : (g 0 : F) = 0 := (algebraMap F K).injective (by simpa [hg1F] using hgK)
  have hg0 : g 0 = 0 := RingOfIntegers.coe_injective hg0F
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

private lemma span_one_halfGenKF_eq_top {F K : Type*} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    Submodule.span (𝓞 F) (Set.range ![1, halfGenKF hp3 hyK]) = ⊤ := by
  have : Algebra.IsQuadraticExtension F K :=
    ⟨finrank_F_K_eq_two hd1 hdsf hθd hFgen hp.out.pos hyK hFK⟩
  have hy_not : yK ∉ Set.range (algebraMap F K) :=
    yK_notMem_range hd1 hdsf hθd hFgen hp.out.pos hyK
  have hp_max := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  let τ := conjKF hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  let τO := ringOfIntegersConjKF hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  rw [eq_top_iff]
  intro z _
  obtain ⟨b', a', hba⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul F K hy_not (z : K)
  let β : F := 2 * b'
  let α : F := a' - b'
  have hz_eq : (z : K) = algebraMap F K α + algebraMap F K β * ((1 + yK) / 2) := by
    rw [hba]
    simp only [α, β, map_sub, map_mul, map_ofNat]
    ring
  have hdiff : (z : K) - τ (z : K) = algebraMap F K β * yK := by
    simp only [τ, hz_eq, map_add, map_mul, map_div₀, map_one, map_ofNat,
      AlgEquiv.commutes, conjKF_yK]
    ring
  have hdiff_int : IsIntegral ℤ ((z : K) - τ (z : K)) := by
    have hτz : τ (z : K) = (τO z : K) :=
      (coe_ringOfIntegersConjKF hd1 hdsf hθd hFgen hp.out.pos hyK hFK z).symm
    rw [hτz, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← map_sub]
    exact (z - τO z).isIntegral_coe
  have hsq_int : IsIntegral ℤ (algebraMap F K (-(p : F) * β ^ 2)) := by
    have hsq_eq : algebraMap F K (-(p : F) * β ^ 2) = ((z : K) - τ (z : K)) ^ 2 := by
      calc algebraMap F K (-(p : F) * β ^ 2)
          = (algebraMap F K β) ^ 2 * (-(p : K)) := by
            rw [map_mul, map_neg, map_natCast, map_pow]; ring
        _ = (algebraMap F K β) ^ 2 * yK ^ 2 := by rw [hyK]
        _ = (algebraMap F K β * yK) ^ 2 := (mul_pow _ _ _).symm
        _ = ((z : K) - τ (z : K)) ^ 2 := by rw [hdiff]
    rw [hsq_eq]
    exact hdiff_int.pow 2
  have hpβ_int : IsIntegral ℤ (-(p : F) * β ^ 2) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F K) (algebraMap F K).injective).mp hsq_int
  have hβ_le_one : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), v.valuation F β ≤ 1 := by
    intro v
    by_contra! hgt
    have hvβ0 : v.valuation F β ≠ 0 := (zero_le.trans_lt hgt).ne'
    have hlog_pos : 0 < WithZero.log (v.valuation F β) := by
      rw [← WithZero.exp_log hvβ0] at hgt
      exact (WithZero.one_lt_exp_iff (a := WithZero.log (v.valuation F β))).mp hgt
    have hv_p_ge : WithZero.exp (-1) ≤ v.valuation F (p : F) := by
      rw [← map_natCast (algebraMap (𝓞 F) F) p, v.valuation_of_algebraMap]
      by_cases hv : v.asIdeal = Ideal.span {(p : 𝓞 F)}
      · exact le_of_eq (v.intValuation_singleton (by exact_mod_cast hp.out.ne_zero) hv).symm
      · have hnotmem : (p : 𝓞 F) ∉ v.asIdeal := by
          intro hmem
          apply hv
          exact (hp_max.eq_of_le v.isPrime.ne_top
            ((Ideal.span_singleton_le_iff_mem _).mpr hmem)).symm
        rw [v.intValuation_eq_one_iff.mpr hnotmem]
        exact WithZero.exp_le_one_iff.mpr (by omega)
    have hpβ_le : v.valuation F (-(p : F) * β ^ 2) ≤ 1 := by
      let r : 𝓞 F := ⟨-(p : F) * β ^ 2, hpβ_int⟩
      rw [show -(p : F) * β ^ 2 = algebraMap (𝓞 F) F r from rfl, v.valuation_of_algebraMap]
      exact v.intValuation_le_one r
    have hvpβ : v.valuation F (-(p : F) * β ^ 2) =
        v.valuation F (p : F) * (v.valuation F β) ^ 2 := by
      rw [map_mul, Valuation.map_neg, map_pow]
    have hprod_ge : WithZero.exp (-1 + 2 * WithZero.log (v.valuation F β)) ≤
        v.valuation F (-(p : F) * β ^ 2) := by
      rw [hvpβ, WithZero.exp_add, two_mul, WithZero.exp_add, sq, ← WithZero.exp_log hvβ0]
      exact mul_le_mul hv_p_ge le_rfl zero_le zero_le
    have hle0 : -1 + 2 * WithZero.log (v.valuation F β) ≤ 0 :=
      WithZero.exp_le_one_iff.mp (hprod_ge.trans hpβ_le)
    omega
  obtain ⟨b, hb⟩ :=
    IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F β hβ_le_one
  have hβ_eq : algebraMap (𝓞 F) K b = algebraMap F K β := by
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F K, hb]
  have hα_int : IsIntegral ℤ α := by
    refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F K) (algebraMap F K).injective).mp ?_
    have hα_eq : (IsScalarTower.toAlgHom ℤ F K) α =
        (z : K) - algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) b * halfGenKF hp3 hyK) := by
      change algebraMap F K α = _
      rw [hz_eq, map_mul (algebraMap (𝓞 K) K),
        ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K, hβ_eq]
      change algebraMap F K α =
        algebraMap F K α + algebraMap F K β * ((1 + yK) / 2) -
          algebraMap F K β * (halfGenKF hp3 hyK : K)
      rw [coe_halfGenKF]
      ring
    rw [hα_eq, RingOfIntegers.coe_eq_algebraMap, ← map_sub]
    exact (z - algebraMap (𝓞 F) (𝓞 K) b * halfGenKF hp3 hyK).isIntegral_coe
  let a : 𝓞 F := ⟨α, hα_int⟩
  have ha : algebraMap (𝓞 F) F a = α := rfl
  have hz_O : z = a • (1 : 𝓞 K) + b • halfGenKF hp3 hyK := by
    apply RingOfIntegers.coe_injective
    rw [← RingOfIntegers.coe_eq_algebraMap, hz_eq, map_add, Algebra.smul_def, Algebra.smul_def,
      mul_one, map_mul (algebraMap (𝓞 K) K),
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
      IsScalarTower.algebraMap_apply (𝓞 F) F K, hβ_eq]
    change algebraMap F K α + algebraMap F K β * ((1 + yK) / 2) =
      algebraMap F K (algebraMap (𝓞 F) F a) + algebraMap F K β * (halfGenKF hp3 hyK : K)
    rw [ha, coe_halfGenKF]
  rw [hz_O]
  exact add_mem
    (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))

/-- The integral `(𝓞 F)`-basis `{1, (1 + √(-p)) / 2}` of `𝓞 K`. -/
noncomputable def basisHalfGenKF {F K : Type*} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    Module.Basis (Fin 2) (𝓞 F) (𝓞 K) :=
  Module.Basis.mk (linearIndependent_one_halfGenKF hd1 hdsf hθd hFgen hp.out.pos hp3 hyK hFK)
    (span_one_halfGenKF_eq_top hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK).ge

/-- `basisHalfGenKF` evaluates to `![1, halfGenKF]`. -/
@[simp]
theorem basisHalfGenKF_apply {F K : Type*} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (i : Fin 2) :
    basisHalfGenKF hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK i =
      ![1, halfGenKF hp3 hyK] i := by
  rw [basisHalfGenKF, Module.Basis.mk_apply]

/-- `basisHalfGenKF 0 = 1`. -/
theorem basisHalfGenKF_zero {F K : Type*} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    basisHalfGenKF hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK 0 = 1 := by
  simp

/-- `basisHalfGenKF 1 = halfGenKF`. -/
theorem basisHalfGenKF_one {F K : Type*} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    basisHalfGenKF hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK 1 = halfGenKF hp3 hyK := by
  simp

/-- The ring of integers `𝓞 K` equals `(𝓞 F)[halfGenKF]`. -/
theorem adjoin_halfGenKF_eq_top {F K : Type*} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    Algebra.adjoin (𝓞 F) {halfGenKF hp3 hyK} = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hsum := (basisHalfGenKF hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK).sum_repr z
  rw [Fin.sum_univ_two, basisHalfGenKF_zero, basisHalfGenKF_one, Algebra.smul_def, mul_one,
    Algebra.smul_def] at hsum
  rw [← hsum]
  exact add_mem (Subalgebra.algebraMap_mem _ _)
    (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.self_mem_adjoin_singleton _ _))

/-- **Lemma `pof`**: the relative discriminant `relDiscr (𝓞 F) (𝓞 K)` equals `p 𝓞 F`. -/
theorem relDiscr_eq_span_p {F K : Type*} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    TauCeti.relDiscr (𝓞 F) (𝓞 K) = Ideal.span {(p : 𝓞 F)} := by
  let x := halfGenKF hp3 hyK
  have hx_adjoin : Algebra.adjoin (𝓞 F) {x} = ⊤ :=
    adjoin_halfGenKF_eq_top hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hsep : Algebra.IsSeparable F K := inferInstance
  let c : ℤ := (1 + (p : ℤ)) / 4
  have hc4 : 4 * c = 1 + (p : ℤ) := by dsimp [c]; omega
  let cF : 𝓞 F := (c : 𝓞 F)
  have hx_eval : aeval x (X ^ 2 - X + C cF : (𝓞 F)[X]) = 0 := by
    apply RingOfIntegers.coe_injective
    have hcK : 4 * (c : K) = 1 + (p : K) := by exact_mod_cast hc4
    simp only [map_add, map_sub, map_pow, aeval_X, aeval_C, map_zero,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
      IsScalarTower.algebraMap_apply (𝓞 F) F K, show (cF : F) = (c : F) by simp [cF],
      map_intCast, ← RingOfIntegers.coe_eq_algebraMap, coe_halfGenKF, x]
    field_simp
    linear_combination hyK + hcK
  have hmonic : (X ^ 2 - X + C cF : (𝓞 F)[X]).Monic := by monicity!
  have hx_int : IsIntegral (𝓞 F) x := IsIntegralClosure.isIntegral (𝓞 F) K x
  have hnot_deg1 : (minpoly (𝓞 F) x).natDegree ≠ 1 := by
    intro h1
    have hfrac := minpoly.isIntegrallyClosed_eq_field_fractions F K hx_int
    have hdegF : (minpoly F (x : K)).natDegree = 1 := by
      rw [hfrac, (minpoly.monic hx_int).natDegree_map, h1]
    obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.mp hdegF
    apply yK_notMem_range hd1 hdsf hθd hFgen hp.out.pos hyK
    refine ⟨2 * a - 1, ?_⟩
    rw [map_sub, map_mul, map_ofNat, map_one, ha, RingOfIntegers.coe_eq_algebraMap,
      ← RingOfIntegers.coe_eq_algebraMap, coe_halfGenKF]
    ring
  have h2le : 2 ≤ (minpoly (𝓞 F) x).natDegree := by
    have hpos := minpoly.natDegree_pos hx_int
    omega
  have hmin : minpoly (𝓞 F) x = X ^ 2 - X + C cF := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hx_int) hmonic
      (minpoly.isIntegrallyClosed_dvd hx_int hx_eval) ?_).symm
    have hdeg : (X ^ 2 - X + C cF : (𝓞 F)[X]).natDegree = 2 := by compute_degree!
    rw [hdeg]
    exact h2le
  have hdiff : differentIdeal (𝓞 F) (𝓞 K) = Ideal.span {2 * x - 1} := by
    have h := TauCeti.differentIdeal_eq_span_aeval_derivative_minpoly (𝓞 F) F K (𝓞 K) x hx_adjoin
    rw [hmin, derivative_add, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
      add_zero] at h
    have haev : aeval x (C ((2 : ℕ) : 𝓞 F) * X ^ (2 - 1) - 1) = 2 * x - 1 := by
      rw [map_sub, map_mul, aeval_C, map_natCast, aeval_X_pow]
      simp
    rwa [haev] at h
  have hyK_eq : ((2 * x - 1 : 𝓞 K) : K) = yK := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_ofNat, map_one,
      ← RingOfIntegers.coe_eq_algebraMap, coe_halfGenKF]
    ring
  have hnorm_yK : Algebra.norm F yK = (p : F) :=
    norm_F_yK_eq hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hint_norm : Algebra.intNorm (𝓞 F) (𝓞 K) (2 * x - 1) = (p : 𝓞 F) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 F) F
    rw [Algebra.algebraMap_intNorm (L := K), ← RingOfIntegers.coe_eq_algebraMap, hyK_eq, hnorm_yK,
      map_natCast]
  rw [TauCeti.relDiscr_def, hdiff, Ideal.relNorm_singleton, hint_norm]

/-- The finite part of `abelianConductor F K` equals `p 𝓞 F`. -/
theorem abelianConductor_finitePart_eq (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    (TauCeti.ClassFieldTheory.abelianConductor F K).finitePart = Ideal.span {(p : 𝓞 F)} := by
  classical
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hcard : Nat.card (K ≃ₐ[F] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, finrank_F_K_eq_two hd1 hdsf hθd hFgen hp.out.pos hyK hFK]
  have hbot : (⊥ : Subgroup (K ≃ₐ[F] K)).index = 2 := by
    rw [Subgroup.index_bot, hcard]
  let χ₀ : (K ≃ₐ[F] K) →* ℂˣ := TauCeti.Multiquadratic.charOfIndexTwo hbot
  have hχ₀_ne : χ₀ ≠ 1 := TauCeti.Multiquadratic.charOfIndexTwo_ne_one hbot
  have hχ₀_ker : χ₀.ker = ⊥ := TauCeti.Multiquadratic.ker_charOfIndexTwo hbot
  have hcd := TauCeti.ClassFieldTheory.relDiscr_eq_finprod_finitePart_abelianConductor
    (K := F) (L := K) ℂ
  have hfin : Fintype ((K ≃ₐ[F] K) →* ℂˣ) := Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype] at hcd
  have hset : (Finset.univ : Finset ((K ≃ₐ[F] K) →* ℂˣ)) = {1, χ₀} := by
    ext χ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h1 : χ = 1
    · exact Or.inl h1
    · refine Or.inr ?_
      have hexp : Monoid.exponent (K ≃ₐ[F] K) ∣ 2 := by
        rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
        intro g
        rw [← hcard]
        exact pow_card_eq_one'
      have hker_idx : χ.ker.index = 2 :=
        (TauCeti.Multiquadratic.ker_index_eq_two_iff_ne_one hexp χ).mpr h1
      have hker_bot : χ.ker = ⊥ := by
        have hmul := Subgroup.index_mul_card χ.ker
        rw [hker_idx, hcard] at hmul
        have hcard1 : Nat.card χ.ker = 1 := by omega
        exact (Subgroup.card_eq_one.mp hcard1)
      have hχ_eq := TauCeti.Multiquadratic.eq_charOfIndexTwo_of_ne_one hexp h1
      rw [hχ_eq]
      dsimp only [χ₀]
      congr 1
  rw [hset, Finset.prod_pair hχ₀_ne.symm, MonoidHom.ker_one,
    TauCeti.ClassFieldTheory.abelianConductor_fixedField_top,
    TauCeti.GlobalNumberFields.Modulus.one_finitePart, Ideal.top_mul, hχ₀_ker,
    TauCeti.ClassFieldTheory.abelianConductor_fixedField_bot] at hcd
  rw [← hcd]
  exact relDiscr_eq_span_p hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK

/-- Every real place of `F` belongs to the infinite part of `abelianConductor F K`. -/
theorem mem_abelianConductor_infinitePart (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (v : InfinitePlace F) (hv : v.IsReal) :
    ⟨v, hv⟩ ∈ (TauCeti.ClassFieldTheory.abelianConductor F K).infinitePart := by
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp hyK hFK
  let _ : IsTotallyComplex K := isTotallyComplex_K hp hyK
  have hadm := TauCeti.ClassFieldTheory.isAdmissibleModulus_abelianConductor F K
  by_contra hmem
  obtain ⟨w, hw_over⟩ := InfinitePlace.comap_surjective (K := K) v
  have : w.LiesOver v := ⟨by rw [← hw_over]; rfl⟩
  have hunr : w.IsUnramified F :=
    hadm.isUnramified_of_forall_ne (fun v' hv' hveq ↦ hmem (by
      have hvv : (⟨v, hv⟩ : { w : InfinitePlace F // w.IsReal }) = v' := Subtype.ext hveq.symm
      subst hvv
      exact hv')) w
  rw [InfinitePlace.isUnramified_iff, InfinitePlace.LiesOver.comap_eq w v] at hunr
  rcases hunr with hw_real | hv_comp
  · have h1 := hw_real.mult_eq_one
    have h2 := (IsTotallyComplex.isComplex w).mult_eq_two
    omega
  · have h1 := hv.mult_eq_one
    have h2 := hv_comp.mult_eq_two
    omega

/-- The infinite part of `abelianConductor F K` consists of all real places of `F`. -/
theorem abelianConductor_infinitePart_eq (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] [Fintype { w : InfinitePlace F // w.IsReal }]
    {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    (TauCeti.ClassFieldTheory.abelianConductor F K).infinitePart = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true]
  exact mem_abelianConductor_infinitePart F K hd1 hdsf hθd hFgen hp hyK hFK v.1 v.2

end RelDiscriminant

/-! ### 2. Regulator identity `regulator_lemma` -/

section RegulatorLemma

private lemma regulator_fieldRange_eq {F K : Type*} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) :
    let E : IntermediateField ℚ K := ℚ⟮algebraMap F K (θd : F)⟯
    let _ : NumberField E :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional
          (IsIntegral.of_pow two_pos (by
            rw [← map_pow, hθd, map_intCast]
            exact (isIntegral_intCast (R := ℚ) (B := K) d))) }
    NumberField.Units.regulator E = NumberField.Units.regulator F := by
  intro E nfE
  have hdegF := finrank_rat_F_eq_two hd1 hdsf hθd hFgen
  have hrealF := isTotallyReal_F hd1 hdsf hθd hFgen
  let _ := hrealF
  let f : F →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ F K
  have hE_eq : f.fieldRange = E := by
    apply IntermediateField.eq_of_le_of_finrank_eq
    · intro z ⟨a, ha⟩
      subst ha
      have ha_adj : a ∈ Algebra.adjoin ℚ {(θd : F)} := by rw [hFgen]; exact Algebra.mem_top
      change f a ∈ E
      induction ha_adj using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.mp hx]
        exact IntermediateField.mem_adjoin_simple_self ℚ (algebraMap F K (θd : F))
      | algebraMap r =>
        rw [AlgHom.commutes]
        exact E.algebraMap_mem r
      | add x y _ _ hx hy =>
        rw [map_add]
        exact E.add_mem hx hy
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact E.mul_mem hx hy
    · rw [← LinearEquiv.finrank_eq f.equivFieldRange.toLinearEquiv, hdegF]
      exact (TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
        (by rw [← map_pow, hθd]; simp) (not_isSquare_ratCast hd1 hdsf)).symm
  let e : F ≃ₐ[ℚ] E := f.equivFieldRange.trans (IntermediateField.equivOfEq hE_eq)
  have hdegE : Module.finrank ℚ E = 2 := by
    rw [← LinearEquiv.finrank_eq e.toLinearEquiv]; exact hdegF
  let wF₀ : InfinitePlace F := (inferInstance : Nonempty (InfinitePlace F)).some
  let φF : F →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal wF₀)
  have hrF : NumberField.Units.rank F = 1 :=
    NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hdegF (IsTotallyReal.isReal wF₀)
  obtain ⟨η, -, hη_gen⟩ := exists_fundUnit_gt_one hdegF hrealF φF
  let eUnits : (𝓞 F)ˣ ≃* (𝓞 E)ˣ :=
    Units.mapEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv).toMulEquiv
  let ηE : (𝓞 E)ˣ := eUnits η
  have hηE_gen : Subgroup.closure {ηE} ⊔ NumberField.Units.torsion E = ⊤ := by
    have hmap_tors : Subgroup.map eUnits.toMonoidHom (NumberField.Units.torsion F) =
        NumberField.Units.torsion E := by
      ext u
      simp only [Subgroup.mem_map, NumberField.Units.torsion, CommGroup.mem_torsion]
      exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ MonoidHom.isOfFinOrder eUnits.toMonoidHom hv,
        fun hu ↦ ⟨eUnits.symm u, MonoidHom.isOfFinOrder eUnits.symm.toMonoidHom hu, by simp⟩⟩
    rw [← Subgroup.map_top_of_surjective eUnits.toMonoidHom eUnits.surjective, ← hη_gen,
      Subgroup.map_sup, MonoidHom.map_closure, Set.image_singleton, hmap_tors]
    rfl
  let wE : InfinitePlace E := InfinitePlace.mk (Complex.ofRealHom.comp (φF.comp e.symm.toRingHom))
  have hwE_real : wE.IsReal :=
    InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr (by ext; simp))
  have hrE : NumberField.Units.rank E = 1 :=
    NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hdegE hwE_real
  have hregF := TauCeti.NumberField.Units.regulator_eq_mult_abs_log_of_rank_eq_one hrF η hη_gen wF₀
  have hregE := TauCeti.NumberField.Units.regulator_eq_mult_abs_log_of_rank_eq_one hrE ηE hηE_gen wE
  have hwE_val : wE (ηE : E) = wF₀ (η : F) := by
    have hcoe : (ηE : E) = e (η : F) := by simp [ηE, eUnits]
    rw [hcoe]
    change ‖Complex.ofRealHom (φF (e.symm (e (η : F))))‖ = wF₀ (η : F)
    rw [e.symm_apply_apply]
    change ‖((φF (η : F) : ℝ) : ℂ)‖ = wF₀ (η : F)
    rw [Complex.norm_real, InfinitePlace.norm_embedding_of_isReal]
  rw [hregE, hregF, hwE_val, hwE_real.mult_eq_one, (IsTotallyReal.isReal wF₀).mult_eq_one]

/-- **Lemma `regulator_lemma`**: `regulator K = 2 * regulator F`. -/
theorem regulator_eq_two_mul_regulator {F K : Type*} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1)
    {yK : K} (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) :
    NumberField.Units.regulator K = 2 * NumberField.Units.regulator F := by
  have : IsGalois ℚ K := isGalois_rat_K hθd hFgen hyK hFK
  have : IsTotallyComplex K := isTotallyComplex_K hp.out.pos hyK
  have hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2 := aut_exponent_dvd_two_K hθd hFgen hyK hFK
  have hdegK := finrank_rat_K_eq_four hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hunit := unitIndex_K_eq_one hd1 hdsf hθd hFgen hp7 hpinert hyK hFK
  have hreg := TauCeti.Multiquadratic.unitIndex_mul_regulator_of_isTotallyComplex hexp (n := 2)
    (by omega) (by rw [hdegK]; norm_num)
  rw [hunit, Nat.cast_one, one_mul] at hreg
  let x : K := algebraMap F K (θd : F)
  have hx : x ^ 2 = algebraMap ℚ K (d : ℚ) := by
    change (algebraMap F K (θd : F)) ^ 2 = algebraMap ℚ K (d : ℚ)
    rw [← map_pow, hθd]
    simp
  have hy : yK ^ 2 = algebraMap ℚ K (-(p : ℚ)) := by
    rw [hyK, map_neg, map_natCast]
  have ha : ¬ IsSquare (d : ℚ) := not_isSquare_ratCast hd1 hdsf
  have hb : ¬ IsSquare (-(p : ℚ)) :=
    not_isSquare_of_neg (by exact_mod_cast (by omega : -(p : ℤ) < 0))
  have hab : ¬ IsSquare ((d : ℚ) * -(p : ℚ)) :=
    not_isSquare_of_neg (mul_neg_of_pos_of_neg (by exact_mod_cast (by omega : 0 < d))
      (by exact_mod_cast (by omega : -(p : ℤ) < 0)))
  have htop : ℚ⟮x, yK⟯ = ⊤ := adjoin_pair_eq_top hFgen hFK
  obtain ⟨-, -, hmem_iff, h12, h13, h23⟩ :=
    TauCeti.Multiquadratic.mem_quadraticSubfields_iff_of_adjoin_pair_eq_top hx hy ha hb hab htop
  classical
  have hset : TauCeti.Multiquadratic.quadraticSubfields ℚ K = {ℚ⟮x⟯, ℚ⟮yK⟯, ℚ⟮x * yK⟯} := by
    ext E
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hmem_iff E
  have hreg_x : NumberField.Units.regulator ℚ⟮x⟯ = NumberField.Units.regulator F :=
    regulator_fieldRange_eq hd1 hdsf hθd hFgen
  have hreg_y : NumberField.Units.regulator ℚ⟮yK⟯ = 1 := by
    have hcomp : IsTotallyComplex ℚ⟮yK⟯ :=
      isTotallyComplex_K hp.out.pos (yK := IntermediateField.AdjoinSimple.gen ℚ yK)
        (Subtype.ext (by simpa using hyK))
    have hdeg := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hy hb
    exact NumberField.Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two _ hdeg
  have hreg_xy : NumberField.Units.regulator ℚ⟮x * yK⟯ = 1 := by
    have hxy : (x * yK) ^ 2 = algebraMap ℚ K ((d : ℚ) * -(p : ℚ)) := by
      rw [mul_pow, hx, hy, map_mul]
    have hxy_neg : (IntermediateField.AdjoinSimple.gen ℚ (x * yK)) ^ 2 =
        algebraMap ℚ ℚ⟮x * yK⟯ ((d : ℚ) * -(p : ℚ)) := by
      apply Subtype.ext
      simpa using hxy
    have hcomp : IsTotallyComplex ℚ⟮x * yK⟯ :=
      NumberField.isTotallyComplex_of_sq_ratCast_of_neg hxy_neg
        (mul_neg_of_pos_of_neg (by exact_mod_cast (by omega : 0 < d))
          (by exact_mod_cast (by omega : -(p : ℤ) < 0)))
    have hdeg := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hxy hab
    exact NumberField.Units.regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two _ hdeg
  rw [hset, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
    Finset.prod_singleton, hreg_x, hreg_y, hreg_xy, mul_one, mul_one] at hreg
  simpa using hreg

end RegulatorLemma

/-! ### 3. The quadratic Hecke character `χ_{K/F}` -/

section HeckeChar

/-- The unique nontrivial complex character of `Gal(K / F)`. -/
noncomputable def galCharKF (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) : (K ≃ₐ[F] K) →* ℂˣ :=
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp hyK hFK
  TauCeti.Multiquadratic.charOfIndexTwo (H := (⊥ : Subgroup (K ≃ₐ[F] K))) (by
    rw [Subgroup.index_bot, IsGalois.card_aut_eq_finrank]
    exact finrank_F_K_eq_two hd1 hdsf hθd hFgen hp hyK hFK)

/-- Definitional unfolding of `galCharKF`. -/
theorem galCharKF_def (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp hyK hFK
    galCharKF F K hd1 hdsf hθd hFgen hp hyK hFK =
      TauCeti.Multiquadratic.charOfIndexTwo (H := (⊥ : Subgroup (K ≃ₐ[F] K))) (by
        rw [Subgroup.index_bot, IsGalois.card_aut_eq_finrank]
        exact finrank_F_K_eq_two hd1 hdsf hθd hFgen hp hyK hFK) :=
  (rfl)

/-- `galCharKF` is nontrivial. -/
theorem galCharKF_ne_one (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    galCharKF F K hd1 hdsf hθd hFgen hp hyK hFK ≠ 1 := by
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp hyK hFK
  rw [galCharKF_def]
  exact TauCeti.Multiquadratic.charOfIndexTwo_ne_one _

/-- The kernel of `galCharKF` is trivial. -/
theorem galCharKF_ker (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    (galCharKF F K hd1 hdsf hθd hFgen hp hyK hFK).ker = ⊥ := by
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp hyK hFK
  rw [galCharKF_def]
  exact TauCeti.Multiquadratic.ker_charOfIndexTwo _

/-- `galCharKF` is injective. -/
theorem galCharKF_injective (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    Function.Injective (galCharKF F K hd1 hdsf hθd hFgen hp hyK hFK) :=
  (MonoidHom.ker_eq_bot_iff _).mp (galCharKF_ker F K hd1 hdsf hθd hFgen hp hyK hFK)

/-- `galCharKF σ = 1 ↔ σ = 1`. -/
@[simp]
theorem galCharKF_apply_eq_one_iff (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (σ : K ≃ₐ[F] K) :
    galCharKF F K hd1 hdsf hθd hFgen hp hyK hFK σ = 1 ↔ σ = 1 :=
  (galCharKF_injective F K hd1 hdsf hθd hFgen hp hyK hFK).eq_iff' (map_one _)

/-- On any non-identity automorphism of `K / F`, `galCharKF` equals `-1`. -/
theorem galCharKF_apply_of_ne_one (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {σ : K ≃ₐ[F] K} (hσ : σ ≠ 1) :
    galCharKF F K hd1 hdsf hθd hFgen hp hyK hFK σ = -1 := by
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp hyK hFK
  rw [galCharKF_def]
  exact TauCeti.Multiquadratic.charOfIndexTwo_apply_of_notMem _ (by simpa using hσ)

/-- Uniqueness of `galCharKF` among nontrivial characters of `Gal(K / F)`. -/
theorem galCharKF_unique (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {χ : (K ≃ₐ[F] K) →* ℂˣ} (hχ : χ ≠ 1) :
    χ = galCharKF F K hd1 hdsf hθd hFgen hp hyK hFK := by
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp hyK hFK
  have hcard : Nat.card (K ≃ₐ[F] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, finrank_F_K_eq_two hd1 hdsf hθd hFgen hp hyK hFK]
  have hexp : Monoid.exponent (K ≃ₐ[F] K) ∣ 2 := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro g
    rw [← hcard]
    exact pow_card_eq_one'
  have hker_idx : χ.ker.index = 2 :=
    (TauCeti.Multiquadratic.ker_index_eq_two_iff_ne_one hexp χ).mpr hχ
  have hker_bot : χ.ker = ⊥ := by
    have hmul := Subgroup.index_mul_card χ.ker
    rw [hker_idx, hcard] at hmul
    have hcard1 : Nat.card χ.ker = 1 := by omega
    exact Subgroup.card_eq_one.mp hcard1
  rw [galCharKF_def, TauCeti.Multiquadratic.eq_charOfIndexTwo_of_ne_one hexp hχ]
  congr 1

/-- The primitive Artin ray class character of `F` associated to `K / F`. -/
noncomputable def primArtinCharKF (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    TauCeti.LFunctions.PrimitiveRayClassCharacter F :=
  @TauCeti.ClassFieldTheory.primitiveArtinCharacter F K _ _ _ _ _
    (isAbelianGalois_F_K hd1 hdsf hθd hFgen hp hyK hFK)
    (galCharKF F K hd1 hdsf hθd hFgen hp hyK hFK)

/-- Definitional unfolding of `primArtinCharKF`. -/
theorem primArtinCharKF_def (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    primArtinCharKF F K hd1 hdsf hθd hFgen hp hyK hFK =
      @TauCeti.ClassFieldTheory.primitiveArtinCharacter F K _ _ _ _ _
        (isAbelianGalois_F_K hd1 hdsf hθd hFgen hp hyK hFK)
        (galCharKF F K hd1 hdsf hθd hFgen hp hyK hFK) :=
  (rfl)

/-- The conductor of `primArtinCharKF` equals `abelianConductor F K`. -/
theorem conductor_primArtinCharKF (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    (primArtinCharKF F K hd1 hdsf hθd hFgen hp hyK hFK).conductor =
      TauCeti.ClassFieldTheory.abelianConductor F K := by
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp hyK hFK
  rw [primArtinCharKF_def]
  exact TauCeti.ClassFieldTheory.conductor_primitiveArtinCharacter_of_injective
    (galCharKF_injective F K hd1 hdsf hθd hFgen hp hyK hFK)

/-- The quadratic Hecke character `χ_{K/F}` as a multiplicative ideal weight on `𝓞 F`. -/
noncomputable def heckeCharKF (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    TauCeti.MultiplicativeIdealWeight F :=
  (primArtinCharKF F K hd1 hdsf hθd hFgen hp hyK hFK).character.toMultiplicativeIdealWeight

/-- Definitional unfolding of `heckeCharKF`. -/
theorem heckeCharKF_def (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp hyK hFK =
      (primArtinCharKF F K hd1 hdsf hθd hFgen hp hyK hFK).character.toMultiplicativeIdealWeight :=
  (rfl)

/-- `heckeCharKF` vanishes on the unique ramified prime `p 𝓞 F`. -/
theorem heckeCharKF_apply_span_p (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {(p : 𝓞 F)}) = 0 := by
  have hp_max := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  have hp_ne_bot : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.out.ne_zero
  let vp : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
    ⟨Ideal.span {(p : 𝓞 F)}, hp_max.isPrime, hp_ne_bot⟩
  have hcond_fin :
      (primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).conductor.finitePart =
        Ideal.span {(p : 𝓞 F)} := by
    rw [conductor_primArtinCharKF]
    exact abelianConductor_finitePart_eq F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  have hsupp : vp ∈ (primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).conductor.support :=
    (TauCeti.GlobalNumberFields.Modulus.mem_support_iff _ vp).mpr (by rw [hcond_fin])
  have hbad : vp ∈ (heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).badPrimes := by
    rw [heckeCharKF_def,
      TauCeti.GlobalNumberFields.RayClassCharacter.badPrimes_toMultiplicativeIdealWeight]
    exact hsupp
  exact TauCeti.MultiplicativeIdealWeight.mem_badPrimes.mp hbad

/-- `heckeCharKF` vanishes on any maximal ideal ramified in `K / F`. -/
theorem heckeCharKF_apply_eq_zero_of_ramified (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (𝔭 : Ideal (𝓞 F)) [𝔭.IsMaximal]
    (hram : ¬ ∀ (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 F) Q) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK 𝔭 = 0 := by
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have : Algebra.IsSeparable F K := inferInstance
  have hdvd : 𝔭 ∣ TauCeti.relDiscr (𝓞 F) (𝓞 K) := by
    rw [TauCeti.dvd_relDiscr_iff_exists_not_isUnramifiedAt]
    push Not at hram
    obtain ⟨Q, hQp, hQo, hQu⟩ := hram
    exact ⟨⟨Q, hQp, hQo⟩, hQu⟩
  rw [relDiscr_eq_span_p hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK] at hdvd
  have heq : 𝔭 = Ideal.span {(p : 𝓞 F)} :=
    ((isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert).eq_of_le ‹𝔭.IsMaximal›.ne_top
      (Ideal.le_of_dvd hdvd)).symm
  rw [heq]
  exact heckeCharKF_apply_span_p F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK

private lemma isUnramifiedAt_of_ncard_primesOver_eq_two {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (𝔭 : Ideal (𝓞 F)) [𝔭.IsMaximal]
    (hsplit : (𝔭.primesOver (𝓞 K)).ncard = 2) :
    ∀ (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 F) Q := by
  classical
  let B := basisHalfGenKF hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  let _ : Module.Free (𝓞 F) (𝓞 K) := Module.Free.of_basis B
  let _ : Module.Finite (𝓞 F) (𝓞 K) := Module.Finite.of_basis B
  have hsum : ∑ q : 𝔭.primesOver (𝓞 K), q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) = 2 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 F) (S := 𝓞 K) (p := 𝔭),
      Module.finrank_eq_card_basis B, Fintype.card_fin]
  have hcard : Fintype.card (𝔭.primesOver (𝓞 K)) = 2 := by
    rw [← ENat.toNat_natCast (Fintype.card (𝔭.primesOver (𝓞 K))), Set.coe_fintypeCard,
      ← Set.ncard_def]
    exact hsplit
  intro Q hQp hQo
  have hpos : ∀ q : 𝔭.primesOver (𝓞 K),
      1 ≤ q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) := fun q ↦ by
    have : q.1.IsPrime := q.2.1
    have : q.1.LiesOver 𝔭 := q.2.2
    exact Nat.mul_pos (Ideal.ramificationIdx_pos (q := q.1) (𝓞 F)) (Ideal.inertiaDeg_pos q.1 (𝓞 F))
  let q0 : 𝔭.primesOver (𝓞 K) := ⟨Q, hQp, hQo⟩
  have hrest : ∑ q ∈ Finset.univ.erase q0,
      q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) ≥ 1 := by
    have hcard_er : (Finset.univ.erase q0).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ q0), Finset.card_univ, hcard]
    calc 1 = ∑ _q ∈ Finset.univ.erase q0, 1 := by simp [hcard_er]
      _ ≤ ∑ q ∈ Finset.univ.erase q0, q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) :=
        Finset.sum_le_sum fun q _ ↦ hpos q
  have hq0_split := Finset.add_sum_erase Finset.univ
    (fun q : 𝔭.primesOver (𝓞 K) ↦ q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F))
    (Finset.mem_univ q0)
  rw [hsum] at hq0_split
  have hmul_le : q0.1.ramificationIdx (𝓞 F) * q0.1.inertiaDeg (𝓞 F) ≤ 1 := by omega
  have hge1 : 1 ≤ q0.1.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos (q := q0.1) (𝓞 F)
  have hdeg_pos : 1 ≤ q0.1.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos q0.1 (𝓞 F)
  have he1 : Q.ramificationIdx (𝓞 F) = 1 := by nlinarith
  exact Ideal.ramificationIdx_eq_one_iff.mp he1

/-- `heckeCharKF` evaluates to `1` on any maximal ideal `𝔭` splitting in `K / F`. -/
theorem heckeCharKF_apply_eq_one_of_splits (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (𝔭 : Ideal (𝓞 F)) [𝔭.IsMaximal]
    (hsplit : (𝔭.primesOver (𝓞 K)).ncard = 2) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK 𝔭 = 1 := by
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  open scoped IsMulCommutative in
  have hur := isUnramifiedAt_of_ncard_primesOver_eq_two hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
    𝔭 hsplit
  rw [heckeCharKF_def, primArtinCharKF_def,
    TauCeti.ClassFieldTheory.primitiveArtinCharacter_weight_apply_of_unramified _ 𝔭 hur]
  have hartin : NumberField.artinSymbol (L := K) 𝔭 hur = 1 := by
    rw [NumberField.artinSymbol_eq_one_iff_ncard_primesOver_eq_finrank]
    rw [finrank_F_K_eq_two hd1 hdsf hθd hFgen hp.out.pos hyK hFK]
    exact hsplit
  have hout : (NumberField.artinSymbol (L := K) 𝔭 hur).out = 1 := by
    open scoped IsMulCommutative in
    have hmk : ConjClasses.mk (NumberField.artinSymbol (L := K) 𝔭 hur).out =
        NumberField.artinSymbol (L := K) 𝔭 hur := Quotient.out_eq' _
    open scoped IsMulCommutative in
    exact ConjClasses.mk_injective (hmk.trans (hartin.trans ConjClasses.one_eq_mk_one))
  rw [hout, map_one]
  rfl

/-- `heckeCharKF` evaluates to `-1` on any maximal ideal `𝔭 ≠ p 𝓞 F` inert in `K / F`. -/
theorem heckeCharKF_apply_eq_neg_one_of_inert (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (𝔭 : Ideal (𝓞 F)) [𝔭.IsMaximal]
    (hne : 𝔭 ≠ Ideal.span {(p : 𝓞 F)}) (hinert : (𝔭.primesOver (𝓞 K)).ncard = 1) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK 𝔭 = -1 := by
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hur : ∀ (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver 𝔭], Algebra.IsUnramifiedAt (𝓞 F) Q := by
    by_contra hnot
    have hdiscr : 𝔭 ∣ TauCeti.relDiscr (𝓞 F) (𝓞 K) := by
      rw [TauCeti.dvd_relDiscr_iff_exists_not_isUnramifiedAt]
      push Not at hnot
      obtain ⟨Q, hQp, hQo, hQu⟩ := hnot
      exact ⟨⟨Q, hQp, hQo⟩, hQu⟩
    rw [relDiscr_eq_span_p hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK] at hdiscr
    exact hne (((isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert).eq_of_le ‹𝔭.IsMaximal›.ne_top
      (Ideal.le_of_dvd hdiscr)).symm)
  rw [heckeCharKF_def, primArtinCharKF_def,
    TauCeti.ClassFieldTheory.primitiveArtinCharacter_weight_apply_of_unramified _ 𝔭 hur]
  have hartin_ne : NumberField.artinSymbol (L := K) 𝔭 hur ≠ 1 := by
    rw [ne_eq, NumberField.artinSymbol_eq_one_iff_ncard_primesOver_eq_finrank,
      finrank_F_K_eq_two hd1 hdsf hθd hFgen hp.out.pos hyK hFK, hinert]
    norm_num
  have hout_ne : (NumberField.artinSymbol (L := K) 𝔭 hur).out ≠ 1 := by
    intro h1
    apply hartin_ne
    have hmk : ConjClasses.mk (NumberField.artinSymbol (L := K) 𝔭 hur).out =
        NumberField.artinSymbol (L := K) 𝔭 hur := Quotient.out_eq' _
    rw [← hmk, h1, ← ConjClasses.one_eq_mk_one]
  rw [galCharKF_apply_of_ne_one _ _ _ _ _ _ _ _ _ hout_ne]
  simp

/-- Complete prime evaluation of `heckeCharKF` (`0` if ramified, `1` if split, `-1` if inert). -/
theorem heckeCharKF_apply_prime (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (𝔭 : Ideal (𝓞 F)) [𝔭.IsMaximal] :
    (𝔭 = Ideal.span {(p : 𝓞 F)} →
      heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK 𝔭 = 0) ∧
    ((𝔭.primesOver (𝓞 K)).ncard = 2 →
      heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK 𝔭 = 1) ∧
    (𝔭 ≠ Ideal.span {(p : 𝓞 F)} → (𝔭.primesOver (𝓞 K)).ncard = 1 →
      heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK 𝔭 = -1) :=
  ⟨fun h ↦ h ▸ heckeCharKF_apply_span_p F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK,
   fun h ↦ heckeCharKF_apply_eq_one_of_splits F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK 𝔭 h,
   fun h1 h2 ↦
     heckeCharKF_apply_eq_neg_one_of_inert F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK 𝔭 h1 h2⟩

/-- On any nonzero integral ideal of `𝓞 F` not divisible by `p 𝓞 F`, `heckeCharKF` equals `1` or
`-1`. -/
theorem heckeCharKF_apply_eq_one_or_neg_one (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {I : Ideal (𝓞 F)} (hI0 : I ≠ ⊥)
    (hIp : ¬ Ideal.span {(p : 𝓞 F)} ∣ I) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK I = 1 ∨
      heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK I = -1 := by
  let _ : IsAbelianGalois F K := isAbelianGalois_F_K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hrel := relDiscr_eq_span_p hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI0
  | h₂ u hu => exact Or.inl (by rw [Ideal.isUnit_iff.mp hu, ← Ideal.one_eq_top, map_one])
  | h₃ J 𝔭 hJ0 h𝔭 ih =>
    have h𝔭_ne_bot : 𝔭 ≠ ⊥ := h𝔭.ne_zero
    have h𝔭_isPrime : 𝔭.IsPrime := Ideal.isPrime_of_prime h𝔭
    have : 𝔭.IsMaximal := Ring.DimensionLEOne.maximalOfPrime h𝔭_ne_bot h𝔭_isPrime
    have hJp : ¬ Ideal.span {(p : 𝓞 F)} ∣ J := fun h ↦ hIp (dvd_trans h (dvd_mul_left J 𝔭))
    have h𝔭p : 𝔭 ≠ Ideal.span {(p : 𝓞 F)} := fun heq ↦
      hIp (heq ▸ dvd_mul_right 𝔭 J)
    have hur : ∀ (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver 𝔭],
        Algebra.IsUnramifiedAt (𝓞 F) Q := by
      by_contra hnot
      have hdvd : 𝔭 ∣ TauCeti.relDiscr (𝓞 F) (𝓞 K) := by
        rw [TauCeti.dvd_relDiscr_iff_exists_not_isUnramifiedAt]
        push Not at hnot
        obtain ⟨Q, hQp, hQo, hQu⟩ := hnot
        exact ⟨⟨Q, hQp, hQo⟩, hQu⟩
      rw [hrel] at hdvd
      exact h𝔭p (((isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert).eq_of_le
        ‹𝔭.IsMaximal›.ne_top (Ideal.le_of_dvd hdvd)).symm)
    have h𝔭_val :
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK 𝔭 = 1 ∨
          heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK 𝔭 = -1 := by
      rw [heckeCharKF_def, primArtinCharKF_def,
        TauCeti.ClassFieldTheory.primitiveArtinCharacter_weight_apply_of_unramified _ 𝔭 hur]
      by_cases hσ : (NumberField.artinSymbol (L := K) 𝔭 hur).out = 1
      · left; rw [hσ, map_one]; rfl
      · right; rw [galCharKF_apply_of_ne_one _ _ _ _ _ _ _ _ _ hσ]; simp
    rw [map_mul]
    rcases ih hJ0 hJp with hJ1 | hJ1 <;> rcases h𝔭_val with hP1 | hP1 <;>
      simp [hJ1, hP1]

/-- **Remark `mult_ideal_by_unit`**: multiplying an ideal of `𝓞 F` by `(u)` for a unit `u : (𝓞 F)ˣ`
leaves the ideal and its `heckeCharKF` value unchanged. -/
theorem heckeCharKF_span_unit_mul (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (u : (𝓞 F)ˣ) (𝔞 : Ideal (𝓞 F)) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp hyK hFK (Ideal.span {(u : 𝓞 F)} * 𝔞) =
      heckeCharKF F K hd1 hdsf hθd hFgen hp hyK hFK 𝔞 := by
  rw [Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.top_mul]

/-- Multiplying a principal generator `x : 𝓞 F` by a unit `u : (𝓞 F)ˣ` preserves `heckeCharKF`. -/
theorem heckeCharKF_span_singleton_mul_unit (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} (hp : 0 < p) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) (u : (𝓞 F)ˣ) (x : 𝓞 F) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp hyK hFK (Ideal.span {(u : 𝓞 F) * x}) =
      heckeCharKF F K hd1 hdsf hθd hFgen hp hyK hFK (Ideal.span {x}) := by
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact heckeCharKF_span_unit_mul F K hd1 hdsf hθd hFgen hp hyK hFK u (Ideal.span {x})

/-- Ray-class invariance of `heckeCharKF` on totally positive integers congruent modulo `p 𝓞 F`. -/
theorem heckeCharKF_span_eq_of_sub_mem_of_isTotallyPositive (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {x y : 𝓞 F}
    (hx_pos : NumberField.IsTotallyPositive (x : F))
    (hy_pos : NumberField.IsTotallyPositive (y : F))
    (hcong : x - y ∈ Ideal.span {(p : 𝓞 F)}) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {x}) =
      heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {y}) := by
  let _ : IsTotallyReal F := isTotallyReal_F hd1 hdsf hθd hFgen
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have hlt := NumberField.isTotallyPositive_iff.mp hx_pos w₀ (IsTotallyReal.isReal w₀)
    simp [h0] at hlt
  have hy0 : y ≠ 0 := fun h0 ↦ by
    have hlt := NumberField.isTotallyPositive_iff.mp hy_pos w₀ (IsTotallyReal.isReal w₀)
    simp [h0] at hlt
  let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hcond_fin : ψ.conductor.finitePart = Ideal.span {(p : 𝓞 F)} := by
    dsimp only [ψ]
    rw [conductor_primArtinCharKF]
    exact abelianConductor_finitePart_eq F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  have hp_max := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  have hp_ne_bot : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.out.ne_zero
  let vp : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
    ⟨Ideal.span {(p : 𝓞 F)}, hp_max.isPrime, hp_ne_bot⟩
  have hvp_supp : vp ∈ ψ.conductor.support :=
    (TauCeti.GlobalNumberFields.Modulus.mem_support_iff _ vp).mpr (by rw [hcond_fin])
  by_cases hxp : x ∈ Ideal.span {(p : 𝓞 F)}
  · have hyp : y ∈ Ideal.span {(p : 𝓞 F)} := by
      simpa using sub_mem hxp hcong
    have hx_not : ¬ Ideal.IsPrimeTo (Ideal.span {x}) ψ.conductor.support := fun hg ↦
      (Ideal.isPrimeTo_iff.mp hg).2 vp hvp_supp (Ideal.dvd_span_singleton.mpr hxp)
    have hy_not : ¬ Ideal.IsPrimeTo (Ideal.span {y}) ψ.conductor.support := fun hg ↦
      (Ideal.isPrimeTo_iff.mp hg).2 vp hvp_supp (Ideal.dvd_span_singleton.mpr hyp)
    have hx_val :
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {x}) = 0 := by
      open TauCeti.GlobalNumberFields in
      rw [heckeCharKF_def, RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
        _ hx_not]
    have hy_val :
        heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {y}) = 0 := by
      open TauCeti.GlobalNumberFields in
      rw [heckeCharKF_def, RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo
        _ hy_not]
    rw [hx_val, hy_val]
  · have hyp : y ∉ Ideal.span {(p : 𝓞 F)} := fun hy_mem ↦
      hxp (by simpa using add_mem hcong hy_mem)
    have hprime_span : ∀ z : 𝓞 F, z ≠ 0 → z ∉ Ideal.span {(p : 𝓞 F)} →
        Ideal.IsPrimeTo (Ideal.span {z}) ψ.conductor.support := by
      intro z hz0 hzp
      rw [Ideal.isPrimeTo_iff]
      refine ⟨by simpa [Ideal.span_singleton_eq_bot] using hz0, fun v hv hvdvd ↦ ?_⟩
      have hv_eq : v.asIdeal = Ideal.span {(p : 𝓞 F)} := by
        have hdvd := (TauCeti.GlobalNumberFields.Modulus.mem_support_iff _ v).mp hv
        rw [hcond_fin] at hdvd
        exact (hp_max.eq_of_le v.isMaximal.ne_top (Ideal.le_of_dvd hdvd)).symm
      exact hzp (hv_eq ▸ Ideal.dvd_span_singleton.mp hvdvd)
    have hx_good := hprime_span x hx0 hxp
    have hy_good := hprime_span y hy0 hyp
    have hcop_span : ∀ z : 𝓞 F, z ≠ 0 → z ∉ Ideal.span {(p : 𝓞 F)} →
        ψ.conductor.IsCoprimeTo (Ideal.span {z}) := by
      intro z hz0 hzp
      rw [TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff]
      refine ⟨by simpa [Ideal.span_singleton_eq_bot] using hz0, fun v hv hvdvd ↦ ?_⟩
      have hv_eq : v.asIdeal = Ideal.span {(p : 𝓞 F)} := by
        have hdvd := (TauCeti.GlobalNumberFields.Modulus.mem_support_iff _ v).mp hv
        rw [hcond_fin] at hdvd
        exact (hp_max.eq_of_le v.isMaximal.ne_top (Ideal.le_of_dvd hdvd)).symm
      exact hzp (hv_eq ▸ Ideal.dvd_span_singleton.mp hvdvd)
    let Ix : TauCeti.GlobalNumberFields.integralIdealsPrimeTo ψ.conductor :=
      ⟨Ideal.span {x},
        TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo.mpr (hcop_span x hx0 hxp)⟩
    let Iy : TauCeti.GlobalNumberFields.integralIdealsPrimeTo ψ.conductor :=
      ⟨Ideal.span {y},
        TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo.mpr (hcop_span y hy0 hyp)⟩
    obtain ⟨xu, hxu_val, hx_class⟩ :=
      TauCeti.GlobalNumberFields.exists_idealClass_eq_principalRayClass (J := Ix) rfl
    obtain ⟨yu, hyu_val, hy_class⟩ :=
      TauCeti.GlobalNumberFields.exists_idealClass_eq_principalRayClass (J := Iy) rfl
    have hcongr : TauCeti.GlobalNumberFields.IsCongrOne ψ.conductor ((xu * yu⁻¹ : _) : Fˣ) := by
      rw [TauCeti.GlobalNumberFields.isCongrOne_iff]
      refine ⟨fun v hv ↦ ?_, fun w _ ↦ ?_⟩
      · have hv_eq : v.asIdeal = Ideal.span {(p : 𝓞 F)} := by
          rw [hcond_fin] at hv
          exact (hp_max.eq_of_le v.isMaximal.ne_top (Ideal.le_of_dvd hv)).symm
        have hexp1 : ψ.conductor.exponent v = 1 := by
          rw [TauCeti.GlobalNumberFields.Modulus.exponent_eq_multiplicity, hcond_fin, ← hv_eq]
          exact multiplicity_self (.of_prime_left v.prime v.ne_bot)
        have hsub_val : (((xu * yu⁻¹ : _) : Fˣ) : F) - 1 =
            algebraMap (𝓞 F) F (x - y) / algebraMap (𝓞 F) F y := by
          simp only [Subgroup.coe_mul, Units.val_mul, Units.val_inv_eq_inv_val, Subgroup.coe_inv,
            hxu_val, hyu_val, map_sub, RingOfIntegers.coe_eq_algebraMap]
          have hyF0 : (algebraMap (𝓞 F) F y) ≠ 0 :=
            (FaithfulSMul.algebraMap_injective (𝓞 F) F).ne hy0
          field_simp
        have hy_val : v.valuation F (algebraMap (𝓞 F) F y) = 1 := by
          rw [v.valuation_of_algebraMap, v.intValuation_eq_one_iff, hv_eq]
          exact hyp
        have hdiff_val : v.valuation F (algebraMap (𝓞 F) F (x - y)) ≤ WithZero.exp (-1) := by
          rw [v.valuation_of_algebraMap]
          simpa [hv_eq] using (v.intValuation_le_pow_iff_mem (x - y) 1).mpr
            (by rw [pow_one, hv_eq]; exact hcong)
        rw [hsub_val, map_div₀, hy_val, div_one, hexp1, Nat.cast_one]
        exact hdiff_val
      · have hpos_div : NumberField.IsTotallyPositive ((((xu * yu⁻¹ : _) : Fˣ) : F)) := by
          have heq : ((((xu * yu⁻¹ : _) : Fˣ) : F)) = (x : F) * (y : F)⁻¹ := by
            simp [hxu_val, hyu_val]
          rw [heq]
          exact hx_pos.mul hy_pos.inv
        exact NumberField.isTotallyPositive_iff.mp hpos_div w.1 w.2
    have hpr_eq : TauCeti.GlobalNumberFields.principalRayClass ψ.conductor xu =
        TauCeti.GlobalNumberFields.principalRayClass ψ.conductor yu := by
      apply eq_of_mul_inv_eq_one
      rw [← map_inv, ← map_mul]
      exact TauCeti.GlobalNumberFields.principalRayClass_eq_one_of_isCongrOne hcongr
    have hon : ψ.character.onIdeals Ix = ψ.character.onIdeals Iy := by
      rw [TauCeti.GlobalNumberFields.RayClassCharacter.onIdeals_apply,
        TauCeti.GlobalNumberFields.RayClassCharacter.onIdeals_apply,
        hx_class, hy_class, hpr_eq]
    rw [heckeCharKF_def,
      TauCeti.GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
        ψ.character hx_good,
      TauCeti.GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
        ψ.character hy_good]
    exact congrArg Units.val hon

end HeckeChar

end Papers.arxiv_2309_04066
