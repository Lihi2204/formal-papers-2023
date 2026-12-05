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

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2309_04066.Discriminant
public import Papers.arxiv_2309_04066.ShintaniSet

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Conductor
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact

/-!
# Multiplicative Generators, Rational Generating Series, and Alternating Hecke Evaluation

Formalization of the multiplicative generator $\rho_{F,p} = a + b \theta_F$, rational generating
series $X_{F,p}(z)$ and $Y_{F,p}(z)$ (Eqs. (3)–(6)), Shintani coset coordinates $\tilde{x}_i(m),
\tilde{y}_i(m), x_i(m), y_i(m)$ (Eq. `tilde_defns`), coset bijection, and alternating Hecke
character evaluation $\chi_{K/F}((\tilde{x}_i(m) + \tilde{y}_i(m)\varepsilon_F) p\mathcal{O}_F)
= (-1)^m$ in Sections 1 and 3 of Elizabeth Athaide, Emma Cardwell, and Christina Thompson,
*Class Number Formulas for Certain Biquadratic Fields* (arXiv:2309.04066v1).

## Main declarations

- `rhoElem`, `rhoElem_def`, `coe_rhoElem`, `IsMulGenQuotSpanP`, `isMulGenQuotSpanP_def`,
  `exists_isMulGenQuotSpanP`, `isMulGenQuotSpanP_of_orderOf_eq`, `powRhoEquivNonzero`:
  generator $\rho_{F,p} = a + b \theta_F$ of $(\mathcal{O}_F / p\mathcal{O}_F)^\times$ and
  bijection $m \mapsto \bar{\rho}^m$ on $\{1, \dots, p^2 - 1\}$.
- `coeffC`, `coeffD`, `rhoElem_sq_sub_mul_add_eq_zero`, `genSeriesDenom`,
  `constantCoeff_genSeriesDenom`, `genSeriesX`, `genSeriesY`, `seqX`, `seqY`, `coeff_genSeriesX`,
  `coeff_genSeriesY`, `seqX_succ`, `seqY_succ`, `rhoElem_pow_eq_seq`, `genSeriesX_eq_system`,
  `genSeriesY_eq_system`: recurrences and generating series for $\rho^m = x(m) + y(m)\theta_F$.
- `fractIoc`, `fractIoc_mem_Ioc`, `sub_fractIoc_mem_range_intCast`, `fractIoc_eq_iff`,
  `fractIoc_add_intCast`, `fractIoc_eq_self_of_mem_Ioc`, `tildeX`, `tildeY`, `tildeSubX`,
  `tildeSubY`, `subSeqX`, `subSeqY`, `exists_intCast_eq_subSeqX`, `exists_intCast_eq_subSeqY`,
  `cosetElem`, `shintaniCoord₁_cosetElem`, `shintaniCoord₂_cosetElem`, `shintaniProj_cosetElem`,
  `cosetElem_eq_zero_add_kappaElem`, `cosetElemEquivNonKer`: Shintani coset parametrization and
  bijection onto $R_{F,p} \setminus \ker(\pi)$.
- `heckeCharKF_span_eq_neg_one_pow`, `isTotallyPositive_mul_cosetElem`,
  `heckeCharKF_span_mul_cosetElem`, `sum_neg_one_pow_Icc_sq_sub_one`: alternating character
  evaluation $(-1)^m$ and constant-term cancellation.

## Source correspondence

- Eqs. (3)–(6) in Section 1 (lines 79–96) and Section 3 (lines 448–569) of
  `ATHAIDE_CARDWELL_THOMPSON.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_04066

open NumberField Module
open scoped NumberField nonZeroDivisors

/-! ### 1. Generator `ρ_{F,p}`, invariants `C_{F,p}`, `D_{F,p}`, and generating series -/

section GeneratorAndSeries

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))

/-- The algebraic integer `ρ_{F,p} = a + b * θ_F ∈ 𝓞 F`. -/
noncomputable def rhoElem (a b : ℤ) : 𝓞 F := (a : 𝓞 F) + (b : 𝓞 F) * thetaF hd1 hdsf hθd
/-- Definitional unfolding of `rhoElem`. -/
theorem rhoElem_def (a b : ℤ) :
    rhoElem hd1 hdsf hθd a b = (a : 𝓞 F) + (b : 𝓞 F) * thetaF hd1 hdsf hθd := (rfl)
/-- Coercion of `rhoElem` to `F`. -/
@[simp] theorem coe_rhoElem (a b : ℤ) :
    ((rhoElem hd1 hdsf hθd a b : 𝓞 F) : F) = (a : F) + (b : F) * (thetaF hd1 hdsf hθd : F) := by
  simp [rhoElem_def]

/-- Predicate asserting that `rhoElem a b` generates `(𝓞 F ⧸ p 𝓞 F)ˣ`. -/
def IsMulGenQuotSpanP (p : ℕ) (a b : ℤ) : Prop :=
  ∃ u : (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)})ˣ,
    (u : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) =
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) (rhoElem hd1 hdsf hθd a b) ∧
    Subgroup.zpowers u = ⊤
/-- Definitional characterization of `IsMulGenQuotSpanP`. -/
theorem isMulGenQuotSpanP_def (p : ℕ) (a b : ℤ) :
    IsMulGenQuotSpanP hd1 hdsf hθd p a b ↔
      ∃ u : (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)})ˣ,
        (u : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) =
          Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) (rhoElem hd1 hdsf hθd a b) ∧
        Subgroup.zpowers u = ⊤ := Iff.rfl

private lemma card_units_quotSpanP (hd1 : 1 < d) (hdsf : Squarefree d) (hθd : (θd : F) ^ 2 = d)
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hpinert : legendreSym p d = -1) : Nat.card (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)})ˣ = p ^ 2 - 1 := by
  classical
  have _ := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  let _ : Field (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := Ideal.Quotient.field _
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : Finite (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := finite_quotient_span_p hd1 hdsf hθd hFgen p
  let _ : Fintype (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
    card_quotient_span_p hd1 hdsf hθd hFgen p]

/-- Existence of a multiplicative generator `a + b * θ_F` of `(𝓞 F ⧸ p 𝓞 F)ˣ`. -/
theorem exists_isMulGenQuotSpanP (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) {p : ℕ}
    [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1) :
    ∃ a b : ℤ, IsMulGenQuotSpanP hd1 hdsf hθd p a b := by
  have _ := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  let _ : Field (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := Ideal.Quotient.field _
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : Finite (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := finite_quotient_span_p hd1 hdsf hθd hFgen p
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)})ˣ)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)})
  let a := (basisThetaF hd1 hdsf hθd hFgen).repr z 0
  let b := (basisThetaF hd1 hdsf hθd hFgen).repr z 1
  have hz_eq : z = rhoElem hd1 hdsf hθd a b := by
    have hsum := (basisThetaF hd1 hdsf hθd hFgen).sum_repr z
    rw [Fin.sum_univ_two, basisThetaF_zero, basisThetaF_one, zsmul_eq_mul, zsmul_eq_mul,
      mul_one] at hsum
    exact hsum.symm
  exact ⟨a, b, u, by rw [← hz, hz_eq], eq_top_iff.mpr fun x _ ↦ hu x⟩

/-- Order criterion for `IsMulGenQuotSpanP`: order `p ^ 2 - 1` in `𝓞 F ⧸ p 𝓞 F` suffices. -/
theorem isMulGenQuotSpanP_of_orderOf_eq (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) {p : ℕ}
    [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1) {a b : ℤ}
    (hord : orderOf (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) (rhoElem hd1 hdsf hθd a b)) =
      p ^ 2 - 1) : IsMulGenQuotSpanP hd1 hdsf hθd p a b := by
  have _ := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  let _ : Field (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := Ideal.Quotient.field _
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : Finite (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := finite_quotient_span_p hd1 hdsf hθd hFgen p
  let x := Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) (rhoElem hd1 hdsf hθd a b)
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have hz : orderOf x = 0 := h0 ▸ orderOf_zero _
    have hord' : orderOf x = p ^ 2 - 1 := hord
    have : 1 < p ^ 2 := by nlinarith
    omega
  let u : (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)})ˣ := Units.mk0 x hx0
  have hu_ord : orderOf u = p ^ 2 - 1 := (orderOf_units (y := u)).symm.trans hord
  refine ⟨u, rfl, Subgroup.eq_top_of_card_eq _ ?_⟩
  rw [Nat.card_zpowers, hu_ord, card_units_quotSpanP hd1 hdsf hθd hFgen hp7 hpinert]

/-- Powers `m ↦ (ρ mod p) ^ m` give a bijection
`Icc 1 (p ^ 2 - 1) ≃ {q : 𝓞 F ⧸ p 𝓞 F // q ≠ 0}`. -/
noncomputable def powRhoEquivNonzero (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) {p : ℕ}
    [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1) {a b : ℤ}
    (hgen : IsMulGenQuotSpanP hd1 hdsf hθd p a b) :
    Finset.Icc 1 (p ^ 2 - 1) ≃ {q : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)} // q ≠ 0} := by
  have _ := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  let _ : Field (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := Ideal.Quotient.field _
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : Finite (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := finite_quotient_span_p hd1 hdsf hθd hFgen p
  let u := Classical.choose hgen
  have hu : (u : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) =
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) (rhoElem hd1 hdsf hθd a b) ∧
      Subgroup.zpowers u = ⊤ := Classical.choose_spec hgen
  have hord : orderOf u = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun x ↦ hu.2 ▸ Subgroup.mem_top x),
      card_units_quotSpanP hd1 hdsf hθd hFgen hp7 hpinert]
  let f : Finset.Icc 1 (p ^ 2 - 1) → {q : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)} // q ≠ 0} := fun m ↦
    ⟨Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) (rhoElem hd1 hdsf hθd a b) ^ (m : ℕ), by
      rw [← hu.1, ← Units.val_pow_eq_pow_val]; exact (u ^ (m : ℕ)).ne_zero⟩
  have hinj_le : ∀ {m₁ m₂ : Finset.Icc 1 (p ^ 2 - 1)},
      f m₁ = f m₂ → (m₁ : ℕ) ≤ (m₂ : ℕ) → m₁ = m₂ := by
    intro m₁ m₂ heq hle
    let n₁ : ℕ := m₁.1
    let n₂ : ℕ := m₂.1
    have hu_eq : u ^ n₁ = u ^ n₂ := Units.ext (by
      simpa [f, hu.1, n₁, n₂] using congrArg Subtype.val heq)
    have hpow1 : u ^ (n₂ - n₁) = 1 :=
      mul_right_cancel (b := u ^ n₁)
        (by rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hu_eq])
    have hdvd : p ^ 2 - 1 ∣ n₂ - n₁ := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
    have h1 := Finset.mem_Icc.mp m₁.2; have h2 := Finset.mem_Icc.mp m₂.2
    have hzero := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Subtype.ext (by omega)
  have hinj : Function.Injective f := fun m₁ m₂ heq ↦
    if hle : (m₁ : ℕ) ≤ (m₂ : ℕ) then hinj_le heq hle
    else (hinj_le heq.symm (Nat.le_of_not_ge hle)).symm
  have hbij : Function.Bijective f := by
    classical
    let _ : Fintype (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩
    have hsub := Fintype.card_subtype_compl (fun q : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)} ↦ q = 0)
    have hcard0 : Fintype.card {q : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)} // q = 0} = 1 :=
      Fintype.card_unique
    have hcardQ : Fintype.card (𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) = p ^ 2 := by
      rw [← Nat.card_eq_fintype_card, card_quotient_span_p hd1 hdsf hθd hFgen p]
    have hcard_ne : Fintype.card {q : 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)} // q ≠ 0} = p ^ 2 - 1 := by
      rw [(Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)).trans hsub, hcardQ,
        hcard0]
    rw [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel, hcard_ne]
  exact Equiv.ofBijective f hbij

/-- Evaluation of `powRhoEquivNonzero`. -/
@[simp] theorem powRhoEquivNonzero_apply (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) {p : ℕ}
    [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1) {a b : ℤ}
    (hgen : IsMulGenQuotSpanP hd1 hdsf hθd p a b) (m : Finset.Icc 1 (p ^ 2 - 1)) :
    (powRhoEquivNonzero hd1 hdsf hθd hFgen hp7 hpinert hgen m :
        𝓞 F ⧸ Ideal.span {(p : 𝓞 F)}) =
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) (rhoElem hd1 hdsf hθd a b) ^ (m : ℕ) := by
  have _ := hp
  simp only [powRhoEquivNonzero, Equiv.ofBijective_apply]

/-- The invariant `C_{F,p} = a ^ 2 + a * b * Tr(θ_F) + N(θ_F) * b ^ 2`. -/
noncomputable def coeffC (a b : ℤ) : ℤ :=
  a ^ 2 + a * b * trThetaF hd1 hdsf hθd + normThetaF hd1 hdsf hθd * b ^ 2
/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (a b : ℤ) : coeffC hd1 hdsf hθd a b =
    a ^ 2 + a * b * trThetaF hd1 hdsf hθd + normThetaF hd1 hdsf hθd * b ^ 2 := (rfl)
/-- The invariant `D_{F,p} = 2 * a + b * Tr(θ_F)`. -/
noncomputable def coeffD (a b : ℤ) : ℤ := 2 * a + b * trThetaF hd1 hdsf hθd
/-- Definitional unfolding of `coeffD`. -/
theorem coeffD_def (a b : ℤ) :
    coeffD hd1 hdsf hθd a b = 2 * a + b * trThetaF hd1 hdsf hθd := (rfl)

/-- Quadratic characteristic relation `ρ ^ 2 - D_{F,p} * ρ + C_{F,p} = 0`. -/
theorem rhoElem_sq_sub_mul_add_eq_zero (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (a b : ℤ) :
    (rhoElem hd1 hdsf hθd a b) ^ 2 - (coeffD hd1 hdsf hθd a b : 𝓞 F) * rhoElem hd1 hdsf hθd a b +
      (coeffC hd1 hdsf hθd a b : 𝓞 F) = 0 := by
  have hsq := thetaF_sq hd1 hdsf hθd hFgen
  rw [rhoElem_def, coeffC_def, coeffD_def]
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat] at hsq ⊢
  linear_combination (b : 𝓞 F) ^ 2 * hsq

/-- Denominator power series `C_{F,p} X ^ 2 - D_{F,p} X + 1` of `X_{F,p}` and `Y_{F,p}`. -/
noncomputable def genSeriesDenom (a b : ℤ) : PowerSeries ℚ :=
  PowerSeries.C (coeffC hd1 hdsf hθd a b : ℚ) * PowerSeries.X ^ 2 -
    PowerSeries.C (coeffD hd1 hdsf hθd a b : ℚ) * PowerSeries.X + 1
/-- Definitional unfolding of `genSeriesDenom`. -/
theorem genSeriesDenom_def (a b : ℤ) : genSeriesDenom hd1 hdsf hθd a b =
    PowerSeries.C (coeffC hd1 hdsf hθd a b : ℚ) * PowerSeries.X ^ 2 -
      PowerSeries.C (coeffD hd1 hdsf hθd a b : ℚ) * PowerSeries.X + 1 := (rfl)
/-- The constant coefficient of `genSeriesDenom` is `1`. -/
@[simp] theorem constantCoeff_genSeriesDenom (a b : ℤ) :
    PowerSeries.constantCoeff (genSeriesDenom hd1 hdsf hθd a b) = 1 := by
  rw [genSeriesDenom_def]; simp

/-- Rational generating power series `X_{F,p}(z)`. -/
noncomputable def genSeriesX (a b : ℤ) : PowerSeries ℚ :=
  (PowerSeries.C (a : ℚ) * PowerSeries.X -
      PowerSeries.C (coeffC hd1 hdsf hθd a b : ℚ) * PowerSeries.X ^ 2) *
    (genSeriesDenom hd1 hdsf hθd a b)⁻¹
/-- Definitional unfolding of `genSeriesX`. -/
theorem genSeriesX_def (a b : ℤ) : genSeriesX hd1 hdsf hθd a b =
    (PowerSeries.C (a : ℚ) * PowerSeries.X -
        PowerSeries.C (coeffC hd1 hdsf hθd a b : ℚ) * PowerSeries.X ^ 2) *
      (genSeriesDenom hd1 hdsf hθd a b)⁻¹ := (rfl)
/-- Rational generating power series `Y_{F,p}(z)`. -/
noncomputable def genSeriesY (a b : ℤ) : PowerSeries ℚ :=
  (PowerSeries.C (b : ℚ) * PowerSeries.X) * (genSeriesDenom hd1 hdsf hθd a b)⁻¹
/-- Definitional unfolding of `genSeriesY`. -/
theorem genSeriesY_def (a b : ℤ) : genSeriesY hd1 hdsf hθd a b =
    (PowerSeries.C (b : ℚ) * PowerSeries.X) * (genSeriesDenom hd1 hdsf hθd a b)⁻¹ := (rfl)

private def seqPair (T N a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (a, b)
  | m + 2 =>
      let p := seqPair T N a b (m + 1)
      (a * p.1 - N * b * p.2, b * p.1 + (a + T * b) * p.2)

/-- Integer coefficient sequence `x(m)` of `X_{F,p}(z)` (with `x(0) = 0`). -/
noncomputable def seqX (a b : ℤ) (m : ℕ) : ℤ :=
  (seqPair (trThetaF hd1 hdsf hθd) (normThetaF hd1 hdsf hθd) a b m).1
/-- Integer coefficient sequence `y(m)` of `Y_{F,p}(z)` (with `y(0) = 0`). -/
noncomputable def seqY (a b : ℤ) (m : ℕ) : ℤ :=
  (seqPair (trThetaF hd1 hdsf hθd) (normThetaF hd1 hdsf hθd) a b m).2
/-- `seqX a b 0 = 0`. -/
@[simp] theorem seqX_zero (a b : ℤ) : seqX hd1 hdsf hθd a b 0 = 0 := by rfl
/-- `seqY a b 0 = 0`. -/
@[simp] theorem seqY_zero (a b : ℤ) : seqY hd1 hdsf hθd a b 0 = 0 := by rfl
/-- `seqX a b 1 = a`. -/
@[simp] theorem seqX_one (a b : ℤ) : seqX hd1 hdsf hθd a b 1 = a := by rfl
/-- `seqY a b 1 = b`. -/
@[simp] theorem seqY_one (a b : ℤ) : seqY hd1 hdsf hθd a b 1 = b := by rfl

/-- First-order recurrence for `seqX`: `x(m + 1) = a * x(m) - N(θ_F) * b * y(m)` for `1 ≤ m`. -/
theorem seqX_succ (a b : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    seqX hd1 hdsf hθd a b (m + 1) =
      a * seqX hd1 hdsf hθd a b m - normThetaF hd1 hdsf hθd * b * seqY hd1 hdsf hθd a b m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rfl

/-- First-order recurrence for `seqY`: `y(m + 1) = b * x(m) + (a + Tr(θ_F) * b) * y(m)`. -/
theorem seqY_succ (a b : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    seqY hd1 hdsf hθd a b (m + 1) =
      b * seqX hd1 hdsf hθd a b m +
        (a + trThetaF hd1 hdsf hθd * b) * seqY hd1 hdsf hθd a b m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rfl

/-- Power expansion `ρ ^ m = x(m) + y(m) * θ_F` for all `1 ≤ m`. -/
theorem rhoElem_pow_eq_seq (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (a b : ℤ) {m : ℕ}
    (hm : 1 ≤ m) :
    (rhoElem hd1 hdsf hθd a b) ^ m =
      (seqX hd1 hdsf hθd a b m : 𝓞 F) +
        (seqY hd1 hdsf hθd a b m : 𝓞 F) * thetaF hd1 hdsf hθd := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero => simp [rhoElem_def]
  | succ k ih =>
    have hsq := thetaF_sq hd1 hdsf hθd hFgen
    rw [pow_succ, ih, rhoElem_def, seqX_succ hd1 hdsf hθd a b (m := k + 1) (Nat.succ_pos k),
      seqY_succ hd1 hdsf hθd a b (m := k + 1) (Nat.succ_pos k)]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_add, Int.cast_sub, Int.cast_mul] at hsq ⊢
    linear_combination (seqY hd1 hdsf hθd a b (k + 1) : 𝓞 F) * (b : 𝓞 F) * hsq

private lemma coeff_succ_X_mul (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * p) = PowerSeries.coeff n p := by
  have h := PowerSeries.coeff_X_pow_mul p 1 n; rwa [pow_one] at h

private lemma mk_seq_system_and_eq (a b : ℤ) :
    let SX : PowerSeries ℚ := PowerSeries.mk (fun m ↦ (seqX hd1 hdsf hθd a b m : ℚ))
    let SY : PowerSeries ℚ := PowerSeries.mk (fun m ↦ (seqY hd1 hdsf hθd a b m : ℚ))
    (SX = PowerSeries.X * (PowerSeries.C (a : ℚ) * SX -
        PowerSeries.C ((normThetaF hd1 hdsf hθd * b : ℤ) : ℚ) * SY) +
        PowerSeries.C (a : ℚ) * PowerSeries.X) ∧
    (SY = PowerSeries.X * (PowerSeries.C (b : ℚ) * SX +
        PowerSeries.C ((a + trThetaF hd1 hdsf hθd * b : ℤ) : ℚ) * SY) +
        PowerSeries.C (b : ℚ) * PowerSeries.X) ∧
    SX = genSeriesX hd1 hdsf hθd a b ∧ SY = genSeriesY hd1 hdsf hθd a b := by
  let T := trThetaF hd1 hdsf hθd; let N := normThetaF hd1 hdsf hθd
  let SX : PowerSeries ℚ := PowerSeries.mk (fun m ↦ (seqX hd1 hdsf hθd a b m : ℚ))
  let SY : PowerSeries ℚ := PowerSeries.mk (fun m ↦ (seqY hd1 hdsf hθd a b m : ℚ))
  have hXsys : SX = PowerSeries.X * (PowerSeries.C (a : ℚ) * SX -
      PowerSeries.C ((N * b : ℤ) : ℚ) * SY) + PowerSeries.C (a : ℚ) * PowerSeries.X := by
    ext m; cases m with
    | zero => simp [SX]
    | succ m => cases m with
      | zero => simp [SX, SY]
      | succ m =>
        have hr := seqX_succ hd1 hdsf hθd a b (m := m + 1) (Nat.succ_pos m)
        simp only [SX, SY, map_add, map_sub, coeff_succ_X_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_mk, PowerSeries.coeff_X, show m + 1 + 1 ≠ 1 by omega, ↓reduceIte,
          mul_zero, add_zero]
        exact_mod_cast hr
  have hYsys : SY = PowerSeries.X * (PowerSeries.C (b : ℚ) * SX +
      PowerSeries.C ((a + T * b : ℤ) : ℚ) * SY) + PowerSeries.C (b : ℚ) * PowerSeries.X := by
    ext m; cases m with
    | zero => simp [SY]
    | succ m => cases m with
      | zero => simp [SX, SY]
      | succ m =>
        have hr := seqY_succ hd1 hdsf hθd a b (m := m + 1) (Nat.succ_pos m)
        simp only [SX, SY, map_add, coeff_succ_X_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_mk, PowerSeries.coeff_X, show m + 1 + 1 ≠ 1 by omega, ↓reduceIte,
          mul_zero, add_zero]
        exact_mod_cast hr
  have hC : PowerSeries.C (coeffC hd1 hdsf hθd a b : ℚ) =
      PowerSeries.C (a : ℚ) ^ 2 + PowerSeries.C (a : ℚ) * PowerSeries.C (b : ℚ) *
        PowerSeries.C (T : ℚ) + PowerSeries.C (N : ℚ) * PowerSeries.C (b : ℚ) ^ 2 := by
    rw [coeffC_def]; push_cast; simp [T, N]
  have hD : PowerSeries.C (coeffD hd1 hdsf hθd a b : ℚ) =
      2 * PowerSeries.C (a : ℚ) + PowerSeries.C (b : ℚ) * PowerSeries.C (T : ℚ) := by
    rw [coeffD_def]; push_cast; rw [map_add, map_mul, map_mul, map_ofNat]
  have hNb : PowerSeries.C ((N * b : ℤ) : ℚ) = PowerSeries.C (N : ℚ) * PowerSeries.C (b : ℚ) := by
    push_cast; simp
  have haTb : PowerSeries.C ((a + T * b : ℤ) : ℚ) =
      PowerSeries.C (a : ℚ) + PowerSeries.C (T : ℚ) * PowerSeries.C (b : ℚ) := by
    push_cast; simp
  have hXsys' := hNb ▸ hXsys; have hYsys' := haTb ▸ hYsys
  have hden_ne : PowerSeries.constantCoeff (genSeriesDenom hd1 hdsf hθd a b) ≠ 0 := by
    rw [constantCoeff_genSeriesDenom]; exact one_ne_zero
  have hmulX : SX * genSeriesDenom hd1 hdsf hθd a b =
      PowerSeries.C (a : ℚ) * PowerSeries.X -
        PowerSeries.C (coeffC hd1 hdsf hθd a b : ℚ) * PowerSeries.X ^ 2 := by
    rw [genSeriesDenom_def, hC, hD]
    linear_combination (1 - PowerSeries.X * (PowerSeries.C (a : ℚ) +
      PowerSeries.C (T : ℚ) * PowerSeries.C (b : ℚ))) * hXsys' -
      PowerSeries.X * PowerSeries.C (N : ℚ) * PowerSeries.C (b : ℚ) * hYsys'
  have hmulY : SY * genSeriesDenom hd1 hdsf hθd a b = PowerSeries.C (b : ℚ) * PowerSeries.X := by
    rw [genSeriesDenom_def, hC, hD]
    linear_combination PowerSeries.X * PowerSeries.C (b : ℚ) * hXsys' +
      (1 - PowerSeries.X * PowerSeries.C (a : ℚ)) * hYsys'
  exact ⟨hXsys, hYsys,
    by rw [genSeriesX_def, ← hmulX, mul_assoc, PowerSeries.mul_inv_cancel _ hden_ne, mul_one],
    by rw [genSeriesY_def, ← hmulY, mul_assoc, PowerSeries.mul_inv_cancel _ hden_ne, mul_one]⟩

/-- The `m`-th coefficient of `genSeriesX` equals `(seqX m : ℚ)` for all `m : ℕ`. -/
theorem coeff_genSeriesX (a b : ℤ) (m : ℕ) :
    PowerSeries.coeff m (genSeriesX hd1 hdsf hθd a b) = (seqX hd1 hdsf hθd a b m : ℚ) := by
  rw [← (mk_seq_system_and_eq hd1 hdsf hθd a b).2.2.1, PowerSeries.coeff_mk]
/-- The `m`-th coefficient of `genSeriesY` equals `(seqY m : ℚ)` for all `m : ℕ`. -/
theorem coeff_genSeriesY (a b : ℤ) (m : ℕ) :
    PowerSeries.coeff m (genSeriesY hd1 hdsf hθd a b) = (seqY hd1 hdsf hθd a b m : ℚ) := by
  rw [← (mk_seq_system_and_eq hd1 hdsf hθd a b).2.2.2, PowerSeries.coeff_mk]
/-- First-order linear system satisfied by `genSeriesX` and `genSeriesY` (first equation). -/
theorem genSeriesX_eq_system (a b : ℤ) :
    genSeriesX hd1 hdsf hθd a b =
      PowerSeries.X * (PowerSeries.C (a : ℚ) * genSeriesX hd1 hdsf hθd a b -
        PowerSeries.C ((normThetaF hd1 hdsf hθd * b : ℤ) : ℚ) * genSeriesY hd1 hdsf hθd a b) +
        PowerSeries.C (a : ℚ) * PowerSeries.X := by
  obtain ⟨hX, -, hXeq, hYeq⟩ := mk_seq_system_and_eq hd1 hdsf hθd a b
  rw [← hXeq, ← hYeq]; exact hX
/-- First-order linear system satisfied by `genSeriesX` and `genSeriesY` (second equation). -/
theorem genSeriesY_eq_system (a b : ℤ) :
    genSeriesY hd1 hdsf hθd a b =
      PowerSeries.X * (PowerSeries.C (b : ℚ) * genSeriesX hd1 hdsf hθd a b +
        PowerSeries.C ((a + trThetaF hd1 hdsf hθd * b : ℤ) : ℚ) * genSeriesY hd1 hdsf hθd a b) +
        PowerSeries.C (b : ℚ) * PowerSeries.X := by
  obtain ⟨-, hY, hXeq, hYeq⟩ := mk_seq_system_and_eq hd1 hdsf hθd a b
  rw [← hXeq, ← hYeq]; exact hY

end GeneratorAndSeries

/-! ### 2. Fractional coordinates, integer-scaled `x_i(m)`, `y_i(m)`, and coset bijection -/

section FractionalCoords

/-- Fractional part taking values in `(0, 1]`, defined by `fractIoc x = 1 - Int.fract (-x)`. -/
def fractIoc (x : ℚ) : ℚ := 1 - Int.fract (-x)
/-- Definitional unfolding of `fractIoc`. -/
theorem fractIoc_def (x : ℚ) : fractIoc x = 1 - Int.fract (-x) := (rfl)
/-- `fractIoc x` lies in `(0, 1]`. -/
theorem fractIoc_mem_Ioc (x : ℚ) : fractIoc x ∈ Set.Ioc 0 1 :=
  ⟨sub_pos.mpr (Int.fract_lt_one (-x)), sub_le_self 1 (Int.fract_nonneg (-x))⟩
/-- `x - fractIoc x` is an integer. -/
theorem sub_fractIoc_mem_range_intCast (x : ℚ) : ∃ k : ℤ, x - fractIoc x = (k : ℚ) :=
  ⟨-1 - ⌊-x⌋, by rw [fractIoc_def, Int.fract]; push_cast; ring⟩
/-- Characterization of `fractIoc`: `fractIoc x = y` iff `y ∈ (0, 1]` and `x - y ∈ ℤ`. -/
theorem fractIoc_eq_iff (x y : ℚ) :
    fractIoc x = y ↔ y ∈ Set.Ioc 0 1 ∧ ∃ k : ℤ, x - y = (k : ℚ) := by
  refine ⟨fun h ↦ h ▸ ⟨fractIoc_mem_Ioc x, sub_fractIoc_mem_range_intCast x⟩,
    fun ⟨hy, k, hk⟩ ↦ ?_⟩
  have hfr : Int.fract (-x) = 1 - y :=
    Int.fract_eq_iff.mpr ⟨sub_nonneg.mpr hy.2, sub_lt_self 1 hy.1, -k - 1, by push_cast; linarith⟩
  rw [fractIoc_def, hfr]; ring
/-- Adding an integer leaves `fractIoc` unchanged. -/
@[simp] theorem fractIoc_add_intCast (x : ℚ) (k : ℤ) : fractIoc (x + (k : ℚ)) = fractIoc x := by
  rw [fractIoc_def, fractIoc_def, neg_add, ← sub_eq_add_neg, Int.fract_sub_intCast]
/-- Subtracting an integer leaves `fractIoc` unchanged. -/
@[simp] theorem fractIoc_sub_intCast (x : ℚ) (k : ℤ) : fractIoc (x - (k : ℚ)) = fractIoc x := by
  simpa [sub_eq_add_neg] using fractIoc_add_intCast x (-k)
/-- `fractIoc x = x` when `x ∈ (0, 1]`. -/
theorem fractIoc_eq_self_of_mem_Ioc {x : ℚ} (hx : x ∈ Set.Ioc 0 1) : fractIoc x = x :=
  (fractIoc_eq_iff x x).mpr ⟨hx, 0, by simp⟩

end FractionalCoords

section CosetParametrization

variable {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
  {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
  (ι : F →+* ℝ)

/-- Base Shintani first coordinate `\tilde{x}(m) ∈ (0, 1]`. -/
noncomputable def tildeX (p : ℕ) (a b : ℤ) (m : ℕ) : ℚ :=
  fractIoc ((seqX hd1 hdsf hθd a b m : ℚ) / p -
    (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (seqY hd1 hdsf hθd a b m : ℚ) /
      ((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * p))
/-- Definitional unfolding of `tildeX`. -/
theorem tildeX_def (p : ℕ) (a b : ℤ) (m : ℕ) : tildeX hd1 hdsf hθd hFgen ι p a b m =
    fractIoc ((seqX hd1 hdsf hθd a b m : ℚ) / p -
      (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (seqY hd1 hdsf hθd a b m : ℚ) /
        ((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * p)) := (rfl)
/-- Base Shintani second coordinate `\tilde{y}(m) ∈ [0, 1)`. -/
noncomputable def tildeY (p : ℕ) (a b : ℤ) (m : ℕ) : ℚ :=
  Int.fract ((seqY hd1 hdsf hθd a b m : ℚ) /
    ((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * p))
/-- Definitional unfolding of `tildeY`. -/
theorem tildeY_def (p : ℕ) (a b : ℤ) (m : ℕ) : tildeY hd1 hdsf hθd hFgen ι p a b m =
    Int.fract ((seqY hd1 hdsf hθd a b m : ℚ) /
      ((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * p)) := (rfl)

/-- Shifted Shintani first coordinate `\tilde{x}_i(m) ∈ (0, 1]`. -/
noncomputable def tildeSubX (p : ℕ) (a b : ℤ) (i m : ℕ) : ℚ :=
  fractIoc ((seqX hd1 hdsf hθd a b m : ℚ) / p -
    (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (seqY hd1 hdsf hθd a b m : ℚ) /
      ((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * p) +
    1 - Int.fract ((fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (i : ℚ) /
      (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ)))
/-- Definitional unfolding of `tildeSubX`. -/
theorem tildeSubX_def (p : ℕ) (a b : ℤ) (i m : ℕ) : tildeSubX hd1 hdsf hθd hFgen ι p a b i m =
    fractIoc ((seqX hd1 hdsf hθd a b m : ℚ) / p -
      (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (seqY hd1 hdsf hθd a b m : ℚ) /
        ((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * p) +
      1 - Int.fract ((fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (i : ℚ) /
        (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ))) := (rfl)
/-- Shifted Shintani second coordinate `\tilde{y}_i(m) ∈ [0, 1)`. -/
noncomputable def tildeSubY (p : ℕ) (a b : ℤ) (i m : ℕ) : ℚ :=
  Int.fract ((seqY hd1 hdsf hθd a b m : ℚ) /
    ((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * p) +
    (i : ℚ) / (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ))
/-- Definitional unfolding of `tildeSubY`. -/
theorem tildeSubY_def (p : ℕ) (a b : ℤ) (i m : ℕ) : tildeSubY hd1 hdsf hθd hFgen ι p a b i m =
    Int.fract ((seqY hd1 hdsf hθd a b m : ℚ) /
      ((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * p) +
      (i : ℚ) / (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ)) := (rfl)

/-- At `i = 0`, `tildeSubX` reduces to `tildeX`. -/
@[simp] theorem tildeSubX_zero (p : ℕ) (a b : ℤ) (m : ℕ) :
    tildeSubX hd1 hdsf hθd hFgen ι p a b 0 m = tildeX hd1 hdsf hθd hFgen ι p a b m := by
  rw [tildeSubX_def, tildeX_def]
  simpa using fractIoc_add_intCast ((seqX hd1 hdsf hθd a b m : ℚ) / p -
    (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : ℚ) * (seqY hd1 hdsf hθd a b m : ℚ) /
      ((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * p)) 1
/-- At `i = 0`, `tildeSubY` reduces to `tildeY`. -/
@[simp] theorem tildeSubY_zero (p : ℕ) (a b : ℤ) (m : ℕ) :
    tildeSubY hd1 hdsf hθd hFgen ι p a b 0 m = tildeY hd1 hdsf hθd hFgen ι p a b m := by
  rw [tildeSubY_def, tildeY_def]; simp

/-- Integer-scaled first coordinate `x_i(m) = t * p * (2 * \tilde{x}_i(m) - 1)`. -/
noncomputable def subSeqX (p : ℕ) (a b : ℤ) (i m : ℕ) : ℚ :=
  (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * (p : ℚ) *
    (2 * tildeSubX hd1 hdsf hθd hFgen ι p a b i m - 1)
/-- Definitional unfolding of `subSeqX`. -/
theorem subSeqX_def (p : ℕ) (a b : ℤ) (i m : ℕ) : subSeqX hd1 hdsf hθd hFgen ι p a b i m =
    (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * (p : ℚ) *
      (2 * tildeSubX hd1 hdsf hθd hFgen ι p a b i m - 1) := (rfl)
/-- Integer-scaled second coordinate `y_i(m) = t * p * (2 * \tilde{y}_i(m) - 1)`. -/
noncomputable def subSeqY (p : ℕ) (a b : ℤ) (i m : ℕ) : ℚ :=
  (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * (p : ℚ) *
    (2 * tildeSubY hd1 hdsf hθd hFgen ι p a b i m - 1)
/-- Definitional unfolding of `subSeqY`. -/
theorem subSeqY_def (p : ℕ) (a b : ℤ) (i m : ℕ) : subSeqY hd1 hdsf hθd hFgen ι p a b i m =
    (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) * (p : ℚ) *
      (2 * tildeSubY hd1 hdsf hθd hFgen ι p a b i m - 1) := (rfl)

/-- Integrality of `subSeqX`: for `0 < ι(θd)` and `0 < p`, `subSeqX` is an integer. -/
theorem exists_intCast_eq_subSeqX (hι : 0 < ι (θd : F)) {p : ℕ} (hp : 0 < p) (a b : ℤ)
    (i m : ℕ) : ∃ z : ℤ, (z : ℚ) = subSeqX hd1 hdsf hθd hFgen ι p a b i m := by
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have ht0 : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fundPosUnit_im_pos hd1 hdsf hθd hFgen ι hι).ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  obtain ⟨k, hk⟩ := sub_fractIoc_mem_range_intCast ((seqX hd1 hdsf hθd a b m : ℚ) / p -
    (s : ℚ) * (seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) + 1 -
    Int.fract ((s : ℚ) * (i : ℚ) / (t : ℚ)))
  refine ⟨2 * (t * seqX hd1 hdsf hθd a b m - s * seqY hd1 hdsf hθd a b m - s * p * i +
      t * p * (1 + ⌊(s : ℚ) * (i : ℚ) / (t : ℚ)⌋ - k)) - t * p, ?_⟩
  have hfr : Int.fract ((s : ℚ) * (i : ℚ) / (t : ℚ)) =
      (s : ℚ) * (i : ℚ) / (t : ℚ) - (⌊(s : ℚ) * (i : ℚ) / (t : ℚ)⌋ : ℚ) := rfl
  have hts : tildeSubX hd1 hdsf hθd hFgen ι p a b i m = (seqX hd1 hdsf hθd a b m : ℚ) / p -
      (s : ℚ) * (seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) + 1 -
      Int.fract ((s : ℚ) * (i : ℚ) / (t : ℚ)) - (k : ℚ) := by rw [tildeSubX_def]; linarith
  rw [subSeqX_def, hts, hfr]; dsimp only [s, t] at *; push_cast; field_simp; ring

/-- Integrality of `subSeqY`: for `0 < ι(θd)` and `0 < p`, `subSeqY` is an integer. -/
theorem exists_intCast_eq_subSeqY (hι : 0 < ι (θd : F)) {p : ℕ} (hp : 0 < p) (a b : ℤ)
    (i m : ℕ) : ∃ z : ℤ, (z : ℚ) = subSeqY hd1 hdsf hθd hFgen ι p a b i m := by
  let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have ht0 : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fundPosUnit_im_pos hd1 hdsf hθd hFgen ι hι).ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let k : ℤ := ⌊(seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) + (i : ℚ) / (t : ℚ)⌋
  refine ⟨2 * (seqY hd1 hdsf hθd a b m + p * i - t * p * k) - t * p, ?_⟩
  rw [subSeqY_def, tildeSubY_def]
  change _ = (t : ℚ) * (p : ℚ) * (2 * ((seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) +
    (i : ℚ) / (t : ℚ) - (k : ℚ)) - 1)
  push_cast; field_simp

private lemma mul_p_cosetCoords_eq (p : ℕ) (hp : 0 < p) (a b : ℤ) (i m : ℕ) :
    ∃ w : 𝓞 F,
      (p : F) * (algebraMap ℚ F (tildeSubX hd1 hdsf hθd hFgen ι p a b i m) +
        algebraMap ℚ F (tildeSubY hd1 hdsf hθd hFgen ι p a b i m) *
          ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) =
        (((seqX hd1 hdsf hθd a b m : 𝓞 F) +
          (seqY hd1 hdsf hθd a b m : 𝓞 F) * thetaF hd1 hdsf hθd + (p : 𝓞 F) * w : 𝓞 F) : F) := by
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have ht0 : (t : F) ≠ 0 := Int.cast_ne_zero.mpr (fundPosUnitCoordT_ne_zero hd1 hdsf hθd hFgen ι)
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  obtain ⟨k₁, hk₁⟩ := sub_fractIoc_mem_range_intCast ((seqX hd1 hdsf hθd a b m : ℚ) / p -
    (s : ℚ) * (seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) + 1 -
    Int.fract ((s : ℚ) * (i : ℚ) / (t : ℚ)))
  let u₁ : ℤ := k₁ - 1 - ⌊(s : ℚ) * (i : ℚ) / (t : ℚ)⌋
  let u₂ : ℤ := ⌊(seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) + (i : ℚ) / (t : ℚ)⌋
  have hq₁ : tildeSubX hd1 hdsf hθd hFgen ι p a b i m = (seqX hd1 hdsf hθd a b m : ℚ) / p -
      (s : ℚ) * (seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) - (s : ℚ) * (i : ℚ) / (t : ℚ) -
      (u₁ : ℚ) := by
    have hfr : Int.fract ((s : ℚ) * (i : ℚ) / (t : ℚ)) =
        (s : ℚ) * (i : ℚ) / (t : ℚ) - (⌊(s : ℚ) * (i : ℚ) / (t : ℚ)⌋ : ℚ) := rfl
    rw [tildeSubX_def]; dsimp only [u₁, s, t] at hk₁ hfr ⊢; push_cast; linarith
  have hq₂ : tildeSubY hd1 hdsf hθd hFgen ι p a b i m =
      (seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) + (i : ℚ) / (t : ℚ) - (u₂ : ℚ) := rfl
  have hε : ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (s : F) + (t : F) * (thetaF hd1 hdsf hθd : F) := by
    simpa [s, t] using congrArg (algebraMap (𝓞 F) F) (fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι)
  refine ⟨((-u₁ - u₂ * s : ℤ) : 𝓞 F) + (((i : ℤ) - u₂ * t : ℤ) : 𝓞 F) * thetaF hd1 hdsf hθd, ?_⟩
  rw [hq₁, hq₂, hε, RingOfIntegers.coe_eq_algebraMap]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast, map_add,
    map_sub, map_neg, map_mul, map_intCast, map_natCast, Int.cast_sub, Int.cast_neg, Int.cast_mul,
    Int.cast_natCast]
  rw [← RingOfIntegers.coe_eq_algebraMap]; field_simp; ring

/-- The Shintani coset representative `\tilde{x}_i(m) + \tilde{y}_i(m) ε_F ∈ R_{F,p}`. -/
noncomputable def cosetElem {p : ℕ} (hp : 0 < p) (a b : ℤ) (i m : ℕ) :
    shintaniSet F hd1 hdsf hθd hFgen ι p :=
  let x := algebraMap ℚ F (tildeSubX hd1 hdsf hθd hFgen ι p a b i m) +
    algebraMap ℚ F (tildeSubY hd1 hdsf hθd hFgen ι p a b i m) *
      ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)
  have hx_frac : x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((p : F)⁻¹) := by
    obtain ⟨w, hw⟩ := mul_p_cosetCoords_eq hd1 hdsf hθd hFgen ι p hp a b i m
    refine (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mpr
      ⟨(seqX hd1 hdsf hθd a b m : 𝓞 F) + (seqY hd1 hdsf hθd a b m : 𝓞 F) * thetaF hd1 hdsf hθd +
        (p : 𝓞 F) * w, ?_⟩
    have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rw [Algebra.smul_def, ← RingOfIntegers.coe_eq_algebraMap, ← hw]; dsimp [x]; field_simp
  ⟨x, (mem_shintaniSet_iff hd1 hdsf hθd hFgen ι p x).mpr
    ⟨hx_frac, tildeSubX hd1 hdsf hθd hFgen ι p a b i m, tildeSubY hd1 hdsf hθd hFgen ι p a b i m,
      fractIoc_mem_Ioc _, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩⟩

/-- Definitional unfolding of `cosetElem` in `F`. -/
theorem cosetElem_def {p : ℕ} (hp : 0 < p) (a b : ℤ) (i m : ℕ) :
    (cosetElem hd1 hdsf hθd hFgen ι hp a b i m : F) =
      algebraMap ℚ F (tildeSubX hd1 hdsf hθd hFgen ι p a b i m) +
        algebraMap ℚ F (tildeSubY hd1 hdsf hθd hFgen ι p a b i m) *
          ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := (rfl)
/-- First Shintani coordinate of `cosetElem` is `tildeSubX`. -/
@[simp] theorem shintaniCoord₁_cosetElem {p : ℕ} (hp : 0 < p) (a b : ℤ) (i m : ℕ) :
    shintaniCoord₁ (cosetElem hd1 hdsf hθd hFgen ι hp a b i m) =
      tildeSubX hd1 hdsf hθd hFgen ι p a b i m :=
  (shintaniCoords_unique _ (cosetElem_def hd1 hdsf hθd hFgen ι hp a b i m)).1.symm
/-- Second Shintani coordinate of `cosetElem` is `tildeSubY`. -/
@[simp] theorem shintaniCoord₂_cosetElem {p : ℕ} (hp : 0 < p) (a b : ℤ) (i m : ℕ) :
    shintaniCoord₂ (cosetElem hd1 hdsf hθd hFgen ι hp a b i m) =
      tildeSubY hd1 hdsf hθd hFgen ι p a b i m :=
  (shintaniCoords_unique _ (cosetElem_def hd1 hdsf hθd hFgen ι hp a b i m)).2.symm

/-- Projection `shintaniProj` maps `cosetElem i m` to `ρ ^ m mod p 𝓞 F` for `1 ≤ m`. -/
theorem shintaniProj_cosetElem {p : ℕ} [NeZero p] (a b : ℤ) (i : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    shintaniProj hd1 hdsf hθd hFgen ι p (cosetElem hd1 hdsf hθd hFgen ι (NeZero.pos p) a b i m) =
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) ((rhoElem hd1 hdsf hθd a b) ^ m) := by
  obtain ⟨w, hw⟩ := mul_p_cosetCoords_eq hd1 hdsf hθd hFgen ι p (NeZero.pos p) a b i m
  rw [shintaniProj_apply hd1 hdsf hθd hFgen ι _ hw.symm,
    ← rhoElem_pow_eq_seq hd1 hdsf hθd hFgen a b hm, map_add, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
    zero_mul, add_zero]

/-- Coset decomposition `cosetElem i m = cosetElem 0 m + kappaElem (i % |t|)` in `R_{F,p}`. -/
theorem cosetElem_eq_zero_add_kappaElem (hι : 0 < ι (θd : F)) {p : ℕ} [NeZero p] (a b : ℤ)
    (i m : ℕ) :
    cosetElem hd1 hdsf hθd hFgen ι (NeZero.pos p) a b i m =
      cosetElem hd1 hdsf hθd hFgen ι (NeZero.pos p) a b 0 m +
        kappaElem hd1 hdsf hθd hFgen ι hι (NeZero.pos p)
          ⟨i % (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs,
            Nat.mod_lt i (Int.natAbs_pos.mpr
              (fundPosUnitCoordT_ne_zero hd1 hdsf hθd hFgen ι))⟩ := by
  let s := fundPosUnitCoordS hd1 hdsf hθd hFgen ι; let t := fundPosUnitCoordT hd1 hdsf hθd hFgen ι
  have ht_pos : 0 < t := fundPosUnit_im_pos hd1 hdsf hθd hFgen ι hι
  have ht0 : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht_pos.ne'
  let j : Fin t.natAbs := ⟨i % t.natAbs, Nat.mod_lt i (Int.natAbs_pos.mpr ht_pos.ne')⟩
  let q : ℕ := i / t.natAbs
  have hij : (i : ℚ) / (t : ℚ) = (q : ℚ) + (j : ℚ) / (t : ℚ) := by
    have hdivq : (i : ℚ) = (t : ℚ) * (q : ℚ) + (j : ℚ) := by
      have htn : (t.natAbs : ℚ) = (t : ℚ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg ht_pos.le]
      rw [← htn]; exact_mod_cast (Nat.div_add_mod i t.natAbs).symm
    rw [hdivq]; field_simp
  have hfr_si : Int.fract ((s : ℚ) * (i : ℚ) / (t : ℚ)) =
      Int.fract ((s : ℚ) * (j : ℚ) / (t : ℚ)) := by
    have heq : (s : ℚ) * (i : ℚ) / (t : ℚ) = (s : ℚ) * (j : ℚ) / (t : ℚ) + ((s * q : ℤ) : ℚ) := by
      rw [show (s : ℚ) * (i : ℚ) / (t : ℚ) = (s : ℚ) * ((i : ℚ) / (t : ℚ)) by ring, hij]
      push_cast; ring
    rw [heq, Int.fract_add_intCast]
  obtain ⟨k₁, hk₁⟩ := sub_fractIoc_mem_range_intCast ((seqX hd1 hdsf hθd a b m : ℚ) / p -
    (s : ℚ) * (seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) + 1 -
    Int.fract ((s : ℚ) * (i : ℚ) / (t : ℚ)))
  obtain ⟨k₀, hk₀⟩ := sub_fractIoc_mem_range_intCast ((seqX hd1 hdsf hθd a b m : ℚ) / p -
    (s : ℚ) * (seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p))
  have hdiff₁ : tildeSubX hd1 hdsf hθd hFgen ι p a b i m -
      (tildeSubX hd1 hdsf hθd hFgen ι p a b 0 m +
        (1 - Int.fract ((s : ℚ) * (j : ℚ) / (t : ℚ)))) = ((k₀ - k₁ : ℤ) : ℚ) := by
    rw [tildeSubX_zero, tildeSubX_def, tildeX_def, ← hfr_si]; push_cast; linarith
  let l₁ : ℤ := ⌊(seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) + (i : ℚ) / (t : ℚ)⌋
  let l₀ : ℤ := ⌊(seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p)⌋
  have hdiff₂ : tildeSubY hd1 hdsf hθd hFgen ι p a b i m -
      (tildeSubY hd1 hdsf hθd hFgen ι p a b 0 m + (j : ℚ) / (t : ℚ)) =
      (((q : ℤ) + l₀ - l₁ : ℤ) : ℚ) := by
    rw [tildeSubY_zero, tildeSubY_def, tildeY_def]
    change ((seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) + (i : ℚ) / (t : ℚ) - (l₁ : ℚ)) -
      (((seqY hd1 hdsf hθd a b m : ℚ) / ((t : ℚ) * p) - (l₀ : ℚ)) + (j : ℚ) / (t : ℚ)) = _
    rw [hij]; push_cast; ring
  apply (shintaniSetEquivQuotient hd1 hdsf hθd hFgen ι p).injective
  rw [map_add, shintaniSetEquivQuotient_apply, shintaniSetEquivQuotient_apply,
    shintaniSetEquivQuotient_apply, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq,
    mem_adjoinSubmodule_iff, mem_adjoin_fundPosUnit_iff]
  refine ⟨k₀ - k₁, (q : ℤ) + l₀ - l₁, ?_⟩
  change (cosetElem hd1 hdsf hθd hFgen ι (NeZero.pos p) a b i m : F) -
    ((cosetElem hd1 hdsf hθd hFgen ι (NeZero.pos p) a b 0 m : F) +
      (kappaElem hd1 hdsf hθd hFgen ι hι (NeZero.pos p) j : F)) = _
  rw [cosetElem_def, cosetElem_def, kappaElem_def]
  have hd1F := congrArg (algebraMap ℚ F) hdiff₁; have hd2F := congrArg (algebraMap ℚ F) hdiff₂
  simp only [map_sub, map_add, eq_ratCast, Rat.cast_intCast] at hd1F hd2F ⊢
  linear_combination hd1F + hd2F * ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)

/-- Bijection `(m, i) ↦ cosetElem i m` from `Icc 1 (p ^ 2 - 1) ×ˢ Icc 1 |t|` onto
`R_{F,p} \ ker(shintaniProj)`. -/
noncomputable def cosetElemEquivNonKer (hι : 0 < ι (θd : F)) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1) {a b : ℤ}
    (hgen : IsMulGenQuotSpanP hd1 hdsf hθd p a b) :
    (Finset.Icc 1 (p ^ 2 - 1) ×ˢ
        Finset.Icc 1 (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs) ≃
      {r : shintaniSet F hd1 hdsf hθd hFgen ι p //
        r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)} := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  let tAbs := (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs
  have ht_ne : (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (fundPosUnitCoordT_ne_zero hd1 hdsf hθd hFgen ι)
  let ePow := powRhoEquivNonzero hd1 hdsf hθd hFgen hp7 hpinert hgen
  let f : (Finset.Icc 1 (p ^ 2 - 1) ×ˢ Finset.Icc 1 tAbs) →
      {r : shintaniSet F hd1 hdsf hθd hFgen ι p //
        r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)} := fun x ↦
    ⟨cosetElem hd1 hdsf hθd hFgen ι (NeZero.pos p) a b x.1.2 x.1.1, by
      have hm := (Finset.mem_product.mp x.2).1
      rw [LinearMap.mem_ker, shintaniProj_cosetElem hd1 hdsf hθd hFgen ι a b x.1.2
        (Finset.mem_Icc.mp hm).1, map_pow]
      simpa only [ePow, powRhoEquivNonzero_apply] using (ePow ⟨x.1.1, hm⟩).2⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hx := Finset.mem_product.mp x.2; have hy := Finset.mem_product.mp y.2
    have hval : cosetElem hd1 hdsf hθd hFgen ι (NeZero.pos p) a b x.1.2 x.1.1 =
        cosetElem hd1 hdsf hθd hFgen ι (NeZero.pos p) a b y.1.2 y.1.1 := congrArg Subtype.val hxy
    have hm_eq : x.1.1 = y.1.1 := by
      have hproj := congrArg (shintaniProj hd1 hdsf hθd hFgen ι p) hval
      rw [shintaniProj_cosetElem hd1 hdsf hθd hFgen ι a b x.1.2 (Finset.mem_Icc.mp hx.1).1,
        shintaniProj_cosetElem hd1 hdsf hθd hFgen ι a b y.1.2 (Finset.mem_Icc.mp hy.1).1,
        map_pow, map_pow] at hproj
      have heq : ePow ⟨x.1.1, hx.1⟩ = ePow ⟨y.1.1, hy.1⟩ :=
        Subtype.ext (by simpa only [ePow, powRhoEquivNonzero_apply] using hproj)
      exact congrArg Subtype.val (ePow.injective heq)
    rw [hm_eq, cosetElem_eq_zero_add_kappaElem hd1 hdsf hθd hFgen ι hι a b x.1.2 y.1.1,
      cosetElem_eq_zero_add_kappaElem hd1 hdsf hθd hFgen ι hι a b y.1.2 y.1.1] at hval
    have hmod : x.1.2 % tAbs = y.1.2 % tAbs := by
      have hc := congrArg shintaniCoord₂ (add_left_cancel hval)
      rw [shintaniCoord₂_kappaElem, shintaniCoord₂_kappaElem] at hc
      exact Nat.cast_injective (R := ℚ) ((div_left_inj₀ ht_ne).mp hc)
    have hi_eq : x.1.2 = y.1.2 := by
      have hx2 := Finset.mem_Icc.mp hx.2; have hy2 := Finset.mem_Icc.mp hy.2
      by_cases hxt : x.1.2 = tAbs <;> by_cases hyt : y.1.2 = tAbs
      · omega
      · rw [hxt, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [hyt, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
    exact Subtype.ext (Prod.ext hm_eq hi_eq)
  have hbij : Function.Bijective f := by
    classical
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩
    rw [Fintype.card_coe, Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel,
      Nat.add_sub_cancel,
      show Fintype.card {r // r ∉ LinearMap.ker (shintaniProj hd1 hdsf hθd hFgen ι p)} =
          @Fintype.card _ (Fintype.ofFinite _) from
        congrArg (@Fintype.card _) (Subsingleton.elim _ _),
      card_compl_ker_shintaniProj hd1 hdsf hθd hFgen ι hι p, Nat.sub_mul, one_mul, mul_comm]
  exact Equiv.ofBijective f hbij

/-- Evaluation of `cosetElemEquivNonKer`. -/
@[simp] theorem cosetElemEquivNonKer_apply (hι : 0 < ι (θd : F)) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1) {a b : ℤ}
    (hgen : IsMulGenQuotSpanP hd1 hdsf hθd p a b)
    (x : Finset.Icc 1 (p ^ 2 - 1) ×ˢ
      Finset.Icc 1 (fundPosUnitCoordT hd1 hdsf hθd hFgen ι).natAbs) :
    (cosetElemEquivNonKer hd1 hdsf hθd hFgen ι hι hp7 hpinert hgen x :
        shintaniSet F hd1 hdsf hθd hFgen ι p) =
      cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b x.1.2 x.1.1 := by
  simp only [cosetElemEquivNonKer, Equiv.ofBijective_apply]

end CosetParametrization

/-! ### 3. Alternating Hecke character evaluation `(-1) ^ m` and constant cancellation -/

section AlternatingHecke

open TauCeti.GlobalNumberFields

private lemma not_mem_ideal_of_unit_mk {R : Type*} [CommRing R] {I : Ideal R} (hI : I ≠ ⊤)
    {z : R} (u : (R ⧸ I)ˣ) (hu : (u : R ⧸ I) = Ideal.Quotient.mk I z) : z ∉ I := fun hmem ↦ by
  have hu0 : (u : R ⧸ I) = 0 := by rw [hu, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
  have h10 : (1 : R ⧸ I) = 0 := by
    calc (1 : R ⧸ I) = (u : R ⧸ I) * (u⁻¹ : (R ⧸ I)ˣ) := (Units.mul_inv u).symm
      _ = 0 := by rw [hu0, zero_mul]
  exact hI (Ideal.eq_top_of_isUnit_mem I (Ideal.Quotient.eq_zero_iff_mem.mp h10) isUnit_one)

section HeckeEval

private lemma heckeCharKF_span_eq_residueSignRayClass (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {z : 𝓞 F}
    (hz_pos : NumberField.IsTotallyPositive (z : F))
    (u : (𝓞 F ⧸
      (primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).conductor.finitePart)ˣ)
    (hu : (u : 𝓞 F ⧸
        (primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).conductor.finitePart) =
      Ideal.Quotient.mk _ z) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {z}) =
      ((primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).character
        (residueSignRayClass _ (MonoidHom.inl _ _ u)) : ℂ) := by
  let _ : IsTotallyReal F := isTotallyReal_F hd1 hdsf hθd hFgen
  let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hcond_fin : ψ.conductor.finitePart = Ideal.span {(p : 𝓞 F)} := by
    dsimp only [ψ]; rw [conductor_primArtinCharKF]
    exact abelianConductor_finitePart_eq F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  have hp_max := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
  have hz0 : z ≠ 0 := fun h0 ↦ by
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hlt := NumberField.isTotallyPositive_iff.mp hz_pos w₀ (IsTotallyReal.isReal w₀)
    simp [h0] at hlt
  have hzp : z ∉ Ideal.span {(p : 𝓞 F)} := hcond_fin ▸
    not_mem_ideal_of_unit_mk (hcond_fin.symm ▸ hp_max.ne_top) u hu
  have hprime : Ideal.IsPrimeTo (Ideal.span {z}) ψ.conductor.support := by
    rw [Ideal.isPrimeTo_iff]
    refine ⟨by simpa [Ideal.span_singleton_eq_bot] using hz0, fun v hv hvdvd ↦ ?_⟩
    have hv_eq : v.asIdeal = Ideal.span {(p : 𝓞 F)} := by
      have hdvd := (Modulus.mem_support_iff _ v).mp hv; rw [hcond_fin] at hdvd
      exact (hp_max.eq_of_le v.isMaximal.ne_top (Ideal.le_of_dvd hdvd)).symm
    exact hzp (hv_eq ▸ Ideal.dvd_span_singleton.mp hvdvd)
  let Iz : integralIdealsPrimeTo ψ.conductor :=
    ⟨Ideal.span {z}, Modulus.mem_integralIdealsPrimeTo.mpr
      ((Modulus.isCoprimeTo_iff).mpr (Ideal.isPrimeTo_iff.mp hprime))⟩
  obtain ⟨xz, hxz_val, hxz_class⟩ := exists_idealClass_eq_principalRayClass (J := Iz) rfl
  have hres : residueSignHom ψ.conductor xz = MonoidHom.inl _ _ u := by
    refine Prod.ext (Units.ext ?_) ?_
    · rw [residueSignHom_fst, coe_residueHom]
      change residue ψ.conductor xz = (u : 𝓞 F ⧸ ψ.conductor.finitePart)
      rw [residue_eq xz (a := z) (b := 1) (by simp)
        (by rw [map_one, one_mul, hxz_val, RingOfIntegers.coe_eq_algebraMap]), hu]
    · rw [residueSignHom_snd]; change modulusSignHom ψ.conductor (xz : Fˣ) = 1
      rw [modulusSignHom_eq_one_iff]
      intro w _; rw [hxz_val]; exact NumberField.isTotallyPositive_iff.mp hz_pos w.1 w.2
  rw [heckeCharKF_def, RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hprime,
    RayClassCharacter.onIdeals_apply, hxz_class, ← residueSignRayClass_residueSignHom, hres]

private lemma residueSignRayClass_inl_ne_one (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) :
    (primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK).character.comp
      ((residueSignRayClass _).comp (MonoidHom.inl _ _)) ≠ 1 := by
  let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hcond_fin : ψ.conductor.finitePart = Ideal.span {(p : 𝓞 F)} := by
    dsimp only [ψ]; rw [conductor_primArtinCharKF]
    exact abelianConductor_finitePart_eq F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  have hcond_inf :
      ∀ w : {w : InfinitePlace F // w.IsReal}, w ∈ ψ.conductor.infinitePart := fun w ↦ by
    dsimp only [ψ]; rw [conductor_primArtinCharKF]
    exact mem_abelianConductor_infinitePart F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK w.1 w.2
  have hnarrow_dvd : narrowModulus F ∣ ψ.conductor :=
    Modulus.dvd_iff.mpr ⟨by rw [narrowModulus_finitePart, ← Ideal.one_eq_top]; exact one_dvd _,
      fun w _ ↦ hcond_inf w⟩
  have hnarrow_ne : narrowModulus F ≠ ψ.conductor := fun heq ↦ by
    have hfin := congrArg Modulus.finitePart heq; rw [narrowModulus_finitePart, hcond_fin] at hfin
    exact (isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert).ne_top hfin.symm
  intro htriv
  have hker_le : (classMap hnarrow_dvd).ker ≤ ψ.character.ker := by
    intro c hc; rw [MonoidHom.mem_ker] at hc ⊢
    have hcl1 : rayClassToClassGroup ψ.conductor c = 1 := by
      rw [rayClassToClassGroup_eq_oneEquivClassGroup_comp_classMap, MonoidHom.comp_apply,
        ← classMap_classMap (Modulus.one_dvd (narrowModulus F)) hnarrow_dvd c, hc, map_one,
        map_one]
    obtain ⟨⟨u, s⟩, hcus⟩ : c ∈ (residueSignRayClass ψ.conductor).range := by
      rw [range_residueSignRayClass, MonoidHom.mem_ker]; exact hcl1
    have hcls : residueSignRayClass (narrowModulus F)
        (finiteUnitsMap (Modulus.dvd_iff.mp hnarrow_dvd).1 u,
          fun w ↦ s ⟨w.1, (Modulus.dvd_iff.mp hnarrow_dvd).2 w.2⟩) = 1 := by
      rw [← classMap_residueSignRayClass hnarrow_dvd (u, s), hcus, hc]
    obtain ⟨ε, hε⟩ : _ ∈ (unitsResidueSignHom (narrowModulus F)).range := by
      rw [← ker_residueSignRayClass, MonoidHom.mem_ker]; exact hcls
    let a' := (u, s) * (unitsResidueSignHom ψ.conductor ε)⁻¹
    have ha'_map : residueSignRayClass ψ.conductor a' = c := by
      have hε_ker : residueSignRayClass ψ.conductor (unitsResidueSignHom ψ.conductor ε) = 1 := by
        rw [← MonoidHom.mem_ker, ker_residueSignRayClass]; exact ⟨ε, rfl⟩
      rw [map_mul, map_inv, hcus, hε_ker, inv_one, mul_one]
    have ha'_snd : a'.2 = 1 := funext fun w ↦ by
      have hw_eq : (unitsResidueSignHom ψ.conductor ε).2 w = s w := by
        have hε2 := congrFun (congrArg Prod.snd hε) ⟨w.1, mem_narrowModulus_infinitePart w.1⟩
        simpa only [unitsResidueSignHom_apply, residueSignHom_snd, modulusSignHom_apply,
          coe_unitsToPrimeToSubgroup] using hε2
      change s w * ((unitsResidueSignHom ψ.conductor ε).2 w)⁻¹ = 1; rw [hw_eq, mul_inv_cancel]
    rw [← ha'_map, show a' = MonoidHom.inl _ _ a'.1 from Prod.ext rfl ha'_snd]
    exact DFunLike.congr_fun htriv a'.1
  let e := QuotientGroup.quotientKerEquivOfSurjective (classMap hnarrow_dvd)
    (classMap_surjective hnarrow_dvd)
  let φ : RayClassCharacter (narrowModulus F) :=
    (QuotientGroup.lift (classMap hnarrow_dvd).ker ψ.character hker_le).comp e.symm.toMonoidHom
  have hφ : φ.induced hnarrow_dvd = ψ.character := MonoidHom.ext fun c ↦ by
    rw [RayClassCharacter.induced_apply]
    change QuotientGroup.lift _ ψ.character hker_le (e.symm (classMap hnarrow_dvd c)) = _
    have hec : e.symm (classMap hnarrow_dvd c) = QuotientGroup.mk c := e.symm_apply_eq.mpr rfl
    rw [hec, QuotientGroup.lift_mk]
  exact hnarrow_ne ((RayClassCharacter.isPrimitive_iff _).mp ψ.isPrimitive (narrowModulus F)
    hnarrow_dvd φ hφ)

/-- Alternating Hecke character evaluation: for any totally positive `z : 𝓞 F` congruent to
`ρ_{F,p} ^ m` modulo `p 𝓞 F`, `χ_{K/F}((z)) = (-1) ^ m`. -/
theorem heckeCharKF_span_eq_neg_one_pow (F K : Type) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d)
    {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {a b : ℤ} (hgen : IsMulGenQuotSpanP hd1 hdsf hθd p a b)
    {m : ℕ} {z : 𝓞 F} (hz_pos : NumberField.IsTotallyPositive (z : F))
    (hz_cong : Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) z =
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞 F)}) ((rhoElem hd1 hdsf hθd a b) ^ m)) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {z}) = (-1 : ℂ) ^ m := by
  let _ : IsTotallyReal F := isTotallyReal_F hd1 hdsf hθd hFgen
  let ψ := primArtinCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  have hcond_fin : ψ.conductor.finitePart = Ideal.span {(p : 𝓞 F)} := by
    dsimp only [ψ]; rw [conductor_primArtinCharKF]
    exact abelianConductor_finitePart_eq F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  let χfin : (𝓞 F ⧸ ψ.conductor.finitePart)ˣ →* ℂˣ :=
    ψ.character.comp ((residueSignRayClass ψ.conductor).comp (MonoidHom.inl _ _))
  have hχ_ne : χfin ≠ 1 :=
    residueSignRayClass_inl_ne_one F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
  obtain ⟨u, hu_val, hu_gen⟩ := hgen
  let eQ := Ideal.quotEquivOfEq hcond_fin; let eU := Units.mapEquiv eQ.toMulEquiv
  let u' : (𝓞 F ⧸ ψ.conductor.finitePart)ˣ := eU.symm u
  have hu'_val : (u' : 𝓞 F ⧸ ψ.conductor.finitePart) =
      Ideal.Quotient.mk ψ.conductor.finitePart (rhoElem hd1 hdsf hθd a b) := eQ.injective (by
    rw [show eQ (u' : _) = (u : _) from congrArg Units.val (eU.apply_symm_apply u), hu_val]
    exact (Ideal.quotEquivOfEq_mk hcond_fin _).symm)
  have hu'_gen : Subgroup.zpowers u' = ⊤ := by
    ext v; simp only [Subgroup.mem_zpowers_iff, Subgroup.mem_top, iff_true]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu_gen ▸ Subgroup.mem_top (eU v))
    exact ⟨k, eU.injective (by rw [map_zpow, eU.apply_symm_apply, hk])⟩
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  let ι : F →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w₀)
  let x := rhoElem hd1 hdsf hθd a b
  obtain ⟨k, hk⟩ := exists_nat_gt (max (-ι (x : F)) (-conjRealEmb hd1 hdsf hθd hFgen ι (x : F)) /
    (p : ℝ))
  let z₁ : 𝓞 F := x + ((k * p : ℕ) : 𝓞 F)
  have hz₁_pos : NumberField.IsTotallyPositive (z₁ : F) := by
    rw [isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι]
    have hkp := (div_lt_iff₀ (Nat.cast_pos.mpr hp.out.pos : (0 : ℝ) < p)).mp hk
    have h1 := lt_of_le_of_lt (le_max_left _ _) hkp
    have h2 := lt_of_le_of_lt (le_max_right _ _) hkp
    rw [show (z₁ : F) = (x : F) + ((k * p : ℕ) : F) by simp [z₁], map_add, map_add, map_natCast,
      map_natCast, Nat.cast_mul]
    exact ⟨by linarith, by linarith⟩
  have hz₁_mk : (u' : 𝓞 F ⧸ ψ.conductor.finitePart) =
      Ideal.Quotient.mk ψ.conductor.finitePart z₁ := by
    have hkp_mem : ((k * p : ℕ) : 𝓞 F) ∈ ψ.conductor.finitePart := by
      rw [hcond_fin, Nat.cast_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rw [hu'_val, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hkp_mem, add_zero]
  have hχ_u'_val : (χfin u' : ℂ) =
      heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {z₁}) :=
    (heckeCharKF_span_eq_residueSignRayClass F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
      hz₁_pos u' hz₁_mk).symm
  have hz₁_ne0 : Ideal.span {z₁} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; intro h0
    have hlt := NumberField.isTotallyPositive_iff.mp hz₁_pos w₀ (IsTotallyReal.isReal w₀)
    simp [h0] at hlt
  have hz₁_ndvd : ¬ Ideal.span {(p : 𝓞 F)} ∣ Ideal.span {z₁} := by
    rw [Ideal.dvd_span_singleton]
    exact hcond_fin ▸ not_mem_ideal_of_unit_mk
      (hcond_fin.symm ▸ (isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert).ne_top) u' hz₁_mk
  have hχ_dich := heckeCharKF_apply_eq_one_or_neg_one F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK
    hFK hz₁_ne0 hz₁_ndvd
  have hχ_u'_neg : (χfin u' : ℂ) = -1 := by
    rw [← hχ_u'_val] at hχ_dich
    rcases hχ_dich with h1 | hm1
    · exfalso; apply hχ_ne; ext v
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hu'_gen ▸ Subgroup.mem_top v)
      rw [map_zpow, show χfin u' = 1 from Units.ext h1, one_zpow, MonoidHom.one_apply]
    · exact hm1
  have hz_mk : ((u' ^ m : (𝓞 F ⧸ ψ.conductor.finitePart)ˣ) : 𝓞 F ⧸ ψ.conductor.finitePart) =
      Ideal.Quotient.mk ψ.conductor.finitePart z := eQ.injective (by
    rw [Units.val_pow_eq_pow_val, map_pow, hu'_val, Ideal.quotEquivOfEq_mk,
      Ideal.quotEquivOfEq_mk, ← map_pow, hz_cong])
  rw [heckeCharKF_span_eq_residueSignRayClass F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK
    hz_pos (u' ^ m) hz_mk]
  change (χfin (u' ^ m) : ℂ) = (-1 : ℂ) ^ m
  rw [map_pow, Units.val_pow_eq_pow_val, hχ_u'_neg]

end HeckeEval

/-- Every `cosetElem` is totally positive, hence `(p : F) * (cosetElem ... : F)` is too. -/
theorem isTotallyPositive_mul_cosetElem {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) {p : ℕ} (hp : 0 < p) (a b : ℤ)
    (i m : ℕ) :
    NumberField.IsTotallyPositive
      ((p : F) * (cosetElem hd1 hdsf hθd hFgen ι hp a b i m : F)) := by
  rw [isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι]
  have hε_pos := (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mp
    (fundPosUnit_isTotallyPositive hd1 hdsf hθd hFgen ι)
  have hr₁ : (0 : ℝ) < (tildeSubX hd1 hdsf hθd hFgen ι p a b i m : ℝ) := by
    exact_mod_cast (fractIoc_mem_Ioc _).1
  have hr₂ : (0 : ℝ) ≤ (tildeSubY hd1 hdsf hθd hFgen ι p a b i m : ℝ) := by
    exact_mod_cast Int.fract_nonneg _
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [cosetElem_def, map_mul, map_mul, map_add, map_add, map_mul, map_mul, map_natCast,
    map_natCast, eq_ratCast, eq_ratCast, map_ratCast, map_ratCast, map_ratCast, map_ratCast]
  exact ⟨mul_pos hpR (by nlinarith [hε_pos.1]), mul_pos hpR (by nlinarith [hε_pos.2])⟩

/-- Alternating Hecke evaluation on the principal ideal generated by `p * cosetElem i m`. -/
theorem heckeCharKF_span_mul_cosetElem (F K : Type) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p d = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin F {yK} = ⊤) {a b : ℤ}
    (hgen : IsMulGenQuotSpanP hd1 hdsf hθd p a b) (i : ℕ) {m : ℕ} (hm : 1 ≤ m) {z : 𝓞 F}
    (hz : (z : F) = (p : F) * (cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b i m : F)) :
    heckeCharKF F K hd1 hdsf hθd hFgen hp.out.pos hyK hFK (Ideal.span {z}) = (-1 : ℂ) ^ m := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  exact heckeCharKF_span_eq_neg_one_pow F K hd1 hdsf hθd hFgen hp7 hp3 hpinert hyK hFK hgen
    (hz ▸ isTotallyPositive_mul_cosetElem hd1 hdsf hθd hFgen ι hp.out.pos a b i m)
    (by rw [← shintaniProj_apply hd1 hdsf hθd hFgen ι _ hz,
      shintaniProj_cosetElem hd1 hdsf hθd hFgen ι a b i hm])

/-- Alternating constant cancellation: `∑ m ∈ Icc 1 (p ^ 2 - 1), (-1) ^ m = 0` for odd `p`. -/
theorem sum_neg_one_pow_Icc_sq_sub_one {R : Type*} [Ring R] {p : ℕ} (hp : Odd p) :
    ∑ m ∈ Finset.Icc 1 (p ^ 2 - 1), (-1 : R) ^ m = 0 := by
  obtain ⟨j, rfl⟩ := hp
  have heven : (2 * j + 1) ^ 2 - 1 = 2 * (2 * j ^ 2 + 2 * j) := by
    have : (2 * j + 1) ^ 2 = 2 * (2 * j ^ 2 + 2 * j) + 1 := by ring
    omega
  have hsum : ∀ k : ℕ, ∑ m ∈ Finset.Icc 1 (2 * k), (-1 : R) ^ m = 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Finset.Icc 1 (2 * (k + 1)) =
          insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih, add_zero,
        pow_add, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, one_mul]
      norm_num
  rw [heven]; exact hsum (2 * j ^ 2 + 2 * j)

end AlternatingHecke

end Papers.arxiv_2309_04066
