module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Koymans, Jesse Thorner, "Bounds for
   moments of $$\ell $$-torsion in class groups", arXiv:2309.07204,
   https://arxiv.org/abs/2309.07204, DOI: https://doi.org/10.1007/s00208-024-02839-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber
public import TauCeti.RingTheory.Localization.DenIdeal

import PaperLib.NumberTheory.NumberField.UnitHeightCount
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.NumberField.Units.Balanced
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Multiplicative Height Prerequisites over Number Fields

This module formalizes the multiplicative Weil height and ideal-class prerequisites over an
arbitrary algebraic number field $F$ (`Height.mulHeight₁`, corresponding to $H_F(\alpha)$),
covering balanced generators of principal ideals, bounded-height fractional representations with
prescribed ideal-class greatest common divisor, denominator ideals, and sub-polynomial or
almost-linear counting bounds for units, principal-ideal generators, and algebraic integers of
bounded height.

## Main declarations

- `Papers.arxiv_2309_07204.exists_generator_mulHeight₁_le_mul_absNorm`: existence of a constant
  $C > 0$ depending only on $F$ such that every nonzero principal ideal $\mathfrak{a} \subseteq
  \mathcal{O}_F$ admits a nonzero generator $\alpha \in \mathcal{O}_F$ satisfying
  $H_F(\alpha) \le C \cdot \mathrm{N}_{F/\mathbb{Q}}(\mathfrak{a}) =
  C \cdot |\mathrm{N}_{F/\mathbb{Q}}(\alpha)|$.
- `Papers.arxiv_2309_07204.exists_generator_mulHeight₁_le_mul_absNorm_of_isPrincipalIdealRing`:
  unconditional specialization when $\mathcal{O}_F$ is a principal ideal ring.
- `Papers.arxiv_2309_07204.erratum_lSmallGen_nonprincipal_counterexample` and
  `Papers.arxiv_2309_07204.erratum_lSmallGen_signed_norm_counterexample`: counterexamples on
  $\mathbb{Q}(\sqrt{-5})$ and $\mathbb{Q}(\sqrt{3})$ demonstrating the necessity of principality
  and of taking the absolute/ideal norm in the small-generator bound.
- `Papers.arxiv_2309_07204.exists_integral_classGroup_reps`,
  `Papers.arxiv_2309_07204.coeIdeal_denIdeal_eq_inv_one_sup_spanSingleton`,
  `Papers.arxiv_2309_07204.absNorm_denIdeal_le_mulHeight₁`,
  `Papers.arxiv_2309_07204.exists_coprime_classRep_div_mulHeight₁_le`, and
  `Papers.arxiv_2309_07204.exists_coprime_fin_classNumber_div_mulHeight₁_le`: full sets of
  nonzero integral ideal-class representatives, fractional-ideal and norm properties of
  `Algebra.denIdeal F α`, and existence of nonzero $t, t' \in \mathcal{O}_F$ with
  $\alpha = t / t'$, $H_F(t), H_F(t') \le C_{\mathrm{frac}} H_F(\alpha)$,
  $(t) + (t') = \mathfrak{C}_i$, and $(t') = \mathrm{denIdeal}(\alpha) \cdot \mathfrak{C}_i$.
- `Papers.arxiv_2309_07204.eq_empty_units_infinitePlace_le_of_lt_one`,
  `Papers.arxiv_2309_07204.finite_units_infinitePlace_le`, and
  `Papers.arxiv_2309_07204.exists_ncard_units_infinitePlace_le_bound`: finiteness and
  $O_\varepsilon(X^\varepsilon)$ bound on
  $|\{u \in \mathcal{O}_F^\times : \forall v \mid \infty,\, |u|_v \le X\}|$.
- `Papers.arxiv_2309_07204.finite_units_mul_mulHeight₁_le` and
  `Papers.arxiv_2309_07204.exists_ncard_units_mul_mulHeight₁_le_bound`: finiteness and
  $O_\varepsilon(X^\varepsilon)$ bound on $|\{u \in \mathcal{O}_F^\times : H_F(\alpha u) \le X\}|$
  when $\alpha \ne 0$ and $H_F(\alpha) \le X$.
- `Papers.arxiv_2309_07204.eq_empty_ringOfIntegers_mulHeight₁_le_of_lt_one` and
  `Papers.arxiv_2309_07204.exists_ncard_ringOfIntegers_mulHeight₁_le_bound`:
  $O_\varepsilon(X^{1+\varepsilon})$ bound on $|\{\alpha \in \mathcal{O}_F : H_F(\alpha) \le X\}|$.
- `Papers.arxiv_2309_07204.rat_heightPrerequisites_witness`: concrete non-vacuity witness
  instantiating all prerequisites over $\mathbb{Q}$.

## Source correspondence

Corresponds to Subsection 4.1 (`\subsection{Prerequisites}`, lines 436–487) of
`TorsionV7.tex`:
- `\label{lSmallGen}` (lines 439–445):
  `Papers.arxiv_2309_07204.exists_generator_mulHeight₁_le_mul_absNorm`,
  `Papers.arxiv_2309_07204.exists_generator_mulHeight₁_le_mul_absNorm_of_isPrincipalIdealRing`,
  `Papers.arxiv_2309_07204.erratum_lSmallGen_nonprincipal_counterexample`,
  `Papers.arxiv_2309_07204.erratum_lSmallGen_signed_norm_counterexample`.
- `\label{lFraction}` (lines 437, 446–459):
  `Papers.arxiv_2309_07204.exists_integral_classGroup_reps`,
  `Papers.arxiv_2309_07204.coeIdeal_denIdeal_eq_inv_one_sup_spanSingleton`,
  `Papers.arxiv_2309_07204.absNorm_denIdeal_le_mulHeight₁`,
  `Papers.arxiv_2309_07204.exists_coprime_classRep_div_mulHeight₁_le`,
  `Papers.arxiv_2309_07204.exists_coprime_fin_classNumber_div_mulHeight₁_le`.
- `\label{lUnitCount}` (lines 461–468):
  `Papers.arxiv_2309_07204.eq_empty_units_infinitePlace_le_of_lt_one`,
  `Papers.arxiv_2309_07204.finite_units_infinitePlace_le`,
  `Papers.arxiv_2309_07204.exists_ncard_units_infinitePlace_le_bound`.
- `\label{lGeneratorCount}` (lines 470–477):
  `Papers.arxiv_2309_07204.finite_units_mul_mulHeight₁_le`,
  `Papers.arxiv_2309_07204.exists_ncard_units_mul_mulHeight₁_le_bound`.
- `\label{lWidmer}` (lines 479–486):
  `Papers.arxiv_2309_07204.eq_empty_ringOfIntegers_mulHeight₁_le_of_lt_one`,
  `Papers.arxiv_2309_07204.exists_ncard_ringOfIntegers_mulHeight₁_le_bound`.

## Formalization notes

In `TorsionV7.tex` lines 439–442 (`\label{lSmallGen}`), the source
writes: "If $\mathfrak{a} \in \mathcal{I}_F$, then there exists $\alpha \in F^\times$ such that
$H_F(\alpha) \ll \mathrm{N}_{F/\mathbb{Q}}(\alpha)$ and $\mathfrak{a} = (\alpha)$", where
$\mathcal{I}_F$ was defined on line 290 as the set of all nonzero ideals of $\mathcal{O}_F$.
1. **Principality omission**: When $|\mathrm{Cl}_F| > 1$, a non-principal ideal
   $\mathfrak{a} \in \mathcal{I}_F$ has no single generator in $\mathcal{O}_F$ or $F^\times$
   (refuted on $F = \mathbb{Q}(\sqrt{-5})$ by
   `erratum_lSmallGen_nonprincipal_counterexample`). Downstream in `\label{lFraction}` (line 452),
   `\label{lSmallGen}` is invoked exclusively on principal ideals $I \mathfrak{C}_i$.
2. **Signed field norm vs. ideal/absolute norm**: Reading $H_F(\alpha) \le C \cdot
   \mathrm{N}_{F/\mathbb{Q}}(\alpha)$ literally with the signed field norm fails for principal
   ideals generated by elements of negative norm in fields lacking units of norm $-1$, such as
   $\mathfrak{a} = (1 - \sqrt{3})$ in $F = \mathbb{Q}(\sqrt{3})$ where every generator has
   $\mathrm{N}_{F/\mathbb{Q}}(\alpha) = -2 < 0 < 1 \le H_F(\alpha)$ (refuted by
   `erratum_lSmallGen_signed_norm_counterexample`). The sharp repaired theorem
   `exists_generator_mulHeight₁_le_mul_absNorm` proves
   $H_F(\alpha) \le C \cdot \mathrm{N}_{F/\mathbb{Q}}(\mathfrak{a}) =
   C \cdot |\mathrm{N}_{F/\mathbb{Q}}(\alpha)|$ for every nonzero principal ideal
   $\mathfrak{a} \subseteq \mathcal{O}_F$.
-/

public section

open scoped NumberField QuadraticAlgebra nonZeroDivisors
open Height Ideal Module NumberField

namespace Papers.arxiv_2309_07204

/-! ### Logarithmic-to-power dominance helper -/

/-- Any power of `max 1 (log B)` is uniformly dominated on `[1, ∞)` by `B ^ δ` for every `δ > 0`. -/
private lemma exists_max_one_log_pow_le_rpow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M > (0 : ℝ), ∀ {B : ℝ}, 1 ≤ B → (max 1 (Real.log B)) ^ k ≤ M * B ^ δ := by
  rcases k.eq_zero_or_pos with rfl | hk
  · refine ⟨1, zero_lt_one, fun {B} hB ↦ ?_⟩
    rw [pow_zero, one_mul]
    exact Real.one_le_rpow hB hδ.le
  · let η : ℝ := δ / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hη : 0 < η := div_pos hδ hk_pos
    let κ : ℝ := max 1 η⁻¹
    have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨κ ^ k, pow_pos hκ k, fun {B} hB ↦ ?_⟩
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
    have hlog_nn : 0 ≤ Real.log B := Real.log_nonneg hB
    have hexp : Real.log B * η + 1 ≤ B ^ η := by
      rw [Real.rpow_def_of_pos hBpos]
      exact Real.add_one_le_exp (Real.log B * η)
    have hBη1 : 1 ≤ B ^ η := by linarith [mul_nonneg hlog_nn hη.le]
    have hbase : max 1 (Real.log B) ≤ κ * B ^ η := by
      refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left 1 η⁻¹) hBη1) ?_
      have hlog_eq : Real.log B = η⁻¹ * (Real.log B * η) := by
        have h1 : η⁻¹ * η = 1 := inv_mul_cancel₀ hη.ne'
        linear_combination -(Real.log B * h1)
      calc Real.log B
          = η⁻¹ * (Real.log B * η) := hlog_eq
        _ ≤ κ * (Real.log B * η + 1) := by
            refine mul_le_mul (le_max_right 1 η⁻¹) (by linarith) (mul_nonneg hlog_nn hη.le) hκ.le
        _ ≤ κ * B ^ η := mul_le_mul_of_nonneg_left hexp hκ.le
    calc (max 1 (Real.log B)) ^ k
        ≤ (κ * B ^ η) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = κ ^ k * (B ^ η) ^ k := mul_pow κ (B ^ η) k
      _ = κ ^ k * B ^ δ := by
          rw [← Real.rpow_natCast (B ^ η) k, ← Real.rpow_mul hBpos.le,
            div_mul_cancel₀ δ hk_pos.ne']

/-! ### Balanced generators of principal ideals and erratum counterexamples -/

section SmallGenerator

variable (F : Type*) [Field F] [NumberField F]

/-- Every number field `F` admits a constant `C > 0` such that every nonzero principal ideal
`𝔞` of `𝓞 F` is generated by some nonzero `α : 𝓞 F` with
`Height.mulHeight₁ (α : F) ≤ C * Ideal.absNorm 𝔞` and
`|(Algebra.norm ℚ (α : F) : ℝ)| = Ideal.absNorm 𝔞`. -/
theorem exists_generator_mulHeight₁_le_mul_absNorm :
    ∃ C > (0 : ℝ), ∀ {𝔞 : Ideal (𝓞 F)}, 𝔞 ≠ ⊥ → 𝔞.IsPrincipal →
      ∃ α : 𝓞 F, α ≠ 0 ∧ Ideal.span {α} = 𝔞 ∧
        |(Algebra.norm ℚ (α : F) : ℝ)| = (Ideal.absNorm 𝔞 : ℝ) ∧
        Height.mulHeight₁ (α : F) ≤ C * (Ideal.absNorm 𝔞 : ℝ) ∧
        Height.mulHeight₁ (α : F) ≤ C * |(Algebra.norm ℚ (α : F) : ℝ)| := by
  classical
  let u := _root_.NumberField.Units.fundSystem F
  have hu : _root_.NumberField.Units.IsMaxRank u :=
    _root_.NumberField.Units.isMaxRank_fundSystem F
  let c₁ : ℝ := _root_.NumberField.Units.rank F *
    ∑ j, ‖_root_.NumberField.Units.logEmbedding F (Additive.ofMul (u j))‖
  have hc₁ : 0 ≤ c₁ := by positivity
  let d : ℕ := finrank ℚ F
  have hd : 0 < d := Module.finrank_pos
  let C : ℝ := Real.exp ((d : ℝ) * c₁)
  refine ⟨C, Real.exp_pos _, fun {𝔞} h0 hprinc ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hprinc.principal
  have hx₀_ne : x₀ ≠ 0 := by
    rintro rfl
    apply h0
    rw [hx₀, Submodule.span_zero_singleton]
  have hx₀F : (x₀ : F) ≠ 0 := _root_.NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hx₀_ne
  obtain ⟨n, hn⟩ :=
    TauCeti.NumberField.Units.exists_forall_norm_embedding_prod_zpow_mul_mem_Icc hu hx₀F
  let ε : (𝓞 F)ˣ := ∏ j, u j ^ n j
  let α : 𝓞 F := (ε : 𝓞 F) * x₀
  have hα_ne : α ≠ 0 := mul_ne_zero (Units.ne_zero ε) hx₀_ne
  have hspan : Ideal.span {α} = 𝔞 := by
    rw [hx₀]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨(ε : 𝓞 F), mul_comm _ _⟩
    · rw [Ideal.span_singleton_le_span_singleton]
      refine ⟨(ε⁻¹ : (𝓞 F)ˣ), ?_⟩
      calc x₀ = (1 : 𝓞 F) * x₀ := (one_mul x₀).symm
        _ = ((ε⁻¹ : (𝓞 F)ˣ) * (ε : 𝓞 F)) * x₀ := by rw [Units.inv_mul]
        _ = α * (ε⁻¹ : (𝓞 F)ˣ) := by simp [α, mul_assoc, mul_comm]
  have hnorm_eq : |(Algebra.norm ℚ (α : F) : ℝ)| = (Ideal.absNorm 𝔞 : ℝ) := by
    rw [← hspan, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← Algebra.coe_norm_int, Rat.cast_intCast]
  have hnorm_x₀ : |(Algebra.norm ℚ (x₀ : F) : ℝ)| = (Ideal.absNorm 𝔞 : ℝ) := by
    have hspan_x₀ : Ideal.span {x₀} = 𝔞 := hx₀.symm
    rw [← hspan_x₀, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← Algebra.coe_norm_int, Rat.cast_intCast]
  have hN1 : (1 : ℝ) ≤ |(Algebra.norm ℚ (x₀ : F) : ℝ)| :=
    _root_.NumberField.RingOfIntegers.one_le_abs_norm hx₀_ne
  let R : ℝ := Real.exp c₁ * |(Algebra.norm ℚ (x₀ : F) : ℝ)| ^ (1 / (d : ℝ))
  have hR1 : 1 ≤ R :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp hc₁) (Real.one_le_rpow hN1 (by positivity))
  have hy_ne : (![α, 1] : Fin 2 → 𝓞 F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have hH_le : Height.mulHeight₁ (α : F) ≤ R ^ d := by
    have htuple : Height.mulHeight (fun i : Fin 2 ↦ ((![α, 1] : Fin 2 → 𝓞 F) i : F)) ≤ R ^ d := by
      refine _root_.NumberField.mulHeight_le_pow_finrank_of_forall_le hy_ne fun i w ↦ ?_
      fin_cases i
      · change w (α : F) ≤ R
        rw [← _root_.NumberField.InfinitePlace.norm_embedding_eq]
        have hαF : (α : F) = ((ε : (𝓞 F)ˣ) : F) * (x₀ : F) := by
          simp [α, _root_.NumberField.RingOfIntegers.coe_eq_algebraMap]
        rw [hαF]
        exact (hn w.embedding).2
      · change w ((1 : 𝓞 F) : F) ≤ R
        rw [_root_.NumberField.RingOfIntegers.coe_eq_algebraMap, map_one, map_one]
        exact hR1
    have hfun : (fun i : Fin 2 ↦ ((![α, 1] : Fin 2 → 𝓞 F) i : F)) = ![(α : F), 1] := by
      ext i
      fin_cases i <;> simp
    rw [Height.mulHeight₁_eq_mulHeight, ← hfun]
    exact htuple
  have hRd : R ^ d = C * (Ideal.absNorm 𝔞 : ℝ) := by
    calc R ^ d
        = (Real.exp c₁) ^ d * (|(Algebra.norm ℚ (x₀ : F) : ℝ)| ^ (1 / (d : ℝ))) ^ d :=
          mul_pow _ _ d
      _ = C * |(Algebra.norm ℚ (x₀ : F) : ℝ)| := by
          rw [← Real.exp_nat_mul, one_div,
            Real.rpow_inv_natCast_pow (abs_nonneg _) hd.ne']
      _ = C * (Ideal.absNorm 𝔞 : ℝ) := by rw [hnorm_x₀]
  have hH_bound : Height.mulHeight₁ (α : F) ≤ C * (Ideal.absNorm 𝔞 : ℝ) := hH_le.trans_eq hRd
  exact ⟨α, hα_ne, hspan, hnorm_eq, hH_bound, hnorm_eq.symm ▸ hH_bound⟩

/-- When `𝓞 F` is a principal ideal ring, every nonzero ideal `𝔞` of `𝓞 F` admits a nonzero
generator `α : 𝓞 F` with `Height.mulHeight₁ (α : F) ≤ C * Ideal.absNorm 𝔞`. -/
theorem exists_generator_mulHeight₁_le_mul_absNorm_of_isPrincipalIdealRing
    [IsPrincipalIdealRing (𝓞 F)] :
    ∃ C > (0 : ℝ), ∀ {𝔞 : Ideal (𝓞 F)}, 𝔞 ≠ ⊥ →
      ∃ α : 𝓞 F, α ≠ 0 ∧ Ideal.span {α} = 𝔞 ∧
        |(Algebra.norm ℚ (α : F) : ℝ)| = (Ideal.absNorm 𝔞 : ℝ) ∧
        Height.mulHeight₁ (α : F) ≤ C * (Ideal.absNorm 𝔞 : ℝ) ∧
        Height.mulHeight₁ (α : F) ≤ C * |(Algebra.norm ℚ (α : F) : ℝ)| := by
  obtain ⟨C, hC, hgen⟩ := exists_generator_mulHeight₁_le_mul_absNorm F
  exact ⟨C, hC, fun {𝔞} h0 ↦ hgen h0 (IsPrincipalIdealRing.principal 𝔞)⟩

end SmallGenerator

section SmallGeneratorCounterexamples

/-- Over `ℚ(√-5)`, there exists a nonzero ideal `𝔞` of `𝓞 ℚ(√-5)` that is generated neither by
any element of `𝓞 ℚ(√-5)` as an integral ideal nor by any element of `ℚ(√-5)` as a fractional
ideal, showing that principality cannot be omitted when choosing a single generator. -/
theorem erratum_lSmallGen_nonprincipal_counterexample :
    ∃ 𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)),
      𝔞 ≠ ⊥ ∧ ¬ 𝔞.IsPrincipal ∧
      (∀ α : 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0), Ideal.span {α} ≠ 𝔞) ∧
      (∀ α : QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0,
        FractionalIdeal.spanSingleton (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))⁰ α ≠
          (𝔞 : FractionalIdeal (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))⁰
            (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))) := by
  let K := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
  let 𝔞 : Ideal (𝓞 K) :=
    Ideal.span {(2 : 𝓞 K),
      _root_.NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -5)) - 1}
  have hnot_princ : ¬ 𝔞.IsPrincipal :=
    TauCeti.NumberField.SqrtNegFive.not_isPrincipal_span_two_integralSqrt_sub_one
  have hne_bot : 𝔞 ≠ ⊥ := fun hbot ↦ hnot_princ (hbot ▸ bot_isPrincipal)
  refine ⟨𝔞, hne_bot, hnot_princ, fun α hspan ↦ hnot_princ ⟨α, hspan.symm⟩, fun α hfrac ↦ ?_⟩
  have hmem : α ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← hfrac]
    exact FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ α
  obtain ⟨α₀, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hmem
  have hspan_coe :
      (Ideal.span {α₀} : FractionalIdeal (𝓞 K)⁰ K) = (𝔞 : FractionalIdeal (𝓞 K)⁰ K) := by
    rwa [FractionalIdeal.coeIdeal_span_singleton]
  have hspan : Ideal.span {α₀} = 𝔞 := FractionalIdeal.coeIdeal_injective hspan_coe
  exact hnot_princ ⟨α₀, hspan.symm⟩

/-- `3` is not a square in `ℤ`, making `QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0` a number field
modelling `ℚ(√3)`. -/
local instance fact_not_isSquare_three : Fact (¬ IsSquare (3 : ℤ)) :=
  ⟨Int.prime_three.not_isSquare⟩

/-- Over `ℚ(√3)`, the nonzero principal ideal `𝔞 = (1 - √3)` has the property that every
fractional-ideal or integral-ideal generator `α` satisfies `Algebra.norm ℚ α = -2 < 0`, so
`Height.mulHeight₁ α ≤ C * Algebra.norm ℚ α` fails for every positive constant `C`. -/
theorem erratum_lSmallGen_signed_norm_counterexample :
    ∃ 𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0)),
      𝔞 ≠ ⊥ ∧ 𝔞.IsPrincipal ∧
      ∀ α : QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0,
        FractionalIdeal.spanSingleton (𝓞 (QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0))⁰ α =
          (𝔞 : FractionalIdeal (𝓞 (QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0))⁰
            (QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0)) →
          Algebra.norm ℚ α = -2 ∧
            ∀ {C : ℝ}, 0 < C → ¬ (Height.mulHeight₁ α ≤ C * (Algebra.norm ℚ α : ℝ)) := by
  let K := QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0
  let θ : 𝓞 K :=
    _root_.NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 3))
  let α₀ : 𝓞 K := 1 - θ
  let 𝔞 : Ideal (𝓞 K) := Ideal.span {α₀}
  have hα₀K : (α₀ : K) = ⟨1, -1⟩ := by
    have hθ : (θ : K) = QuadraticAlgebra.omega := by
      rw [_root_.NumberField.RingOfIntegers.coe_eq_algebraMap,
        _root_.NumberField.algebraMap_integralSqrt]
    have hsub : (α₀ : K) = 1 - (θ : K) := by
      simp [α₀, _root_.NumberField.RingOfIntegers.coe_eq_algebraMap]
    rw [hsub, hθ]
    exact QuadraticAlgebra.ext (by dsimp [K]; simp) (by dsimp [K]; simp)
  have hnorm_α₀ : Algebra.norm ℚ (α₀ : K) = -2 := by
    rw [hα₀K, Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
    norm_num
  have hα₀K_ne : (α₀ : K) ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hnorm_α₀
    norm_num at hnorm_α₀
  have hα₀_ne : α₀ ≠ 0 := _root_.NumberField.RingOfIntegers.coe_ne_zero_iff.mp hα₀K_ne
  have hne_bot : 𝔞 ≠ ⊥ := fun hbot ↦ hα₀_ne (Ideal.span_singleton_eq_bot.mp hbot)
  refine ⟨𝔞, hne_bot, ⟨α₀, rfl⟩, fun α hfrac ↦ ?_⟩
  have hfrac' :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ α = FractionalIdeal.spanSingleton (𝓞 K)⁰ (α₀ : K) := by
    rwa [FractionalIdeal.coeIdeal_span_singleton] at hfrac
  have hα_ne : α ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, FractionalIdeal.spanSingleton_eq_zero_iff] at hfrac'
    exact hα₀K_ne hfrac'
  let v : Kˣ := Units.mk0 α hα_ne * (Units.mk0 (α₀ : K) hα₀K_ne)⁻¹
  have hv_princ : toPrincipalIdeal (𝓞 K) K v = 1 := by
    apply Units.ext
    rw [Units.val_one, coe_toPrincipalIdeal]
    simp only [v, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [map_mul, hfrac', ← map_mul, mul_inv_cancel₀ hα₀K_ne, map_one]
  obtain ⟨u, hu⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff v).mp hv_princ
  have hα_eq : α = ((u : 𝓞 K) : K) * (α₀ : K) := by
    have hv_val : (v : K) = ((u : 𝓞 K) : K) := by
      simpa [_root_.NumberField.RingOfIntegers.coe_eq_algebraMap] using congrArg Units.val hu.symm
    have hv_def : (v : K) = α * (α₀ : K)⁻¹ := by
      simp [v]
    rw [hv_def] at hv_val
    calc α = (α * (α₀ : K)⁻¹) * (α₀ : K) := (div_mul_cancel₀ α hα₀K_ne).symm
      _ = ((u : 𝓞 K) : K) * (α₀ : K) := by rw [hv_val]
  have hu_abs : |Algebra.norm ℚ ((u : 𝓞 K) : K)| = 1 := _root_.NumberField.Units.norm K u
  have hu_ne_neg : Algebra.norm ℚ ((u : 𝓞 K) : K) ≠ -1 :=
    TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd
      QuadraticAlgebra.minpoly_integralSqrt_omega QuadraticAlgebra.adjoin_integralSqrt_omega
      Int.prime_three.squarefree (p := 3) (by decide) dvd_rfl (u : 𝓞 K)
  have hu_one : Algebra.norm ℚ ((u : 𝓞 K) : K) = 1 := by
    rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp hu_abs with h1 | hneg1
    · exact h1
    · exact absurd hneg1 hu_ne_neg
  have hnorm_α : Algebra.norm ℚ α = -2 := by
    rw [hα_eq, map_mul, hu_one, one_mul, hnorm_α₀]
  refine ⟨hnorm_α, fun {C} hC hle ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ Height.mulHeight₁ α := Height.one_le_mulHeight₁ α
  rw [hnorm_α, Rat.cast_neg, Rat.cast_ofNat] at hle
  linarith

end SmallGeneratorCounterexamples

/-! ### Denominator ideals and fractional representations with prescribed class gcd -/

section FractionRepresentation

variable (F : Type*) [Field F] [NumberField F]

/-- Every number field `F` admits a finite family of nonzero integral ideals of `𝓞 F` indexed by
`Fin (NumberField.classNumber F)` that represents each ideal class in `ClassGroup (𝓞 F)`
bijectively. -/
theorem exists_integral_classGroup_reps :
    ∃ (C_rep : Fin (_root_.NumberField.classNumber F) → Ideal (𝓞 F)) (hC0 : ∀ i, C_rep i ≠ ⊥),
      Function.Bijective
        (fun i ↦ ClassGroup.mk0 ⟨C_rep i, mem_nonZeroDivisors_of_ne_zero (hC0 i)⟩) := by
  let e : Fin (_root_.NumberField.classNumber F) ≃ ClassGroup (𝓞 F) :=
    (Fintype.equivFinOfCardEq rfl).symm
  choose J hJ using fun i ↦ ClassGroup.mk0_surjective (e i)
  refine ⟨fun i ↦ (J i : Ideal (𝓞 F)), fun i ↦ nonZeroDivisors.coe_ne_zero (J i), ?_⟩
  have heq : (fun i ↦ ClassGroup.mk0 ⟨(J i : Ideal (𝓞 F)),
      mem_nonZeroDivisors_of_ne_zero (nonZeroDivisors.coe_ne_zero (J i))⟩) = e := by
    ext i
    simpa using hJ i
  rw [heq]
  exact e.bijective

variable {F}

/-- As a fractional ideal of `F`, the denominator ideal `Algebra.denIdeal F α` of `α : F` equals
the inverse of `1 ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ α`. -/
theorem coeIdeal_denIdeal_eq_inv_one_sup_spanSingleton (α : F) :
    ((Algebra.denIdeal F α : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) =
      ((1 : FractionalIdeal (𝓞 F)⁰ F) ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ α)⁻¹ := by
  let I : Ideal (𝓞 F) := Algebra.denIdeal F α
  let M : FractionalIdeal (𝓞 F)⁰ F := 1 ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ α
  have h1leM : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ M := le_sup_left
  have hM0 : M ≠ 0 := by
    intro h0
    have h10 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ 0 := h0 ▸ h1leM
    exact one_ne_zero (le_bot_iff.mp h10)
  have hIM_le : (I : FractionalIdeal (𝓞 F)⁰ F) * M ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    intro u hu v hv
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hu
    obtain ⟨s, hs⟩ := (Algebra.mem_denIdeal_iff F).mp hr
    have hv' : v ∈ ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ⊔
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ α : Submodule (𝓞 F) F) := by
      have hv_sub : v ∈ (M : Submodule (𝓞 F) F) := hv
      rwa [FractionalIdeal.coeToSubmodule_sup] at hv_sub
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv'
    rw [mul_add]
    refine (1 : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.add_mem ?_ ?_
    · obtain ⟨t₁, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hv₁
      exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨r * t₁, map_mul _ _ _⟩
    · obtain ⟨t₂, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hv₂
      refine (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨t₂ * s, ?_⟩
      rw [map_mul, Algebra.smul_def, ← hs]
      ring
  have hle_inv : (I : FractionalIdeal (𝓞 F)⁰ F) ≤ M⁻¹ := by
    calc (I : FractionalIdeal (𝓞 F)⁰ F)
        = M⁻¹ * ((I : FractionalIdeal (𝓞 F)⁰ F) * M) := by
            rw [mul_comm M⁻¹, mul_assoc, mul_inv_cancel₀ hM0, mul_one]
      _ ≤ M⁻¹ * 1 := mul_le_mul_right hIM_le M⁻¹
      _ = M⁻¹ := mul_one _
  refine le_antisymm hle_inv ?_
  intro x hx
  have hx_mul : ∀ y ∈ M, x * y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    intro y hy
    rw [← inv_mul_cancel₀ hM0]
    exact FractionalIdeal.mul_mem_mul hx hy
  have hx1 : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa using hx_mul 1 (h1leM (FractionalIdeal.one_mem_one (𝓞 F)⁰))
  obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx1
  have hrα : algebraMap (𝓞 F) F r * α ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    refine hx_mul α ?_
    exact (le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ α ≤ M)
      (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ α)
  obtain ⟨s, hs⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hrα
  have hrI : r ∈ I := (Algebra.mem_denIdeal_iff F).mpr ⟨s, hs.symm⟩
  exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨r, hrI, rfl⟩

/-- Given any finite full set `C_rep` of nonzero integral representatives for `ClassGroup (𝓞 F)`,
there exists `C_frac > 0` such that every nonzero `α : F` can be written as `α = t / t'` with
nonzero `t, t' : 𝓞 F` satisfying `Height.mulHeight₁ t ≤ C_frac * Height.mulHeight₁ α`,
`Height.mulHeight₁ t' ≤ C_frac * Height.mulHeight₁ α`,
`Ideal.span {t} ⊔ Ideal.span {t'} = C_rep i`, and
`Ideal.span {t'} = Algebra.denIdeal F α * C_rep i` for some `i`. -/
theorem exists_coprime_classRep_div_mulHeight₁_le {ι : Type*} [Finite ι]
    {C_rep : ι → Ideal (𝓞 F)} (hC0 : ∀ i, C_rep i ≠ ⊥)
    (hCsurj : ∀ c : ClassGroup (𝓞 F),
      ∃ i, ClassGroup.mk0 ⟨C_rep i, mem_nonZeroDivisors_of_ne_zero (hC0 i)⟩ = c) :
    ∃ C_frac > (0 : ℝ), ∀ {α : F}, α ≠ 0 →
      ∃ (t t' : 𝓞 F) (i : ι),
        t ≠ 0 ∧ t' ≠ 0 ∧ α = (t : F) / (t' : F) ∧
        Height.mulHeight₁ (t : F) ≤ C_frac * Height.mulHeight₁ α ∧
        Height.mulHeight₁ (t' : F) ≤ C_frac * Height.mulHeight₁ α ∧
        Ideal.span {t} ⊔ Ideal.span {t'} = C_rep i ∧
        Ideal.span {t'} = (Algebra.denIdeal F α : Ideal (𝓞 F)) * C_rep i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨C_gen, hC_gen, hgen⟩ := exists_generator_mulHeight₁_le_mul_absNorm F
  obtain ⟨i₀, -⟩ := hCsurj 1
  have hnorm_pos : ∀ j : ι, (0 : ℝ) < (Ideal.absNorm (C_rep j) : ℝ) := fun j ↦
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hC0 j)))
  let M_rep : ℝ := ∑ j : ι, (Ideal.absNorm (C_rep j) : ℝ)
  have hM_rep : 0 < M_rep :=
    lt_of_lt_of_le (hnorm_pos i₀)
      (Finset.single_le_sum (fun j _ ↦ (hnorm_pos j).le) (Finset.mem_univ i₀))
  let C_frac : ℝ := C_gen * M_rep
  refine ⟨C_frac, mul_pos hC_gen hM_rep, fun {α} hα ↦ ?_⟩
  let I : Ideal (𝓞 F) := Algebra.denIdeal F α
  have hI0 : I ≠ ⊥ := Algebra.denIdeal_ne_bot F (𝓞 F)⁰ α
  let I_nz : (Ideal (𝓞 F))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
  obtain ⟨i, hi⟩ := hCsurj (ClassGroup.mk0 I_nz)⁻¹
  let C_nz : (Ideal (𝓞 F))⁰ := ⟨C_rep i, mem_nonZeroDivisors_of_ne_zero (hC0 i)⟩
  have hIC0 : I * C_rep i ≠ ⊥ := mul_ne_zero hI0 (hC0 i)
  have hIC_princ : (I * C_rep i).IsPrincipal := by
    refine (ClassGroup.mk0_eq_one_iff (I_nz * C_nz).2).mp ?_
    rw [map_mul, hi, mul_inv_cancel]
  obtain ⟨t', ht'0, hspan_t', -, hHt'_le, -⟩ := hgen hIC0 hIC_princ
  have ht'_mem_I : t' ∈ I := by
    have hmem : t' ∈ I * C_rep i := hspan_t' ▸ Ideal.mem_span_singleton_self t'
    exact Ideal.mul_le_left hmem
  obtain ⟨t, ht_eq⟩ := (Algebra.mem_denIdeal_iff F).mp ht'_mem_I
  have ht'F0 : (t' : F) ≠ 0 := _root_.NumberField.RingOfIntegers.coe_ne_zero_iff.mpr ht'0
  have ht_eq' : (t : F) = (t' : F) * α := by
    simpa [_root_.NumberField.RingOfIntegers.coe_eq_algebraMap] using ht_eq.symm
  have htF0 : (t : F) ≠ 0 := ht_eq' ▸ mul_ne_zero ht'F0 hα
  have ht0 : t ≠ 0 := _root_.NumberField.RingOfIntegers.coe_ne_zero_iff.mp htF0
  have hdiv : α = (t : F) / (t' : F) := by
    rw [ht_eq', mul_div_cancel_left₀ α ht'F0]
  have hsup_eq : Ideal.span {t} ⊔ Ideal.span {t'} = C_rep i := by
    apply FractionalIdeal.coeIdeal_injective (K := F)
    dsimp only
    let J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ α
    have h1J : (I : FractionalIdeal (𝓞 F)⁰ F) * (1 ⊔ J) = 1 := by
      have hM0 : (1 : FractionalIdeal (𝓞 F)⁰ F) ⊔ J ≠ 0 := by
        intro h0
        exact one_ne_zero (le_bot_iff.mp (h0 ▸ (le_sup_left : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ _)))
      rw [show (I : FractionalIdeal (𝓞 F)⁰ F) = (1 ⊔ J)⁻¹ from
        coeIdeal_denIdeal_eq_inv_one_sup_spanSingleton α]
      exact inv_mul_cancel₀ hM0
    have hspan_t_frac : (Ideal.span {t} : FractionalIdeal (𝓞 F)⁰ F) =
        (C_rep i : FractionalIdeal (𝓞 F)⁰ F) * ((I : FractionalIdeal (𝓞 F)⁰ F) * J) := by
      rw [FractionalIdeal.coeIdeal_span_singleton, ht_eq.symm, map_mul,
        ← FractionalIdeal.coeIdeal_span_singleton, hspan_t', FractionalIdeal.coeIdeal_mul]
      ring
    have hspan_t'_frac : (Ideal.span {t'} : FractionalIdeal (𝓞 F)⁰ F) =
        (C_rep i : FractionalIdeal (𝓞 F)⁰ F) * ((I : FractionalIdeal (𝓞 F)⁰ F) * 1) := by
      rw [hspan_t', FractionalIdeal.coeIdeal_mul]
      ring
    rw [FractionalIdeal.coeIdeal_sup, hspan_t_frac, hspan_t'_frac, add_comm, ← mul_add,
      ← mul_add, ← FractionalIdeal.sup_eq_add, h1J, mul_one]
  have hrange_pair : Ideal.span (Set.range (![t, t'] : Fin 2 → 𝓞 F)) = C_rep i := by
    have hrng : Set.range (![t, t'] : Fin 2 → 𝓞 F) = {t, t'} := by
      ext x
      simp [or_comm]
    rw [hrng, Ideal.span_insert, hsup_eq]
  have hprod_pair :
      Height.mulHeight₁ α * (Ideal.absNorm (C_rep i) : ℝ) =
        ∏ v : _root_.NumberField.InfinitePlace F, (max (v (t : F)) (v (t' : F))) ^ v.mult := by
    have h1 := _root_.NumberField.mulHeight_mul_absNorm_span_range (![t, t'] : Fin 2 → 𝓞 F)
    have hfun : (fun j : Fin 2 ↦ ((![t, t'] : Fin 2 → 𝓞 F) j : F)) = ![(t : F), (t' : F)] := by
      ext j
      fin_cases j <;> rfl
    rw [hrange_pair, hfun, ← Height.mulHeight₁_div_eq_mulHeight, ← hdiv] at h1
    refine h1.trans (Finset.prod_congr rfl fun v _ ↦ ?_)
    congr 1
    refine eq_of_forall_ge_iff fun c ↦ ?_
    simp [ciSup_le_iff, Fin.forall_fin_two]
  have hprod_t' :
      (Ideal.absNorm (Ideal.span {t'}) : ℝ) =
        ∏ v : _root_.NumberField.InfinitePlace F, v (t' : F) ^ v.mult := by
    have h1 := _root_.NumberField.mulHeight_mul_absNorm_span_range (fun _ : Unit ↦ t')
    rw [Height.mulHeight_eq_one_of_subsingleton, one_mul, Set.range_const] at h1
    exact h1.trans (Finset.prod_congr rfl fun v _ ↦ by rw [ciSup_unique])
  let S : ℝ := (Ideal.absNorm (Ideal.span {t'}) : ℝ)
  have hS_pos : 0 < S :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (hspan_t' ▸ hIC0)))
  have hS_le : S ≤ Height.mulHeight₁ α * (Ideal.absNorm (C_rep i) : ℝ) := by
    rw [hprod_pair, show S = (Ideal.absNorm (Ideal.span {t'}) : ℝ) from rfl, hprod_t']
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    exact pow_le_pow_left₀ (apply_nonneg v _) (le_max_right _ _) _
  have hCi_le : (Ideal.absNorm (C_rep i) : ℝ) ≤ M_rep :=
    Finset.single_le_sum (fun j _ ↦ (hnorm_pos j).le) (Finset.mem_univ i)
  have hHt'_bound : Height.mulHeight₁ (t' : F) ≤ C_frac * Height.mulHeight₁ α := by
    calc Height.mulHeight₁ (t' : F)
        ≤ C_gen * (Ideal.absNorm (I * C_rep i) : ℝ) := hHt'_le
      _ = C_gen * S := by rw [← hspan_t']
      _ ≤ C_gen * (Height.mulHeight₁ α * (Ideal.absNorm (C_rep i) : ℝ)) :=
          mul_le_mul_of_nonneg_left hS_le hC_gen.le
      _ ≤ C_gen * (Height.mulHeight₁ α * M_rep) := by gcongr
      _ = C_frac * Height.mulHeight₁ α := by simp only [C_frac]; ring
  have hHt_inf : Height.mulHeight₁ (t : F) ≤
      ∏ v : _root_.NumberField.InfinitePlace F, max (v (t : F)) 1 ^ v.mult := by
    rw [_root_.NumberField.mulHeight₁_eq]
    refine mul_le_of_le_one_right (Finset.prod_nonneg fun v _ ↦ by positivity) ?_
    have hfin := _root_.NumberField.finprod_iSup_finitePlace_le_one (![t, 1] : Fin 2 → 𝓞 F)
    refine le_trans (le_of_eq ?_) hfin
    congr 1
    ext w
    refine eq_of_forall_ge_iff fun c ↦ ?_
    simp [ciSup_le_iff, Fin.forall_fin_two]
  have hHt'_inf : ∏ v : _root_.NumberField.InfinitePlace F, max (v (t' : F)) 1 ^ v.mult ≤
      Height.mulHeight₁ (t' : F) := by
    simpa using _root_.NumberField.prod_max_apply_one_le_mulHeight₁
      (Finset.univ : Finset (_root_.NumberField.InfinitePlace F)) ∅ (t' : F)
  have hHt_mul_S :
      Height.mulHeight₁ (t : F) * S ≤
        (Height.mulHeight₁ α * (Ideal.absNorm (C_rep i) : ℝ)) * (C_gen * S) := by
    calc Height.mulHeight₁ (t : F) * S
        ≤ (∏ v : _root_.NumberField.InfinitePlace F, max (v (t : F)) 1 ^ v.mult) *
            (∏ v : _root_.NumberField.InfinitePlace F, v (t' : F) ^ v.mult) :=
          mul_le_mul hHt_inf hprod_t'.le hS_pos.le (Finset.prod_nonneg fun v _ ↦ by positivity)
      _ = ∏ v : _root_.NumberField.InfinitePlace F, (max (v (t : F)) 1 * v (t' : F)) ^ v.mult := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun v _ ↦ (mul_pow _ _ _).symm
      _ ≤ ∏ v : _root_.NumberField.InfinitePlace F,
            (max (v (t : F)) (v (t' : F)) * max (v (t' : F)) 1) ^ v.mult := by
          refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have ha : 0 ≤ v (t : F) := apply_nonneg v _
          have hb : 0 ≤ v (t' : F) := apply_nonneg v _
          rw [max_mul_of_nonneg _ _ hb, one_mul]
          refine max_le ?_ ?_
          · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) hb (le_trans ha (le_max_left _ _))
          · calc v (t' : F) = v (t' : F) * 1 := (mul_one _).symm
              _ ≤ max (v (t : F)) (v (t' : F)) * max (v (t' : F)) 1 :=
                  mul_le_mul (le_max_right _ _) (le_max_right _ _) zero_le_one
                    (le_trans hb (le_max_right _ _))
      _ = (∏ v : _root_.NumberField.InfinitePlace F, (max (v (t : F)) (v (t' : F))) ^ v.mult) *
            (∏ v : _root_.NumberField.InfinitePlace F, max (v (t' : F)) 1 ^ v.mult) := by
          simp_rw [mul_pow]
          exact Finset.prod_mul_distrib
      _ ≤ (Height.mulHeight₁ α * (Ideal.absNorm (C_rep i) : ℝ)) * Height.mulHeight₁ (t' : F) := by
          rw [← hprod_pair]
          exact mul_le_mul_of_nonneg_left hHt'_inf (by positivity)
      _ ≤ (Height.mulHeight₁ α * (Ideal.absNorm (C_rep i) : ℝ)) * (C_gen * S) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [S, hspan_t'] using hHt'_le
  have hHt_le_Ci : Height.mulHeight₁ (t : F) ≤
      C_gen * (Ideal.absNorm (C_rep i) : ℝ) * Height.mulHeight₁ α := by
    refine le_of_mul_le_mul_right ?_ hS_pos
    calc Height.mulHeight₁ (t : F) * S
        ≤ (Height.mulHeight₁ α * (Ideal.absNorm (C_rep i) : ℝ)) * (C_gen * S) := hHt_mul_S
      _ = (C_gen * (Ideal.absNorm (C_rep i) : ℝ) * Height.mulHeight₁ α) * S := by ring
  have hHt_bound : Height.mulHeight₁ (t : F) ≤ C_frac * Height.mulHeight₁ α := by
    calc Height.mulHeight₁ (t : F)
        ≤ C_gen * (Ideal.absNorm (C_rep i) : ℝ) * Height.mulHeight₁ α := hHt_le_Ci
      _ ≤ C_gen * M_rep * Height.mulHeight₁ α := by gcongr
      _ = C_frac * Height.mulHeight₁ α := rfl
  exact ⟨t, t', i, ht0, ht'0, hdiv, hHt_bound, hHt'_bound, hsup_eq, hspan_t'⟩

/-- The absolute norm of the denominator ideal `Algebra.denIdeal F α` is at most the relative
multiplicative height `Height.mulHeight₁ α` for every `α : F`. -/
theorem absNorm_denIdeal_le_mulHeight₁ (α : F) :
    (Ideal.absNorm (Algebra.denIdeal F α : Ideal (𝓞 F)) : ℝ) ≤ Height.mulHeight₁ α := by
  rcases eq_or_ne α 0 with rfl | hα
  · have htop : (Algebra.denIdeal F (0 : F) : Ideal (𝓞 F)) = ⊤ := by
      ext r
      simp only [Submodule.mem_top, iff_true, Algebra.mem_denIdeal_iff, mul_zero]
      exact ⟨0, (map_zero _).symm⟩
    rw [htop, Ideal.absNorm_top, Nat.cast_one, Height.mulHeight₁_zero]
  · obtain ⟨C_rep, hC0, hCbij⟩ := exists_integral_classGroup_reps F
    obtain ⟨_, -, hfrac⟩ :=
      exists_coprime_classRep_div_mulHeight₁_le hC0 (fun c ↦ hCbij.surjective c)
    obtain ⟨t, t', i, -, -, hdiv, -, -, hsup, hspan_t'⟩ := hfrac hα
    have hCi_pos : (0 : ℝ) < (Ideal.absNorm (C_rep i) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hC0 i)))
    have hrange_pair : Ideal.span (Set.range (![t, t'] : Fin 2 → 𝓞 F)) = C_rep i := by
      have hrng : Set.range (![t, t'] : Fin 2 → 𝓞 F) = {t, t'} := by
        ext x
        simp [or_comm]
      rw [hrng, Ideal.span_insert, hsup]
    have hprod_pair :
        Height.mulHeight₁ α * (Ideal.absNorm (C_rep i) : ℝ) =
          ∏ v : _root_.NumberField.InfinitePlace F, (max (v (t : F)) (v (t' : F))) ^ v.mult := by
      have h1 := _root_.NumberField.mulHeight_mul_absNorm_span_range (![t, t'] : Fin 2 → 𝓞 F)
      have hfun : (fun j : Fin 2 ↦ ((![t, t'] : Fin 2 → 𝓞 F) j : F)) = ![(t : F), (t' : F)] := by
        ext j
        fin_cases j <;> rfl
      rw [hrange_pair, hfun, ← Height.mulHeight₁_div_eq_mulHeight, ← hdiv] at h1
      refine h1.trans (Finset.prod_congr rfl fun v _ ↦ ?_)
      congr 1
      refine eq_of_forall_ge_iff fun c ↦ ?_
      simp [ciSup_le_iff, Fin.forall_fin_two]
    have hprod_t' :
        (Ideal.absNorm (Ideal.span {t'}) : ℝ) =
          ∏ v : _root_.NumberField.InfinitePlace F, v (t' : F) ^ v.mult := by
      have h1 := _root_.NumberField.mulHeight_mul_absNorm_span_range (fun _ : Unit ↦ t')
      rw [Height.mulHeight_eq_one_of_subsingleton, one_mul, Set.range_const] at h1
      exact h1.trans (Finset.prod_congr rfl fun v _ ↦ by rw [ciSup_unique])
    refine le_of_mul_le_mul_right ?_ hCi_pos
    calc (Ideal.absNorm (Algebra.denIdeal F α : Ideal (𝓞 F)) : ℝ) * (Ideal.absNorm (C_rep i) : ℝ)
        = (Ideal.absNorm ((Algebra.denIdeal F α : Ideal (𝓞 F)) * C_rep i) : ℝ) := by
            rw [map_mul, Nat.cast_mul]
      _ = (Ideal.absNorm (Ideal.span {t'}) : ℝ) := by rw [← hspan_t']
      _ ≤ Height.mulHeight₁ α * (Ideal.absNorm (C_rep i) : ℝ) := by
          rw [hprod_t', hprod_pair]
          refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
          exact pow_le_pow_left₀ (apply_nonneg v _) (le_max_right _ _) _

variable (F) in
/-- Canonical specialization of `exists_coprime_classRep_div_mulHeight₁_le` furnishing both a
bijective `Fin (NumberField.classNumber F)`-indexed family of nonzero integral class-group
representatives and the uniform fractional-height constant `C_frac > 0`. -/
theorem exists_coprime_fin_classNumber_div_mulHeight₁_le :
    ∃ (C_rep : Fin (_root_.NumberField.classNumber F) → Ideal (𝓞 F)) (hC0 : ∀ i, C_rep i ≠ ⊥)
      (C_frac : ℝ),
      Function.Bijective
        (fun i ↦ ClassGroup.mk0 ⟨C_rep i, mem_nonZeroDivisors_of_ne_zero (hC0 i)⟩) ∧
      0 < C_frac ∧
      ∀ {α : F}, α ≠ 0 →
        ∃ (t t' : 𝓞 F) (i : Fin (_root_.NumberField.classNumber F)),
          t ≠ 0 ∧ t' ≠ 0 ∧ α = (t : F) / (t' : F) ∧
          Height.mulHeight₁ (t : F) ≤ C_frac * Height.mulHeight₁ α ∧
          Height.mulHeight₁ (t' : F) ≤ C_frac * Height.mulHeight₁ α ∧
          Ideal.span {t} ⊔ Ideal.span {t'} = C_rep i ∧
          Ideal.span {t'} = (Algebra.denIdeal F α : Ideal (𝓞 F)) * C_rep i := by
  obtain ⟨C_rep, hC0, hbij⟩ := exists_integral_classGroup_reps F
  obtain ⟨C_frac, hC_frac, hfrac⟩ :=
    exists_coprime_classRep_div_mulHeight₁_le hC0 (fun c ↦ hbij.surjective c)
  exact ⟨C_rep, hC0, C_frac, hbij, hC_frac, hfrac⟩

end FractionRepresentation

/-! ### Counting units, generators, and algebraic integers of bounded height -/

section HeightCounting

variable (F : Type*) [Field F] [NumberField F]

/-- When `X < 1`, no unit `u : (𝓞 F)ˣ` satisfies `w (u : F) ≤ X` at every infinite place `w`,
because the archimedean norm product of a unit equals `1`. -/
theorem eq_empty_units_infinitePlace_le_of_lt_one {X : ℝ} (hX : X < 1) :
    {u : (𝓞 F)ˣ | ∀ w : _root_.NumberField.InfinitePlace F, w (u : F) ≤ X} = ∅ := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hu
  let q : ℝ := max 0 X
  have hq0 : 0 ≤ q := le_max_left 0 X
  have hq1 : q < 1 := max_lt zero_lt_one hX
  have hnorm1 : Rat.cast |Algebra.norm ℚ (u : F)| = (1 : ℝ) := by
    rw [_root_.NumberField.Units.norm F u, Rat.cast_one]
  have hprod : (1 : ℝ) ≤ q ^ finrank ℚ F := by
    calc (1 : ℝ)
        = Rat.cast |Algebra.norm ℚ (u : F)| := hnorm1.symm
      _ = ∏ w : _root_.NumberField.InfinitePlace F, w (u : F) ^ w.mult :=
          (_root_.NumberField.InfinitePlace.prod_eq_abs_norm (u : F)).symm
      _ ≤ ∏ w : _root_.NumberField.InfinitePlace F, q ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ ↦ by positivity) fun w _ ↦ ?_
          exact pow_le_pow_left₀ (apply_nonneg w _)
            ((hu w).trans (le_max_right 0 X)) _
      _ = q ^ finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, _root_.NumberField.InfinitePlace.sum_mult_eq]
  have hlt1 : q ^ finrank ℚ F < 1 := pow_lt_one₀ hq0 hq1 Module.finrank_pos.ne'
  linarith

/-- For every `X : ℝ`, the set of units `u : (𝓞 F)ˣ` bounded by `X` at all infinite places is
finite. -/
theorem finite_units_infinitePlace_le (X : ℝ) :
    {u : (𝓞 F)ˣ | ∀ w : _root_.NumberField.InfinitePlace F, w (u : F) ≤ X}.Finite := by
  let M : ℝ := max 1 X
  refine (_root_.NumberField.Units.finite_mulHeight₁_le (K := F)
    (M ^ finrank ℚ F)).subset fun u hu ↦ ?_
  have hy_ne : (![(u : 𝓞 F), 1] : Fin 2 → 𝓞 F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have htuple : Height.mulHeight (fun i : Fin 2 ↦ ((![(u : 𝓞 F), 1] : Fin 2 → 𝓞 F) i : F)) ≤
      M ^ finrank ℚ F := by
    refine _root_.NumberField.mulHeight_le_pow_finrank_of_forall_le hy_ne fun i w ↦ ?_
    fin_cases i
    · exact (hu w).trans (le_max_right 1 X)
    · change w ((1 : 𝓞 F) : F) ≤ M
      rw [_root_.NumberField.RingOfIntegers.coe_eq_algebraMap, map_one, map_one]
      exact le_max_left 1 X
  have hfun : (fun i : Fin 2 ↦ ((![(u : 𝓞 F), 1] : Fin 2 → 𝓞 F) i : F)) = ![(u : F), 1] := by
    ext i
    fin_cases i <;> simp
  rw [Set.mem_ofPred_eq, Height.mulHeight₁_eq_mulHeight, ← hfun]
  exact htuple

/-- For every `ε > 0`, there exists `C > 0` depending only on `F` and `ε` such that for all
`X ≥ 0`, the number of units `u : (𝓞 F)ˣ` with `w (u : F) ≤ X` for all infinite places `w` is
at most `C * X ^ ε`. -/
theorem exists_ncard_units_infinitePlace_le_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {X : ℝ}, 0 ≤ X →
      (({u : (𝓞 F)ˣ |
        ∀ w : _root_.NumberField.InfinitePlace F, w (u : F) ≤ X}).ncard : ℝ) ≤ C * X ^ ε := by
  obtain ⟨C₀, hC₀, hunit⟩ := _root_.NumberField.Units.exists_ncard_mulHeight₁_le_bound F
  let d : ℕ := finrank ℚ F
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨M, hM, hlog⟩ := exists_max_one_log_pow_le_rpow (_root_.NumberField.Units.rank F)
    (div_pos hε hd_pos)
  refine ⟨C₀ * M, mul_pos hC₀ hM, fun {X} hX0 ↦ ?_⟩
  rcases lt_or_ge X 1 with hlt1 | hge1
  · rw [eq_empty_units_infinitePlace_le_of_lt_one F hlt1, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (mul_pos hC₀ hM).le (Real.rpow_nonneg hX0 ε)
  · have hsub : {u : (𝓞 F)ˣ | ∀ w : _root_.NumberField.InfinitePlace F, w (u : F) ≤ X} ⊆
        {u : (𝓞 F)ˣ | Height.mulHeight₁ (u : F) ≤ X ^ d} := by
      intro u hu
      have hy_ne : (![(u : 𝓞 F), 1] : Fin 2 → 𝓞 F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
      have htuple : Height.mulHeight (fun i : Fin 2 ↦ ((![(u : 𝓞 F), 1] : Fin 2 → 𝓞 F) i : F)) ≤
          X ^ d := by
        refine _root_.NumberField.mulHeight_le_pow_finrank_of_forall_le hy_ne fun i w ↦ ?_
        fin_cases i
        · exact hu w
        · change w ((1 : 𝓞 F) : F) ≤ X
          rw [_root_.NumberField.RingOfIntegers.coe_eq_algebraMap, map_one, map_one]
          exact hge1
      have hfun : (fun i : Fin 2 ↦ ((![(u : 𝓞 F), 1] : Fin 2 → 𝓞 F) i : F)) = ![(u : F), 1] := by
        ext i
        fin_cases i <;> simp
      rw [Set.mem_ofPred_eq, Height.mulHeight₁_eq_mulHeight, ← hfun]
      exact htuple
    have hB1 : 1 ≤ X ^ d := one_le_pow₀ hge1
    have hcard_le :
        (({u : (𝓞 F)ˣ | ∀ w : _root_.NumberField.InfinitePlace F, w (u : F) ≤ X}).ncard : ℝ) ≤
          (({u : (𝓞 F)ˣ | Height.mulHeight₁ (u : F) ≤ X ^ d}).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub
        (_root_.NumberField.Units.finite_mulHeight₁_le (X ^ d))
    calc (({u : (𝓞 F)ˣ | ∀ w : _root_.NumberField.InfinitePlace F, w (u : F) ≤ X}).ncard : ℝ)
        ≤ (({u : (𝓞 F)ˣ | Height.mulHeight₁ (u : F) ≤ X ^ d}).ncard : ℝ) := hcard_le
      _ ≤ C₀ * (max 1 (Real.log (X ^ d))) ^ _root_.NumberField.Units.rank F := hunit (X ^ d) hB1
      _ ≤ C₀ * (M * (X ^ d) ^ (ε / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (hlog hB1) hC₀.le
      _ = (C₀ * M) * X ^ ε := by
          rw [← Real.rpow_natCast X d, ← Real.rpow_mul hX0, mul_div_cancel₀ ε hd_pos.ne',
            mul_assoc]

variable {F} in
/-- For every nonzero `α : F` and every `X : ℝ`, only finitely many units `u : (𝓞 F)ˣ` satisfy
`Height.mulHeight₁ (α * (u : F)) ≤ X`. -/
theorem finite_units_mul_mulHeight₁_le {α : F} (hα : α ≠ 0) (X : ℝ) :
    {u : (𝓞 F)ˣ | Height.mulHeight₁ (α * (u : F)) ≤ X}.Finite := by
  refine (_root_.NumberField.Units.finite_mulHeight₁_le (K := F)
    (Height.mulHeight₁ α * max 1 X)).subset fun u hu ↦ ?_
  rw [Set.mem_ofPred_eq] at hu ⊢
  calc Height.mulHeight₁ (u : F)
      = Height.mulHeight₁ (α⁻¹ * (α * (u : F))) := by rw [inv_mul_cancel_left₀ hα]
    _ ≤ Height.mulHeight₁ α⁻¹ * Height.mulHeight₁ (α * (u : F)) := Height.mulHeight₁_mul_le _ _
    _ = Height.mulHeight₁ α * Height.mulHeight₁ (α * (u : F)) := by rw [Height.mulHeight₁_inv]
    _ ≤ Height.mulHeight₁ α * max 1 X :=
        mul_le_mul_of_nonneg_left (hu.trans (le_max_right 1 X)) (Height.mulHeight₁_nonneg α)

/-- For every `ε > 0`, there exists `C > 0` depending only on `F` and `ε` such that for every
nonzero `α : F` and every `X : ℝ` with `Height.mulHeight₁ α ≤ X`, the number of units
`u : (𝓞 F)ˣ` satisfying `Height.mulHeight₁ (α * (u : F)) ≤ X` is at most `C * X ^ ε`. -/
theorem exists_ncard_units_mul_mulHeight₁_le_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {α : F}, α ≠ 0 → ∀ {X : ℝ}, Height.mulHeight₁ α ≤ X →
      (({u : (𝓞 F)ˣ | Height.mulHeight₁ (α * (u : F)) ≤ X}).ncard : ℝ) ≤ C * X ^ ε := by
  obtain ⟨C₀, hC₀, hunit⟩ := _root_.NumberField.Units.exists_ncard_mulHeight₁_le_bound F
  obtain ⟨M, hM, hlog⟩ := exists_max_one_log_pow_le_rpow (_root_.NumberField.Units.rank F)
    (half_pos hε)
  refine ⟨C₀ * M, mul_pos hC₀ hM, fun {α} hα {X} hX ↦ ?_⟩
  have hX1 : 1 ≤ X := (Height.one_le_mulHeight₁ α).trans hX
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hsub : {u : (𝓞 F)ˣ | Height.mulHeight₁ (α * (u : F)) ≤ X} ⊆
      {u : (𝓞 F)ˣ | Height.mulHeight₁ (u : F) ≤ X ^ 2} := by
    intro u hu
    rw [Set.mem_ofPred_eq] at hu ⊢
    calc Height.mulHeight₁ (u : F)
        = Height.mulHeight₁ (α⁻¹ * (α * (u : F))) := by rw [inv_mul_cancel_left₀ hα]
      _ ≤ Height.mulHeight₁ α⁻¹ * Height.mulHeight₁ (α * (u : F)) := Height.mulHeight₁_mul_le _ _
      _ = Height.mulHeight₁ α * Height.mulHeight₁ (α * (u : F)) := by rw [Height.mulHeight₁_inv]
      _ ≤ X * X := mul_le_mul hX hu (Height.mulHeight₁_nonneg _) hX0
      _ = X ^ 2 := (sq X).symm
  have hXsq1 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have hcard_le :
      (({u : (𝓞 F)ˣ | Height.mulHeight₁ (α * (u : F)) ≤ X}).ncard : ℝ) ≤
        (({u : (𝓞 F)ˣ | Height.mulHeight₁ (u : F) ≤ X ^ 2}).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub (_root_.NumberField.Units.finite_mulHeight₁_le (X ^ 2))
  calc (({u : (𝓞 F)ˣ | Height.mulHeight₁ (α * (u : F)) ≤ X}).ncard : ℝ)
      ≤ (({u : (𝓞 F)ˣ | Height.mulHeight₁ (u : F) ≤ X ^ 2}).ncard : ℝ) := hcard_le
    _ ≤ C₀ * (max 1 (Real.log (X ^ 2))) ^ _root_.NumberField.Units.rank F := hunit (X ^ 2) hXsq1
    _ ≤ C₀ * (M * (X ^ 2) ^ (ε / 2)) := mul_le_mul_of_nonneg_left (hlog hXsq1) hC₀.le
    _ = (C₀ * M) * X ^ ε := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX0, Nat.cast_ofNat,
          mul_div_cancel₀ ε two_ne_zero, mul_assoc]

/-- When `X < 1`, no algebraic integer `α : 𝓞 F` satisfies `Height.mulHeight₁ (α : F) ≤ X`,
since multiplicative heights are always at least `1`. -/
theorem eq_empty_ringOfIntegers_mulHeight₁_le_of_lt_one {X : ℝ} (hX : X < 1) :
    {α : 𝓞 F | Height.mulHeight₁ (α : F) ≤ X} = ∅ := by
  ext α
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hle
  linarith [Height.one_le_mulHeight₁ (α : F)]

/-- For every `ε > 0`, there exists `C > 0` depending only on `F` and `ε` such that for all
`X ≥ 0`, the number of algebraic integers `α : 𝓞 F` with `Height.mulHeight₁ (α : F) ≤ X` is at
most `C * X ^ (1 + ε)`. -/
theorem exists_ncard_ringOfIntegers_mulHeight₁_le_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {X : ℝ}, 0 ≤ X →
      (({α : 𝓞 F | Height.mulHeight₁ (α : F) ≤ X}).ncard : ℝ) ≤ C * X ^ (1 + ε) := by
  obtain ⟨C₀, hC₀, hint⟩ := _root_.NumberField.RingOfIntegers.exists_ncard_mulHeight₁_le_bound F
  obtain ⟨M, hM, hlog⟩ := exists_max_one_log_pow_le_rpow (_root_.NumberField.Units.rank F) hε
  refine ⟨C₀ * M, mul_pos hC₀ hM, fun {X} hX0 ↦ ?_⟩
  rcases lt_or_ge X 1 with hlt1 | hge1
  · rw [eq_empty_ringOfIntegers_mulHeight₁_le_of_lt_one F hlt1, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (mul_pos hC₀ hM).le (Real.rpow_nonneg hX0 (1 + ε))
  · have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hge1
    calc (({α : 𝓞 F | Height.mulHeight₁ (α : F) ≤ X}).ncard : ℝ)
        ≤ C₀ * X * (max 1 (Real.log X)) ^ _root_.NumberField.Units.rank F := hint X hge1
      _ ≤ C₀ * X * (M * X ^ ε) :=
          mul_le_mul_of_nonneg_left (hlog hge1) (mul_nonneg hC₀.le hX0)
      _ = (C₀ * M) * (X ^ (1 : ℝ) * X ^ ε) := by
          rw [Real.rpow_one]
          ring
      _ = (C₀ * M) * X ^ (1 + ε) := by rw [← Real.rpow_add hXpos]

end HeightCounting

/-! ### Concrete non-vacuity witness over `ℚ` -/

/-- Non-vacuity witness over `ℚ` simultaneously instantiating small principal-ideal generators,
coprime fractional representations (`2 / 3`), and unit/generator/integer height counting bounds
at nontrivial thresholds. -/
theorem rat_heightPrerequisites_witness :
    (∃ C₁ > (0 : ℝ), ∃ α : 𝓞 ℚ, α ≠ 0 ∧ Ideal.span {α} = Ideal.span {(6 : 𝓞 ℚ)} ∧
      Height.mulHeight₁ (α : ℚ) ≤ C₁ * (Ideal.absNorm (Ideal.span {(6 : 𝓞 ℚ)}) : ℝ)) ∧
    (∃ C₂ > (0 : ℝ), ∃ t t' : 𝓞 ℚ, t ≠ 0 ∧ t' ≠ 0 ∧ ((2 / 3 : ℚ) : ℚ) = (t : ℚ) / (t' : ℚ) ∧
      Height.mulHeight₁ (t : ℚ) ≤ C₂ * Height.mulHeight₁ (2 / 3 : ℚ) ∧
      Height.mulHeight₁ (t' : ℚ) ≤ C₂ * Height.mulHeight₁ (2 / 3 : ℚ)) ∧
    (({u : (𝓞 ℚ)ˣ | Height.mulHeight₁ ((2 : ℚ) * (u : ℚ)) ≤ 2}).ncard = 2) ∧
    (({α : 𝓞 ℚ | Height.mulHeight₁ (α : ℚ) ≤ 1}).ncard = 3) := by
  refine ⟨?_, ?_, ?_, _root_.NumberField.RingOfIntegers.ncard_mulHeight₁_le_rat_one⟩
  · have : IsPrincipalIdealRing (𝓞 ℚ) :=
      IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom
        Rat.ringOfIntegersEquiv.symm.surjective
    obtain ⟨C₁, hC₁, hgen⟩ :=
      exists_generator_mulHeight₁_le_mul_absNorm_of_isPrincipalIdealRing ℚ
    have h6_ne : Ideal.span {(6 : 𝓞 ℚ)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      norm_num
    obtain ⟨α, hα0, hspan, -, hH, -⟩ := hgen h6_ne
    exact ⟨C₁, hC₁, α, hα0, hspan, hH⟩
  · obtain ⟨_, _, C₂, -, hC₂, hfrac⟩ := exists_coprime_fin_classNumber_div_mulHeight₁_le ℚ
    obtain ⟨t, t', _, ht0, ht'0, hdiv, hHt, hHt', -, -⟩ := hfrac (by norm_num : (2 / 3 : ℚ) ≠ 0)
    exact ⟨C₂, hC₂, t, t', ht0, ht'0, hdiv, hHt, hHt'⟩
  · have hset : {u : (𝓞 ℚ)ˣ | Height.mulHeight₁ ((2 : ℚ) * (u : ℚ)) ≤ 2} =
        {u : (𝓞 ℚ)ˣ | Height.mulHeight₁ (u : ℚ) ≤ 2} := by
      ext u
      have hu_pm : (u : ℚ) = 1 ∨ (u : ℚ) = -1 := by
        have habs : |(u : ℚ)| = 1 := by
          simpa using _root_.NumberField.Units.norm ℚ u
        exact abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp habs
      have h2H : Height.mulHeight₁ (2 : ℚ) = 2 := by
        simpa using _root_.NumberField.mulHeight₁_natCast (K := ℚ) 2
      simp only [Set.mem_ofPred_eq]
      rcases hu_pm with hu1 | huneg1
      · rw [hu1, mul_one, h2H, Height.mulHeight₁_one]
        norm_num
      · rw [huneg1, mul_neg_one, Height.mulHeight₁_neg, Height.mulHeight₁_neg, h2H,
          Height.mulHeight₁_one]
        norm_num
    rw [hset]
    exact _root_.NumberField.Units.ncard_mulHeight₁_le_rat (by norm_num : (1 : ℝ) ≤ 2)

end Papers.arxiv_2309_07204
