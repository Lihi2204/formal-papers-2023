/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "The Generalized Riemann
   Hypothesis from zeros of the zeta function", arXiv:2303.09510v3,
   https://arxiv.org/abs/2303.09510, DOI: https://doi.org/10.1007/s40993-023-00502-5. Original
   paper copyright (c) 2024 William D. Banks, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.LFunctions.FunctionalFactor
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized

import Papers.arxiv_2303_09510.Prelims
import Papers.arxiv_2303_09510.TwistedVonMangoldt
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# The Generalized Riemann Hypothesis from Zeros of the Zeta Function

This module formalizes the main equivalence theorem (Theorem 1.1) and Section 4
(*Proof of Theorem 1.1*) of William Banks, *The Generalized Riemann Hypothesis from zeros of the
zeta function* (`RHvsGRH_II-v3.tex`, `arXiv:2303.09510v3`), characterizing
`GeneralizedRiemannHypothesis` purely in terms of `RiemannHypothesis` and smoothed twisted sums
over the nontrivial zeros of `riemannZeta`.

In addition to both equivalent repaired formulations of the main theorem, this module formalizes
the literal printed statement `(ii)` of Theorem 1.1 (`Papers.arxiv_2303_09510.LiteralStatementII`),
its unconditional refutation under standard Lean axioms
(`Papers.arxiv_2303_09510.not_literalStatementII`), and a concrete joint intended-domain witness
(`Papers.arxiv_2303_09510.exists_intended_domain_witness_thm_RHvsGRH`).

## Main declarations

* `Papers.arxiv_2303_09510.LiteralStatementII`,
  `Papers.arxiv_2303_09510.literalStatementII_def`,
  `Papers.arxiv_2303_09510.literalStatementII_iff`: the literal printed statement `(ii)` of
  Theorem 1.1 (eq. `(1.1)`) with unscaled test argument `B (ρ.im / (2 * π * X))` and main term
  `(μ q / φ q) * (∫_{0}^{∞} B) * X`.
* `Papers.arxiv_2303_09510.thm_RHvsGRH`: primary equivalence between `GeneralizedRiemannHypothesis`
  and `RiemannHypothesis` plus the `O_{ξ, B, ε}(X ^ (1 / 2 + ε))` bound with test argument
  `B (ρ.im / (2 * π * (m / q) * X))` matching Section 4.
* `Papers.arxiv_2303_09510.thm_RHvsGRH_rescaled`: equivalent rescaled formulation keeping the
  test argument `B (ρ.im / (2 * π * X))` and scaling the main term to
  `(μ q / ((m / q) * φ q)) * (∫_{0}^{∞} B) * X`.
* `Papers.arxiv_2303_09510.not_literalStatementII`: unconditional refutation under standard Lean
  axioms of `Papers.arxiv_2303_09510.LiteralStatementII`.
* `Papers.arxiv_2303_09510.not_thm_RHvsGRH_literal_of_grh`: conditional refutation of
  `GeneralizedRiemannHypothesis ↔ Papers.arxiv_2303_09510.LiteralStatementII` under
  `GeneralizedRiemannHypothesis`.
* `Papers.arxiv_2303_09510.exists_intended_domain_witness_thm_RHvsGRH`: concrete joint witness
  at `m = 1`, `q = 3`, `ε = 1 / 4`, primitive odd quadratic `χ : DirichletCharacter ℂ 3`, and
  nonnegative `B ∈ C_c^∞(ℝ_{> 0})` with positive integral.

## Source correspondence

* `RHvsGRH_II-v3.tex`, Section 1 (Theorem 1.1, eq. `(1.1)`) and Section 4 (proof equations
  `(4.1)`, `(4.2)`, `(4.3)`, `(4.4)`):
  * `Papers.arxiv_2303_09510.LiteralStatementII`,
    `Papers.arxiv_2303_09510.literalStatementII_def`,
    `Papers.arxiv_2303_09510.literalStatementII_iff`,
    `Papers.arxiv_2303_09510.not_literalStatementII`,
    `Papers.arxiv_2303_09510.not_thm_RHvsGRH_literal_of_grh`.
  * `Papers.arxiv_2303_09510.thm_RHvsGRH`,
    `Papers.arxiv_2303_09510.thm_RHvsGRH_rescaled`,
    `Papers.arxiv_2303_09510.exists_intended_domain_witness_thm_RHvsGRH`.

## Mathematical notes

In Theorem 1.1(ii) (eq. `(1.1)`), the test argument `B(γ / (2π X))` appears alongside the main
term `(μ(q) / φ(q)) C_B X`, whereas Section 4 (eq. `(4.2)`) uses the scaled test argument
`B(γ / (2π ξ X))` with `ξ = m / q ∈ (0, 1)`. Substituting `X = Y / ξ` scales the linear main term
by `ξ⁻¹ ≠ 1`, while `cor_vonMangoldt_twist` forces the true main term at `Y` to have coefficient
`μ(q) / φ(q)`. Specializing at `m = 1, q = 3` (`ξ = 1 / 3`, `μ(3) / φ(3) = -1 / 2`) with a
nonnegative bump `B` of positive integral yields `(-1 / 3) C_B Y = O(Y^{3/4})` under
`RiemannHypothesis`, refuting `Papers.arxiv_2303_09510.LiteralStatementII` unconditionally under
standard Lean axioms (`Papers.arxiv_2303_09510.not_literalStatementII`). Including `ξ` in
`B(γ / (2π ξ X))` (`Papers.arxiv_2303_09510.thm_RHvsGRH`), or equivalently scaling the main term
to `(μ(q) / (ξ φ(q))) C_B X` (`Papers.arxiv_2303_09510.thm_RHvsGRH_rescaled`), yields the valid
equivalence proved in Section 4 (using the exact Gauss-sum Fourier identity without the extra
`χ(-1)` factor from `Papers.arxiv_2303_09510.Prelims`).
-/

public section

namespace Papers.arxiv_2303_09510

open Complex Real Filter Set Finset MeasureTheory Asymptotics
open scoped Topology ArithmeticFunction ContDiff

/-! ### 1. Literal printed statement `(ii)` of Theorem 1.1 -/

/-- Literal printed statement `(ii)` of the paper's main theorem: `RiemannHypothesis` together with
the `O_{ξ, B, ε}(X ^ (1 / 2 + ε))` estimate for the unscaled zero sum
`∑_{ζ(ρ) = 0, Re ρ = 1 / 2} m_ρ (m / q)^{-ρ} X(1 - ρ) B(Im ρ / (2π X))` plus
`(μ(q) / φ(q)) (∫_{0}^{∞} B) X` across all reduced fractions `m / q ∈ (0, 1)`. -/
@[expose]
def LiteralStatementII : Prop :=
  RiemannHypothesis ∧
    ∀ (m q : ℕ), 0 < m → m < q → m.Coprime q →
      ∀ (B : ℝ → ℂ), ContDiff ℝ ∞ B → HasCompactSupport B → tsupport B ⊆ Set.Ioi 0 →
        ∀ ε : ℝ, 0 < ε →
          (fun X : ℝ ↦
            (∑' ρ : ℂ,
              if riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 then
                (RiemannZeta.zetaZeroOrder ρ : ℂ) * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-ρ) *
                  RiemannZeta.functionalFactor (1 - ρ) * B (ρ.im / (2 * Real.pi * X))
              else 0) +
              ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
                (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ))
            =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε))

/-- Definitional equality for `Papers.arxiv_2303_09510.LiteralStatementII`. -/
lemma literalStatementII_def :
    LiteralStatementII =
      (RiemannHypothesis ∧
        ∀ (m q : ℕ), 0 < m → m < q → m.Coprime q →
          ∀ (B : ℝ → ℂ), ContDiff ℝ ∞ B → HasCompactSupport B → tsupport B ⊆ Set.Ioi 0 →
            ∀ ε : ℝ, 0 < ε →
              (fun X : ℝ ↦
                (∑' ρ : ℂ,
                  if riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 then
                    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-ρ) *
                      RiemannZeta.functionalFactor (1 - ρ) * B (ρ.im / (2 * Real.pi * X))
                  else 0) +
                  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
                    (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ))
                =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε))) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2303_09510.LiteralStatementII`. -/
theorem literalStatementII_iff :
    LiteralStatementII ↔
      RiemannHypothesis ∧
        ∀ (m q : ℕ), 0 < m → m < q → m.Coprime q →
          ∀ (B : ℝ → ℂ), ContDiff ℝ ∞ B → HasCompactSupport B → tsupport B ⊆ Set.Ioi 0 →
            ∀ ε : ℝ, 0 < ε →
              (fun X : ℝ ↦
                (∑' ρ : ℂ,
                  if riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 then
                    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-ρ) *
                      RiemannZeta.functionalFactor (1 - ρ) * B (ρ.im / (2 * Real.pi * X))
                  else 0) +
                  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
                    (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ))
                =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) :=
  Iff.rfl

/-! ### 2. Private helpers for critical-line zero sums and Big-O rescaling -/

private lemma zeta_zero_half_iff_strip (hRH : RiemannHypothesis) (ρ : ℂ) :
    (riemannZeta ρ = 0 ∧ ρ.re = 1 / 2) ↔ (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) :=
  ⟨fun ⟨hζ, hre⟩ ↦ ⟨hζ, by linarith, by linarith⟩,
    fun ⟨hζ, h0, h1⟩ ↦ ⟨hζ, riemannHypothesis_iff_strip.mp hRH ρ h0 h1 hζ⟩⟩

private lemma cor_vonMangoldt_twist_rat_half_isBigO (hRH : RiemannHypothesis) {m q : ℕ}
    (hm0 : 0 < m) (hq0 : 0 < q) {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    (hcomp : HasCompactSupport B) (hsupp : tsupport B ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    (fun X : ℝ ↦
      (∑' ρ : ℂ,
          if riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 then
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-ρ) *
              RiemannZeta.functionalFactor (1 - ρ) *
              B (ρ.im / (2 * Real.pi * ((m : ℝ) / (q : ℝ)) * X))
          else 0) +
        ∑' n : ℕ, (Λ n : ℂ) *
          Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m : ℝ) / (q : ℝ)) : ℂ)) *
          B ((n : ℝ) / X))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
  have hξ : (0 : ℝ) < (m : ℝ) / (q : ℝ) :=
    div_pos (Nat.cast_pos.mpr hm0) (Nat.cast_pos.mpr hq0)
  have hO := cor_vonMangoldt_twist_isBigO_half_add hξ hB hcomp hsupp hε
  refine hO.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with X
  simp only [zeta_zero_half_iff_strip hRH, Complex.ofReal_div]

private lemma isBigO_finset_sum {ι α E F : Type*} [NormedAddCommGroup E] [Norm F]
    {l : Filter α} {s : Finset ι} {f : ι → α → E} {g : α → F}
    (hf : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isBigO_comp_const_mul_rpow {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {c p : ℝ} (hc : 0 < c) (hf : f =O[Filter.atTop] (fun X : ℝ ↦ X ^ p)) :
    (fun X : ℝ ↦ f (c * X)) =O[Filter.atTop] (fun X : ℝ ↦ X ^ p) := by
  have htend : Tendsto (fun X : ℝ ↦ c * X) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have hcomp : (fun X : ℝ ↦ f (c * X)) =O[Filter.atTop] (fun X : ℝ ↦ (c * X) ^ p) :=
    hf.comp_tendsto htend
  have hrpow : (fun X : ℝ ↦ (c * X) ^ p) =O[Filter.atTop] (fun X : ℝ ↦ X ^ p) := by
    refine ((Asymptotics.isBigO_refl (fun X : ℝ ↦ X ^ p) Filter.atTop).const_mul_left
      (c ^ p)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact (Real.mul_rpow hc.le hX.le).symm
  exact hcomp.trans hrpow

private lemma summable_mul_smooth_div {B : ℝ → ℂ} {u₁ u₂ X : ℝ}
    (hX : 0 < X) (hsupp_Icc : ∀ u : ℝ, u ∉ Set.Icc u₁ u₂ → B u = 0) (w : ℕ → ℂ) :
    Summable fun n : ℕ ↦ w n * B ((n : ℝ) / X) := by
  refine summable_of_ne_finset_zero (s := Finset.Iic ⌊X * u₂⌋₊) fun n hn ↦ ?_
  have hlt : X * u₂ < (n : ℝ) :=
    Nat.lt_of_floor_lt (by simpa only [Finset.mem_Iic, not_le] using hn)
  have hdiv : u₂ < (n : ℝ) / X := (lt_div_iff₀ hX).mpr (by linarith)
  rw [hsupp_Icc _ fun hmem ↦ not_le.mpr hdiv hmem.2, mul_zero]

private lemma val_pos_and_coprime_of_isUnit {q : ℕ} [NeZero q] (hq : 1 < q)
    {m : ZMod q} (hm : IsUnit m) :
    0 < m.val ∧ m.val < q ∧ m.val.Coprime q := by
  have hcop : m.val.Coprime q := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hm
  have hpos : 0 < m.val := by
    rcases Nat.eq_zero_or_pos m.val with h0 | hpos
    · rw [h0, Nat.coprime_zero_left] at hcop
      omega
    · exact hpos
  exact ⟨hpos, m.val_lt, hcop⟩

/-! ### 3. Repaired equivalences between GRH and zeta-zero sums -/

/-- `GeneralizedRiemannHypothesis` holds if and only if `RiemannHypothesis` holds and for every
reduced rational `m / q ∈ (0, 1)` (`0 < m < q`, `m.Coprime q`), every smooth compactly supported
test function `B` on `(0, ∞)`, and every `ε > 0`, the twisted critical-line zeta-zero sum
`∑_{ζ(ρ) = 0, Re ρ = 1 / 2} m_ρ (m / q)^{-ρ} X(1 - ρ) B(Im ρ / (2π (m / q) X))` plus
`(μ(q) / φ(q)) (∫_{0}^{∞} B) X` is `O(X ^ (1 / 2 + ε))` as `X → ∞`. -/
theorem thm_RHvsGRH :
    GeneralizedRiemannHypothesis ↔
      RiemannHypothesis ∧
        ∀ (m q : ℕ), 0 < m → m < q → m.Coprime q →
          ∀ (B : ℝ → ℂ), ContDiff ℝ ∞ B → HasCompactSupport B → tsupport B ⊆ Set.Ioi 0 →
            ∀ ε : ℝ, 0 < ε →
              (fun X : ℝ ↦
                (∑' ρ : ℂ,
                  if riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 then
                    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-ρ) *
                      RiemannZeta.functionalFactor (1 - ρ) *
                      B (ρ.im / (2 * Real.pi * ((m : ℝ) / (q : ℝ)) * X))
                  else 0) +
                  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
                    (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ))
                =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
  refine ⟨fun hGRH ↦ ⟨(lem_ultraclean.mp hGRH).1, fun m q hm0 hmq hcop B hB hcomp hsupp ε hε ↦ ?_⟩,
    ?_⟩
  · have hq0 : 0 < q := lt_trans hm0 hmq
    have hstick := cor_vonMangoldt_twist_rat_half_isBigO (lem_ultraclean.mp hGRH).1 hm0 hq0 hB hcomp
      hsupp hε
    have hdrum := lem_green_of_grh hGRH hm0 hmq hcop hB hcomp hsupp hε
    refine (hstick.sub hdrum).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with X
    ring
  · rintro ⟨hRH, hsuper⟩
    refine lem_ultraclean.mpr ⟨hRH, fun q _ hq χ hχ B hB hcomp hsupp ε hε ↦ ?_⟩
    have ha0 : (Λ 0 : ℂ) = 0 := by simp
    obtain ⟨u₁, u₂, _, _, hsupp_Icc, _⟩ :=
      DirichletCharacter.exists_smooth_abel_summation (a := fun n : ℕ ↦ (Λ n : ℂ))
        ha0 hB hcomp hsupp
    set c_χ : ℂ := gaussSum χ ZMod.stdAddChar / (q : ℂ)
    let P_m : ZMod q → ℝ → ℂ := fun m X ↦
      ∑' n : ℕ, (Λ n : ℂ) *
        Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m.val : ℝ) / (q : ℝ)) : ℂ)) *
        B ((n : ℝ) / X)
    let M_q : ℝ → ℂ := fun X ↦
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
        (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ)
    have hχ_ne1 : χ ≠ 1 := mt hχ.eq_one_iff.mp (Nat.ne_of_gt hq)
    have hsum_inv_zero : ∑ m : ZMod q, χ⁻¹ m = 0 :=
      MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hχ_ne1)
    have hterm_O : ∀ m ∈ (Finset.univ : Finset (ZMod q)),
        (fun X : ℝ ↦ χ⁻¹ m * (P_m m X - M_q X))
          =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
      intro m _
      by_cases hm : IsUnit m
      · obtain ⟨hm_pos, hm_lt, hm_cop⟩ := val_pos_and_coprime_of_isUnit hq hm
        have hstick := cor_vonMangoldt_twist_rat_half_isBigO hRH hm_pos (lt_trans hm_pos hm_lt)
          hB hcomp hsupp hε
        have hsup_m := hsuper m.val q hm_pos hm_lt hm_cop B hB hcomp hsupp ε hε
        have hdiff : (fun X : ℝ ↦ P_m m X - M_q X)
            =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
          refine (hstick.sub hsup_m).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
          filter_upwards with X
          dsimp only [P_m, M_q]
          ring
        exact hdiff.const_mul_left (χ⁻¹ m)
      · have h0 : χ⁻¹ m = 0 := MulChar.map_nonunit χ⁻¹ hm
        simpa only [h0, zero_mul] using
          (Asymptotics.isBigO_zero (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) Filter.atTop)
    have hsum_O : (fun X : ℝ ↦ c_χ * ∑ m : ZMod q, χ⁻¹ m * (P_m m X - M_q X))
        =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) :=
      (isBigO_finset_sum hterm_O).const_mul_left c_χ
    refine hsum_O.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hS_m : ∀ m : ZMod q,
        Summable fun n : ℕ ↦
          χ⁻¹ m * ((Λ n : ℂ) *
            Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m.val : ℝ) / (q : ℝ)) : ℂ)) *
            B ((n : ℝ) / X)) := fun m ↦
      (summable_mul_smooth_div hX hsupp_Icc fun n ↦
        (Λ n : ℂ) *
          Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m.val : ℝ) / (q : ℝ)) : ℂ))).mul_left
        (χ⁻¹ m)
    have hpt : ∀ n : ℕ,
        (Λ n : ℂ) * χ n * B ((n : ℝ) / X) =
          c_χ * ∑ m : ZMod q,
            χ⁻¹ m * ((Λ n : ℂ) *
              Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m.val : ℝ) / (q : ℝ)) : ℂ)) *
              B ((n : ℝ) / X)) := fun n ↦ by
      have hχn := dirichletCharacter_apply_eq_sum_gaussSum hχ (n : ℤ)
      simp only [Int.cast_natCast] at hχn
      rw [hχn]
      dsimp only [c_χ]
      calc (Λ n : ℂ) *
            ((gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
              ∑ m : ZMod q, χ⁻¹ m *
                Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (m.val : ℝ) / (q : ℝ) : ℂ))) *
            B ((n : ℝ) / X)
          = (gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
              ((Λ n : ℂ) *
                (∑ m : ZMod q, χ⁻¹ m *
                  Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (m.val : ℝ) / (q : ℝ) : ℂ))) *
                B ((n : ℝ) / X)) := by ring
        _ = (gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
              ∑ m : ZMod q,
                χ⁻¹ m * ((Λ n : ℂ) *
                  Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m.val : ℝ) / (q : ℝ)) : ℂ)) *
                  B ((n : ℝ) / X)) := by
            congr 1
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hexp :
                Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (m.val : ℝ) / (q : ℝ) : ℂ)) =
                  Complex.exp
                    (-2 * Real.pi * I * ((n : ℝ) * ((m.val : ℝ) / (q : ℝ)) : ℂ)) := by
              congr 1
              push_cast
              ring
            rw [hexp]
            ring
    have htsum_eq :
        (∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / X)) = c_χ * ∑ m : ZMod q, χ⁻¹ m * P_m m X := by
      calc ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / X)
          = ∑' n : ℕ, c_χ * ∑ m : ZMod q,
              χ⁻¹ m * ((Λ n : ℂ) *
                Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m.val : ℝ) / (q : ℝ)) : ℂ)) *
                B ((n : ℝ) / X)) := tsum_congr hpt
        _ = c_χ * ∑' n : ℕ, ∑ m : ZMod q,
              χ⁻¹ m * ((Λ n : ℂ) *
                Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m.val : ℝ) / (q : ℝ)) : ℂ)) *
                B ((n : ℝ) / X)) := tsum_mul_left
        _ = c_χ * ∑ m : ZMod q, ∑' n : ℕ,
              χ⁻¹ m * ((Λ n : ℂ) *
                Complex.exp (-2 * Real.pi * I * ((n : ℝ) * ((m.val : ℝ) / (q : ℝ)) : ℂ)) *
                B ((n : ℝ) / X)) := by
            rw [Summable.tsum_finsetSum fun m _ ↦ hS_m m]
        _ = c_χ * ∑ m : ZMod q, χ⁻¹ m * P_m m X := by
            congr 1
            exact Finset.sum_congr rfl fun m _ ↦ tsum_mul_left
    have hsub_main :
        ∑ m : ZMod q, χ⁻¹ m * (P_m m X - M_q X) = ∑ m : ZMod q, χ⁻¹ m * P_m m X := by
      have hlin : ∑ m : ZMod q, χ⁻¹ m * (P_m m X - M_q X) =
          (∑ m : ZMod q, χ⁻¹ m * P_m m X) - (∑ m : ZMod q, χ⁻¹ m) * M_q X := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ mul_sub _ _ _
      rw [hlin, hsum_inv_zero, zero_mul, sub_zero]
    rw [htsum_eq, hsub_main]

/-- Rescaled equivalence between `GeneralizedRiemannHypothesis` and zeta-zero sums: keeping the
unscaled test argument `B(Im ρ / (2π X))` while scaling the main-term coefficient to
`μ(q) / ((m / q) * φ(q))` yields an equivalent characterization of
`GeneralizedRiemannHypothesis`. -/
theorem thm_RHvsGRH_rescaled :
    GeneralizedRiemannHypothesis ↔
      RiemannHypothesis ∧
        ∀ (m q : ℕ), 0 < m → m < q → m.Coprime q →
          ∀ (B : ℝ → ℂ), ContDiff ℝ ∞ B → HasCompactSupport B → tsupport B ⊆ Set.Ioi 0 →
            ∀ ε : ℝ, 0 < ε →
              (fun X : ℝ ↦
                (∑' ρ : ℂ,
                  if riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 then
                    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-ρ) *
                      RiemannZeta.functionalFactor (1 - ρ) * B (ρ.im / (2 * Real.pi * X))
                  else 0) +
                  ((ArithmeticFunction.moebius q : ℂ) /
                    ((((m : ℝ) / (q : ℝ) : ℝ) : ℂ) * (q.totient : ℂ))) *
                    (∫ u in Set.Ioi (0 : ℝ), B u) * (X : ℂ))
                =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε)) := by
  rw [thm_RHvsGRH]
  refine ⟨fun ⟨hRH, hF⟩ ↦ ⟨hRH, fun m q hm0 hmq hcop B hB hcomp hsupp ε hε ↦ ?_⟩,
    fun ⟨hRH, hG⟩ ↦ ⟨hRH, fun m q hm0 hmq hcop B hB hcomp hsupp ε hε ↦ ?_⟩⟩
  · have hq0 : 0 < q := lt_trans hm0 hmq
    have hξ : 0 < (m : ℝ) / (q : ℝ) := div_pos (Nat.cast_pos.mpr hm0) (Nat.cast_pos.mpr hq0)
    have hξ_ne : (m : ℝ) / (q : ℝ) ≠ 0 := hξ.ne'
    have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
    have hcomp_O := isBigO_comp_const_mul_rpow (inv_pos.mpr hξ)
      (hF m q hm0 hmq hcop B hB hcomp hsupp ε hε)
    refine hcomp_O.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with X
    have harg : 2 * Real.pi * ((m : ℝ) / (q : ℝ)) * (((m : ℝ) / (q : ℝ))⁻¹ * X) =
        2 * Real.pi * X := by
      field_simp [hξ_ne]
    rw [harg]
    congr 1
    push_cast
    field_simp [hmC_ne, hqC_ne]
  · have hq0 : 0 < q := lt_trans hm0 hmq
    have hξ : 0 < (m : ℝ) / (q : ℝ) := div_pos (Nat.cast_pos.mpr hm0) (Nat.cast_pos.mpr hq0)
    have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
    have hcomp_O := isBigO_comp_const_mul_rpow hξ
      (hG m q hm0 hmq hcop B hB hcomp hsupp ε hε)
    refine hcomp_O.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with X
    have harg : 2 * Real.pi * (((m : ℝ) / (q : ℝ)) * X) =
        2 * Real.pi * ((m : ℝ) / (q : ℝ)) * X := by ring
    rw [harg]
    congr 1
    push_cast
    field_simp [hmC_ne, hqC_ne]

/-! ### 4. Refutation of `LiteralStatementII` under standard Lean axioms -/

private lemma cos_neg_two_pi_mul_one_third (n : ℕ) :
    Real.cos (-2 * Real.pi * ((n : ℝ) * (1 / 3 : ℝ))) =
      (-1 / 2 : ℝ) + if 3 ∣ n then (3 / 2 : ℝ) else 0 := by
  have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  set k : ℕ := n / 3
  set r : ℕ := n % 3
  rw [hdiv]
  have harg : -2 * Real.pi * (((3 * k + r : ℕ) : ℝ) * (1 / 3 : ℝ)) =
      -((2 * Real.pi * (r : ℝ) / 3) + (k : ℤ) * (2 * Real.pi)) := by
    push_cast
    ring
  rw [harg, Real.cos_neg, Real.cos_add_int_mul_two_pi]
  interval_cases r
  · have hdvd : 3 ∣ 3 * k + 0 := ⟨k, by omega⟩
    rw [ite_eq_left hdvd]
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
    norm_num
  · have hndvd : ¬ (3 ∣ 3 * k + 1) := by omega
    rw [ite_eq_right hndvd, add_zero]
    have hp : 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 := by
      push_cast; ring
    rw [hp, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · have hndvd : ¬ (3 ∣ 3 * k + 2) := by omega
    rw [ite_eq_right hndvd, add_zero]
    have hp : 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi := by
      push_cast; ring
    rw [hp, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num

private lemma sum_vonMangoldt_three_dvd_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (3 ∣ ·), Λ n ≤ Real.log ((N : ℝ) + 2) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.filter_empty, Finset.sum_empty,
      Nat.cast_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hsub_eq :
      ∑ n ∈ (Finset.Icc 1 N).filter (3 ∣ ·), Λ n =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 3 ∣ n ∧ IsPrimePow n), Λ n := by
    symm
    refine Finset.sum_subset (fun n hn ↦ ?_) fun n hn hnot ↦ ?_
    · simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · simp only [Finset.mem_filter, not_and] at hn hnot
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (hnot hn.1 hn.2)
  have hcov : (Finset.Icc 1 N).filter (fun n ↦ 3 ∣ n ∧ IsPrimePow n) ⊆
      (Finset.Icc 1 (Nat.log 3 N)).image (fun k ↦ 3 ^ k) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hn.2.2
    have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow hn.2.1
    have hp3 : p = 3 := ((hp.eq_one_or_self_of_dvd 3 h3p).resolve_left (by decide)).symm
    subst hp3
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, Nat.le_log_of_pow_le (by decide) hn.1.2⟩, rfl⟩
  have hinj : Set.InjOn (fun k : ℕ ↦ 3 ^ k) (Finset.Icc 1 (Nat.log 3 N) : Set ℕ) :=
    fun a _ b _ h ↦ Nat.pow_right_injective (by decide : 2 ≤ 3) h
  have hterm : ∀ k ∈ Finset.Icc 1 (Nat.log 3 N), Λ (3 ^ k) = Real.log 3 := fun k hk ↦ by
    have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk_ne,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
    norm_num
  calc ∑ n ∈ (Finset.Icc 1 N).filter (3 ∣ ·), Λ n
      = ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 3 ∣ n ∧ IsPrimePow n), Λ n := hsub_eq
    _ ≤ ∑ n ∈ (Finset.Icc 1 (Nat.log 3 N)).image (fun k ↦ 3 ^ k), Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ k ∈ Finset.Icc 1 (Nat.log 3 N), Λ (3 ^ k) := Finset.sum_image hinj
    _ = (Nat.log 3 N : ℝ) * Real.log 3 := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul]
    _ = Real.log ((3 : ℝ) ^ Nat.log 3 N) := (Real.log_pow 3 _).symm
    _ ≤ Real.log ((N : ℝ) + 2) := by
        refine Real.log_le_log (by positivity) ?_
        have hpow : (3 : ℝ) ^ Nat.log 3 N ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 3 hN0
        linarith

private lemma isBigO_three_dvd_smoothed_vonMangoldt {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B)
    (hcomp : HasCompactSupport B) (hsupp : tsupport B ⊆ Set.Ioi 0) :
    (fun Y : ℝ ↦ ∑' n : ℕ, if 3 ∣ n then Λ n * (B ((n : ℝ) / Y)).re else 0)
      =O[Filter.atTop] (fun Y : ℝ ↦ Y ^ (3 / 4 : ℝ)) := by
  have ha0 : (Λ 0 : ℂ) = 0 := by simp
  obtain ⟨u₁, u₂, hu₁, hu₁₂, hsupp_Icc, _⟩ :=
    DirichletCharacter.exists_smooth_abel_summation (a := fun n : ℕ ↦ (Λ n : ℂ))
      ha0 hB hcomp hsupp
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB.continuous.continuousOn (s := Set.Icc u₁ u₂))
  set M_B : ℝ := max M₀ 0
  have hB_bd : ∀ u : ℝ, |(B u).re| ≤ M_B := fun u ↦ by
    by_cases hu : u ∈ Set.Icc u₁ u₂
    · exact (Complex.abs_re_le_norm (B u)).trans ((hM₀ u hu).trans (le_max_left _ _))
    · rw [hsupp_Icc u hu, Complex.zero_re, abs_zero]
      exact le_max_right _ _
  have hu₂ : 0 < u₂ := hu₁.trans_le hu₁₂
  set K_log : ℝ := max 0 (Real.log (u₂ + 2)) + 4 / 3
  refine IsBigO.of_bound (M_B * K_log) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
  have hY_pos : 0 < Y := by linarith
  set N : ℕ := ⌊Y * u₂⌋₊
  let g : ℕ → ℝ := fun n ↦ if 3 ∣ n then Λ n * (B ((n : ℝ) / Y)).re else 0
  have hsupp_g : ∀ n ∉ (Finset.Icc 1 N).filter (3 ∣ ·), g n = 0 := fun n hn ↦ by
    dsimp only [g]
    by_cases hdvd : 3 ∣ n
    · rw [ite_eq_left hdvd]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hgt : N < n := lt_of_not_ge fun hle ↦
          hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩, hdvd⟩)
        have hdiv : u₂ < (n : ℝ) / Y :=
          (lt_div_iff₀ hY_pos).mpr (by linarith [Nat.lt_of_floor_lt hgt])
        rw [hsupp_Icc _ fun hmem ↦ not_le.mpr hdiv hmem.2, Complex.zero_re, mul_zero]
    · exact ite_eq_right hdvd
  change ‖∑' n : ℕ, g n‖ ≤ M_B * K_log * ‖Y ^ (3 / 4 : ℝ)‖
  rw [tsum_eq_sum hsupp_g, Real.norm_of_nonneg (Real.rpow_nonneg hY_pos.le _)]
  have hterm_bd : ∀ n ∈ (Finset.Icc 1 N).filter (3 ∣ ·), ‖g n‖ ≤ M_B * Λ n := fun n hn ↦ by
    dsimp only [g]
    rw [ite_eq_left (Finset.mem_filter.mp hn).2, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm M_B]
    exact mul_le_mul_of_nonneg_left (hB_bd _) ArithmeticFunction.vonMangoldt_nonneg
  have hlog_bd : Real.log ((N : ℝ) + 2) ≤ K_log * Y ^ (3 / 4 : ℝ) := by
    have hN_le : (N : ℝ) + 2 ≤ (u₂ + 2) * Y := by
      have hfl : (N : ℝ) ≤ Y * u₂ := Nat.floor_le (mul_pos hY_pos hu₂).le
      nlinarith
    have hlog_Y : Real.log Y ≤ (4 / 3 : ℝ) * Y ^ (3 / 4 : ℝ) :=
      (Real.log_le_rpow_div (ε := 3 / 4) hY_pos.le (by norm_num)).trans_eq (by ring)
    have h1_le : (1 : ℝ) ≤ Y ^ (3 / 4 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    have hlog_u₂ : Real.log (u₂ + 2) ≤ max 0 (Real.log (u₂ + 2)) * 1 := by
      simpa only [mul_one] using le_max_right (0 : ℝ) (Real.log (u₂ + 2))
    calc Real.log ((N : ℝ) + 2) ≤ Real.log ((u₂ + 2) * Y) :=
          Real.log_le_log (by positivity) hN_le
      _ = Real.log (u₂ + 2) + Real.log Y := Real.log_mul (by positivity) hY_pos.ne'
      _ ≤ max 0 (Real.log (u₂ + 2)) * 1 + (4 / 3 : ℝ) * Y ^ (3 / 4 : ℝ) := by linarith
      _ ≤ max 0 (Real.log (u₂ + 2)) * Y ^ (3 / 4 : ℝ) + (4 / 3 : ℝ) * Y ^ (3 / 4 : ℝ) := by gcongr
      _ = K_log * Y ^ (3 / 4 : ℝ) := by dsimp only [K_log]; ring
  have hM_B_nn : 0 ≤ M_B := le_max_right _ _
  calc ‖∑ n ∈ (Finset.Icc 1 N).filter (3 ∣ ·), g n‖
      ≤ ∑ n ∈ (Finset.Icc 1 N).filter (3 ∣ ·), ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (3 ∣ ·), M_B * Λ n := Finset.sum_le_sum hterm_bd
    _ = M_B * ∑ n ∈ (Finset.Icc 1 N).filter (3 ∣ ·), Λ n := (Finset.mul_sum _ _ _).symm
    _ ≤ M_B * Real.log ((N : ℝ) + 2) := by gcongr; exact sum_vonMangoldt_three_dvd_le N
    _ ≤ M_B * (K_log * Y ^ (3 / 4 : ℝ)) := by gcongr
    _ = M_B * K_log * Y ^ (3 / 4 : ℝ) := by ring

private lemma re_isBigO {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : f =O[Filter.atTop] g) :
    (fun x : ℝ ↦ (f x).re) =O[Filter.atTop] g := by
  obtain ⟨C, hC⟩ := hf.bound
  refine IsBigO.of_bound C (hC.mono fun x hx ↦ ?_)
  exact (Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm (f x)).trans hx

private lemma not_linear_isBigO_rpow_three_fourths {c : ℝ} (hc : c ≠ 0) :
    ¬ ((fun Y : ℝ ↦ c * Y) =O[Filter.atTop] (fun Y : ℝ ↦ Y ^ (3 / 4 : ℝ))) := by
  intro hO
  obtain ⟨M, hM⟩ := hO.bound
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hM
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  set A : ℝ := max 1 (max 0 M / |c| + 1)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMA : M < |c| * A := by
    have h1 : M / |c| < A := by
      calc M / |c| ≤ max 0 M / |c| := div_le_div_of_nonneg_right (le_max_right _ _) hc_pos.le
        _ < max 0 M / |c| + 1 := by linarith
        _ ≤ A := le_max_right _ _
    rwa [div_lt_iff₀ hc_pos, mul_comm] at h1
  set Y : ℝ := max Y₀ (A ^ (4 : ℕ))
  have hA4_le : A ^ (4 : ℕ) ≤ Y := le_max_right _ _
  have hY_pos : 0 < Y := lt_of_lt_of_le (pow_pos hA_pos 4) hA4_le
  have hbd := hY₀ Y (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hY_pos,
    Real.norm_of_nonneg (Real.rpow_nonneg hY_pos.le _)] at hbd
  have hA_le_rpow : A ≤ Y ^ (1 / 4 : ℝ) := by
    have heq : (A ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = A := by
      rw [← Real.rpow_natCast A 4, ← Real.rpow_mul hA_pos.le]
      norm_num
    rw [← heq]
    exact Real.rpow_le_rpow (by positivity) hA4_le (by norm_num)
  have hY_split : Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) = Y := by
    rw [← Real.rpow_add hY_pos]
    norm_num
  have hY34_pos : 0 < Y ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hY_pos _
  have hstrict : M * Y ^ (3 / 4 : ℝ) < |c| * Y := by
    calc M * Y ^ (3 / 4 : ℝ) < (|c| * A) * Y ^ (3 / 4 : ℝ) :=
          mul_lt_mul_of_pos_right hMA hY34_pos
      _ ≤ (|c| * Y ^ (1 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ) := by gcongr
      _ = |c| * (Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ)) := by ring
      _ = |c| * Y := by rw [hY_split]
  linarith

/-- Refutation under standard Lean axioms of `Papers.arxiv_2303_09510.LiteralStatementII`:
evaluating the unscaled bound at `m = 1, q = 3`, `ε = 1 / 4`, and a smooth nonnegative bump `B`
on `(0, ∞)` of positive integral, rescaling `X = Y / 3`, and comparing with
`Papers.arxiv_2303_09510.cor_vonMangoldt_twist_isBigO_half_add` and
`Papers.arxiv_2303_09510.lem_blue_of_rh` forces
`(-1 / 3) * (∫_{0}^{∞} B).re * Y = O(Y ^ (3 / 4))`, a contradiction. -/
theorem not_literalStatementII : ¬ LiteralStatementII := by
  intro hlit
  obtain ⟨hRH, hsuper⟩ := literalStatementII_iff.mp hlit
  obtain ⟨B, hB, hcomp, hsupp, hreal, hint_pos⟩ :=
    DirichletCharacter.exists_smooth_compactSupport_Ioi_integral_pos
  have ha0 : (Λ 0 : ℂ) = 0 := by simp
  obtain ⟨u₁, u₂, _, _, hsupp_Icc, _⟩ :=
    DirichletCharacter.exists_smooth_abel_summation (a := fun n : ℕ ↦ (Λ n : ℂ))
      ha0 hB hcomp hsupp
  set C_B : ℂ := ∫ u in Set.Ioi (0 : ℝ), B u
  have hlit_13 := hsuper 1 3 zero_lt_one (by decide) (by decide) B hB hcomp hsupp (1 / 4)
    (by norm_num)
  have hlit_resc := isBigO_comp_const_mul_rpow (c := ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) (by norm_num)
    hlit_13
  have hstick := cor_vonMangoldt_twist_rat_half_isBigO hRH (m := 1) (q := 3) zero_lt_one
    (by decide) hB hcomp hsupp (ε := 1 / 4) (by norm_num)
  have hμ3 : (ArithmeticFunction.moebius 3 : ℂ) / ((3 : ℕ).totient : ℂ) = (-1 / 2 : ℂ) := by
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_three,
      show (3 : ℕ).totient = 2 by decide]
    norm_num
  let P_13 : ℝ → ℂ := fun Y ↦
    ∑' n : ℕ, (Λ n : ℂ) *
      Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) : ℂ)) *
      B ((n : ℝ) / Y)
  have hwrong_O : (fun Y : ℝ ↦ P_13 Y + (1 / 6 : ℂ) * C_B * (Y : ℂ))
      =O[Filter.atTop] (fun Y : ℝ ↦ Y ^ (3 / 4 : ℝ)) := by
    have hsub := hstick.sub hlit_resc
    have hexp_eq : ((1 / 2 : ℝ) + (1 / 4 : ℝ)) = (3 / 4 : ℝ) := by norm_num
    refine hsub.congr' ?_ (Eventually.of_forall fun Y ↦ by rw [hexp_eq])
    filter_upwards with Y
    have harg : 2 * Real.pi * ((((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) * Y) =
        2 * Real.pi * (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) * Y := by ring
    dsimp only [P_13, C_B]
    rw [harg, hμ3]
    push_cast
    ring
  have hwrong_re : (fun Y : ℝ ↦ (P_13 Y).re + (1 / 6 : ℝ) * C_B.re * Y)
      =O[Filter.atTop] (fun Y : ℝ ↦ Y ^ (3 / 4 : ℝ)) := by
    refine (re_isBigO hwrong_O).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with Y
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hpoly : (fun Y : ℝ ↦ Y ^ (1 / 2 : ℝ) * (Real.log Y) ^ 2)
      =O[Filter.atTop] (fun Y : ℝ ↦ Y ^ (3 / 4 : ℝ)) := by
    refine IsBigO.of_bound 64 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
    have hY_pos : 0 < Y := by linarith
    have hlog : Real.log Y ≤ 8 * Y ^ (1 / 8 : ℝ) :=
      (Real.log_le_rpow_div (ε := 1 / 8) hY_pos.le (by norm_num)).trans_eq (by ring)
    have hsq : (Real.log Y) ^ 2 ≤ 64 * Y ^ (1 / 4 : ℝ) := by
      calc (Real.log Y) ^ 2 ≤ (8 * Y ^ (1 / 8 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg hY1) hlog 2
        _ = 64 * (Y ^ (1 / 8 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 64 * Y ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast (Y ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hY_pos.le]; ring_nf
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hY_pos.le _) (sq_nonneg _)),
      Real.norm_of_nonneg (Real.rpow_nonneg hY_pos.le _)]
    calc Y ^ (1 / 2 : ℝ) * (Real.log Y) ^ 2 ≤ Y ^ (1 / 2 : ℝ) * (64 * Y ^ (1 / 4 : ℝ)) := by gcongr
      _ = 64 * (Y ^ (1 / 2 : ℝ) * Y ^ (1 / 4 : ℝ)) := by ring
      _ = 64 * Y ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
  have hblue_re : (fun Y : ℝ ↦
      (∑' n : ℕ, Λ n * (B ((n : ℝ) / Y)).re) - C_B.re * Y)
      =O[Filter.atTop] (fun Y : ℝ ↦ Y ^ (3 / 4 : ℝ)) := by
    have h1 := re_isBigO ((lem_blue_of_rh hRH hB hcomp hsupp).trans hpoly)
    refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    have hS : Summable fun n : ℕ ↦ (Λ n : ℂ) * B ((n : ℝ) / Y) :=
      summable_mul_smooth_div hY hsupp_Icc fun n ↦ (Λ n : ℂ)
    rw [Complex.sub_re, Complex.re_tsum hS]
    have hpt : ∀ n : ℕ, ((Λ n : ℂ) * B ((n : ℝ) / Y)).re = Λ n * (B ((n : ℝ) / Y)).re :=
      fun n ↦ by simp [Complex.mul_re]
    simp only [hpt, C_B, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have h3dvd_O := isBigO_three_dvd_smoothed_vonMangoldt hB hcomp hsupp
  have htrue_re : (fun Y : ℝ ↦ (P_13 Y).re + (1 / 2 : ℝ) * C_B.re * Y)
      =O[Filter.atTop] (fun Y : ℝ ↦ Y ^ (3 / 4 : ℝ)) := by
    have hcomb := (hblue_re.const_mul_left (-1 / 2 : ℝ)).add (h3dvd_O.const_mul_left (3 / 2 : ℝ))
    refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    have hS_P : Summable fun n : ℕ ↦
        (Λ n : ℂ) *
          Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) : ℂ)) *
          B ((n : ℝ) / Y) :=
      summable_mul_smooth_div hY hsupp_Icc fun n ↦
        (Λ n : ℂ) *
          Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) : ℂ))
    have hS_u : Summable fun n : ℕ ↦ Λ n * (B ((n : ℝ) / Y)).re := by
      refine summable_of_ne_finset_zero (s := Finset.Iic ⌊Y * u₂⌋₊) fun n hn ↦ ?_
      have hdiv : u₂ < (n : ℝ) / Y := (lt_div_iff₀ hY).mpr
        (by linarith [Nat.lt_of_floor_lt (by simpa only [Finset.mem_Iic, not_le] using hn)])
      rw [hsupp_Icc _ fun hmem ↦ not_le.mpr hdiv hmem.2, Complex.zero_re, mul_zero]
    have hS_3 : Summable fun n : ℕ ↦ if 3 ∣ n then Λ n * (B ((n : ℝ) / Y)).re else 0 := by
      refine summable_of_ne_finset_zero (s := Finset.Iic ⌊Y * u₂⌋₊) fun n hn ↦ ?_
      split_ifs
      · have hdiv : u₂ < (n : ℝ) / Y := (lt_div_iff₀ hY).mpr
          (by linarith [Nat.lt_of_floor_lt (by simpa only [Finset.mem_Iic, not_le] using hn)])
        rw [hsupp_Icc _ fun hmem ↦ not_le.mpr hdiv hmem.2, Complex.zero_re, mul_zero]
      · rfl
    have hterm_re : ∀ n : ℕ,
        ((Λ n : ℂ) *
            Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) : ℂ)) *
            B ((n : ℝ) / Y)).re =
          (-1 / 2 : ℝ) * (Λ n * (B ((n : ℝ) / Y)).re) +
            (3 / 2 : ℝ) * (if 3 ∣ n then Λ n * (B ((n : ℝ) / Y)).re else 0) := fun n ↦ by
      have hexp_re :
          (Complex.exp
              (-2 * Real.pi * I * ((n : ℝ) * (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) : ℂ))).re =
            Real.cos (-2 * Real.pi * ((n : ℝ) * (1 / 3 : ℝ))) := by
        rw [show -2 * (Real.pi : ℂ) * I * ((n : ℝ) * (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) : ℂ) =
              ((-2 * Real.pi * ((n : ℝ) * (1 / 3 : ℝ)) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
      have hB_im : (B ((n : ℝ) / Y)).im = 0 := (hreal ((n : ℝ) / Y)).2
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hB_im,
        mul_zero, zero_mul, sub_zero, add_zero, hexp_re, cos_neg_two_pi_mul_one_third n]
      split_ifs <;> ring
    have hP_re : (P_13 Y).re =
        (-1 / 2 : ℝ) * (∑' n : ℕ, Λ n * (B ((n : ℝ) / Y)).re) +
          (3 / 2 : ℝ) * (∑' n : ℕ, if 3 ∣ n then Λ n * (B ((n : ℝ) / Y)).re else 0) := by
      dsimp only [P_13]
      rw [Complex.re_tsum hS_P, tsum_congr hterm_re,
        (hS_u.mul_left (-1 / 2 : ℝ)).tsum_add (hS_3.mul_left (3 / 2 : ℝ)),
        tsum_mul_left, tsum_mul_left]
    rw [hP_re]
    ring
  have hlin_O : (fun Y : ℝ ↦ ((-1 / 3 : ℝ) * C_B.re) * Y)
      =O[Filter.atTop] (fun Y : ℝ ↦ Y ^ (3 / 4 : ℝ)) := by
    refine (hwrong_re.sub htrue_re).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with Y
    ring
  exact not_linear_isBigO_rpow_three_fourths (mul_ne_zero (by norm_num) hint_pos.ne') hlin_O

/-- Under `GeneralizedRiemannHypothesis`, the equivalence
`GeneralizedRiemannHypothesis ↔ Papers.arxiv_2303_09510.LiteralStatementII` is false. -/
theorem not_thm_RHvsGRH_literal_of_grh (hGRH : GeneralizedRiemannHypothesis) :
    ¬ (GeneralizedRiemannHypothesis ↔ LiteralStatementII) :=
  fun hiff ↦ not_literalStatementII (hiff.mp hGRH)

/-! ### 5. Intended-domain joint consistency witness -/

/-- Concrete intended-domain witness simultaneously instantiating `m = 1`, `q = 3` (`0 < m < q`,
`m.Coprime q`, `μ(q) ≠ 0`), a primitive odd quadratic Dirichlet character `χ` modulo `3` (`χ ≠ 1`),
a smooth compactly supported nonnegative real-valued bump `B` on `(0, ∞)` with positive integral,
and `ε = 1 / 4`, together with `Papers.arxiv_2303_09510.cor_vonMangoldt_twist`,
`Papers.arxiv_2303_09510.cor_vonMangoldt_twist_isBigO_half_add`,
`DirichletCharacter.isBigO_smoothed_vonMangoldt_twist`, and
`Papers.arxiv_2303_09510.dirichletCharacter_apply_eq_sum_gaussSum`. -/
theorem exists_intended_domain_witness_thm_RHvsGRH :
    ∃ (m q : ℕ) (χ : DirichletCharacter ℂ 3) (B : ℝ → ℂ) (ε : ℝ),
      m = 1 ∧ q = 3 ∧ 0 < m ∧ m < q ∧ m.Coprime q ∧ ArithmeticFunction.moebius q ≠ 0 ∧
      χ.IsPrimitive ∧ χ.Odd ∧ χ.IsQuadratic ∧ χ ≠ 1 ∧
      ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧ tsupport B ⊆ Set.Ioi 0 ∧
      (∀ u : ℝ, 0 ≤ (B u).re ∧ (B u).im = 0) ∧
      0 < (∫ u in Set.Ioi (0 : ℝ), B u).re ∧
      ε = 1 / 4 ∧ 0 < ε ∧
      (∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, max 2 (100 * ((m : ℝ) / (q : ℝ))⁻¹) ≤ X →
        ‖(∑' ρ : ℂ,
            if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-ρ) *
                RiemannZeta.functionalFactor (1 - ρ) *
                B (ρ.im / (2 * Real.pi * ((m : ℝ) / (q : ℝ)) * X))
            else 0) +
          ∑' n : ℕ, (Λ n : ℂ) *
            Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ))) *
            B ((n : ℝ) / X)‖ ≤
          C * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) ∧
      ((fun X : ℝ ↦
        (∑' ρ : ℂ,
            if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-ρ) *
                RiemannZeta.functionalFactor (1 - ρ) *
                B (ρ.im / (2 * Real.pi * ((m : ℝ) / (q : ℝ)) * X))
            else 0) +
          ∑' n : ℕ, (Λ n : ℂ) *
            Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ))) *
            B ((n : ℝ) / X))
        =O[Filter.atTop] (fun X : ℝ ↦ X ^ ((1 / 2 : ℝ) + ε))) ∧
      ((fun X : ℝ ↦ ∑' n : ℕ, (Λ n : ℂ) * χ n * B ((n : ℝ) / X))
        =O[Filter.atTop] id) ∧
      (∀ n : ℕ,
        χ n = (gaussSum χ ZMod.stdAddChar / (3 : ℂ)) *
          ∑ a : ZMod 3, χ⁻¹ a *
            Complex.exp (-2 * Real.pi * I * ((n : ℝ) * (a.val : ℝ) / (3 : ℝ) : ℂ))) := by
  obtain ⟨χ, hχ_prim, hχ_quad, hχ_odd⟩ :=
    DirichletCharacter.exists_isPrimitive_odd_isQuadratic_mod_three
  obtain ⟨B, hB, hcomp, hsupp, hreal, hint_pos⟩ :=
    DirichletCharacter.exists_smooth_compactSupport_Ioi_integral_pos
  have hχ_ne1 : χ ≠ 1 := mt hχ_prim.eq_one_iff.mp (by decide)
  have hμ3 : ArithmeticFunction.moebius 3 ≠ 0 := by
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    decide
  have hξ : (0 : ℝ) < ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by norm_num
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  exact ⟨1, 3, χ, B, 1 / 4, rfl, rfl, zero_lt_one, by decide, by decide, hμ3, hχ_prim, hχ_odd,
    hχ_quad, hχ_ne1, hB, hcomp, hsupp, hreal, hint_pos, rfl, hε,
    cor_vonMangoldt_twist hξ hB hcomp hsupp,
    cor_vonMangoldt_twist_isBigO_half_add hξ hB hcomp hsupp hε,
    DirichletCharacter.isBigO_smoothed_vonMangoldt_twist χ hB hcomp hsupp,
    fun n ↦ by simpa only [Int.cast_natCast, Nat.cast_ofNat] using
      dirichletCharacter_apply_eq_sum_gaussSum hχ_prim (n : ℤ)⟩

end Papers.arxiv_2303_09510
