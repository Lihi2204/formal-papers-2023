module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2309_12687.IdentityBased.Likelihood
public import Papers.arxiv_2309_12687.IdentityBased.RelaxationCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Identity-Based Stopping Statistic, Relaxation `Y(t)`, and Repaired Lower Bound

This module formalizes the prior-averaged likelihood statistic `W_{a,b}(t)` (`idWStat`), its
step-by-step continuous relaxation `Y_{a,b}(t)` (`idYab`), `Y(t)` (`idY`, `paperIdY`), the minimax
identity `lemma_Y` (including tie cases `S_a = S_b`), and the sharp repaired comparison
`idYab - K ≤ idWStat` (correcting the `+1` per observed community boundary integral discrepancy in
`eq:Wab_T2` / `Yabt_lower_bound`).

## Main declarations

- `priorD`, `summable_priorD`, `tsum_priorD_eq_one`: product prior `D` over `Fin K → ℕ`
  (`Eqn:Prior`).
- `idExpectedLikelihood`, `idMaxAltLikelihood`, `idWStat`, `idT1`, `idT2`,
  `idWStat_eq_idT1_sub_idT2`: prior-averaged GLR `W_{a,b}(t)` over `ℕ_+^K` (`def_Wabt`, Step 1).
- `truncSupport`, `truncAvgNum`, `log_truncAvgNum_le_idT1`: truncated finite average `S_α(t)`
  over `ℕ_+^K` (`eq:Wab_T1`, Step 2).
- `idYab`, `idY`, `paperIdY`, `lemma_Y`, `idY_le_idYab_of_distinctMode_eq`: computationally
  tractable relaxation `Y_{a,b}(t)` and `Y(t)` (`eq:Yabt`, `Yabt_lower_bound`, `Lemma:Y`).
- `idT2_le_paperFt_add`, `idWStat_ge_idYab_sub`: sharp repaired bound `idYab - K ≤ idWStat`.

## Source correspondence

From `revised_identity.tex` and
`revised_appendix_identitybased.tex` (`arXiv:2309.12687v1`):

- `\label{Eqn:Prior}`: `priorD`, `tsum_priorD_eq_one`.
- `\label{def_Wabt}`: `idExpectedLikelihood`, `idMaxAltLikelihood`, `idWStat`,
  `idWStat_eq_idT1_sub_idT2`.
- `\label{eq:Wab_T1}`: `truncSupport`, `truncAvgNum`, `log_truncAvgNum_le_idT1`.
- `\label{eq:Wab_T2}`, `\label{Yabt_lower_bound}`: `idT2_le_paperFt_add`, `idWStat_ge_idYab_sub`.
- `\label{eq:Yabt}`, `\label{Lemma:Y}`: `idYab`, `idY`, `paperIdY`, `lemma_Y`.
-/

@[expose] public section

namespace Papers.arxiv_2309_12687

open Filter MeasureTheory Real Set
open scoped Topology

section Prior

/-- Product prior `ℙ_D(d') = ∏ j, θ(d' j)` over `Fin K → ℕ` induced by `θ : PMF ℕ`
(`\label{Eqn:Prior}`). -/
noncomputable def priorD {K : ℕ} (θ : PMF ℕ) (d' : Fin K → ℕ) : ℝ :=
  ∏ j : Fin K, (θ (d' j)).toReal

theorem priorD_def {K : ℕ} (θ : PMF ℕ) (d' : Fin K → ℕ) :
    priorD θ d' = ∏ j : Fin K, (θ (d' j)).toReal := rfl

theorem priorD_nonneg {K : ℕ} (θ : PMF ℕ) (d' : Fin K → ℕ) : 0 ≤ priorD θ d' :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma pmf_ne_top (θ : PMF ℕ) (n : ℕ) : θ n ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one θ n)

private lemma pmf_toReal_le_one (θ : PMF ℕ) (n : ℕ) : (θ n).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one θ n)

theorem priorD_le_one {K : ℕ} (θ : PMF ℕ) (d' : Fin K → ℕ) : priorD θ d' ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun j _ ↦ pmf_toReal_le_one θ (d' j)

theorem priorD_pos {K : ℕ} {θ : PMF ℕ} {d' : Fin K → ℕ} (hθ : ∀ j : Fin K, 0 < θ (d' j)) :
    0 < priorD θ d' :=
  Finset.prod_pos fun j _ ↦ ENNReal.toReal_pos (hθ j).ne' (pmf_ne_top θ (d' j))

theorem priorD_pos_of_pos {K : ℕ} {θ : PMF ℕ} (hθ : ∀ i : ℕ, 1 ≤ i → 0 < θ i)
    {d' : Fin K → ℕ} (hd' : ∀ j : Fin K, 1 ≤ d' j) : 0 < priorD θ d' :=
  priorD_pos fun j ↦ hθ (d' j) (hd' j)

private lemma summable_pmf_toReal (θ : PMF ℕ) : Summable fun i : ℕ ↦ (θ i).toReal := by
  have hne : ∑' i : ℕ, ((θ i).toNNReal : ENNReal) ≠ ⊤ := by
    have hcoe : (fun i : ℕ ↦ ((θ i).toNNReal : ENNReal)) = fun i ↦ θ i := funext fun i ↦
      ENNReal.coe_toNNReal (pmf_ne_top θ i)
    rw [hcoe, PMF.tsum_coe]
    exact ENNReal.one_ne_top
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)

private lemma tsum_pmf_toReal (θ : PMF ℕ) : ∑' i : ℕ, (θ i).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (pmf_ne_top θ), PMF.tsum_coe, ENNReal.toReal_one]

/-- Summability of `priorD θ` over `Fin K → ℕ`, and normalization `∑' d', priorD θ d' = 1`. -/
theorem summable_and_tsum_priorD (K : ℕ) (θ : PMF ℕ) :
    Summable (priorD θ (K := K)) ∧ ∑' d' : Fin K → ℕ, priorD θ d' = 1 := by
  induction K with
  | zero =>
    have hfun : (priorD θ (K := 0)) = fun _ ↦ 1 := by ext d'; simp [priorD_def]
    rw [hfun]
    exact ⟨Summable.of_finite, by simp⟩
  | succ K ih =>
    let e := Fin.snocEquiv (fun _ : Fin (K + 1) ↦ ℕ)
    have hcomp : ∀ p : ℕ × (Fin K → ℕ),
        priorD θ (e p) = (θ p.1).toReal * priorD θ p.2 := fun p ↦ by
      rw [priorD_def, priorD_def, Fin.prod_univ_castSucc, Fin.snocEquiv_apply, Fin.snoc_last,
        mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.snoc_castSucc]
    have hprod_sum : Summable fun p : ℕ × (Fin K → ℕ) ↦ (θ p.1).toReal * priorD θ p.2 :=
      Summable.mul_of_nonneg (summable_pmf_toReal θ) ih.1
        (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ priorD_nonneg θ _)
    have hsum_e : Summable fun p : ℕ × (Fin K → ℕ) ↦ priorD θ (e p) := by
      simpa only [hcomp] using hprod_sum
    refine ⟨e.summable_iff.mp hsum_e, ?_⟩
    rw [← e.tsum_eq (priorD θ), show (∑' p : ℕ × (Fin K → ℕ), priorD θ (e p)) =
        ∑' p : ℕ × (Fin K → ℕ), (θ p.1).toReal * priorD θ p.2 from by
      simp_rw [hcomp], hprod_sum.tsum_prod]
    simp_rw [tsum_mul_left, ih.2, mul_one, tsum_pmf_toReal]

theorem summable_priorD (K : ℕ) (θ : PMF ℕ) : Summable (priorD θ (K := K)) :=
  (summable_and_tsum_priorD K θ).1

theorem tsum_priorD_eq_one (K : ℕ) (θ : PMF ℕ) : ∑' d' : Fin K → ℕ, priorD θ d' = 1 :=
  (summable_and_tsum_priorD K θ).2

end Prior

section GLRStatistics

/-- Upper bound `idLikelihood d' w ≤ 1` for every community vector `d'` and prefix `w`. -/
theorem idLikelihood_le_one {K t : ℕ} (d' : Fin K → ℕ) (w : Fin t → Fin K × Bool) :
    idLikelihood d' w ≤ 1 := by
  by_cases hd' : ∃ j : Fin K, 0 < d' j
  · calc idLikelihood d' w
        ≤ ∑ u : Fin t → Fin K × Bool, idLikelihood d' u :=
          Finset.single_le_sum (fun u _ ↦ idLikelihood_nonneg d' u) (Finset.mem_univ w)
      _ = 1 := sum_idLikelihood_eq_one d' hd' t
  · push Not at hd'
    have h0 : ∀ j, d' j = 0 := fun j ↦ Nat.eq_zero_of_le_zero (hd' j)
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [idLikelihood_eq_natLikelihoodNum_div]
    · have hN0 : ∑ i : Fin K, d' i = 0 := Finset.sum_eq_zero fun j _ ↦ h0 j
      rw [idLikelihood_eq_natLikelihoodNum_div, hN0, Nat.cast_zero, zero_pow ht.ne', div_zero]
      exact zero_le_one

/-- Normalized new-sample factor `∏_{j} ∏_{l < S_j} (d'_j - l) / (∑ d'_i)^t` without `L_rep`. -/
noncomputable def idLikelihoodNumNoRep {K : ℕ} (S d' : Fin K → ℕ) (t : ℕ) : ℝ :=
  (∏ j : Fin K, ∏ l ∈ Finset.range (S j), ((d' j : ℝ) - (l : ℝ))) /
    ((∑ i : Fin K, d' i : ℕ) : ℝ) ^ t

theorem idLikelihoodNumNoRep_def {K : ℕ} (S d' : Fin K → ℕ) (t : ℕ) :
    idLikelihoodNumNoRep S d' t =
      (∏ j : Fin K, ∏ l ∈ Finset.range (S j), ((d' j : ℝ) - (l : ℝ))) /
        ((∑ i : Fin K, d' i : ℕ) : ℝ) ^ t := rfl

/-- Repeat-sample integer numerator `∏_{s < t} (if σ_s then 1 else S_{x_s}(s - 1))`. -/
noncomputable def repNum {K t : ℕ} (w : Fin t → Fin K × Bool) : ℝ :=
  ((∏ s : Fin t, if (w s).2 then 1 else prefixDistinctBefore w s : ℕ) : ℝ)

theorem repNum_def {K t : ℕ} (w : Fin t → Fin K × Bool) :
    repNum w = ((∏ s : Fin t, if (w s).2 then 1 else prefixDistinctBefore w s : ℕ) : ℝ) := rfl

theorem repNum_nonneg {K t : ℕ} (w : Fin t → Fin K × Bool) : 0 ≤ repNum w := by
  rw [repNum_def]; exact Nat.cast_nonneg _

private lemma prod_range_sub_eq_descFactorial_real (n m : ℕ) :
    ∏ l ∈ Finset.range m, ((n : ℝ) - (l : ℝ)) = (n.descFactorial m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases lt_or_ge m n with hmn | hnm
    · rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub hmn.le, mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_le hnm), Nat.cast_zero,
        Finset.prod_range_succ, ih]
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]

/-- Exact factorization `idLikelihood d' w = repNum w * idLikelihoodNumNoRep S d' t`. -/
theorem idLikelihood_eq_repNum_mul {K t : ℕ} (d' : Fin K → ℕ) (w : Fin t → Fin K × Bool) :
    idLikelihood d' w = repNum w * idLikelihoodNumNoRep (prefixDistinctTotal w) d' t := by
  rw [idLikelihood_eq_natLikelihoodNum_div, natLikelihoodNum_def, repNum_def,
    idLikelihoodNumNoRep_def, Nat.cast_mul, Nat.cast_prod]
  simp_rw [prod_range_sub_eq_descFactorial_real, ← Nat.cast_prod]
  ring

theorem repNum_pos_of_idLikelihood_pos {K t : ℕ} {d' : Fin K → ℕ} {w : Fin t → Fin K × Bool}
    (h : 0 < idLikelihood d' w) : 0 < repNum w := by
  rw [idLikelihood_eq_repNum_mul] at h
  by_contra hle; push Not at hle
  have h0 : repNum w = 0 := le_antisymm hle (repNum_nonneg w)
  rw [h0, zero_mul] at h; exact lt_irrefl _ h

theorem idLikelihoodNumNoRep_nonneg {K : ℕ} {S d' : Fin K → ℕ} (hd' : ∀ j, S j ≤ d' j) (t : ℕ) :
    0 ≤ idLikelihoodNumNoRep S d' t := by
  rw [idLikelihoodNumNoRep_def]
  refine div_nonneg (Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun l hl ↦ ?_)
    (pow_nonneg (Nat.cast_nonneg _) _)
  have : l < S j := Finset.mem_range.mp hl
  have : (l : ℝ) ≤ d' j := Nat.cast_le.mpr (le_trans (le_of_lt this) (hd' j))
  linarith

theorem idLikelihoodNumNoRep_pos {K : ℕ} {S d' : Fin K → ℕ} (hd' : ∀ j, S j ≤ d' j) {t : ℕ}
    (hN : 0 < ∑ i : Fin K, d' i) : 0 < idLikelihoodNumNoRep S d' t := by
  rw [idLikelihoodNumNoRep_def]
  refine div_pos (Finset.prod_pos fun j _ ↦ Finset.prod_pos fun l hl ↦ ?_)
    (pow_pos (Nat.cast_pos.mpr hN) _)
  have : l < S j := Finset.mem_range.mp hl
  have : (l : ℝ) < d' j := Nat.cast_lt.mpr (lt_of_lt_of_le this (hd' j))
  linarith

theorem idLikelihoodNumNoRep_eq_zero_of_lt {K : ℕ} {S d' : Fin K → ℕ}
    (h : ∃ j : Fin K, d' j < S j) (t : ℕ) : idLikelihoodNumNoRep S d' t = 0 := by
  obtain ⟨j, hj⟩ := h
  rw [idLikelihoodNumNoRep_def, Finset.prod_congr rfl fun i _ ↦
    prod_range_sub_eq_descFactorial_real (d' i) (S i),
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj]),
    zero_div]

theorem summable_idLikelihood_mul_priorD {K t : ℕ} (θ : PMF ℕ) (w : Fin t → Fin K × Bool) :
    Summable fun d' : Fin K → ℕ ↦ idLikelihood d' w * priorD θ d' :=
  Summable.of_nonneg_of_le (fun d' ↦ mul_nonneg (idLikelihood_nonneg d' w) (priorD_nonneg θ d'))
    (fun d' ↦ mul_le_of_le_one_left (priorD_nonneg θ d') (idLikelihood_le_one d' w))
    (summable_priorD K θ)

/-- Prior-averaged likelihood `𝔼_{d' ~ D}[ℒ_{d'}(x^t, σ^t)]` (`\label{def_Wabt}`). -/
noncomputable def idExpectedLikelihood {K t : ℕ} (θ : PMF ℕ) (w : Fin t → Fin K × Bool) : ℝ :=
  ∑' d' : Fin K → ℕ, idLikelihood d' w * priorD θ d'

theorem idExpectedLikelihood_def {K t : ℕ} (θ : PMF ℕ) (w : Fin t → Fin K × Bool) :
    idExpectedLikelihood θ w = ∑' d' : Fin K → ℕ, idLikelihood d' w * priorD θ d' := rfl

theorem idExpectedLikelihood_nonneg {K t : ℕ} (θ : PMF ℕ) (w : Fin t → Fin K × Bool) :
    0 ≤ idExpectedLikelihood θ w :=
  tsum_nonneg fun d' ↦ mul_nonneg (idLikelihood_nonneg d' w) (priorD_nonneg θ d')

theorem idExpectedLikelihood_pos {K t : ℕ} {θ : PMF ℕ} {w : Fin t → Fin K × Bool}
    {d₀ : Fin K → ℕ} (hlik : 0 < idLikelihood d₀ w) (hpr : 0 < priorD θ d₀) :
    0 < idExpectedLikelihood θ w := by
  have hsum := summable_idLikelihood_mul_priorD θ w
  exact lt_of_lt_of_le (mul_pos hlik hpr)
    (hsum.le_tsum d₀ fun d' _ ↦ mul_nonneg (idLikelihood_nonneg d' w) (priorD_nonneg θ d'))

/-- Constrained maximum alternative likelihood `sup_{d' ∈ ℕ_+^K : d'_a ≤ d'_b} ℒ_{d'}(x^t, σ^t)`. -/
noncomputable def idMaxAltLikelihood {K t : ℕ} (a b : Fin K) (w : Fin t → Fin K × Bool) : ℝ :=
  sSup {x : ℝ | ∃ d' : Fin K → ℕ, (∀ j, 1 ≤ d' j) ∧ d' a ≤ d' b ∧ x = idLikelihood d' w}

theorem idMaxAltLikelihood_def {K t : ℕ} (a b : Fin K) (w : Fin t → Fin K × Bool) :
    idMaxAltLikelihood a b w =
      sSup {x : ℝ | ∃ d' : Fin K → ℕ, (∀ j, 1 ≤ d' j) ∧ d' a ≤ d' b ∧ x = idLikelihood d' w} :=
  rfl

private lemma bddAbove_idMaxAlt {K t : ℕ} (a b : Fin K) (w : Fin t → Fin K × Bool) :
    BddAbove {x : ℝ | ∃ d' : Fin K → ℕ, (∀ j, 1 ≤ d' j) ∧ d' a ≤ d' b ∧ x = idLikelihood d' w} :=
  ⟨1, by rintro x ⟨d', _, _, rfl⟩; exact idLikelihood_le_one d' w⟩

theorem idMaxAltLikelihood_nonneg {K t : ℕ} (a b : Fin K) (w : Fin t → Fin K × Bool) :
    0 ≤ idMaxAltLikelihood a b w := by
  rw [idMaxAltLikelihood_def]
  exact (idLikelihood_nonneg (fun _ ↦ 1) w).trans
    (le_csSup (bddAbove_idMaxAlt a b w) ⟨fun _ ↦ 1, fun _ ↦ le_rfl, le_rfl, rfl⟩)

theorem le_idMaxAltLikelihood {K t : ℕ} {a b : Fin K} {w : Fin t → Fin K × Bool}
    {d' : Fin K → ℕ} (hd'pos : ∀ j, 1 ≤ d' j) (hd' : d' a ≤ d' b) :
    idLikelihood d' w ≤ idMaxAltLikelihood a b w :=
  le_csSup (bddAbove_idMaxAlt a b w) ⟨d', hd'pos, hd', rfl⟩

theorem idMaxAltLikelihood_pos_of_repNum_pos {K t : ℕ} (a b : Fin K)
    {w : Fin t → Fin K × Bool} (hrep : 0 < repNum w) : 0 < idMaxAltLikelihood a b w := by
  by_cases hK0 : K = 0
  · subst hK0
    have ha : False := Fin.elim0 a
    exact ha.elim
  let S := prefixDistinctTotal w
  let d₀ : Fin K → ℕ := fun j ↦ max (S j) (S a) + 1
  have hd₀_pos : ∀ j, 1 ≤ d₀ j := fun _ ↦ Nat.succ_pos _
  have hd₀_ge : ∀ j, S j ≤ d₀ j := fun j ↦ (le_max_left _ _).trans (Nat.le_succ _)
  have hd₀_ab : d₀ a ≤ d₀ b := Nat.succ_le_succ (max_le (le_max_right _ _) (le_max_right _ _))
  have hN_pos : 0 < ∑ i : Fin K, d₀ i := by
    have : NeZero K := ⟨hK0⟩
    exact Finset.sum_pos (fun j _ ↦ Nat.succ_pos _) Finset.univ_nonempty
  have hpos : 0 < idLikelihood d₀ w := by
    rw [idLikelihood_eq_repNum_mul]
    exact mul_pos hrep (idLikelihoodNumNoRep_pos hd₀_ge hN_pos)
  exact lt_of_lt_of_le hpos (le_idMaxAltLikelihood hd₀_pos hd₀_ab)

/-- Ideal identity-based generalized likelihood ratio `W_{a,b}(t)` (`\label{def_Wabt}`). -/
noncomputable def idWStat {K t : ℕ} (θ : PMF ℕ) (a b : Fin K) (w : Fin t → Fin K × Bool) : ℝ :=
  Real.log (idExpectedLikelihood θ w / idMaxAltLikelihood a b w)

theorem idWStat_def {K t : ℕ} (θ : PMF ℕ) (a b : Fin K) (w : Fin t → Fin K × Bool) :
    idWStat θ a b w = Real.log (idExpectedLikelihood θ w / idMaxAltLikelihood a b w) := rfl

/-- Step-1 full-prior term `T₁ = log ∑_{d'} ∏_{j} ∏_{l<S_j}(d'_j - l) ℙ_D(d') / (∑ d'_i)^t`. -/
noncomputable def idT1 {K : ℕ} (θ : PMF ℕ) (S : Fin K → ℕ) (t : ℕ) : ℝ :=
  Real.log (∑' d' : Fin K → ℕ, idLikelihoodNumNoRep S d' t * priorD θ d')

theorem idT1_def {K : ℕ} (θ : PMF ℕ) (S : Fin K → ℕ) (t : ℕ) :
    idT1 θ S t = Real.log (∑' d' : Fin K → ℕ, idLikelihoodNumNoRep S d' t * priorD θ d') := rfl

/-- Step-1 alternative log-likelihood supremum `T₂` over `d' ∈ ℕ_+^K` with `d'_a ≤ d'_b`. -/
noncomputable def idT2 {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (t : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ d' : Fin K → ℕ, (∀ j, 1 ≤ d' j) ∧ (∀ j, S j ≤ d' j) ∧ d' a ≤ d' b ∧
    x = (∑ j : Fin K, ∑ l ∈ Finset.range (S j), Real.log ((d' j : ℝ) - (l : ℝ))) -
      (t : ℝ) * Real.log (∑ i : Fin K, (d' i : ℝ))}

theorem idT2_def {K : ℕ} (S : Fin K → ℕ) (a b : Fin K) (t : ℕ) :
    idT2 S a b t = sSup {x : ℝ | ∃ d' : Fin K → ℕ, (∀ j, 1 ≤ d' j) ∧ (∀ j, S j ≤ d' j) ∧
      d' a ≤ d' b ∧
      x = (∑ j : Fin K, ∑ l ∈ Finset.range (S j), Real.log ((d' j : ℝ) - (l : ℝ))) -
        (t : ℝ) * Real.log (∑ i : Fin K, (d' i : ℝ))} := rfl

private lemma idLikelihoodNumNoRep_eq_exp {K : ℕ} {S d' : Fin K → ℕ}
    (hd' : ∀ j, S j ≤ d' j) (hpos : ∃ j, 0 < d' j) (t : ℕ) :
    idLikelihoodNumNoRep S d' t = Real.exp
      ((∑ j : Fin K, ∑ l ∈ Finset.range (S j), Real.log ((d' j : ℝ) - (l : ℝ))) -
        (t : ℝ) * Real.log (∑ i : Fin K, (d' i : ℝ))) := by
  have hN : 0 < ∑ i : Fin K, (d' i : ℝ) := by
    obtain ⟨j₀, hj₀⟩ := hpos
    exact Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, Nat.cast_pos.mpr hj₀⟩
  have hfac : ∀ j : Fin K, ∀ l ∈ Finset.range (S j), 0 < (d' j : ℝ) - (l : ℝ) := fun j l hl ↦ by
    have : (l : ℝ) < d' j := Nat.cast_lt.mpr (lt_of_lt_of_le (Finset.mem_range.mp hl) (hd' j))
    linarith
  rw [idLikelihoodNumNoRep_def, Real.exp_sub, Real.exp_sum, Real.exp_nat_mul,
    Real.exp_log hN, Nat.cast_sum]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun l hl ↦ (Real.exp_log (hfac j l hl)).symm

/-- Cancellation of `L_rep` in `W_{a,b}(t) = T₁ - T₂` (Step 1 of Section 4.2). -/
theorem idWStat_eq_idT1_sub_idT2 {K t : ℕ} (ht : 1 ≤ t) {θ : PMF ℕ} {a b : Fin K}
    {w : Fin t → Fin K × Bool} (hrep : 0 < repNum w)
    (hprior : ∃ d₀ : Fin K → ℕ, (∀ j, prefixDistinctTotal w j ≤ d₀ j) ∧ 0 < priorD θ d₀ ∧
      ∃ j, 0 < d₀ j) :
    idWStat θ a b w = idT1 θ (prefixDistinctTotal w) t - idT2 (prefixDistinctTotal w) a b t := by
  have : NeZero K := ⟨by rintro rfl; obtain ⟨_, _, _, j, _⟩ := hprior; exact Fin.elim0 j⟩
  set S := prefixDistinctTotal w
  have ht0 : t ≠ 0 := by omega
  have hsum_no : Summable fun d' : Fin K → ℕ ↦ idLikelihoodNumNoRep S d' t * priorD θ d' := by
    have h1 := (summable_idLikelihood_mul_priorD θ w).div_const (repNum w)
    refine h1.congr fun d' ↦ ?_
    rw [idLikelihood_eq_repNum_mul, mul_assoc, mul_div_cancel_left₀ _ hrep.ne']
  have hE_eq : idExpectedLikelihood θ w =
      repNum w * ∑' d' : Fin K → ℕ, idLikelihoodNumNoRep S d' t * priorD θ d' := by
    rw [idExpectedLikelihood_def, ← hsum_no.tsum_mul_left (repNum w)]
    exact tsum_congr fun d' ↦ by rw [idLikelihood_eq_repNum_mul]; ring
  let A : Set ℝ := {x : ℝ | ∃ d' : Fin K → ℕ, (∀ j, 1 ≤ d' j) ∧ (∀ j, S j ≤ d' j) ∧
    d' a ≤ d' b ∧
    x = (∑ j : Fin K, ∑ l ∈ Finset.range (S j), Real.log ((d' j : ℝ) - (l : ℝ))) -
      (t : ℝ) * Real.log (∑ i : Fin K, (d' i : ℝ))}
  have hA_ne : A.Nonempty := by
    let d₁ : Fin K → ℕ := fun j ↦ max (S j) (S a) + 1
    exact ⟨_, d₁, fun _ ↦ Nat.succ_pos _, fun j ↦ (le_max_left _ _).trans (Nat.le_succ _),
      Nat.succ_le_succ (max_le (le_max_right _ _) (le_max_right _ _)), rfl⟩
  have hSum_le : ∑ j : Fin K, S j ≤ t := sum_prefixDistinctTotal_le w
  have hno_le_one : ∀ d' : Fin K → ℕ, idLikelihoodNumNoRep S d' t ≤ 1 := fun d' ↦ by
    by_cases hS : ∀ j, S j ≤ d' j
    · by_cases hN : 0 < ∑ i : Fin K, d' i
      · rw [idLikelihoodNumNoRep_def]
        have hN_pos : (0 : ℝ) < ((∑ i : Fin K, d' i : ℕ) : ℝ) := Nat.cast_pos.mpr hN
        have hnum_le : ∏ j : Fin K, ∏ l ∈ Finset.range (S j), ((d' j : ℝ) - (l : ℝ)) ≤
            ∏ j : Fin K, (d' j : ℝ) ^ S j := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.prod_nonneg fun l hl ↦ ?_) fun j _ ↦ ?_
          · have : (l : ℝ) ≤ d' j := Nat.cast_le.mpr ((Finset.mem_range.mp hl).le.trans (hS j))
            linarith
          · calc ∏ l ∈ Finset.range (S j), ((d' j : ℝ) - (l : ℝ))
                ≤ ∏ _l ∈ Finset.range (S j), (d' j : ℝ) := by
                  refine Finset.prod_le_prod₀ (fun l hl ↦ ?_) fun l _ ↦
                    by linarith [Nat.cast_nonneg (α := ℝ) l]
                  have : (l : ℝ) ≤ d' j :=
                    Nat.cast_le.mpr ((Finset.mem_range.mp hl).le.trans (hS j))
                  linarith
              _ = (d' j : ℝ) ^ S j := by simp
        have hprod_le_pow : ∏ j : Fin K, (d' j : ℝ) ^ S j ≤
            ((∑ i : Fin K, d' i : ℕ) : ℝ) ^ (∑ j : Fin K, S j) := by
          rw [← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (Nat.cast_nonneg _) _) fun j _ ↦
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by
              rw [Nat.cast_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)) _
        have hpow : ((∑ i : Fin K, d' i : ℕ) : ℝ) ^ (∑ j : Fin K, S j) ≤
            ((∑ i : Fin K, d' i : ℕ) : ℝ) ^ t :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hN) hSum_le
        exact (div_le_one (pow_pos hN_pos _)).mpr (hnum_le.trans (hprod_le_pow.trans hpow))
      · have hN0 : ∑ i : Fin K, d' i = 0 := by omega
        rw [idLikelihoodNumNoRep_def, hN0, Nat.cast_zero, zero_pow ht0, div_zero]
        exact zero_le_one
    · push Not at hS
      rw [idLikelihoodNumNoRep_eq_zero_of_lt hS t]
      exact zero_le_one
  have hA_bdd : BddAbove A := ⟨0, by
    rintro x ⟨d', hd'pos, hd', _, rfl⟩
    rw [← Real.exp_le_one_iff, ← idLikelihoodNumNoRep_eq_exp hd' ⟨a, hd'pos a⟩ t]
    exact hno_le_one d'⟩
  have hM_eq : idMaxAltLikelihood a b w = repNum w * Real.exp (idT2 S a b t) := by
    have hT2_eq : idT2 S a b t = sSup A := rfl
    rw [idMaxAltLikelihood_def, hT2_eq]
    have hM_pos : 0 < idMaxAltLikelihood a b w := idMaxAltLikelihood_pos_of_repNum_pos a b hrep
    rw [idMaxAltLikelihood_def] at hM_pos
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, fun _ ↦ 1, fun _ ↦ le_rfl, le_rfl, rfl⟩ ?_
      rintro y ⟨d', hd'pos, hd'ab, rfl⟩
      rw [idLikelihood_eq_repNum_mul]
      by_cases hS : ∀ j, S j ≤ d' j
      · rw [idLikelihoodNumNoRep_eq_exp hS ⟨a, hd'pos a⟩ t]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (le_csSup hA_bdd ⟨d', hd'pos, hS, hd'ab, rfl⟩)) hrep.le
      · push Not at hS
        rw [idLikelihoodNumNoRep_eq_zero_of_lt hS t, mul_zero]
        exact mul_nonneg hrep.le (Real.exp_pos _).le
    · rw [← le_div_iff₀' hrep, ← Real.exp_log (div_pos hM_pos hrep), Real.exp_le_exp]
      refine csSup_le hA_ne ?_
      rintro x ⟨d', hd'pos, hS, hd'ab, rfl⟩
      rw [← Real.exp_le_exp, Real.exp_log (div_pos hM_pos hrep), le_div_iff₀' hrep,
        ← idLikelihoodNumNoRep_eq_exp hS ⟨a, hd'pos a⟩ t, ← idLikelihood_eq_repNum_mul]
      exact le_idMaxAltLikelihood hd'pos hd'ab
  obtain ⟨d₀, hd₀_ge, hd₀_pr, hd₀_pos⟩ := hprior
  have hT1_pos : 0 < ∑' d' : Fin K → ℕ, idLikelihoodNumNoRep S d' t * priorD θ d' := by
    have hN0 : 0 < ∑ i : Fin K, d₀ i := by
      obtain ⟨j₀, hj₀⟩ := hd₀_pos
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
    exact lt_of_lt_of_le (mul_pos (idLikelihoodNumNoRep_pos hd₀_ge hN0) hd₀_pr)
      (hsum_no.le_tsum d₀ fun d' _ ↦ mul_nonneg (by
        by_cases hS : ∀ j, S j ≤ d' j
        · exact idLikelihoodNumNoRep_nonneg hS t
        · push Not at hS; rw [idLikelihoodNumNoRep_eq_zero_of_lt hS t]) (priorD_nonneg θ d'))
  rw [idWStat_def, hE_eq, hM_eq, mul_div_mul_left _ _ hrep.ne',
    Real.log_div hT1_pos.ne' (Real.exp_pos _).ne', Real.log_exp, idT1_def]

end GLRStatistics

section TruncatedPrior

/-- Finite prior summation support `S_α(t) = {d' ∈ ℕ_+^K | ∀ j, S j ≤ d' j ≤ α * S j}`. -/
def truncSupport {K : ℕ} (α : ℕ) (S : Fin K → ℕ) : Finset (Fin K → ℕ) :=
  Fintype.piFinset fun j ↦ Finset.Icc (max 1 (S j)) (α * S j)

theorem mem_truncSupport {K : ℕ} {α : ℕ} {S d' : Fin K → ℕ} :
    d' ∈ truncSupport α S ↔ ∀ j : Fin K, 1 ≤ d' j ∧ S j ≤ d' j ∧ d' j ≤ α * S j := by
  simp only [truncSupport, Fintype.mem_piFinset, Finset.mem_Icc, max_le_iff]
  exact forall_congr' fun _ ↦ by tauto

theorem self_mem_truncSupport {K : ℕ} {α : ℕ} (hα : 1 ≤ α) {S : Fin K → ℕ}
    (hS : ∀ j : Fin K, 1 ≤ S j) :
    S ∈ truncSupport α S :=
  mem_truncSupport.mpr fun j ↦ ⟨hS j, le_rfl, Nat.le_mul_of_pos_left (S j) hα⟩

theorem truncSupport_eq_empty_of_eq_zero {K : ℕ} (α : ℕ) {S : Fin K → ℕ} {j : Fin K}
    (hj : S j = 0) : truncSupport α S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro d' hd'
  have h := mem_truncSupport.mp hd' j
  rw [hj, mul_zero] at h
  omega

/-- Finite truncated numerator `∑_{d' ∈ S_α(t)} (∏_j ∏_{l < S_j} (d'_j - l)) ℙ_D(d') / (∑ d')^t`
appearing inside the logarithm in `Y(t)` and `Y_{a,b}(t)`. -/
noncomputable def truncAvgNum {K : ℕ} (α : ℕ) (θ : PMF ℕ) (S : Fin K → ℕ) (t : ℕ) : ℝ :=
  ∑ d' ∈ truncSupport α S, idLikelihoodNumNoRep S d' t * priorD θ d'

theorem truncAvgNum_def {K : ℕ} (α : ℕ) (θ : PMF ℕ) (S : Fin K → ℕ) (t : ℕ) :
    truncAvgNum α θ S t =
      ∑ d' ∈ truncSupport α S, idLikelihoodNumNoRep S d' t * priorD θ d' := rfl

theorem truncAvgNum_eq_zero_of_eq_zero {K : ℕ} (α : ℕ) (θ : PMF ℕ) {S : Fin K → ℕ} {j : Fin K}
    (hj : S j = 0) (t : ℕ) : truncAvgNum α θ S t = 0 := by
  rw [truncAvgNum_def, truncSupport_eq_empty_of_eq_zero α hj, Finset.sum_empty]

theorem truncAvgNum_nonneg {K : ℕ} (α : ℕ) (θ : PMF ℕ) (S : Fin K → ℕ) (t : ℕ) :
    0 ≤ truncAvgNum α θ S t := by
  refine Finset.sum_nonneg fun d' hd' ↦ mul_nonneg ?_ (priorD_nonneg θ d')
  exact idLikelihoodNumNoRep_nonneg (fun j ↦ (mem_truncSupport.mp hd' j).2.1) t

theorem truncAvgNum_pos {K : ℕ} {α : ℕ} (hα : 1 ≤ α) {θ : PMF ℕ} {S : Fin K → ℕ}
    (hS : ∀ j : Fin K, 1 ≤ S j) (hθ : ∀ j : Fin K, 0 < θ (S j))
    (hS_ne : ∃ j : Fin K, 0 < S j) (t : ℕ) :
    0 < truncAvgNum α θ S t := by
  obtain ⟨j₀, hj₀⟩ := hS_ne
  have hN : 0 < ∑ i : Fin K, S i :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
  have hterm : 0 < idLikelihoodNumNoRep S S t * priorD θ S :=
    mul_pos (idLikelihoodNumNoRep_pos (fun _ ↦ le_rfl) hN) (priorD_pos hθ)
  refine lt_of_lt_of_le hterm (Finset.single_le_sum (fun d' hd' ↦ mul_nonneg
    (idLikelihoodNumNoRep_nonneg (fun j ↦ (mem_truncSupport.mp hd' j).2.1) t)
    (priorD_nonneg θ d')) (self_mem_truncSupport hα hS))

theorem truncAvgNum_ge_self {K : ℕ} {α : ℕ} (hα : 1 ≤ α) (θ : PMF ℕ) {S : Fin K → ℕ}
    (hS : ∀ j : Fin K, 1 ≤ S j) (t : ℕ) :
    idLikelihoodNumNoRep S S t * priorD θ S ≤ truncAvgNum α θ S t :=
  Finset.single_le_sum (fun d' hd' ↦ mul_nonneg
    (idLikelihoodNumNoRep_nonneg (fun j ↦ (mem_truncSupport.mp hd' j).2.1) t)
    (priorD_nonneg θ d')) (self_mem_truncSupport hα hS)

/-- Step 2 (`\label{eq:Wab_T1}`): `log (truncAvgNum α θ S t) ≤ idT1 θ S t`. -/
theorem log_truncAvgNum_le_idT1 {K t : ℕ} {α : ℕ} (hα : 1 ≤ α) {θ : PMF ℕ} {S : Fin K → ℕ}
    (hS : ∀ j : Fin K, 1 ≤ S j) (hθ : ∀ j : Fin K, 0 < θ (S j)) (hS_ne : ∃ j : Fin K, 0 < S j)
    (hsum : Summable fun d' : Fin K → ℕ ↦ idLikelihoodNumNoRep S d' t * priorD θ d') :
    Real.log (truncAvgNum α θ S t) ≤ idT1 θ S t := by
  have hpos := truncAvgNum_pos hα hS hθ hS_ne t
  rw [idT1_def]
  refine Real.log_le_log hpos (hsum.sum_le_tsum (truncSupport α S) fun d' _ ↦ mul_nonneg ?_
    (priorD_nonneg θ d'))
  by_cases hS' : ∀ j, S j ≤ d' j
  · exact idLikelihoodNumNoRep_nonneg hS' t
  · push Not at hS'; rw [idLikelihoodNumNoRep_eq_zero_of_lt hS' t]

end TruncatedPrior

section RelaxationAndMinimax

/-- Pairwise relaxed GLR statistic `Y_{a,b}(t)` (`\label{eq:Yabt}`, `\label{Yabt_lower_bound}`):
equals `log(truncAvgNum) - f_t(d^{a,b}(γ_0))` when `S_a ≥ S_b` and
`log(truncAvgNum) - f_t(d_u(γ_u))` when `S_a < S_b`. -/
noncomputable def idYab {K : ℕ} (α : ℕ) (θ : PMF ℕ) (S : Fin K → ℕ) (a b : Fin K) (t : ℕ) : ℝ :=
  if S b ≤ S a then
    Real.log (truncAvgNum α θ S t) - paperFt S t (dOpt S a b (gammaZero S a b t))
  else
    Real.log (truncAvgNum α θ S t) - paperFt S t (dUnconstrained S (gammaUnconstrained S t))

theorem idYab_def {K : ℕ} (α : ℕ) (θ : PMF ℕ) (S : Fin K → ℕ) (a b : Fin K) (t : ℕ) :
    idYab α θ S a b t = if S b ≤ S a then
      Real.log (truncAvgNum α θ S t) - paperFt S t (dOpt S a b (gammaZero S a b t))
    else
      Real.log (truncAvgNum α θ S t) - paperFt S t (dUnconstrained S (gammaUnconstrained S t)) :=
  rfl

/-- Identity-based stopping statistic `Y(t) = Y_{ã_t, b̃_t}(t)` (`\label{eq:Yabt}`) using
`gammaZero`. -/
noncomputable def idY {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (t : ℕ)
    (y : ℕ → Fin K × Bool) : ℝ :=
  idYab α θ (fun j ↦ distinctCountAt j t y) (distinctMode t y) (distinctRunnerUp hK t y) t

theorem idY_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (t : ℕ)
    (y : ℕ → Fin K × Bool) : idY hK α θ t y =
      idYab α θ (fun j ↦ distinctCountAt j t y) (distinctMode t y) (distinctRunnerUp hK t y) t :=
  rfl

/-- Literal paper stopping statistic `Y(t)` from Algorithm 2 (`\label{alg:identitybased}`,
`\label{eq:Yabt}`), evaluating `dOpt` at `paperGammaZero` (the unique root of `paperG1 - t`). -/
noncomputable def paperIdY {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (t : ℕ)
    (y : ℕ → Fin K × Bool) : ℝ :=
  let S : Fin K → ℕ := fun j ↦ distinctCountAt j t y
  let a := distinctMode t y
  let b := distinctRunnerUp hK t y
  Real.log (truncAvgNum α θ S t) - paperFt S t (dOpt S a b (paperGammaZero S a b t))

theorem paperIdY_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) (t : ℕ)
    (y : ℕ → Fin K × Bool) :
    paperIdY hK α θ t y =
      let S : Fin K → ℕ := fun j ↦ distinctCountAt j t y
      let a := distinctMode t y
      let b := distinctRunnerUp hK t y
      Real.log (truncAvgNum α θ S t) - paperFt S t (dOpt S a b (paperGammaZero S a b t)) := rfl

theorem paperIdY_eq_idY_of_runnerUp_pos {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    {t : ℕ} {y : ℕ → Fin K × Bool}
    (hb : 1 ≤ distinctCountAt (distinctRunnerUp hK t y) t y) :
    paperIdY hK α θ t y = idY hK α θ t y := by
  set S : Fin K → ℕ := fun j ↦ distinctCountAt j t y
  set a := distinctMode t y
  set b := distinctRunnerUp hK t y
  have hba : S b ≤ S a := distinctMode_spec t y b
  have ha : 1 ≤ S a := hb.trans hba
  have hab : a ≠ b := (distinctRunnerUp_ne hK t y).symm
  rw [paperIdY_def, idY_def, idYab_def, ite_eq_left hba]
  dsimp only
  rw [paperGammaZero_eq_gammaZero_of_pos_pair hab ha hb t]

theorem paperIdY_eq_idY {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    {t : ℕ} {y : ℕ → Fin K × Bool} (hS : ∀ j : Fin K, 1 ≤ distinctCountAt j t y) :
    paperIdY hK α θ t y = idY hK α θ t y :=
  paperIdY_eq_idY_of_runnerUp_pos hK α θ (hS _)

/-- When `S a = S b`, `gammaZero S a b t = gammaUnconstrained S t`. -/
theorem gammaZero_eq_gammaUnconstrained_of_eq {K : ℕ} (hK : 2 ≤ K) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) {a b : Fin K} (hab : a ≠ b) (hSab : S a = S b)
    {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) :
    gammaZero S a b t = gammaUnconstrained S t := by
  obtain ⟨hγ₀, hroot⟩ := gammaZero_spec hK hS hab ht
  have hg1 : g1Unconstrained S (gammaZero S a b t) = (t : ℝ) := by
    have hsum_eq : ∑ j : Fin K, dOpt S a b (gammaZero S a b t) j =
        ∑ j : Fin K, dUnconstrained S (gammaZero S a b t) j :=
      Finset.sum_congr rfl fun j _ ↦ dOpt_eq_dUnconstrained_of_eq hSab hγ₀ j
    have hg := sum_dOpt_mul_log_eq_g1Fun hS hab hγ₀
    rw [hroot, hsum_eq] at hg
    rw [← hg, g1Unconstrained_def]
    simp_rw [dUnconstrained_def, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact gammaUnconstrained_unique (by omega) hS hγ₀ hg1

/-- When `S a ≤ S b` (including `S a = S b`), `idYab α θ S a b t` equals the unconstrained value. -/
theorem idYab_eq_unconstrained_of_le {K : ℕ} (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) {a b : Fin K} (hab : a ≠ b) (hSab : S a ≤ S b)
    {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) :
    idYab α θ S a b t = Real.log (truncAvgNum α θ S t) -
      paperFt S t (dUnconstrained S (gammaUnconstrained S t)) := by
  rw [idYab_def]
  split_ifs with hba
  · have heq : S a = S b := le_antisymm hSab hba
    have hγeq := gammaZero_eq_gammaUnconstrained_of_eq hK hS hab heq ht
    have hγ₀ := (gammaZero_spec hK hS hab ht).1
    have hd_eq : dOpt S a b (gammaZero S a b t) = dUnconstrained S (gammaUnconstrained S t) :=
      funext fun j ↦ (dOpt_eq_dUnconstrained_of_eq heq hγ₀ j).trans (by rw [hγeq])
    rw [hd_eq]
  · rfl

private lemma integral_log_sub_supermodular {s₁ s₂ x y : ℝ} (hs1 : -1 ≤ s₁)
    (hs12 : s₁ ≤ s₂) (hs2x : s₂ < x) (hxy : x ≤ y) :
    (∫ v in (-1 : ℝ)..s₁, Real.log (y - v)) + (∫ v in (-1 : ℝ)..s₂, Real.log (x - v)) ≤
      (∫ v in (-1 : ℝ)..s₁, Real.log (x - v)) + (∫ v in (-1 : ℝ)..s₂, Real.log (y - v)) := by
  have hint : ∀ z : ℝ, s₂ < z → ∀ a b : ℝ, a ≤ b → b ≤ s₂ →
      IntervalIntegrable (fun v ↦ Real.log (z - v)) volume a b := fun z hsz a b hab hbs ↦
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hab]
      exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun v hv ↦ by
        linarith [hv.2])
  have hx1 := hint x hs2x (-1) s₁ (by linarith) hs12
  have hx2 := hint x hs2x s₁ s₂ hs12 le_rfl
  have hy1 := hint y (lt_of_lt_of_le hs2x hxy) (-1) s₁ (by linarith) hs12
  have hy2 := hint y (lt_of_lt_of_le hs2x hxy) s₁ s₂ hs12 le_rfl
  have hsplit_x := intervalIntegral.integral_add_adjacent_intervals hx1 hx2
  have hsplit_y := intervalIntegral.integral_add_adjacent_intervals hy1 hy2
  have hmono : ∫ v in s₁..s₂, Real.log (x - v) ≤ ∫ v in s₁..s₂, Real.log (y - v) :=
    intervalIntegral.integral_mono_on hs12 hx2 hy2 fun v hv ↦
      Real.log_le_log (by linarith [hv.2]) (by linarith)
  linarith

/-- Monotonicity of the constrained supremum `paperFt` wrt the runner-up count `S_b` when
`S b' ≤ S b ≤ S a`. -/
theorem paperFt_dOpt_mono_right {K : ℕ} (hK : 2 ≤ K) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {a b b' : Fin K} (hab : a ≠ b) (hab' : a ≠ b') (hSb : S b ≤ S a) (hSbb' : S b' ≤ S b)
    {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) :
    paperFt S t (dOpt S a b' (gammaZero S a b' t)) ≤
      paperFt S t (dOpt S a b (gammaZero S a b t)) := by
  by_cases hbb' : b = b'
  · subst hbb'; exact le_rfl
  obtain ⟨hγ', _⟩ := gammaZero_spec hK hS hab' ht
  set d' := dOpt S a b' (gammaZero S a b' t)
  have hd'_gt : ∀ j, (S j : ℝ) < d' j := dOpt_gt_S S a b' hγ'
  rcases le_or_gt (d' a) (d' b) with hdab | hdba
  · exact sup_pf_ST_Yabt_wi_of_all_observed hK hS hab hSb ht (fun j ↦ (hd'_gt j).le) hdab
  · let σ := Equiv.swap b b'
    let dswap : Fin K → ℝ := fun j ↦ d' (σ j)
    have hσa : σ a = a := Equiv.swap_apply_of_ne_of_ne hab hab'
    have hσb : σ b = b' := Equiv.swap_apply_left b b'
    have hσb' : σ b' = b := Equiv.swap_apply_right b b'
    have hdab' : d' a = d' b' := dOpt_eq_comm S a b' (gammaZero S a b' t)
    have hd_swap_ab : dswap a ≤ dswap b := by
      change d' (σ a) ≤ d' (σ b); rw [hσa, hσb, hdab']
    have hd_swap_gt : ∀ j : Fin K, (S j : ℝ) < dswap j := fun j ↦ by
      by_cases hjb : j = b
      · rw [hjb]; change (S b : ℝ) < d' (σ b); rw [hσb, ← hdab']
        exact lt_of_le_of_lt (Nat.cast_le.mpr hSb) (hd'_gt a)
      · by_cases hjb' : j = b'
        · rw [hjb']; change (S b' : ℝ) < d' (σ b'); rw [hσb']
          exact lt_of_le_of_lt (Nat.cast_le.mpr hSbb') (hd'_gt b)
        · change (S j : ℝ) < d' (σ j)
          rw [Equiv.swap_apply_of_ne_of_ne hjb hjb']
          exact hd'_gt j
    have hobs : obsSet S = Finset.univ := obsSet_eq_univ_of_pos fun j ↦ hS j
    have hsum_eq : ∑ i : Fin K, dswap i = ∑ i : Fin K, d' i := Equiv.sum_comp σ d'
    have hbb'_mem : b' ∈ Finset.univ.erase b :=
      Finset.mem_erase.mpr ⟨Ne.symm hbb', Finset.mem_univ _⟩
    have hrest_eq :
        ∑ j ∈ (Finset.univ.erase b).erase b',
            ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' j - v) =
          ∑ j ∈ (Finset.univ.erase b).erase b',
            ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (dswap j - v) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjb' : j ≠ b' := (Finset.mem_erase.mp hj).1
      have hjb : j ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      change ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' j - v) =
        ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' (σ j) - v)
      rw [Equiv.swap_apply_of_ne_of_ne hjb hjb']
    have hsplit_gen : ∀ g : Fin K → ℝ,
        ∑ j : Fin K, g j = g b + g b' + ∑ j ∈ (Finset.univ.erase b).erase b', g j := fun g ↦ by
      rw [add_assoc, Finset.add_sum_erase (Finset.univ.erase b) g hbb'_mem,
        Finset.add_sum_erase Finset.univ g (Finset.mem_univ b)]
    have hsplit1 :
        ∑ j : Fin K, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' j - v) =
          (∫ v in (-1 : ℝ)..(S b : ℝ), Real.log (d' b - v)) +
            (∫ v in (-1 : ℝ)..(S b' : ℝ), Real.log (d' b' - v)) +
            ∑ j ∈ (Finset.univ.erase b).erase b',
              ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' j - v) :=
      hsplit_gen fun j ↦ ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d' j - v)
    have hsplit2 :
        ∑ j : Fin K, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (dswap j - v) =
          (∫ v in (-1 : ℝ)..(S b : ℝ), Real.log (d' b' - v)) +
            (∫ v in (-1 : ℝ)..(S b' : ℝ), Real.log (d' b - v)) +
            ∑ j ∈ (Finset.univ.erase b).erase b',
              ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (dswap j - v) := by
      have h := hsplit_gen fun j ↦ ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (dswap j - v)
      simpa only [dswap, hσb, hσb'] using h
    have hsup := integral_log_sub_supermodular
      (by linarith [Nat.cast_nonneg (α := ℝ) (S b')]) (Nat.cast_le.mpr hSbb')
      (hd'_gt b) (by linarith [hdab', hdba] : d' b ≤ d' b')
    have hft_le : paperFt S t d' ≤ paperFt S t dswap := by
      simp only [paperFt_def, hobs, hsum_eq, hsplit1, hsplit2, hrest_eq]; linarith
    exact hft_le.trans
      (sup_pf_ST_Yabt_wi_of_all_observed hK hS hab hSb ht (fun j ↦ (hd_swap_gt j).le) hd_swap_ab)

/-- Monotonicity of `idYab` wrt the runner-up `S_b` when `S b' ≤ S b ≤ S a`. -/
theorem idYab_mono_right {K : ℕ} (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) {a b b' : Fin K} (hab : a ≠ b) (hab' : a ≠ b')
    (hSb : S b ≤ S a) (hSbb' : S b' ≤ S b) {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) :
    idYab α θ S a b t ≤ idYab α θ S a b' t := by
  have hSb' : S b' ≤ S a := hSbb'.trans hSb
  simp only [idYab_def, hSb, hSb', ↓reduceIte]
  exact sub_le_sub_left (paperFt_dOpt_mono_right hK hS hab hab' hSb hSbb' ht) _

/-- Generalized `Lemma:Y` for any positive distinct-count vector `S : Fin K → ℕ`:
for `a₀, b₀` maximizing `S` and runner-up count (`∀ j, S j ≤ S a₀`, `∀ j ≠ a₀, S j ≤ S b₀`),
`⨆ a, ⨅ b ≠ a, idYab α θ S a b t = idYab α θ S a₀ b₀ t`. -/
theorem lemma_Y_of_counts {K : ℕ} (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) {S : Fin K → ℕ}
    (hS : ∀ j, 1 ≤ S j) {a₀ b₀ : Fin K} (hab₀ : a₀ ≠ b₀) (ha₀ : ∀ j, S j ≤ S a₀)
    (hb₀ : ∀ j, j ≠ a₀ → S j ≤ S b₀) {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) :
    (⨅ b : {b : Fin K // b ≠ a₀}, idYab α θ S a₀ b.1 t = idYab α θ S a₀ b₀ t) ∧
    (⨆ a : Fin K, ⨅ b : {b : Fin K // b ≠ a}, idYab α θ S a b.1 t = idYab α θ S a₀ b₀ t) := by
  have hrow_a0 : ⨅ b : {b : Fin K // b ≠ a₀}, idYab α θ S a₀ b.1 t = idYab α θ S a₀ b₀ t := by
    have : Nonempty {b : Fin K // b ≠ a₀} := ⟨⟨b₀, hab₀.symm⟩⟩
    refine le_antisymm
      (ciInf_le (f := fun b : {b : Fin K // b ≠ a₀} ↦ idYab α θ S a₀ b.1 t)
        (Finite.bddBelow_range _) ⟨b₀, hab₀.symm⟩)
      (le_ciInf fun b ↦ idYab_mono_right hK α θ hS hab₀ b.2.symm (ha₀ b₀) (hb₀ b.1 b.2) ht)
  refine ⟨hrow_a0, ?_⟩
  have hrow_le : ∀ a : Fin K,
      ⨅ b : {b : Fin K // b ≠ a}, idYab α θ S a b.1 t ≤ idYab α θ S a₀ b₀ t := fun a ↦ by
    by_cases ha : a = a₀
    · subst ha; exact hrow_a0.le
    · have : Nonempty {b : Fin K // b ≠ a} := ⟨⟨a₀, Ne.symm ha⟩⟩
      refine (ciInf_le (f := fun b : {b : Fin K // b ≠ a} ↦ idYab α θ S a b.1 t)
        (Finite.bddBelow_range _) ⟨a₀, Ne.symm ha⟩).trans ?_
      rw [idYab_eq_unconstrained_of_le hK α θ hS ha (ha₀ a) ht, idYab_def]
      simp only [ha₀ b₀, ↓reduceIte]
      refine sub_le_sub_left ?_ _
      obtain ⟨hγ₀, _⟩ := gammaZero_spec hK hS hab₀ ht
      exact sup_pf_ST_Yabt_wi_unconstrained (by omega) hS ht
        (fun j ↦ (dOpt_gt_S S a₀ b₀ hγ₀ j).le)
  have : Nonempty (Fin K) := ⟨a₀⟩
  refine le_antisymm (ciSup_le hrow_le) ?_
  rw [← hrow_a0]
  exact le_ciSup (f := fun a : Fin K ↦ ⨅ b : {b : Fin K // b ≠ a}, idYab α θ S a b.1 t)
    (Finite.bddAbove_range _) a₀

/-- **Minimax representation of `Y(t)` (`Lemma:Y`)** when all communities have been seen
(`∀ j, 1 ≤ S j`) and `∑ j, S j + K < t` (holding universally including ties `S_a = S_b`). -/
theorem lemma_Y {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ) {t : ℕ}
    {y : ℕ → Fin K × Bool} (hS : ∀ j : Fin K, 1 ≤ distinctCountAt j t y)
    (ht : ∑ j : Fin K, distinctCountAt j t y + K < t) :
    idY hK α θ t y =
      ⨆ a : Fin K, ⨅ b : {b : Fin K // b ≠ a},
        idYab α θ (fun j ↦ distinctCountAt j t y) a b.1 t := by
  have hm := lemma_Y_of_counts hK α θ hS (distinctRunnerUp_ne hK t y).symm
    (distinctMode_spec t y) (fun _ h ↦ distinctRunnerUp_spec hK t y h) ht
  rw [idY_def, hm.2]

/-- If `distinctMode t y = a` (`b ≠ a`), `idY hK α θ t y ≤ idYab α θ S a b t`. -/
theorem idY_le_idYab_of_distinctMode_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) (α : ℕ) (θ : PMF ℕ)
    {t : ℕ} {y : ℕ → Fin K × Bool} (hS : ∀ j : Fin K, 1 ≤ distinctCountAt j t y)
    (ht : ∑ j : Fin K, distinctCountAt j t y + K < t) {a b : Fin K}
    (ha : distinctMode t y = a) (hab : a ≠ b) :
    idY hK α θ t y ≤ idYab α θ (fun j ↦ distinctCountAt j t y) a b t := by
  rw [idY_def, ha]
  have hba : distinctRunnerUp hK t y ≠ a := ha ▸ distinctRunnerUp_ne hK t y
  have hb_spec : distinctCountAt b t y ≤ distinctCountAt (distinctRunnerUp hK t y) t y :=
    distinctRunnerUp_spec hK t y (ha ▸ hab.symm)
  exact idYab_mono_right hK α θ hS hba.symm hab
    (ha ▸ distinctMode_spec t y (distinctRunnerUp hK t y)) hb_spec ht

end RelaxationAndMinimax

section RepairedLowerBound

private lemma discrete_log_sum_le_integral_sub_one (d' : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ k ≤ d', ∑ l ∈ Finset.range k, Real.log ((d' : ℝ) - (l : ℝ)) ≤
      ∫ v in (-1 : ℝ)..((k : ℝ) - 1), Real.log ((d' : ℝ) + ε - v)
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k ≤ d' := Nat.le_of_succ_le hk
    have ih := discrete_log_sum_le_integral_sub_one d' hε k hk'
    have hint_f : ∀ a b : ℝ, a ≤ b → b ≤ k →
        IntervalIntegrable (fun v ↦ Real.log ((d' : ℝ) + ε - v)) volume a b := fun a b hab hbk ↦
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hab]
        exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun v hv ↦ by
          have : (k : ℝ) ≤ d' := Nat.cast_le.mpr hk'
          linarith [hv.2])
    have h1 := hint_f (-1) ((k : ℝ) - 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    have h2 := hint_f ((k : ℝ) - 1) (k : ℝ) (by linarith) le_rfl
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hstep : Real.log ((d' : ℝ) - (k : ℝ)) ≤
        ∫ v in ((k : ℝ) - 1)..(k : ℝ), Real.log ((d' : ℝ) + ε - v) := by
      have hdk : (1 : ℝ) ≤ (d' : ℝ) - (k : ℝ) := by
        have : (k : ℝ) + 1 ≤ d' := by exact_mod_cast hk
        linarith
      have hc : Real.log ((d' : ℝ) - (k : ℝ)) =
          ∫ _ in ((k : ℝ) - 1)..(k : ℝ), Real.log ((d' : ℝ) - (k : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hc]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const h2
        fun v hv ↦ Real.log_le_log (by linarith) (by linarith [hv.2])
    rw [Finset.sum_range_succ, Nat.cast_succ, show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, ← hsplit]
    linarith

private lemma tail_integral_log_sub_ge_neg_one {S d' : ℕ} (hd : S ≤ d') {ε : ℝ} (hε : 0 < ε) :
    -1 ≤ ∫ v in ((S : ℝ) - 1)..(S : ℝ), Real.log ((d' : ℝ) + ε - v) := by
  have heq : ∫ v in ((S : ℝ) - 1)..(S : ℝ), Real.log ((d' : ℝ) + ε - v) =
      ((d' : ℝ) + ε - (S : ℝ) + 1) * Real.log ((d' : ℝ) + ε - (S : ℝ) + 1) -
        ((d' : ℝ) + ε - (S : ℝ)) * Real.log ((d' : ℝ) + ε - (S : ℝ)) - 1 := by
    rw [intervalIntegral.integral_comp_sub_left Real.log ((d' : ℝ) + ε), integral_log]
    ring_nf
  set x : ℝ := (d' : ℝ) + ε - (S : ℝ)
  have hx_pos : 0 < x := by
    have : (S : ℝ) ≤ d' := Nat.cast_le.mpr hd
    linarith
  have hnonneg : 0 ≤ (x + 1) * Real.log (x + 1) - x * Real.log x := by
    rcases le_or_gt 1 x with h1x | hx1
    · have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg h1x
      have hlog_le : Real.log x ≤ Real.log (x + 1) := Real.log_le_log hx_pos (by linarith)
      nlinarith
    · have hlog1 : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
      have hlogx : Real.log x < 0 := Real.log_neg hx_pos hx1
      nlinarith
  rw [heq]; change -1 ≤ (x + 1) * Real.log (x + 1) - x * Real.log x - 1; linarith

/-- Boundary-corrected discrete-to-integral bound: for `S ≤ d'` and any `ε > 0`,
`∑_{l < S} log (d' - l) ≤ (∫_{-1}^{S} log (d' + ε - v) dv) + 1`. -/
theorem discrete_log_sum_le_integral_add_one {S d' : ℕ} (hd : S ≤ d') {ε : ℝ} (hε : 0 < ε) :
    ∑ l ∈ Finset.range S, Real.log ((d' : ℝ) - (l : ℝ)) ≤
      (∫ v in (-1 : ℝ)..(S : ℝ), Real.log ((d' : ℝ) + ε - v)) + 1 := by
  have hint_f : ∀ a b : ℝ, a ≤ b → b ≤ S →
      IntervalIntegrable (fun v ↦ Real.log ((d' : ℝ) + ε - v)) volume a b := fun a b hab hbS ↦
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hab]
      exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun v hv ↦ by
        have : (S : ℝ) ≤ d' := Nat.cast_le.mpr hd
        linarith [hv.2])
  have h1 := hint_f (-1) ((S : ℝ) - 1) (by linarith [Nat.cast_nonneg (α := ℝ) S]) (by linarith)
  have h2 := hint_f ((S : ℝ) - 1) (S : ℝ) (by linarith) le_rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  linarith [discrete_log_sum_le_integral_sub_one d' hε S hd, tail_integral_log_sub_ge_neg_one hd hε]

/-- Repaired upper bound on `idT2`: for `2 ≤ K`, `∀ j, 1 ≤ S j`, and `∑ j, S j + K < t`,
`idT2 S a b t` is bounded above by the continuous relaxation supremum plus `K`. -/
theorem idT2_le_paperFt_add {K : ℕ} (hK : 2 ≤ K) {S : Fin K → ℕ} (hS : ∀ j, 1 ≤ S j)
    {a b : Fin K} (hab : a ≠ b) {t : ℕ} (ht : ∑ j : Fin K, S j + K < t) :
    idT2 S a b t ≤
      (if S b ≤ S a then paperFt S t (dOpt S a b (gammaZero S a b t))
       else paperFt S t (dUnconstrained S (gammaUnconstrained S t))) + (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hobs : obsSet S = Finset.univ := obsSet_eq_univ_of_pos fun j ↦ hS j
  let target : ℝ :=
    if S b ≤ S a then paperFt S t (dOpt S a b (gammaZero S a b t))
    else paperFt S t (dUnconstrained S (gammaUnconstrained S t))
  have hne : {x : ℝ | ∃ d' : Fin K → ℕ, (∀ j, 1 ≤ d' j) ∧ (∀ j, S j ≤ d' j) ∧ d' a ≤ d' b ∧
      x = (∑ j : Fin K, ∑ l ∈ Finset.range (S j), Real.log ((d' j : ℝ) - (l : ℝ))) -
        (t : ℝ) * Real.log (∑ i : Fin K, (d' i : ℝ))}.Nonempty := by
    let d₁ : Fin K → ℕ := fun j ↦ max (S j) (S a) + 1
    exact ⟨_, d₁, fun _ ↦ Nat.succ_pos _, fun j ↦ (le_max_left _ _).trans (Nat.le_succ _),
      Nat.succ_le_succ (max_le (le_max_right _ _) (le_max_right _ _)), rfl⟩
  refine csSup_le hne ?_
  rintro x ⟨d', hd'pos, hd'ge, hd'ab, rfl⟩
  have hN_pos : 0 < ∑ i : Fin K, (d' i : ℝ) :=
    Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
      ⟨a, Finset.mem_univ a, Nat.cast_pos.mpr (hd'pos a)⟩
  have hbound : ∀ ε : ℝ, 0 < ε →
      (∑ j : Fin K, ∑ l ∈ Finset.range (S j), Real.log ((d' j : ℝ) - (l : ℝ))) -
          (t : ℝ) * Real.log (∑ i : Fin K, (d' i : ℝ)) ≤
        target + (K : ℝ) +
          (t : ℝ) * (Real.log ((∑ i : Fin K, (d' i : ℝ)) + (K : ℝ) * ε) -
            Real.log (∑ i : Fin K, (d' i : ℝ))) := fun ε hε ↦ by
    let d'' : Fin K → ℝ := fun j ↦ (d' j : ℝ) + ε
    have hd''_gt : ∀ j : Fin K, (S j : ℝ) < d'' j := fun j ↦ by
      have : (S j : ℝ) ≤ d' j := Nat.cast_le.mpr (hd'ge j)
      dsimp only [d'']; linarith
    have hd''_le : ∀ j : Fin K, (S j : ℝ) ≤ d'' j := fun j ↦ (hd''_gt j).le
    have hd''_ab : d'' a ≤ d'' b := by
      have : (d' a : ℝ) ≤ d' b := Nat.cast_le.mpr hd'ab
      dsimp only [d'']; linarith
    have hsum_d'' : ∑ i : Fin K, d'' i = (∑ i : Fin K, (d' i : ℝ)) + (K : ℝ) * ε := by
      simp [d'', Finset.sum_add_distrib]
    have hint_sum : ∑ j : Fin K, ∑ l ∈ Finset.range (S j), Real.log ((d' j : ℝ) - (l : ℝ)) ≤
        (∑ j : Fin K, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d'' j - v)) + (K : ℝ) := by
      calc ∑ j : Fin K, ∑ l ∈ Finset.range (S j), Real.log ((d' j : ℝ) - (l : ℝ))
          ≤ ∑ j : Fin K, ((∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d'' j - v)) + 1) :=
            Finset.sum_le_sum fun j _ ↦ discrete_log_sum_le_integral_add_one (hd'ge j) hε
        _ = (∑ j : Fin K, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d'' j - v)) + (K : ℝ) := by
            simp [Finset.sum_add_distrib]
    have hft_le : paperFt S t d'' ≤ target := by
      dsimp only [target]
      split_ifs with hba
      · exact sup_pf_ST_Yabt_wi_of_all_observed hK hS hab hba ht hd''_le hd''_ab
      · exact sup_pf_ST_Yabt_wi_unconstrained (by omega) hS ht hd''_le
    rw [paperFt_def, hobs, hsum_d''] at hft_le
    linarith
  have htend : Tendsto (fun ε : ℝ ↦ target + (K : ℝ) +
        (t : ℝ) * (Real.log ((∑ i : Fin K, (d' i : ℝ)) + (K : ℝ) * ε) -
          Real.log (∑ i : Fin K, (d' i : ℝ)))) (𝓝[>] (0 : ℝ)) (𝓝 (target + (K : ℝ))) := by
    have hcont : ContinuousAt
        (fun ε : ℝ ↦ Real.log ((∑ i : Fin K, (d' i : ℝ)) + (K : ℝ) * ε)) 0 :=
      ContinuousAt.log (by fun_prop) (by linarith)
    have hsub0 : Tendsto (fun ε : ℝ ↦
        Real.log ((∑ i : Fin K, (d' i : ℝ)) + (K : ℝ) * ε) -
          Real.log (∑ i : Fin K, (d' i : ℝ))) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.log ((∑ i : Fin K, (d' i : ℝ)) + (K : ℝ) * (0 : ℝ)) -
          Real.log (∑ i : Fin K, (d' i : ℝ)))) :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    simpa only [mul_zero, add_zero, sub_self] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul hsub0)
  change _ ≤ target + (K : ℝ)
  exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hbound ε hε)

/-- **Sharp repaired lower bound (`Y_{a,b}(t) - K ≤ W_{a,b}(t)`)**:
for any prefix `w` with `0 < repNum w` and all communities observed (`∀ j, 1 ≤ S j`) at
`∑ j, S j + K < t`, with `1 ≤ α` and `∀ j, 0 < θ (S j)`:
`idYab α θ S a b t - K ≤ idWStat θ a b w`. -/
theorem idWStat_ge_idYab_sub {K t : ℕ} (hK : 2 ≤ K) {α : ℕ} (hα : 1 ≤ α) {θ : PMF ℕ}
    {a b : Fin K} (hab : a ≠ b) {w : Fin t → Fin K × Bool} (hrep : 0 < repNum w)
    (hS : ∀ j : Fin K, 1 ≤ prefixDistinctTotal w j)
    (hθ : ∀ j : Fin K, 0 < θ (prefixDistinctTotal w j))
    (ht : ∑ j : Fin K, prefixDistinctTotal w j + K < t) :
    idYab α θ (prefixDistinctTotal w) a b t - (K : ℝ) ≤ idWStat θ a b w := by
  set S := prefixDistinctTotal w
  have ht_pos : 1 ≤ t := by
    have hsum_pos : 0 < ∑ j : Fin K, S j :=
      Finset.sum_pos (fun j _ ↦ Nat.pos_of_ne_zero (by have := hS j; omega)) ⟨a, Finset.mem_univ a⟩
    omega
  have hprior : ∃ d₀ : Fin K → ℕ, (∀ j, S j ≤ d₀ j) ∧ 0 < priorD θ d₀ ∧ ∃ j, 0 < d₀ j :=
    ⟨S, fun _ ↦ le_rfl, priorD_pos hθ, ⟨a, hS a⟩⟩
  have hsum_no : Summable fun d' : Fin K → ℕ ↦ idLikelihoodNumNoRep S d' t * priorD θ d' := by
    refine ((summable_idLikelihood_mul_priorD θ w).div_const (repNum w)).congr fun d' ↦ ?_
    rw [idLikelihood_eq_repNum_mul, mul_assoc, mul_div_cancel_left₀ _ hrep.ne']
  have hW_eq := idWStat_eq_idT1_sub_idT2 (a := a) (b := b) ht_pos hrep hprior
  have hT1 := log_truncAvgNum_le_idT1 hα hS hθ ⟨a, hS a⟩ hsum_no
  have hT2 := idT2_le_paperFt_add hK hS hab ht
  change Real.log (truncAvgNum α θ S t) ≤ idT1 θ S t at hT1
  rw [hW_eq, idYab_def]
  change (if S b ≤ S a then
      Real.log (truncAvgNum α θ S t) - paperFt S t (dOpt S a b (gammaZero S a b t))
    else Real.log (truncAvgNum α θ S t) -
      paperFt S t (dUnconstrained S (gammaUnconstrained S t))) - (K : ℝ) ≤
    idT1 θ S t - idT2 S a b t
  split_ifs at hT2 ⊢ <;> linarith

end RepairedLowerBound

end Papers.arxiv_2309_12687

