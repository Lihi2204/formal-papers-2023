module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2309_01702.MomentDeriv
public import Papers.arxiv_2309_01702.NagumoNorms
public import Papers.arxiv_2309_01702.Polydisc
public import Papers.arxiv_2309_01702.RegularMoments

import Papers.arxiv_2309_01702.MomentFunctions
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Moment Derivative Estimates and Gevrey Bounds in Modified Nagumo Norms

This module establishes the action of single-variable and multivariate regular moment
differential operators on modified Nagumo norms on `HolomorphicPolydisc ρ`, together with the
modified Nagumo norm estimates for Gevrey-bounded sequences of analytic coefficients.

## Main declarations

* `modifiedNagumoNorm_momentDerivPolydisc_le`: single-coordinate moment derivative estimate
  `‖∂_{m_d;x_d} f‖_{α + e_d, r, s} ≤ C * (α d)^(s d) * ‖f‖_{α, r, s}` for `α ∈ [1, ∞)^N`.
* `modifiedNagumoNorm_momentDerivMultiPolydisc_le`: iterated multivariate moment derivative
  estimate `‖∂_{m;x}^q f‖_{α + q, r, s} ≤`
  `C^{λ(q)} (∏_d q_d!^{s_d} binom(α_d + q_d - 1, q_d)^{s_d}) ‖f‖_{α, r, s}`
  for `α ∈ [1, ∞)^N` and `q : Fin N → ℕ`.
* `exists_modifiedNagumoNorm_natCast_smul_le`: same-radius `σ`-Gevrey modified Nagumo norm bound
  for `α ∈ [1, ∞)^N`.
* `exists_modifiedNagumoNorm_natCast_smul_le_of_lt`: shrunk-radius `σ`-Gevrey modified Nagumo norm
  bound on `0 < r' < r` for all `α ∈ [1, ∞)^N ∪ {0}`.

## Source correspondence

In `nonlinear_moment_PDE_V11.tex` (`arXiv:2309.01702v1`):
* Section 4, Proposition 4.9 (lines 504–532): `modifiedNagumoNorm_momentDerivPolydisc_le`.
* Section 4, Corollary 4.10 (`\label{NagumoNormDerivative}`, lines 534–539):
  `modifiedNagumoNorm_momentDerivMultiPolydisc_le`.
* Section 4, Proposition 4.11 (`\label{prop:gevrey_norm}`, lines 543–553):
  `exists_modifiedNagumoNorm_natCast_smul_le` (for `α ∈ [1, ∞)^N` at the same radius `r`) and
  `exists_modifiedNagumoNorm_natCast_smul_le_of_lt` (for all `IsNagumoAlpha α` on `0 < r' < r`).
* Section 4, Proposition 4.12 (`\label{prop:sup_norm}`, lines 555–587) is formalized as
  `exists_sup_norm_le_modifiedNagumoNorm` in `Papers.arxiv_2309_01702.NagumoNorms`.

## Formalization Notes

In `nonlinear_moment_PDE_V11.tex`, Proposition 4.11
(`\label{prop:gevrey_norm}`, line 545) states the estimate at the same radius `r` for all
`α ∈ [1, ∞)^N ∪ {0}`; while the case `α ∈ [1, ∞)^N` holds at `r`, the `α = 0` case requires
shrinking to any `0 < r' < r`. Both faithful formulations are provided here.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2309_01702

private lemma binomCoeff_succ_mul_add_one {α : ℝ} (hα : 0 < α) (j : ℕ) :
    ((j : ℝ) + 1) * binomCoeff α (j + 1) = α * binomCoeff (α + 1) j := by
  rw [binomCoeff_add_one_step hα j, ← mul_assoc,
    mul_div_cancel₀ _ (by positivity : (j : ℝ) + 1 ≠ 0)]

private lemma momentDerivPolydisc_eq_multi {M : ℕ}
    {s : Fin M → ℝ} {m : Fin M → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin M → ℝ} (hρ : ∀ d, 0 < ρ d) (d : Fin M) (f : HolomorphicPolydisc ρ) :
    momentDerivPolydisc hm hρ d f = momentDerivMultiPolydisc hm hρ (Pi.single d 1) f := by
  classical
  refine eq_of_taylorCoeff_eq fun α ↦ ?_
  rw [taylorCoeff_momentDerivPolydisc, taylorCoeff_momentDerivMultiPolydisc]
  congr 1
  rw [Finset.prod_eq_single d]
  · simp
  · intro i _ hi
    simp [hi, div_self ((hm i).isMoment.momentSeq_ne_zero (α i))]
  · intro hd
    exact (hd (Finset.mem_univ d)).elim

/-- Single-coordinate regular moment derivative estimate on modified Nagumo norms: for every
`α ∈ [1, ∞)^N` and `f ∈ 𝒪(D_ρ)`,
`‖∂_{m_d; x_d} f‖_{α + e_d, r, s} ≤ C * (α d)^(s d) * ‖f‖_{α, r, s}`
with a positive constant `C` independent of `α` and `f`. -/
theorem modifiedNagumoNorm_momentDerivPolydisc_le {N : ℕ} [NeZero N] {ρ s : Fin N → ℝ}
    {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    (hρ : ∀ d, 0 < ρ d) (hs : ∀ d, 0 < s d) {r : ℝ} (hr₀ : 0 < r) (hrρ : r < minRadius ρ)
    (d : Fin N) :
    ∃ C > 0, ∀ (α : Fin N → ℝ), (∀ i, 1 ≤ α i) → ∀ f : HolomorphicPolydisc ρ,
      modifiedNagumoNorm (α + Pi.single d 1) r s (momentDerivPolydisc hm hρ d f) ≤
        C * (α d) ^ (s d) * modifiedNagumoNorm α r s f := by
  classical
  obtain ⟨A, hA_pos, hA_le⟩ := (hm d).exists_upper_ratio
  refine ⟨A, hA_pos, fun α hα f ↦ ?_⟩
  let α' : Fin N → ℝ := α + Pi.single d 1
  have hα' : ∀ i, 1 ≤ α' i := fun i ↦ by
    dsimp only [α']
    rcases eq_or_ne i d with rfl | hid
    · simp only [Pi.add_apply, Pi.single_eq_same]; linarith [hα i]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hid, add_zero]; exact hα i
  have hαd_pos : 0 < α d := zero_lt_one.trans_le (hα d)
  have hf_nn : 0 ≤ modifiedNagumoNorm α r s f :=
    modifiedNagumoNorm_nonneg (isNagumoAlpha_of_one_le hα) hr₀ hrρ hs f
  have hM_nn : 0 ≤ A * (α d) ^ (s d) * modifiedNagumoNorm α r s f :=
    mul_nonneg (mul_nonneg hA_pos.le (Real.rpow_nonneg hαd_pos.le _)) hf_nn
  refine modifiedNagumoNorm_le_of_bound hα' hM_nn fun β ↦ ?_
  let β' : Fin N → ℕ := β + Pi.single d 1
  have hratio_nn : 0 ≤ momentSeq (m d) (β d + 1) / momentSeq (m d) (β d) :=
    div_nonneg ((hm d).isMoment.momentSeq_pos _).le ((hm d).isMoment.momentSeq_pos _).le
  have hnorm_tc : ‖taylorCoeff (momentDerivPolydisc hm hρ d f) β‖ =
      (momentSeq (m d) (β d + 1) / momentSeq (m d) (β d)) * ‖taylorCoeff f β'‖ := by
    rw [taylorCoeff_momentDerivPolydisc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hratio_nn]
  have hf_bd := norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα hs f β'
  let w : (Fin N → ℝ) → (Fin N → ℕ) → Fin N → ℝ := fun γ δ i ↦
    r ^ (-γ i) * (binomCoeff (γ i) (δ i)) ^ (s i) * r ^ (-(δ i : ℝ))
  have herase : (∏ i ∈ Finset.univ.erase d, w α β' i) =
      ∏ i ∈ Finset.univ.erase d, w α' β i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hid : i ≠ d := (Finset.mem_erase.mp hi).1
    dsimp only [w, α', β']
    simp only [Pi.add_apply, Pi.single_eq_of_ne hid, add_zero]
  have hd_eq : ((β d : ℝ) + 1) ^ (s d) * w α β' d = (α d) ^ (s d) * w α' β d := by
    have hα'_d : α' d = α d + 1 := by simp [α']
    have hβ'_d : β' d = β d + 1 := by simp [β']
    dsimp only [w]
    rw [hα'_d, hβ'_d]
    have hbinom : ((β d : ℝ) + 1) ^ (s d) * (binomCoeff (α d) (β d + 1)) ^ (s d) =
        (α d) ^ (s d) * (binomCoeff (α d + 1) (β d)) ^ (s d) := by
      rw [← Real.mul_rpow (by positivity) (binomCoeff_nonneg hαd_pos.le _),
        binomCoeff_succ_mul_add_one hαd_pos (β d),
        Real.mul_rpow hαd_pos.le (binomCoeff_nonneg (by linarith) _)]
    have hrpow : r ^ (-α d) * r ^ (-(((β d + 1 : ℕ) : ℝ))) =
        r ^ (-(α d + 1)) * r ^ (-(β d : ℝ)) := by
      rw [← Real.rpow_add hr₀, ← Real.rpow_add hr₀]
      congr 1
      push_cast
      ring
    calc ((β d : ℝ) + 1) ^ (s d) *
          (r ^ (-α d) * (binomCoeff (α d) (β d + 1)) ^ (s d) *
            r ^ (-(((β d + 1 : ℕ) : ℝ))))
        = (((β d : ℝ) + 1) ^ (s d) * (binomCoeff (α d) (β d + 1)) ^ (s d)) *
            (r ^ (-α d) * r ^ (-(((β d + 1 : ℕ) : ℝ)))) := by ring
      _ = ((α d) ^ (s d) * (binomCoeff (α d + 1) (β d)) ^ (s d)) *
            (r ^ (-(α d + 1)) * r ^ (-(β d : ℝ))) := by rw [hbinom, hrpow]
      _ = (α d) ^ (s d) *
            (r ^ (-(α d + 1)) * (binomCoeff (α d + 1) (β d)) ^ (s d) *
              r ^ (-(β d : ℝ))) := by ring
  have hprod_split1 : (∏ i : Fin N, w α β' i) =
      w α β' d * ∏ i ∈ Finset.univ.erase d, w α β' i :=
    (Finset.mul_prod_erase Finset.univ (w α β') (Finset.mem_univ d)).symm
  have hprod_split2 : (∏ i : Fin N, w α' β i) =
      w α' β d * ∏ i ∈ Finset.univ.erase d, w α' β i :=
    (Finset.mul_prod_erase Finset.univ (w α' β) (Finset.mem_univ d)).symm
  have hprod_rel : ((β d : ℝ) + 1) ^ (s d) * (∏ i : Fin N, w α β' i) =
      (α d) ^ (s d) * ∏ i : Fin N, w α' β i := by
    rw [hprod_split1, hprod_split2, ← mul_assoc, hd_eq, herase, mul_assoc]
  rw [hnorm_tc]
  calc (momentSeq (m d) (β d + 1) / momentSeq (m d) (β d)) * ‖taylorCoeff f β'‖
      ≤ (A * ((β d : ℝ) + 1) ^ (s d)) * (modifiedNagumoNorm α r s f * ∏ i : Fin N, w α β' i) :=
        mul_le_mul (hA_le (β d)) hf_bd (norm_nonneg _) (by positivity)
    _ = A * modifiedNagumoNorm α r s f *
          (((β d : ℝ) + 1) ^ (s d) * ∏ i : Fin N, w α β' i) := by ring
    _ = A * (α d) ^ (s d) * modifiedNagumoNorm α r s f * ∏ i : Fin N, w α' β i := by
        rw [hprod_rel]; ring

private lemma modifiedNagumoNorm_momentDerivMultiPolydisc_single_le {N : ℕ}
    {ρ s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    (hρ : ∀ d, 0 < ρ d) {r C : ℝ} (hC₀ : 0 ≤ C) (d : Fin N)
    (hC : ∀ (α : Fin N → ℝ), (∀ i, 1 ≤ α i) → ∀ f : HolomorphicPolydisc ρ,
      modifiedNagumoNorm (α + Pi.single d 1) r s (momentDerivPolydisc hm hρ d f) ≤
        C * (α d) ^ (s d) * modifiedNagumoNorm α r s f)
    {α : Fin N → ℝ} (hα : ∀ i, 1 ≤ α i) (k : ℕ) (f : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm (α + (k : ℝ) • Pi.single d 1) r s
        (momentDerivMultiPolydisc hm hρ (Pi.single d k) f) ≤
      C ^ k * ((k.factorial : ℝ) ^ (s d) * (binomCoeff (α d) k) ^ (s d)) *
        modifiedNagumoNorm α r s f := by
  induction k with
  | zero =>
    have hq0 : (Pi.single d 0 : Fin N → ℕ) = 0 := by simp
    simp [hq0, momentDerivMultiPolydisc_zero hm hρ]
  | succ k ih =>
    have hq_split : (Pi.single d (k + 1) : Fin N → ℕ) = Pi.single d 1 + Pi.single d k := by
      ext i
      rcases eq_or_ne i d with rfl | hid
      · simp [Nat.add_comm]
      · simp [hid]
    let αk : Fin N → ℝ := α + (k : ℝ) • Pi.single d 1
    have hαk : ∀ i, 1 ≤ αk i := fun i ↦ by
      dsimp only [αk]
      rcases eq_or_ne i d with rfl | hid
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        linarith [hα i, Nat.cast_nonneg (α := ℝ) k]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hid, mul_zero,
          add_zero]
        exact hα i
    have hα_succ : α + ((k + 1 : ℕ) : ℝ) • Pi.single d 1 = αk + Pi.single d 1 := by
      ext i
      dsimp only [αk]
      rcases eq_or_ne i d with rfl | hid
      · simp [add_assoc]
      · simp [hid]
    have hαk_d : αk d = α d + (k : ℝ) := by
      simp [αk]
    have hderiv_eq : momentDerivMultiPolydisc hm hρ (Pi.single d (k + 1)) f =
        momentDerivPolydisc hm hρ d (momentDerivMultiPolydisc hm hρ (Pi.single d k) f) := by
      rw [hq_split, momentDerivMultiPolydisc_add hm hρ, LinearMap.comp_apply,
        ← momentDerivPolydisc_eq_multi]
    have hstep := hC αk hαk (momentDerivMultiPolydisc hm hρ (Pi.single d k) f)
    rw [hαk_d] at hstep
    rw [hderiv_eq, hα_succ]
    have hαd_nn : 0 ≤ α d := by linarith [hα d]
    have hcoeff_fac : 0 ≤ C * (α d + (k : ℝ)) ^ (s d) :=
      mul_nonneg hC₀ (Real.rpow_nonneg (by positivity) _)
    have hrpow_id : (α d + (k : ℝ)) ^ (s d) *
        ((k.factorial : ℝ) ^ (s d) * (binomCoeff (α d) k) ^ (s d)) =
        ((k + 1).factorial : ℝ) ^ (s d) * (binomCoeff (α d) (k + 1)) ^ (s d) := by
      have hprod_eq : (α d + (k : ℝ)) * ((k.factorial : ℝ) * binomCoeff (α d) k) =
          ((k + 1).factorial : ℝ) * binomCoeff (α d) (k + 1) := by
        rw [factorial_mul_binomCoeff_eq_prod, factorial_mul_binomCoeff_eq_prod,
          Finset.prod_range_succ, mul_comm (α d + (k : ℝ))]
      rw [← Real.mul_rpow (by positivity) (binomCoeff_nonneg hαd_nn k),
        ← Real.mul_rpow (by positivity) (mul_nonneg (by positivity) (binomCoeff_nonneg hαd_nn k)),
        hprod_eq,
        Real.mul_rpow (by positivity) (binomCoeff_nonneg hαd_nn (k + 1))]
    calc modifiedNagumoNorm (αk + Pi.single d 1) r s
          (momentDerivPolydisc hm hρ d (momentDerivMultiPolydisc hm hρ (Pi.single d k) f))
        ≤ C * (α d + (k : ℝ)) ^ (s d) *
            modifiedNagumoNorm αk r s (momentDerivMultiPolydisc hm hρ (Pi.single d k) f) := hstep
      _ ≤ C * (α d + (k : ℝ)) ^ (s d) *
            (C ^ k * ((k.factorial : ℝ) ^ (s d) * (binomCoeff (α d) k) ^ (s d)) *
              modifiedNagumoNorm α r s f) := mul_le_mul_of_nonneg_left ih hcoeff_fac
      _ = (C * C ^ k) *
            ((α d + (k : ℝ)) ^ (s d) *
              ((k.factorial : ℝ) ^ (s d) * (binomCoeff (α d) k) ^ (s d))) *
            modifiedNagumoNorm α r s f := by ring
      _ = C ^ (k + 1) *
            (((k + 1).factorial : ℝ) ^ (s d) * (binomCoeff (α d) (k + 1)) ^ (s d)) *
            modifiedNagumoNorm α r s f := by rw [pow_succ', hrpow_id]

/-- Iterated multivariate regular moment derivative estimate on modified Nagumo norms: there
exists `C > 0` such that for all `α ∈ [1, ∞)^N`, `q : Fin N → ℕ`, and `f ∈ 𝒪(D_ρ)`,
`‖∂_{m; x}^q f‖_{α + q, r, s} ≤`
`C^{λ(q)} (∏_d q_d!^{s_d} binom(α_d + q_d - 1, q_d)^{s_d}) ‖f‖_{α, r, s}`. -/
theorem modifiedNagumoNorm_momentDerivMultiPolydisc_le {N : ℕ} [NeZero N] {ρ s : Fin N → ℝ}
    {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    (hρ : ∀ d, 0 < ρ d) (hs : ∀ d, 0 < s d) {r : ℝ} (hr₀ : 0 < r) (hrρ : r < minRadius ρ) :
    ∃ C > 0, ∀ (α : Fin N → ℝ), (∀ d, 1 ≤ α d) →
      ∀ (q : Fin N → ℕ) (f : HolomorphicPolydisc ρ),
      modifiedNagumoNorm (α + fun d ↦ (q d : ℝ)) r s
          (momentDerivMultiPolydisc hm hρ q f) ≤
        C ^ (∑ d, q d) *
          (∏ d, ((q d).factorial : ℝ) ^ (s d) * (binomCoeff (α d) (q d)) ^ (s d)) *
          modifiedNagumoNorm α r s f := by
  classical
  choose C_d hC_d_pos hC_d_le using fun d ↦
    modifiedNagumoNorm_momentDerivPolydisc_le hm hρ hs hr₀ hrρ d
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty C_d
  have hC_pos : 0 < C := (hC_d_pos 0).trans_le (Finset.le_sup' C_d (Finset.mem_univ 0))
  have hC_step : ∀ (d : Fin N) (α : Fin N → ℝ), (∀ i, 1 ≤ α i) → ∀ f : HolomorphicPolydisc ρ,
      modifiedNagumoNorm (α + Pi.single d 1) r s
          (momentDerivPolydisc hm hρ d f) ≤
        C * (α d) ^ (s d) * modifiedNagumoNorm α r s f := fun d α hα f ↦ by
    have hd_le : C_d d ≤ C := Finset.le_sup' C_d (Finset.mem_univ d)
    have hαd_nn : 0 ≤ (α d) ^ (s d) := Real.rpow_nonneg (by linarith [hα d]) _
    have hf_nn : 0 ≤ modifiedNagumoNorm α r s f :=
      modifiedNagumoNorm_nonneg (isNagumoAlpha_of_one_le hα) hr₀ hrρ hs f
    exact (hC_d_le d α hα f).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_le hαd_nn) hf_nn)
  refine ⟨C, hC_pos, fun α hα q f ↦ ?_⟩
  have hsub : ∀ t : Finset (Fin N),
      modifiedNagumoNorm (α + fun d ↦ if d ∈ t then (q d : ℝ) else 0) r s
          (momentDerivMultiPolydisc hm hρ
            (fun d ↦ if d ∈ t then q d else 0) f) ≤
        C ^ (∑ d ∈ t, q d) *
          (∏ d ∈ t, ((q d).factorial : ℝ) ^ (s d) * (binomCoeff (α d) (q d)) ^ (s d)) *
          modifiedNagumoNorm α r s f := fun t ↦ by
    induction t using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty, pow_zero,
        Finset.prod_empty, one_mul]
      rw [show (fun _ : Fin N ↦ (0 : ℝ)) = 0 from rfl,
        show (fun _ : Fin N ↦ (0 : ℕ)) = 0 from rfl, add_zero,
        momentDerivMultiPolydisc_zero hm hρ, LinearMap.id_apply]
    | @insert d t hdt ih =>
      let qt : Fin N → ℕ := fun i ↦ if i ∈ t then q i else 0
      let αt : Fin N → ℝ := fun i ↦ if i ∈ t then (q i : ℝ) else 0
      have hqt_eq : (fun i ↦ if i ∈ insert d t then q i else 0) = Pi.single d (q d) + qt := by
        ext i
        rcases eq_or_ne i d with rfl | hid
        · simp [qt, hdt]
        · simp [qt, hid]
      have hαt_eq : α + (fun i ↦ if i ∈ insert d t then (q i : ℝ) else 0) =
          (α + αt) + (q d : ℝ) • Pi.single d 1 := by
        ext i
        rcases eq_or_ne i d with rfl | hid
        · simp [αt, hdt]
        · simp [αt, hid]
      have hα_plus : ∀ i, 1 ≤ (α + αt) i := fun i ↦ by
        simp only [Pi.add_apply, αt]
        split_ifs <;> linarith [hα i, Nat.cast_nonneg (α := ℝ) (q i)]
      have hα_d : (α + αt) d = α d := by
        simp [αt, hdt]
      have hderiv : momentDerivMultiPolydisc hm hρ
          (fun i ↦ if i ∈ insert d t then q i else 0) f =
          momentDerivMultiPolydisc hm hρ (Pi.single d (q d))
            (momentDerivMultiPolydisc hm hρ qt f) := by
        rw [hqt_eq, momentDerivMultiPolydisc_add hm hρ, LinearMap.comp_apply]
      have hsingle := modifiedNagumoNorm_momentDerivMultiPolydisc_single_le hm hρ hC_pos.le d
        (hC_step d) hα_plus (q d) (momentDerivMultiPolydisc hm hρ qt f)
      rw [hα_d] at hsingle
      have hfac_nn : 0 ≤ C ^ (q d) *
          (((q d).factorial : ℝ) ^ (s d) * (binomCoeff (α d) (q d)) ^ (s d)) :=
        mul_nonneg (pow_nonneg hC_pos.le _) (mul_nonneg (by positivity)
          (Real.rpow_nonneg (binomCoeff_nonneg (by linarith [hα d]) _) _))
      rw [hαt_eq, hderiv, Finset.sum_insert hdt, Finset.prod_insert hdt]
      calc modifiedNagumoNorm ((α + αt) + (q d : ℝ) • Pi.single d 1) r s
            (momentDerivMultiPolydisc hm hρ (Pi.single d (q d))
              (momentDerivMultiPolydisc hm hρ qt f))
          ≤ C ^ (q d) * (((q d).factorial : ℝ) ^ (s d) * (binomCoeff (α d) (q d)) ^ (s d)) *
              modifiedNagumoNorm (α + αt) r s (momentDerivMultiPolydisc hm hρ qt f) := hsingle
        _ ≤ C ^ (q d) * (((q d).factorial : ℝ) ^ (s d) * (binomCoeff (α d) (q d)) ^ (s d)) *
              (C ^ (∑ i ∈ t, q i) *
                (∏ i ∈ t,
                  ((q i).factorial : ℝ) ^ (s i) * (binomCoeff (α i) (q i)) ^ (s i)) *
                modifiedNagumoNorm α r s f) :=
            mul_le_mul_of_nonneg_left ih hfac_nn
        _ = C ^ (q d + ∑ i ∈ t, q i) *
              ((((q d).factorial : ℝ) ^ (s d) * (binomCoeff (α d) (q d)) ^ (s d)) *
                ∏ i ∈ t,
                  ((q i).factorial : ℝ) ^ (s i) * (binomCoeff (α i) (q i)) ^ (s i)) *
              modifiedNagumoNorm α r s f := by
            rw [pow_add]; ring
  simpa using hsub Finset.univ

private lemma norm_taylorCoeff_mul_pow_le_of_uniformPolydisc {N : ℕ} [NeZero N]
    {ρ : Fin N → ℝ} {r M : ℝ} (hr₀ : 0 < r) (hrρ : r < minRadius ρ)
    (f : HolomorphicPolydisc ρ)
    (hf : ∀ x ∈ uniformPolydisc N r, ‖HolomorphicOn.extend f x‖ ≤ M) (β : Fin N → ℕ) :
    ‖taylorCoeff f β‖ * r ^ (∑ d, β d) ≤ M := by
  have hbound : ∀ R ∈ Set.Ioo (0 : ℝ) r, ‖taylorCoeff f β‖ * R ^ (∑ d, β d) ≤ M := by
    intro R ⟨hR₀, hRr⟩
    have hRρ : ∀ d, R < ρ d := fun d ↦ hRr.trans (lt_minRadius_iff.mp hrρ d)
    have h_sphere : ∀ ζ ∈ Set.univ.pi (fun _ : Fin N ↦ sphere (0 : ℂ) R),
        ‖HolomorphicOn.extend f ζ‖ ≤ M := fun ζ hζ ↦ by
      refine hf ζ (mem_uniformPolydisc_iff.mpr fun d ↦ ?_)
      rw [mem_sphere_zero_iff_norm.mp (hζ d trivial)]
      exact hRr
    have htc := norm_taylorCoeff_le (fun _ ↦ hR₀) hRρ f h_sphere β
    have hmul := mul_le_mul_of_nonneg_right htc (pow_nonneg hR₀.le (∑ d, β d))
    have hcancel : (∏ _d : Fin N, R⁻¹ ^ β _d) * R ^ (∑ d, β d) = 1 := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun d _ ↦ ?_
      rw [← mul_pow, inv_mul_cancel₀ hR₀.ne', one_pow]
    rwa [mul_assoc, hcancel, mul_one] at hmul
  have htend : Tendsto (fun R : ℝ ↦ ‖taylorCoeff f β‖ * R ^ (∑ d, β d)) (𝓝[<] r)
      (𝓝 (‖taylorCoeff f β‖ * r ^ (∑ d, β d))) :=
    ((continuous_const.mul (continuous_id.pow (∑ d, β d))).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  exact le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsLT hr₀) hbound)

/-- Same-radius modified Nagumo norm estimate for a sequence `(u j)` satisfying uniform
`σ`-Gevrey bounds on `uniformPolydisc N r`, for every `α ∈ [1, ∞)^N` and `s ∈ (ℝ^*_+)^N`:
there exist `A, B > 0` such that `‖u j‖_{j α, r, s} ≤ A * B^j * Γ(1 + σ j)` for all `j : ℕ`. -/
theorem exists_modifiedNagumoNorm_natCast_smul_le {N : ℕ} [NeZero N] {ρ s : Fin N → ℝ}
    (hs : ∀ d, 0 < s d) {r σ C K : ℝ} (hr₀ : 0 < r) (hrρ : r < minRadius ρ)
    (hσ : 0 ≤ σ) (hC : 0 < C) (hK : 0 < K) (u : ℕ → HolomorphicPolydisc ρ)
    (hu : ∀ j : ℕ, ∀ x ∈ uniformPolydisc N r,
      ‖HolomorphicOn.extend (u j) x‖ ≤ C * K ^ j * Real.Gamma (1 + σ * (j : ℝ)))
    {α : Fin N → ℝ} (hα : ∀ d, 1 ≤ α d) :
    ∃ A > 0, ∃ B > 0, ∀ j : ℕ,
      modifiedNagumoNorm ((j : ℝ) • α) r s (u j) ≤ A * B ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by
  let A : ℝ := max C (modifiedNagumoNorm 0 r s (u 0))
  let B : ℝ := K * r ^ coordSum α
  have hA_pos : 0 < A := hC.trans_le (le_max_left _ _)
  have hB_pos : 0 < B := mul_pos hK (Real.rpow_pos_of_pos hr₀ _)
  refine ⟨A, hA_pos, B, hB_pos, fun j ↦ ?_⟩
  cases j with
  | zero =>
    simp only [Nat.cast_zero, zero_smul, pow_zero, mul_one, mul_zero, add_zero, Real.Gamma_one]
    exact le_max_right _ _
  | succ j =>
    let n : ℕ := j + 1
    let αn : Fin N → ℝ := (n : ℝ) • α
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hαn : ∀ d, 1 ≤ αn d := fun d ↦ by
      simpa only [αn, Pi.smul_apply, smul_eq_mul] using one_le_mul_of_one_le_of_one_le hn1 (hα d)
    have hG_pos : 0 < Real.Gamma (1 + σ * (n : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    have hbound : modifiedNagumoNorm αn r s (u n) ≤
        C * B ^ n * Real.Gamma (1 + σ * (n : ℝ)) := by
      refine modifiedNagumoNorm_le_of_bound hαn
        (mul_nonneg (mul_nonneg hC.le (pow_nonneg hB_pos.le n)) hG_pos.le) fun β ↦ ?_
      have htc := norm_taylorCoeff_mul_pow_le_of_uniformPolydisc hr₀ hrρ (u n) (hu n) β
      have h1_prod : (1 : ℝ) ≤ ∏ d, (binomCoeff (αn d) (β d)) ^ (s d) :=
        Finset.prod_const_one.symm.trans_le
          (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun d _ ↦
            one_le_binomCoeff_rpow (hαn d) (hs d).le (β d))
      have hpow_inv : r ^ (∑ d, β d) * (∏ d, r ^ (-(β d : ℝ))) = 1 := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun d _ ↦ ?_
        rw [← Real.rpow_natCast r (β d), ← Real.rpow_add hr₀, add_neg_cancel, Real.rpow_zero]
      have hinv_nn : 0 ≤ ∏ d, r ^ (-(β d : ℝ)) :=
        Finset.prod_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos hr₀ _).le
      have hr_cancel : (r ^ coordSum α) ^ n * (∏ d, r ^ (-αn d)) = 1 := by
        have hprod_r : (∏ d : Fin N, r ^ (-αn d)) = r ^ (-(n : ℝ) * coordSum α) := by
          clear htc
          have hsum_neg : (∑ d : Fin N, -αn d) = -(n : ℝ) * coordSum α := by
            rw [Finset.sum_neg_distrib, ← coordSum_def, coordSum_smul]
            ring
          rw [← hsum_neg]
          induction (Finset.univ : Finset (Fin N)) using Finset.induction with
          | empty => simp
          | @insert d t hdt ih =>
            rw [Finset.prod_insert hdt, Finset.sum_insert hdt, ih, Real.rpow_add hr₀]
        rw [hprod_r, ← Real.rpow_natCast (r ^ coordSum α) n, ← Real.rpow_mul hr₀.le,
          ← Real.rpow_add hr₀, show coordSum α * (n : ℝ) + -(n : ℝ) * coordSum α = 0 by ring,
          Real.rpow_zero]
      have hweight_eq :
          (∏ d, (r ^ (-αn d) * (binomCoeff (αn d) (β d)) ^ (s d) * r ^ (-(β d : ℝ)))) =
            (∏ d, r ^ (-αn d)) * (∏ d, (binomCoeff (αn d) (β d)) ^ (s d)) *
              (∏ d, r ^ (-(β d : ℝ))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hM_nn : 0 ≤ C * K ^ n * Real.Gamma (1 + σ * (n : ℝ)) := by positivity
      rw [hweight_eq]
      calc ‖taylorCoeff (u n) β‖
          = (‖taylorCoeff (u n) β‖ * r ^ (∑ d, β d)) * ∏ d, r ^ (-(β d : ℝ)) := by
            rw [mul_assoc, hpow_inv, mul_one]
        _ ≤ (C * K ^ n * Real.Gamma (1 + σ * (n : ℝ))) * 1 * ∏ d, r ^ (-(β d : ℝ)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right htc hinv_nn
        _ ≤ (C * K ^ n * Real.Gamma (1 + σ * (n : ℝ))) *
              (∏ d, (binomCoeff (αn d) (β d)) ^ (s d)) * ∏ d, r ^ (-(β d : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_prod hM_nn) hinv_nn
        _ = (C * B ^ n * Real.Gamma (1 + σ * (n : ℝ))) *
              ((∏ d, r ^ (-αn d)) * (∏ d, (binomCoeff (αn d) (β d)) ^ (s d)) *
                ∏ d, r ^ (-(β d : ℝ))) := by
            dsimp only [B]
            rw [mul_pow]
            calc (C * K ^ n * Real.Gamma (1 + σ * (n : ℝ))) *
                  (∏ d, (binomCoeff (αn d) (β d)) ^ (s d)) * ∏ d, r ^ (-(β d : ℝ))
                = (C * K ^ n * Real.Gamma (1 + σ * (n : ℝ))) * 1 *
                    (∏ d, (binomCoeff (αn d) (β d)) ^ (s d)) *
                    ∏ d, r ^ (-(β d : ℝ)) := by ring
              _ = (C * K ^ n * Real.Gamma (1 + σ * (n : ℝ))) *
                    ((r ^ coordSum α) ^ n * (∏ d, r ^ (-αn d))) *
                    (∏ d, (binomCoeff (αn d) (β d)) ^ (s d)) *
                    ∏ d, r ^ (-(β d : ℝ)) := by
                  rw [hr_cancel]
              _ = (C * (K ^ n * (r ^ coordSum α) ^ n) * Real.Gamma (1 + σ * (n : ℝ))) *
                    ((∏ d, r ^ (-αn d)) * (∏ d, (binomCoeff (αn d) (β d)) ^ (s d)) *
                      ∏ d, r ^ (-(β d : ℝ))) := by ring
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hB_pos.le n)) hG_pos.le)

/-- Shrunk-radius modified Nagumo norm estimate for a sequence `(u j)` satisfying uniform
`σ`-Gevrey bounds on `uniformPolydisc N r`, for every `α` satisfying `IsNagumoAlpha α`, every
`0 < r' < r`, and `s ∈ (ℝ^*_+)^N`: there exist `A, B > 0` such that
`‖u j‖_{j α, r', s} ≤ A * B^j * Γ(1 + σ j)` for all `j : ℕ`. -/
theorem exists_modifiedNagumoNorm_natCast_smul_le_of_lt {N : ℕ} [NeZero N] {ρ s : Fin N → ℝ}
    (hs : ∀ d, 0 < s d) {r' r σ C K : ℝ} (hr'₀ : 0 < r') (hr'r : r' < r)
    (hrρ : r < minRadius ρ) (hσ : 0 ≤ σ) (hC : 0 < C) (hK : 0 < K)
    (u : ℕ → HolomorphicPolydisc ρ)
    (hu : ∀ j : ℕ, ∀ x ∈ uniformPolydisc N r,
      ‖HolomorphicOn.extend (u j) x‖ ≤ C * K ^ j * Real.Gamma (1 + σ * (j : ℝ)))
    {α : Fin N → ℝ} (hα : IsNagumoAlpha α) :
    ∃ A > 0, ∃ B > 0, ∀ j : ℕ,
      modifiedNagumoNorm ((j : ℝ) • α) r' s (u j) ≤ A * B ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by
  have hr₀ : 0 < r := hr'₀.trans hr'r
  rw [isNagumoAlpha_def] at hα
  rcases hα with rfl | hα1
  · let q : ℝ := r' / r
    have hq₀ : 0 < q := div_pos hr'₀ hr₀
    have hq₁ : q < 1 := (div_lt_one hr₀).mpr hr'r
    have hgeom : HasSum (fun β : Fin N → ℕ ↦ ∏ _d : Fin N, q ^ β _d)
        (∏ _d : Fin N, (1 - q)⁻¹) :=
      TauCeti.hasSum_prod_geometric_of_norm_lt_one fun _ ↦ by
        rw [Real.norm_of_nonneg hq₀.le]; exact hq₁
    have h1q_pos : 0 < ∏ _d : Fin N, (1 - q)⁻¹ :=
      Finset.prod_pos fun _ _ ↦ inv_pos.mpr (sub_pos.mpr hq₁)
    refine ⟨C * (∏ _d : Fin N, (1 - q)⁻¹), mul_pos hC h1q_pos, K, hK, fun j ↦ ?_⟩
    rw [smul_zero, modifiedNagumoNorm_zero_alpha]
    have hG_pos : 0 < Real.Gamma (1 + σ * (j : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    let M : ℝ := C * K ^ j * Real.Gamma (1 + σ * (j : ℝ))
    have hM_nn : 0 ≤ M := by positivity
    have hterm_le : ∀ β : Fin N → ℕ,
        ‖taylorCoeff (u j) β‖ * r' ^ (∑ d, β d) ≤ M * ∏ _d : Fin N, q ^ β _d := fun β ↦ by
      have htc := norm_taylorCoeff_mul_pow_le_of_uniformPolydisc hr₀ hrρ (u j) (hu j) β
      have hpow_eq : r' ^ (∑ d, β d) = r ^ (∑ d, β d) * ∏ _d : Fin N, q ^ β _d := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun d _ ↦ ?_
        rw [← mul_pow, show r * q = r' by dsimp only [q]; exact mul_div_cancel₀ r' hr₀.ne']
      rw [hpow_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right htc (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq₀.le _)
    have hsum_lhs : Summable
        (fun β : Fin N → ℕ ↦ ‖taylorCoeff (u j) β‖ * r' ^ (∑ d, β d)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le (hgeom.summable.mul_left M)
    calc ∑' β : Fin N → ℕ, ‖taylorCoeff (u j) β‖ * r' ^ (∑ d, β d)
        ≤ ∑' β : Fin N → ℕ, M * ∏ _d : Fin N, q ^ β _d :=
          hsum_lhs.tsum_le_tsum hterm_le (hgeom.summable.mul_left M)
      _ = M * ∏ _d : Fin N, (1 - q)⁻¹ := by rw [tsum_mul_left, hgeom.tsum_eq]
      _ = (C * (∏ _d : Fin N, (1 - q)⁻¹)) * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by
          dsimp only [M]; ring
  · have hu' : ∀ j : ℕ, ∀ x ∈ uniformPolydisc N r',
        ‖HolomorphicOn.extend (u j) x‖ ≤ C * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) :=
      fun j x hx ↦ hu j x (uniformPolydisc_mono hr'r.le hx)
    exact exists_modifiedNagumoNorm_natCast_smul_le hs hr'₀ (hr'r.trans hrρ) hσ hC hK u hu' hα1

end Papers.arxiv_2309_01702
