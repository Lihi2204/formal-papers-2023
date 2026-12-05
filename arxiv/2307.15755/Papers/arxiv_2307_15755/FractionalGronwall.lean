module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hector Carmenate, Paul Bosch, Juan E.
   Nápoles, José M. Sigarreta, "Generalized Bernoulli Differential Equation", arXiv:2307.15755
   (v1), https://arxiv.org/abs/2307.15755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15755.GenLocalIntegral

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generalized Fractional Gronwall Inequalities

Formalizes the generalized fractional Gronwall inequality, its converse inequality, and the
simplified inequality for nonnegative inhomogeneous terms from Section 2.1 of Carmenate, Bosch,
Nápoles, and Sigarreta, *Generalized Bernoulli Differential Equation* (`arXiv:2307.15755v1`).

## Main declarations

* `genLocalGronwall_le`, `genLocalGronwall_le_Icc`:
  generalized fractional Gronwall inequality on an interval `I` and on `[a, b]`.
* `genLocalGronwall_ge`, `genLocalGronwall_ge_Icc`:
  converse generalized fractional Gronwall inequality on an interval `I` and on `[a, b]`.
* `genLocalGronwall_le_of_nonneg`, `genLocalGronwall_le_of_nonneg_Icc`:
  simplified fractional Gronwall inequality when `c ≥ 0`.

## Source correspondence

* `main.tex` (`arXiv:2307.15755v1`, Section 2.1, lines 390–524):
  * `Theorem 5` (`\label{t:gronwall}`, lines 392–466): `genLocalGronwall_le`,
    `genLocalGronwall_le_Icc`.
  * `Theorem 6` (`\label{t:gronwallconverse}`, lines 474–486): `genLocalGronwall_ge`,
    `genLocalGronwall_ge_Icc`.
  * `Theorem 7` (unlabelled, lines 493–523): `genLocalGronwall_le_of_nonneg`,
    `genLocalGronwall_le_of_nonneg_Icc`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15755

open Filter MeasureTheory Set
open scoped Topology

section Gronwall

/-- **Generalized fractional Gronwall inequality** (`Theorem 5`, `\label{t:gronwall}`): if
`r(s) ≤ c(s) + d(s) J_{T,a}^α(k r)(s)` for all `s ∈ [a, t] ⊆ I` with `0 < α ≤ 1`, positive
continuous kernel `T(·, α)`, continuous `r, c, d, k`, and `d, k ≥ 0`, then
`r(t) ≤ c(t) + d(t) J_{T,a}^α(c k exp(-J_{T,a}^α(d k)))(t) exp(J_{T,a}^α(d k)(t))`. -/
theorem genLocalGronwall_le {T : ℝ → ℝ → ℝ} {α a t : ℝ} {r c d k : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I) (hat : a ≤ t)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hr : ContinuousOn r I) (hc : ContinuousOn c I)
    (hd : ContinuousOn d I) (hk : ContinuousOn k I)
    (hd0 : ∀ ω ∈ I, 0 ≤ d ω) (hk0 : ∀ ω ∈ I, 0 ≤ k ω)
    (hineq : ∀ s ∈ I, a ≤ s → s ≤ t →
      r s ≤ c s + d s * genLocalIntegral T α a (fun ω ↦ k ω * r ω) s) :
    r t ≤ c t + d t *
      genLocalIntegral T α a
        (fun ω ↦ c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) t *
      Real.exp (genLocalIntegral T α a (fun u ↦ d u * k u) t) := by
  let J : Set ℝ := Set.Icc a t
  have hJ : J.OrdConnected := ordConnected_Icc
  have hJI : J ⊆ I := by
    simpa only [J, Set.uIcc_of_le hat] using hI.uIcc_subset ha ht
  have haJ : a ∈ J := Set.left_mem_Icc.mpr hat
  have htJ : t ∈ J := Set.right_mem_Icc.mpr hat
  have hTJ_cont : ContinuousOn (fun ω ↦ T ω α) J := hTcont.mono hJI
  have hTJ_pos : ∀ ω ∈ J, 0 < T ω α := fun ω hω ↦ hTpos ω (hJI hω)
  have hTJ_ne : ∀ ω ∈ J, T ω α ≠ 0 := fun ω hω ↦ (hTJ_pos ω hω).ne'
  let R : ℝ → ℝ := genLocalIntegral T α a (fun ω ↦ k ω * r ω)
  have hR_cont : ContinuousOn R J :=
    continuousOn_genLocalIntegral hJ haJ
      ((hk.mul hr).mono hJI |>.locallyIntegrableOn measurableSet_Icc) hTJ_cont hTJ_ne
  have hR_deriv : ∀ s ∈ J, HasGenLocalDerivWithinAt T α R J (k s * r s) s := fun s hs ↦
    hasGenLocalDerivWithinAt_genLocalIntegral hJ haJ hs hα0 hα1 hTJ_cont hTJ_pos
      ((hk.mul hr).mono hJI)
  let D : ℝ → ℝ := genLocalIntegral T α a (fun u ↦ d u * k u)
  have hD_cont : ContinuousOn D J :=
    continuousOn_genLocalIntegral hJ haJ
      ((hd.mul hk).mono hJI |>.locallyIntegrableOn measurableSet_Icc) hTJ_cont hTJ_ne
  let E : ℝ → ℝ := fun s ↦ Real.exp (-D s)
  have hE_cont : ContinuousOn E J :=
    Real.continuous_exp.comp_continuousOn hD_cont.neg
  have hE_deriv : ∀ s ∈ J, HasGenLocalDerivWithinAt T α E J (-E s * (d s * k s)) s :=
    fun s hs ↦ by
      have hD_d := hasGenLocalDerivWithinAt_genLocalIntegral hJ haJ hs hα0 hα1 hTJ_cont hTJ_pos
        ((hd.mul hk).mono hJI)
      have hcomp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-D s) * -1) (D s) :=
        HasDerivAt.comp (D s) (Real.hasDerivAt_exp (-D s)) (hasDerivAt_neg (D s))
      have hres := HasDerivAt.comp_hasGenLocalDerivWithinAt_real hα0 hα1 hs (hTJ_pos s hs)
        hD_d hcomp
      rw [show Real.exp (-D s) * -1 * ((d * k) s) = -E s * (d s * k s) by
        simp only [E, Pi.mul_apply]; ring] at hres
      exact hres
  let g : ℝ → ℝ := fun s ↦ E s * (k s * r s) + R s * (-E s * (d s * k s))
  have hg_cont : ContinuousOn g J :=
    (hE_cont.mul ((hk.mul hr).mono hJI)).add
      (hR_cont.mul (hE_cont.neg.mul ((hd.mul hk).mono hJI)))
  have hER_deriv : ∀ s ∈ J, HasGenLocalDerivWithinAt T α (fun u ↦ E u * R u) J (g s) s :=
    fun s hs ↦ (hE_deriv s hs).mul hs hα0 hα1 (hTJ_pos s hs) (hR_deriv s hs)
  have hFTC : genLocalIntegral T α a g t = E t * R t := by
    have h1 := genLocalIntegral_of_hasGenLocalDerivWithinAt hJ haJ htJ hα0 hα1 hTJ_cont hTJ_pos
      hER_deriv (hg_cont.locallyIntegrableOn measurableSet_Icc)
    have hRa : R a = 0 := genLocalIntegral_self T α a (fun ω ↦ k ω * r ω)
    rw [hRa, mul_zero, sub_zero] at h1
    exact h1
  let rhs : ℝ → ℝ := fun s ↦ c s * k s * E s
  have hrhs_cont : ContinuousOn rhs J :=
    ((hc.mul hk).mono hJI).mul hE_cont
  have hg_le : ∀ s ∈ J, g s ≤ rhs s := by
    intro s hs
    have hsI : s ∈ I := hJI hs
    have hrs : r s ≤ c s + d s * R s := hineq s hsI hs.1 hs.2
    have hks : 0 ≤ k s := hk0 s hsI
    have hEs : 0 ≤ E s := (Real.exp_pos (-D s)).le
    have h1 : k s * r s ≤ k s * (c s + d s * R s) := mul_le_mul_of_nonneg_left hrs hks
    have h2 : E s * (k s * r s) ≤ E s * (k s * (c s + d s * R s)) :=
      mul_le_mul_of_nonneg_left h1 hEs
    dsimp only [g, rhs]
    linarith
  have hmono : E t * R t ≤ genLocalIntegral T α a rhs t := by
    rw [← hFTC]
    exact genLocalIntegral_mono hJ haJ htJ hat (hrhs_cont.locallyIntegrableOn measurableSet_Icc)
      (hg_cont.locallyIntegrableOn measurableSet_Icc) hTJ_cont hTJ_pos hg_le
  have hexp_mul : E t * Real.exp (D t) = 1 := by
    simp only [E, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hRt_le : R t ≤ genLocalIntegral T α a rhs t * Real.exp (D t) := by
    calc
      R t = (E t * Real.exp (D t)) * R t := by rw [hexp_mul, one_mul]
      _ = (E t * R t) * Real.exp (D t) := by ring
      _ ≤ genLocalIntegral T α a rhs t * Real.exp (D t) :=
          mul_le_mul_of_nonneg_right hmono (Real.exp_pos (D t)).le
  have hdt : 0 ≤ d t := hd0 t ht
  have hrt : r t ≤ c t + d t * R t := hineq t ht hat le_rfl
  calc
    r t ≤ c t + d t * R t := hrt
    _ ≤ c t + d t * (genLocalIntegral T α a rhs t * Real.exp (D t)) := by gcongr
    _ = c t + d t *
        genLocalIntegral T α a
          (fun ω ↦ c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) t *
        Real.exp (genLocalIntegral T α a (fun u ↦ d u * k u) t) := by
        dsimp only [rhs, E, D]
        ring

/-- Specialization of `genLocalGronwall_le` (`Theorem 5`, `\label{t:gronwall}`) to a compact
interval `[a, b]`. -/
theorem genLocalGronwall_le_Icc {T : ℝ → ℝ → ℝ} {α a b t : ℝ} {r c d k : ℝ → ℝ}
    (ht : t ∈ Set.Icc a b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α)
    (hr : ContinuousOn r (Set.Icc a b)) (hc : ContinuousOn c (Set.Icc a b))
    (hd : ContinuousOn d (Set.Icc a b)) (hk : ContinuousOn k (Set.Icc a b))
    (hd0 : ∀ ω ∈ Set.Icc a b, 0 ≤ d ω) (hk0 : ∀ ω ∈ Set.Icc a b, 0 ≤ k ω)
    (hineq : ∀ s ∈ Set.Icc a b,
      r s ≤ c s + d s * genLocalIntegral T α a (fun ω ↦ k ω * r ω) s) :
    r t ≤ c t + d t *
      genLocalIntegral T α a
        (fun ω ↦ c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) t *
      Real.exp (genLocalIntegral T α a (fun u ↦ d u * k u) t) :=
  genLocalGronwall_le ordConnected_Icc (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
    hα0 hα1 hTcont hTpos hr hc hd hk hd0 hk0 fun s hs _ _ ↦ hineq s hs

/-- **Converse generalized fractional Gronwall inequality** (`Theorem 6`,
`\label{t:gronwallconverse}`): reversing the integral inequality reverses the upper bound. -/
theorem genLocalGronwall_ge {T : ℝ → ℝ → ℝ} {α a t : ℝ} {r c d k : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I) (hat : a ≤ t)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hr : ContinuousOn r I) (hc : ContinuousOn c I)
    (hd : ContinuousOn d I) (hk : ContinuousOn k I)
    (hd0 : ∀ ω ∈ I, 0 ≤ d ω) (hk0 : ∀ ω ∈ I, 0 ≤ k ω)
    (hineq : ∀ s ∈ I, a ≤ s → s ≤ t →
      c s + d s * genLocalIntegral T α a (fun ω ↦ k ω * r ω) s ≤ r s) :
    c t + d t *
      genLocalIntegral T α a
        (fun ω ↦ c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) t *
      Real.exp (genLocalIntegral T α a (fun u ↦ d u * k u) t) ≤ r t := by
  have hTne : ∀ ω ∈ I, T ω α ≠ 0 := fun ω hω ↦ (hTpos ω hω).ne'
  have hneg_ineq : ∀ s ∈ I, a ≤ s → s ≤ t →
      (-r) s ≤ (-c) s + d s * genLocalIntegral T α a (fun ω ↦ k ω * (-r) ω) s := by
    intro s hs has hst
    have hkr_loc : LocallyIntegrableOn (fun ω ↦ k ω * r ω) I volume :=
      (hk.mul hr).locallyIntegrableOn hI.measurableSet
    have hlin : genLocalIntegral T α a (fun ω ↦ k ω * -r ω) s =
        (-1 : ℝ) * genLocalIntegral T α a (fun ω ↦ k ω * r ω) s +
          0 * genLocalIntegral T α a (fun ω ↦ k ω * r ω) s := by
      rw [← genLocalIntegral_linear_comb hI ha hs hkr_loc hkr_loc hTcont hTne (-1) 0]
      simp only [genLocalIntegral_apply]
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      ring
    simp only [Pi.neg_apply]
    rw [hlin]
    linarith [hineq s hs has hst]
  have hgron := genLocalGronwall_le hI ha ht hat hα0 hα1 hTcont hTpos hr.neg hc.neg hd hk
    hd0 hk0 hneg_ineq
  have hE_cont : ContinuousOn
      (fun ω ↦ Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) I :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_genLocalIntegral hI ha ((hd.mul hk).locallyIntegrableOn hI.measurableSet)
        hTcont hTne).neg
  have hprod_loc : LocallyIntegrableOn
      (fun ω ↦ c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) I
      volume :=
    ((hc.mul hk).mul hE_cont).locallyIntegrableOn hI.measurableSet
  have hlin_c : genLocalIntegral T α a
      (fun ω ↦ -c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) t =
      (-1 : ℝ) * genLocalIntegral T α a
        (fun ω ↦ c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) t +
      0 * genLocalIntegral T α a
        (fun ω ↦ c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) t := by
    rw [← genLocalIntegral_linear_comb hI ha ht hprod_loc hprod_loc hTcont hTne (-1) 0]
    simp only [genLocalIntegral_apply]
    refine intervalIntegral.integral_congr fun ω _ ↦ ?_
    ring
  simp only [Pi.neg_apply] at hgron
  rw [hlin_c] at hgron
  linarith

/-- Specialization of `genLocalGronwall_ge` (`Theorem 6`, `\label{t:gronwallconverse}`) to a
compact interval `[a, b]`. -/
theorem genLocalGronwall_ge_Icc {T : ℝ → ℝ → ℝ} {α a b t : ℝ} {r c d k : ℝ → ℝ}
    (ht : t ∈ Set.Icc a b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α)
    (hr : ContinuousOn r (Set.Icc a b)) (hc : ContinuousOn c (Set.Icc a b))
    (hd : ContinuousOn d (Set.Icc a b)) (hk : ContinuousOn k (Set.Icc a b))
    (hd0 : ∀ ω ∈ Set.Icc a b, 0 ≤ d ω) (hk0 : ∀ ω ∈ Set.Icc a b, 0 ≤ k ω)
    (hineq : ∀ s ∈ Set.Icc a b,
      c s + d s * genLocalIntegral T α a (fun ω ↦ k ω * r ω) s ≤ r s) :
    c t + d t *
      genLocalIntegral T α a
        (fun ω ↦ c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) t *
      Real.exp (genLocalIntegral T α a (fun u ↦ d u * k u) t) ≤ r t :=
  genLocalGronwall_ge ordConnected_Icc (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
    hα0 hα1 hTcont hTpos hr hc hd hk hd0 hk0 fun s hs _ _ ↦ hineq s hs

/-- **Simplified generalized fractional Gronwall inequality** (`Theorem 7`): when `c ≥ 0` on
`I`, `exp(-J_{T,a}^α(d k)) ≤ 1` simplifies `genLocalGronwall_le` to
`r(t) ≤ c(t) + d(t) J_{T,a}^α(c k)(t) exp(J_{T,a}^α(d k)(t))`. -/
theorem genLocalGronwall_le_of_nonneg {T : ℝ → ℝ → ℝ} {α a t : ℝ} {r c d k : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I) (hat : a ≤ t)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hr : ContinuousOn r I) (hc : ContinuousOn c I)
    (hd : ContinuousOn d I) (hk : ContinuousOn k I)
    (hc0 : ∀ ω ∈ I, 0 ≤ c ω) (hd0 : ∀ ω ∈ I, 0 ≤ d ω) (hk0 : ∀ ω ∈ I, 0 ≤ k ω)
    (hineq : ∀ s ∈ I, a ≤ s → s ≤ t →
      r s ≤ c s + d s * genLocalIntegral T α a (fun ω ↦ k ω * r ω) s) :
    r t ≤ c t + d t *
      genLocalIntegral T α a (fun ω ↦ c ω * k ω) t *
      Real.exp (genLocalIntegral T α a (fun u ↦ d u * k u) t) := by
  have hTne : ∀ ω ∈ I, T ω α ≠ 0 := fun ω hω ↦ (hTpos ω hω).ne'
  have hgron := genLocalGronwall_le hI ha ht hat hα0 hα1 hTcont hTpos hr hc hd hk hd0 hk0 hineq
  have hD_cont : ContinuousOn (genLocalIntegral T α a (fun u ↦ d u * k u)) I :=
    continuousOn_genLocalIntegral hI ha ((hd.mul hk).locallyIntegrableOn hI.measurableSet)
      hTcont hTne
  have hE_cont : ContinuousOn
      (fun ω ↦ Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) I :=
    Real.continuous_exp.comp_continuousOn hD_cont.neg
  let J : Set ℝ := Set.Icc a t
  have hJ : J.OrdConnected := ordConnected_Icc
  have hJI : J ⊆ I := by
    simpa only [J, Set.uIcc_of_le hat] using hI.uIcc_subset ha ht
  have haJ : a ∈ J := Set.left_mem_Icc.mpr hat
  have htJ : t ∈ J := Set.right_mem_Icc.mpr hat
  have hTJ_cont : ContinuousOn (fun ω ↦ T ω α) J := hTcont.mono hJI
  have hTJ_pos : ∀ ω ∈ J, 0 < T ω α := fun ω hω ↦ hTpos ω (hJI hω)
  have hJ_le :
      genLocalIntegral T α a
        (fun ω ↦ c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) t ≤
      genLocalIntegral T α a (fun ω ↦ c ω * k ω) t := by
    refine genLocalIntegral_mono hJ haJ htJ hat
      ((hc.mul hk).mono hJI |>.locallyIntegrableOn measurableSet_Icc)
      (((hc.mul hk).mul hE_cont).mono hJI |>.locallyIntegrableOn measurableSet_Icc)
      hTJ_cont hTJ_pos fun ω hω ↦ ?_
    have hωI : ω ∈ I := hJI hω
    have hck : 0 ≤ c ω * k ω := mul_nonneg (hc0 ω hωI) (hk0 ω hωI)
    have hD_nonneg : 0 ≤ genLocalIntegral T α a (fun u ↦ d u * k u) ω := by
      have h0 : genLocalIntegral T α a (fun _ ↦ (0 : ℝ)) ω = 0 := by
        simp [genLocalIntegral_apply]
      rw [← h0]
      exact genLocalIntegral_mono hJ haJ hω hω.1
        ((hd.mul hk).mono hJI |>.locallyIntegrableOn measurableSet_Icc)
        (continuousOn_const.locallyIntegrableOn measurableSet_Icc) hTJ_cont hTJ_pos
        fun u hu ↦ mul_nonneg (hd0 u (hJI hu)) (hk0 u (hJI hu))
    have hexp_le : Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    calc
      c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)
        ≤ c ω * k ω * 1 := mul_le_mul_of_nonneg_left hexp_le hck
      _ = c ω * k ω := mul_one _
  have hdt : 0 ≤ d t := hd0 t ht
  have hexp_pos : 0 ≤ Real.exp (genLocalIntegral T α a (fun u ↦ d u * k u) t) :=
    (Real.exp_pos _).le
  calc
    r t ≤ c t + d t *
        genLocalIntegral T α a
          (fun ω ↦ c ω * k ω * Real.exp (-genLocalIntegral T α a (fun u ↦ d u * k u) ω)) t *
        Real.exp (genLocalIntegral T α a (fun u ↦ d u * k u) t) := hgron
    _ ≤ c t + d t *
        genLocalIntegral T α a (fun ω ↦ c ω * k ω) t *
        Real.exp (genLocalIntegral T α a (fun u ↦ d u * k u) t) := by
        gcongr

/-- Specialization of `genLocalGronwall_le_of_nonneg` (`Theorem 7`) to a compact interval
`[a, b]`. -/
theorem genLocalGronwall_le_of_nonneg_Icc {T : ℝ → ℝ → ℝ} {α a b t : ℝ} {r c d k : ℝ → ℝ}
    (ht : t ∈ Set.Icc a b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) (Set.Icc a b))
    (hTpos : ∀ ω ∈ Set.Icc a b, 0 < T ω α)
    (hr : ContinuousOn r (Set.Icc a b)) (hc : ContinuousOn c (Set.Icc a b))
    (hd : ContinuousOn d (Set.Icc a b)) (hk : ContinuousOn k (Set.Icc a b))
    (hc0 : ∀ ω ∈ Set.Icc a b, 0 ≤ c ω) (hd0 : ∀ ω ∈ Set.Icc a b, 0 ≤ d ω)
    (hk0 : ∀ ω ∈ Set.Icc a b, 0 ≤ k ω)
    (hineq : ∀ s ∈ Set.Icc a b,
      r s ≤ c s + d s * genLocalIntegral T α a (fun ω ↦ k ω * r ω) s) :
    r t ≤ c t + d t *
      genLocalIntegral T α a (fun ω ↦ c ω * k ω) t *
      Real.exp (genLocalIntegral T α a (fun u ↦ d u * k u) t) :=
  genLocalGronwall_le_of_nonneg ordConnected_Icc (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
    hα0 hα1 hTcont hTpos hr hc hd hk hc0 hd0 hk0 fun s hs _ _ ↦ hineq s hs

end Gronwall

end Papers.arxiv_2307_15755
