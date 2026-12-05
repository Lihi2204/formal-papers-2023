module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexander Domoshnitsky,
   John Ioannis Stavroulakis, "Semicycles and correlated asymptotics of oscillatory solutions to
   second-order delay differential equations", arXiv:2306.13228 (v1),
   https://arxiv.org/abs/2306.13228, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127875. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2306_13228.WellPosedness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Sharpness Examples for Semicycle Bounds and Negative-Coefficient Delay Equations

Explicit oscillatory families demonstrating the sharpness of the semicycle and decay thresholds
for $x''(t) + p(t) x(t - \tau(t)) = 0$ under $\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)| \le 1$:

1. **Zero-delay family** ($\tau \equiv 0$, $A(\varepsilon) = \pi + \varepsilon -
   \arctan(\sinh\varepsilon / \cosh\varepsilon) \ge \pi$): semicycles $[nA, (n + 1)A]$,
   non-decaying at $\varepsilon = 0$ and unbounded for $\varepsilon > 0$.
2. **Large-delay family** ($B(\varepsilon) = 2\sqrt{2} + 2\varepsilon$,
   $\tau_m(0) = \max(2\sqrt{2}, 2\varepsilon)$): disproof of literal $[2nB, (2n + 1)B]$ indexing
   on `IsDelayEqSolFrom` and `IsSemicycleFrom`, and repaired $[nB, (n + 1)B]$ family.
3. **Negative-coefficient boundary example** ($p \equiv -1$, $\tau \equiv \pi$): $y(t) = \sin t$.

## Main declarations

- `tanh_lt_tan_of_mem_Ioo`, `arctan_sinh_div_cosh_lt_of_pos`, `arctan_sinh_div_cosh_le`
- `zeroDelaySharpnessPeriod`, `zeroDelaySharpnessCoeff`, `zeroDelaySharpnessSol`,
  `zeroDelaySharpnessSol_isDelayEqSolFrom`, `zeroDelaySharpnessSol_isSemicycleFrom`,
  `not_tendsto_zeroDelaySharpnessSol_zero`, `unbounded_zeroDelaySharpnessSol_of_pos`
- `largeDelaySharpnessPeriod`, `largeDelayLiteralIndexing_counterexample`,
  `largeDelaySharpnessCoeff`, `largeDelaySharpnessDelay`, `largeDelaySharpnessSol`,
  `maxDelay_largeDelaySharpnessDelay`, `largeDelaySharpnessSol_isDelayEqSolFrom`,
  `largeDelaySharpnessSol_isSemicycleFrom`, `not_tendsto_largeDelaySharpnessSol_zero`,
  `unbounded_largeDelaySharpnessSol_of_pos`
- `sin_isDelayEqSolFrom_neg_one_pi`, `sin_isSemicycleFrom_nat_mul_pi`,
  `isOscillatoryFrom_sin_zero`, `not_tendsto_sin_atTop_zero`, `sin_neg_one_pi_sharpness`

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.13228v1`):

- `\label{ex2}` (`main.tex:1514–1548`): `tanh_lt_tan_of_mem_Ioo`, `arctan_sinh_div_cosh_le`,
  `zeroDelaySharpnessPeriod`, `zeroDelaySharpnessCoeff`, `zeroDelaySharpnessSol`, and their
  solution, semicycle, non-decay, and unboundedness theorems.
- `\label{ex3}` (`main.tex:1550–1594`): `largeDelayLiteralIndexing_counterexample`,
  `largeDelaySharpnessPeriod`, `largeDelaySharpnessCoeff`, `largeDelaySharpnessDelay`,
  `largeDelaySharpnessSol`, and their solution, `maxDelay`, semicycle, non-decay, and
  unboundedness theorems.
- `main.tex:1635–1645`: `sin_isDelayEqSolFrom_neg_one_pi`, `isOscillatoryFrom_sin_zero`,
  `not_tendsto_sin_atTop_zero`, and `sin_neg_one_pi_sharpness`.

## Formalization Notes

In Example 25 (`main.tex:1555–1590`, `arXiv:2306.13228v1`), the piecewise intervals are written
with endpoints $[2nB, \dots, (2n + 1)B]$ instead of $[nB, \dots, (n + 1)B]$. Under literal
$[2nB, (2n + 1)B]$ indexing, `largeDelayLiteralIndexing_counterexample` shows that no
`IsDelayEqSolFrom p τ y 0` satisfies the $n = 0$ terminal piece on $[\sqrt{2} + 2\varepsilon, B]$,
the semicycle $[B, 2B]$, and the $n = 1$ initial piece on $[2B, 2B + \sqrt{2}]$ simultaneously,
because $y'(B) < 0$ forces $y(2B - \sqrt{2}) < 0$ on $(B, 2B)$ whereas the delayed equation on
$(2B, 2B + \sqrt{2})$ requires $y''(t) = y(2B - \sqrt{2}) = 1 + \varepsilon^2 > 0$. Replacing
$2nB, (2n + 1)B$ by $nB, (n + 1)B$ yields `largeDelaySharpnessSol`.
-/

public section

namespace Papers.arxiv_2306_13228

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Private Floquet-lift and piecewise-smooth Carathéodory helpers -/

private lemma nat_floor_div_eq_of_mem_Ico {P t : ℝ} {n : ℕ} (hP : 0 < P)
    (ht : t ∈ Ico ((n : ℝ) * P) (((n + 1 : ℕ) : ℝ) * P)) : ⌊t / P⌋₊ = n := by
  rw [Nat.floor_eq_iff (div_nonneg ((mul_nonneg (Nat.cast_nonneg n) hP.le).trans ht.1) hP.le)]
  exact ⟨(le_div_iff₀ hP).2 ht.1, by simpa [Nat.cast_add] using (div_lt_iff₀ hP).2 ht.2⟩

private lemma measurable_localCoord (P : ℝ) :
    Measurable (fun t : ℝ ↦ t - (⌊t / P⌋₊ : ℝ) * P) :=
  measurable_id.sub (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
    (Nat.measurable_floor.comp (measurable_id.div_const P))).mul_const P)

private lemma exists_mem_Ioo_of_ae_Ici {a b : ℝ} {P : ℝ → Prop} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ t ∂volume.restrict (Ici 0), P t) : ∃ t ∈ Ioo a b, P t := by
  have hvol : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
  have : NeZero (volume.restrict (Ioo a b)) :=
    ⟨fun h ↦ hvol (by simpa [Measure.restrict_apply_univ] using congrArg (· univ) h)⟩
  exact (ae_neBot.mpr (NeZero.ne _)).nonempty_of_mem ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset (fun _ hu ↦ ha.trans hu.1.le) hae))

private lemma hasDerivAt_ite_le {c : ℝ} {g₁ g₁' g₂ g₂' : ℝ → ℝ}
    (hd₁ : ∀ u, HasDerivAt g₁ (g₁' u) u) (hd₂ : ∀ u, HasDerivAt g₂ (g₂' u) u)
    (hval : g₁ c = g₂ c) (hder : g₁' c = g₂' c) (u : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ c then g₁ s else g₂ s) (if u ≤ c then g₁' u else g₂' u) u := by
  rcases lt_trichotomy u c with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt.le).elim]
    refine (hd₁ u).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs using ite_eq_left_iff.mpr fun h ↦ (h hs.le).elim
  · simp only [le_rfl, ↓reduceIte, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := u)]
    refine (((hd₁ u).hasDerivWithinAt (s := Iic u)).congr
      (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ (h hs).elim) (by simp)).union
      (hder ▸ ((hd₂ u).hasDerivWithinAt (s := Ici u)).congr (fun s hs ↦ ?_) (by simp [hval]))
    rcases (mem_Ici.mp hs).eq_or_lt with rfl | h
    · simp [hval]
    · exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr h hle).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim]
    refine (hd₂ u).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs h).elim

private lemma ac_ite_le {c : ℝ} {g₁' g₂' : ℝ → ℝ}
    (hac₁ : ∀ p q, p ≤ q → AbsolutelyContinuousOnInterval g₁' p q)
    (hac₂ : ∀ p q, p ≤ q → AbsolutelyContinuousOnInterval g₂' p q) (hder : g₁' c = g₂' c) :
    ∀ a b, a ≤ b → AbsolutelyContinuousOnInterval (fun s ↦ if s ≤ c then g₁' s else g₂' s) a b := by
  have hleft : ∀ p q, p ≤ q → q ≤ c →
      AbsolutelyContinuousOnInterval (fun s ↦ if s ≤ c then g₁' s else g₂' s) p q :=
    fun p q hpq hqc ↦ (hac₁ p q hpq).congr fun s hs ↦ by simp [((uIcc_of_le hpq ▸ hs).2).trans hqc]
  have hright : ∀ p q, p ≤ q → c ≤ p →
      AbsolutelyContinuousOnInterval (fun s ↦ if s ≤ c then g₁' s else g₂' s) p q :=
    fun p q hpq hcp ↦ (hac₂ p q hpq).congr fun s hs ↦ by
      rcases (hcp.trans (uIcc_of_le hpq ▸ hs).1).eq_or_lt with rfl | hgt
      · simp [hder]
      · simp [not_le.mpr hgt]
  intro a b hab
  rcases le_total b c with hbc | hcb
  · exact hleft a b hab hbc
  · exact (le_total c a).elim (hright a b hab) fun hac ↦
      (hleft a c hac le_rfl).trans (hright c b hcb le_rfl)

private noncomputable def floquetLift (P q : ℝ) (h φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then h t else q ^ ⌊t / P⌋₊ * φ (t - (⌊t / P⌋₊ : ℝ) * P)

private lemma floquetLiftDeriv_on_Icc {P q : ℝ} {h' φ' : ℝ → ℝ} (hP : 0 < P)
    (hφ'P : φ' P = q * φ' 0) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((n : ℝ) * P) (((n + 1 : ℕ) : ℝ) * P)) :
    floquetLift P q h' φ' t = q ^ n * φ' (t - (n : ℝ) * P) := by
  have ht0 : ¬ t < 0 := not_lt.mpr ((mul_nonneg (Nat.cast_nonneg n) hP.le).trans ht.1)
  dsimp only [floquetLift]; rw [ite_eq_right_iff.mpr fun hlt ↦ (ht0 hlt).elim]
  rcases ht.2.eq_or_lt with rfl | hlt
  · rw [mul_div_cancel_right₀ _ hP.ne', Nat.floor_natCast, sub_self,
      show ((n + 1 : ℕ) : ℝ) * P - (n : ℝ) * P = P by push_cast; ring, hφ'P, pow_succ]; ring
  · rw [nat_floor_div_eq_of_mem_Ico hP ⟨ht.1, hlt⟩]

private lemma floquetLift_on_Icc {P q : ℝ} {h φ : ℝ → ℝ} (hP : 0 < P)
    (hφ0 : φ 0 = 0) (hφP : φ P = 0) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((n : ℝ) * P) (((n + 1 : ℕ) : ℝ) * P)) :
    floquetLift P q h φ t = q ^ n * φ (t - (n : ℝ) * P) :=
  floquetLiftDeriv_on_Icc hP (by simp [hφ0, hφP]) n ht

private lemma hasDerivAt_floquetLift {P q : ℝ} {h h' φ φ' : ℝ → ℝ} (hP : 0 < P)
    (hh : ∀ t, HasDerivAt h (h' t) t) (hφ : ∀ u, HasDerivAt φ (φ' u) u)
    (hh0 : h 0 = 0) (hφ0 : φ 0 = 0) (hφP : φ P = 0)
    (hh'0 : h' 0 = φ' 0) (hφ'P : φ' P = q * φ' 0) (t : ℝ) :
    HasDerivAt (floquetLift P q h φ) (floquetLift P q h' φ' t) t := by
  have hneg : ∀ s ≤ 0, HasDerivWithinAt (floquetLift P q h φ)
      (floquetLift P q h' φ' s) (Iic 0) s := fun s hs ↦ by
    have hx_eq : EqOn (floquetLift P q h φ) h (Iic 0) := fun r hr ↦ by
      rcases hr.eq_or_lt with rfl | hlt <;> simp [floquetLift, *]
    have hd_eq : floquetLift P q h' φ' s = h' s := by
      rcases hs.eq_or_lt with rfl | hlt <;> simp [floquetLift, *]
    exact hd_eq ▸ (hh s).hasDerivWithinAt.congr hx_eq (hx_eq hs)
  have hstep : ∀ n : ℕ, ∀ s ∈ Icc ((n : ℝ) * P) (((n + 1 : ℕ) : ℝ) * P),
      HasDerivWithinAt (floquetLift P q h φ) (floquetLift P q h' φ' s)
        (Icc ((n : ℝ) * P) (((n + 1 : ℕ) : ℝ) * P)) s := fun n s hs ↦ by
    rw [floquetLiftDeriv_on_Icc hP hφ'P n hs]
    have hd : HasDerivAt (fun r ↦ q ^ n * φ (r - (n : ℝ) * P))
        (q ^ n * φ' (s - (n : ℝ) * P)) s := by
      simpa using ((hφ (s - (n : ℝ) * P)).comp s
        ((hasDerivAt_id s).sub_const ((n : ℝ) * P))).const_mul (q ^ n)
    exact hd.hasDerivWithinAt.congr (fun _ hr ↦ floquetLift_on_Icc hP hφ0 hφP n hr)
      (floquetLift_on_Icc hP hφ0 hφP n hs)
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact (hneg t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · have hunion : Iic (0 : ℝ) ∪ Icc 0 P = Iic P := by
      ext u; simp only [mem_union, mem_Iic, mem_Icc]
      exact ⟨fun hu ↦ hu.elim (·.trans hP.le) And.right,
        fun hu ↦ (le_or_gt u 0).imp id fun hu0 ↦ ⟨hu0.le, hu⟩⟩
    exact (hunion ▸ (hneg 0 le_rfl).union
      (by simpa using hstep 0 0 ⟨by simp, by simp [hP.le]⟩)).hasDerivAt (Iic_mem_nhds hP)
  · let n := ⌊t / P⌋₊
    have hn_le : (n : ℝ) * P ≤ t := (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg hgt.le hP.le))
    have ht_lt : t < ((n + 1 : ℕ) : ℝ) * P := by
      simpa [Nat.cast_add] using (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one (t / P))
    rcases hn_le.eq_or_lt with heq | hn_lt
    · rcases n with _ | m
      · simp at heq; linarith
      · have hm1 : (m : ℝ) * P < t := by rw [← heq]; push_cast; linarith
        have hm2 : t < ((m + 2 : ℕ) : ℝ) * P := by rw [← heq]; push_cast; linarith
        exact (Icc_union_Icc_eq_Icc (hm1.le.trans heq.ge) (heq.le.trans hm2.le) ▸
          (hstep m t ⟨hm1.le, heq.ge⟩).union (hstep (m + 1) t ⟨heq.le, hm2.le⟩)).hasDerivAt
            (Icc_mem_nhds hm1 hm2)
    · exact (hstep n t ⟨hn_lt.le, ht_lt.le⟩).hasDerivAt (Icc_mem_nhds hn_lt ht_lt)

private lemma isDelayEqSolFrom_floquetLift {p τ h h' φ φ' : ℝ → ℝ} {P q : ℝ} (hP : 0 < P)
    (hp : MemLp p ⊤ volume) (hτ : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hh : ∀ t, HasDerivAt h (h' t) t) (hh'_c1 : ContDiff ℝ 1 h')
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ'_ac : AbsolutelyContinuousOnInterval φ' 0 P)
    (hh0 : h 0 = 0) (hφ0 : φ 0 = 0) (hφP : φ P = 0)
    (hh'0 : h' 0 = φ' 0) (hφ'P : φ' P = q * φ' 0)
    (hae_step : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo ((n : ℝ) * P) (((n + 1 : ℕ) : ℝ) * P)),
      ∃ d : ℝ, HasDerivAt φ' d (t - (n : ℝ) * P) ∧
        q ^ n * d = -p t * floquetLift P q h φ (t - τ t)) :
    IsDelayEqSolFrom p τ (floquetLift P q h φ) 0 := by
  let x := floquetLift P q h φ
  let x' := floquetLift P q h' φ'
  have hx_deriv : ∀ t, HasDerivAt x (x' t) t :=
    hasDerivAt_floquetLift hP hh hφ hh0 hφ0 hφP hh'0 hφ'P
  have hx'_neg : ∀ a ≤ 0, AbsolutelyContinuousOnInterval x' a 0 := fun a ha ↦
    hh'_c1.contDiffOn.absolutelyContinuousOnInterval.congr (uIcc_of_le ha ▸ fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hlt <;> simp [x', floquetLift, *])
  have hx'_step : ∀ n : ℕ,
      AbsolutelyContinuousOnInterval x' ((n : ℝ) * P) (((n + 1 : ℕ) : ℝ) * P) := fun n ↦ by
    have hle : (n : ℝ) * P ≤ ((n + 1 : ℕ) : ℝ) * P := by push_cast; linarith
    have hmaps : MapsTo (fun s : ℝ ↦ 1 * s + -(n : ℝ) * P)
        (uIcc ((n : ℝ) * P) (((n + 1 : ℕ) : ℝ) * P)) (uIcc 0 P) := by
      rw [uIcc_of_le hle, uIcc_of_le hP.le]
      exact fun s hs ↦ ⟨by linarith [hs.1], by push_cast at hs; linarith [hs.2]⟩
    refine ((hφ'_ac.comp_affine 1 (-(n : ℝ) * P) hmaps).const_mul (q ^ n)).congr fun s hs ↦ ?_
    dsimp only [x', Function.comp_apply]
    rw [floquetLiftDeriv_on_Icc hP hφ'P n (uIcc_of_le hle ▸ hs)]; ring_nf
  have hac_all : ∀ a ≤ 0, ∀ N : ℕ, AbsolutelyContinuousOnInterval x' a ((N : ℝ) * P) :=
    fun a ha N ↦ Nat.rec (by simpa using hx'_neg a ha) (fun n ih ↦ ih.trans (hx'_step n)) N
  have hx'_cont : Continuous x' := continuous_iff_continuousAt.mpr fun t ↦ by
    let a := min (t - 1) (-1)
    have hat : a < t := (min_le_left _ _).trans_lt (sub_one_lt t)
    obtain ⟨N, hN⟩ := exists_nat_gt (t / P)
    have htN : t < (N : ℝ) * P := (div_lt_iff₀ hP).mp hN
    have hc : ContinuousOn x' (Icc a ((N : ℝ) * P)) := by
      simpa [uIcc_of_le (hat.le.trans htN.le)] using
        (hac_all a ((min_le_right _ _).trans (by norm_num)) N).continuousOn
    exact hc.continuousAt (Icc_mem_nhds hat htN)
  have hx_c1 : ContDiff ℝ 1 x := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hx_deriv t).differentiableAt, (funext fun t ↦ (hx_deriv t).deriv) ▸ hx'_cont⟩
  let s₀ := 0 - maxDelay τ 0
  have hs₀ : s₀ ≤ 0 := by dsimp [s₀]; linarith [maxDelay_nonneg hτ hτ_nn 0]
  have hdw : ∀ t ∈ Ici s₀, derivWithin x (Ici s₀) t = x' t := fun t ht ↦
    (hx_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici s₀ t ht)
  refine (isDelayEqSolFrom_iff p τ x 0).mpr ⟨hp, hτ, hτ_nn, fun b hb ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (b / P)
    have hbN : b ≤ (N : ℝ) * P := ((div_lt_iff₀ hP).mp hN).le
    have hsub : uIcc s₀ b ⊆ uIcc s₀ ((N : ℝ) * P) := by
      rw [uIcc_of_le hb, uIcc_of_le (hb.trans hbN)]; exact Icc_subset_Icc_right hbN
    exact ⟨hx_c1.contDiffOn.absolutelyContinuousOnInterval,
      ((hac_all s₀ hs₀ N).mono hsub).congr fun t ht ↦ (hdw t (uIcc_of_le hb ▸ ht).1).symm⟩
  · have hcov : Ici (0 : ℝ) = ⋃ n : ℕ, Icc ((n : ℝ) * P) (((n + 1 : ℕ) : ℝ) * P) := by
      ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
      exact ⟨fun ht ↦ ⟨⌊t / P⌋₊, (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg ht hP.le)),
        ((div_lt_iff₀ hP).mp (Nat.lt_floor_add_one (t / P))).le.trans_eq (by push_cast; rfl)⟩,
        fun ⟨n, hn, _⟩ ↦ (mul_nonneg (Nat.cast_nonneg n) hP.le).trans hn⟩
    change ∀ᵐ t ∂volume.restrict (Ici 0), HasDerivAt (derivWithin x (Ici s₀)) (-p t * x (t - τ t)) t
    rw [hcov, ae_restrict_iUnion_iff]; intro n
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_step n] with t ht ⟨d, hd, hqd⟩
    have hs₀_lt : s₀ < t := (hs₀.trans (mul_nonneg (Nat.cast_nonneg n) hP.le)).trans_lt ht.1
    refine (((hd.comp t ((hasDerivAt_id t).sub_const ((n : ℝ) * P))).const_mul (q ^ n)).congr_deriv
      (by rw [mul_one, hqd])).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, Ioi_mem_nhds hs₀_lt] with u hu hu_s₀
    exact (hdw u (mem_Ioi.mp hu_s₀).le).trans (floquetLiftDeriv_on_Icc hP hφ'P n ⟨hu.1.le, hu.2.le⟩)

private lemma isSemicycleFrom_floquetLift {P q : ℝ} {h φ : ℝ → ℝ} (hP : 0 < P) (hq : q ≠ 0)
    (hφ0 : φ 0 = 0) (hφP : φ P = 0) (hφ_nz : ∀ u ∈ Ioo 0 P, φ u ≠ 0) (n : ℕ) :
    IsSemicycleFrom (floquetLift P q h φ) 0 ((n : ℝ) * P) (((n + 1 : ℕ) : ℝ) * P) := by
  have hlt : (n : ℝ) * P < ((n + 1 : ℕ) : ℝ) * P := by push_cast; linarith
  refine (isSemicycleFrom_iff _ _ _ _).mpr ⟨mul_nonneg (Nat.cast_nonneg n) hP.le, hlt, ?_, ?_,
    fun t ht ↦ ?_⟩
  · rw [floquetLift_on_Icc hP hφ0 hφP n ⟨le_rfl, hlt.le⟩, sub_self, hφ0, mul_zero]
  · rw [floquetLift_on_Icc hP hφ0 hφP n ⟨hlt.le, le_rfl⟩,
      show ((n + 1 : ℕ) : ℝ) * P - (n : ℝ) * P = P by push_cast; ring, hφP, mul_zero]
  · rw [floquetLift_on_Icc hP hφ0 hφP n ⟨ht.1.le, ht.2.le⟩]
    exact mul_ne_zero (pow_ne_zero n hq)
      (hφ_nz _ ⟨by linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩)

private lemma isOscillatoryFrom_zero_of_period_zeros {x : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hz : ∀ n : ℕ, x ((n : ℝ) * P) = 0) : IsOscillatoryFrom x 0 :=
  (isOscillatoryFrom_iff x 0).mpr fun T _ ↦
    let ⟨n, hn⟩ := exists_nat_gt (T / P); ⟨(n : ℝ) * P, ((div_lt_iff₀ hP).mp hn).le, hz n⟩

private lemma not_tendsto_atTop_zero_of_peaks {x : ℝ → ℝ}
    (h : ∀ N : ℝ, ∃ t ≥ N, (1 : ℝ) ≤ |x t|) : ¬ Tendsto x atTop (𝓝 0) := fun htend ↦ by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  obtain ⟨t, htN, habs⟩ := h N
  linarith [show |x t| < 1 by simpa [Real.dist_eq] using hN t htN]

private lemma memLp_periodic_sign (P c : ℝ) :
    MemLp (fun t : ℝ ↦ if t < 0 then (-1 : ℝ) else if t - (⌊t / P⌋₊ : ℝ) * P ≤ c then -1 else 1)
      ⊤ volume :=
  memLp_top_of_bound
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite (measurableSet_le (measurable_localCoord P) measurable_const)
        measurable_const measurable_const)).aestronglyMeasurable 1
    (.of_forall fun t ↦ by simp only [Real.norm_eq_abs]; split_ifs <;> norm_num)

/-! ### Zero-delay sharpness family -/

/-- On $(0, \pi / 2)$, the hyperbolic tangent is strictly bounded above by the circular tangent. -/
theorem tanh_lt_tan_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    Real.tanh x < Real.tan x := by
  have hmono : StrictMonoOn (fun t ↦ Real.tan t - Real.tanh t) (Ico 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun t ↦ 1 / Real.cos t ^ 2 - 1 / Real.cosh t ^ 2) (convex_Ico 0 (Real.pi / 2))
      (ContinuousOn.sub (fun t ht ↦ (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).ne').continuousWithinAt)
        Real.continuous_tanh.continuousOn) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ico] at ht
      exact ((Real.hasDerivAt_tan_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).sub
        (Real.hasDerivAt_tanh t)).hasDerivWithinAt
    · rw [interior_Ico] at ht
      have hcos_pos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      have hlt1 : Real.cos t < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
        ⟨ht.1.le, ht.2.le.trans (by linarith [Real.pi_pos])⟩ ht.1
      have hgt1 : 1 < Real.cosh t := Real.one_lt_cosh.mpr ht.1.ne'
      have hc1 : 1 / Real.cosh t ^ 2 < 1 :=
        (div_lt_one (by positivity : 0 < Real.cosh t ^ 2)).mpr (by nlinarith)
      have hc2 : 1 < 1 / Real.cos t ^ 2 :=
        (one_lt_div (sq_pos_of_pos hcos_pos)).mpr (by nlinarith : Real.cos t ^ 2 < 1)
      linarith
  linarith [show Real.tan 0 - Real.tanh 0 < Real.tan x - Real.tanh x from
    hmono ⟨le_rfl, by positivity⟩ ⟨hx.1.le, hx.2⟩ hx.1, Real.tan_zero, Real.tanh_zero]

/-- For $\varepsilon > 0$, $\arctan(\sinh\varepsilon / \cosh\varepsilon) < \varepsilon$. -/
theorem arctan_sinh_div_cosh_lt_of_pos {ε : ℝ} (hε : 0 < ε) :
    Real.arctan (Real.sinh ε / Real.cosh ε) < ε := by
  rw [← Real.tanh_eq_sinh_div_cosh]
  have hθ : Real.arctan (Real.tanh ε) ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (Real.tanh_zero ▸ Real.tanh_strictMono hε), Real.arctan_lt_pi_div_two _⟩
  exact Real.tanh_lt_tanh_iff.mp (by simpa [Real.tan_arctan] using tanh_lt_tan_of_mem_Ioo hθ)

/-- For $\varepsilon \ge 0$, $\arctan(\sinh\varepsilon / \cosh\varepsilon) \le \varepsilon$. -/
theorem arctan_sinh_div_cosh_le {ε : ℝ} (hε : 0 ≤ ε) :
    Real.arctan (Real.sinh ε / Real.cosh ε) ≤ ε :=
  hε.eq_or_lt.elim (fun h ↦ by simp [← h]) fun h ↦ (arctan_sinh_div_cosh_lt_of_pos h).le

/-- Semicycle period $A(\varepsilon) = \pi + \varepsilon -
\arctan(\sinh\varepsilon / \cosh\varepsilon)$ for the zero-delay sharpness family. -/
noncomputable def zeroDelaySharpnessPeriod (ε : ℝ) : ℝ :=
  Real.pi + ε - Real.arctan (Real.sinh ε / Real.cosh ε)

/-- Explicit formula for `zeroDelaySharpnessPeriod`. -/
theorem zeroDelaySharpnessPeriod_def (ε : ℝ) :
    zeroDelaySharpnessPeriod ε = Real.pi + ε - Real.arctan (Real.sinh ε / Real.cosh ε) := by rfl

/-- At $\varepsilon = 0$, the zero-delay sharpness period equals $\pi$. -/
@[simp, grind =]
theorem zeroDelaySharpnessPeriod_zero : zeroDelaySharpnessPeriod 0 = Real.pi := by
  simp [zeroDelaySharpnessPeriod]

/-- For $\varepsilon \ge 0$, the zero-delay sharpness period satisfies $\pi \le A(\varepsilon)$. -/
theorem pi_le_zeroDelaySharpnessPeriod {ε : ℝ} (hε : 0 ≤ ε) :
    Real.pi ≤ zeroDelaySharpnessPeriod ε := by
  linarith [arctan_sinh_div_cosh_le hε, zeroDelaySharpnessPeriod_def ε]

/-- For $\varepsilon > 0$, the zero-delay sharpness period satisfies $\pi < A(\varepsilon)$. -/
theorem pi_lt_zeroDelaySharpnessPeriod_of_pos {ε : ℝ} (hε : 0 < ε) :
    Real.pi < zeroDelaySharpnessPeriod ε := by
  linarith [arctan_sinh_div_cosh_lt_of_pos hε, zeroDelaySharpnessPeriod_def ε]

/-- For $\varepsilon \ge 0$, $A(\varepsilon) = \pi$ holds if and only if $\varepsilon = 0$. -/
theorem zeroDelaySharpnessPeriod_eq_pi_iff {ε : ℝ} (hε : 0 ≤ ε) :
    zeroDelaySharpnessPeriod ε = Real.pi ↔ ε = 0 :=
  ⟨fun _ ↦ hε.eq_or_lt.elim (·.symm) fun hp ↦ by
      linarith [pi_lt_zeroDelaySharpnessPeriod_of_pos hp],
    fun h ↦ h ▸ zeroDelaySharpnessPeriod_zero⟩

/-- Sign-changing coefficient $p_\varepsilon(t) \in \{-1, 1\}$ of period $A(\varepsilon)$ on
$[0, +\infty)$ for the zero-delay sharpness family. -/
noncomputable def zeroDelaySharpnessCoeff (ε t : ℝ) : ℝ :=
  if t < 0 then -1
  else if t - (⌊t / zeroDelaySharpnessPeriod ε⌋₊ : ℝ) * zeroDelaySharpnessPeriod ε ≤ ε then -1
  else 1

/-- Explicit formula for `zeroDelaySharpnessCoeff`. -/
theorem zeroDelaySharpnessCoeff_def (ε t : ℝ) :
    zeroDelaySharpnessCoeff ε t =
      if t < 0 then -1
      else if t - (⌊t / zeroDelaySharpnessPeriod ε⌋₊ : ℝ) * zeroDelaySharpnessPeriod ε ≤ ε then -1
      else 1 := by rfl

/-- Explicit piecewise oscillatory solution $x_\varepsilon(t)$ of
$x''(t) + p_\varepsilon(t) x(t) = 0$ with semicycles of length $A(\varepsilon)$, extended by
$\sinh t$ on $(-\infty, 0)$. -/
noncomputable def zeroDelaySharpnessSol (ε t : ℝ) : ℝ :=
  if t < 0 then Real.sinh t
  else
    let A := zeroDelaySharpnessPeriod ε
    let n := ⌊t / A⌋₊
    let R := Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2)
    if t - (n : ℝ) * A ≤ ε then (-R) ^ n * Real.sinh (t - (n : ℝ) * A)
    else (-1 : ℝ) ^ n * R ^ (n + 1) *
      Real.sin (t - (n : ℝ) * A - ε + Real.arctan (Real.sinh ε / Real.cosh ε))

/-- Explicit formula for `zeroDelaySharpnessSol`. -/
theorem zeroDelaySharpnessSol_def (ε t : ℝ) :
    zeroDelaySharpnessSol ε t =
      if t < 0 then Real.sinh t
      else
        let A := zeroDelaySharpnessPeriod ε
        let n := ⌊t / A⌋₊
        let R := Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2)
        if t - (n : ℝ) * A ≤ ε then (-R) ^ n * Real.sinh (t - (n : ℝ) * A)
        else (-1 : ℝ) ^ n * R ^ (n + 1) *
          Real.sin (t - (n : ℝ) * A - ε + Real.arctan (Real.sinh ε / Real.cosh ε)) := by rfl

private noncomputable def zeroDelayProfile (ε u : ℝ) : ℝ :=
  if u ≤ ε then Real.sinh u
  else Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2) *
    Real.sin (u - ε + Real.arctan (Real.sinh ε / Real.cosh ε))

private noncomputable def zeroDelayProfileDeriv (ε u : ℝ) : ℝ :=
  if u ≤ ε then Real.cosh u
  else Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2) *
    Real.cos (u - ε + Real.arctan (Real.sinh ε / Real.cosh ε))

private lemma zeroDelaySol_eq_floquetLift (ε : ℝ) :
    zeroDelaySharpnessSol ε = floquetLift (zeroDelaySharpnessPeriod ε)
      (-Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2)) Real.sinh (zeroDelayProfile ε) := by
  ext t; simp only [zeroDelaySharpnessSol, floquetLift, zeroDelayProfile]
  split_ifs
  · rfl
  · rfl
  · set R := Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2)
    rw [neg_eq_neg_one_mul R, mul_pow, pow_succ R]; ring

private lemma zeroDelay_amp_trig (ε : ℝ) :
    Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2) *
        Real.sin (Real.arctan (Real.sinh ε / Real.cosh ε)) = Real.sinh ε ∧
      Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2) *
        Real.cos (Real.arctan (Real.sinh ε / Real.cosh ε)) = Real.cosh ε := by
  have hc : 0 < Real.cosh ε := Real.cosh_pos ε
  have hR : 0 < Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.sin_arctan, Real.cos_arctan,
    show 1 + (Real.sinh ε / Real.cosh ε) ^ 2 =
      (Real.sinh ε ^ 2 + Real.cosh ε ^ 2) / Real.cosh ε ^ 2 by field_simp; ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq hc.le]
  exact ⟨by field_simp [hc.ne', hR.ne'], by field_simp [hc.ne', hR.ne']⟩

private lemma zeroDelaySharpnessPeriod_pos {ε : ℝ} (hε : 0 ≤ ε) : 0 < zeroDelaySharpnessPeriod ε :=
  Real.pi_pos.trans_le (pi_le_zeroDelaySharpnessPeriod hε)

private lemma zeroDelayProfile_endpoints {ε : ℝ} (hε : 0 ≤ ε) :
    zeroDelayProfile ε 0 = 0 ∧ zeroDelayProfile ε (zeroDelaySharpnessPeriod ε) = 0 ∧
      zeroDelayProfileDeriv ε 0 = 1 ∧
      zeroDelayProfileDeriv ε (zeroDelaySharpnessPeriod ε) =
        -Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2) * zeroDelayProfileDeriv ε 0 := by
  have heA : ¬ zeroDelaySharpnessPeriod ε ≤ ε := not_le.mpr (by
    linarith [Real.arctan_lt_pi_div_two (Real.sinh ε / Real.cosh ε), Real.pi_pos,
      zeroDelaySharpnessPeriod_def ε])
  have harg : zeroDelaySharpnessPeriod ε - ε + Real.arctan (Real.sinh ε / Real.cosh ε) =
      Real.pi := by dsimp [zeroDelaySharpnessPeriod]; ring
  have hd0 : zeroDelayProfileDeriv ε 0 = 1 := by simp [zeroDelayProfileDeriv, hε]
  refine ⟨by simp [zeroDelayProfile, hε], ?_, hd0, ?_⟩
  · dsimp only [zeroDelayProfile]; rw [ite_eq_right_iff.mpr fun h ↦ (heA h).elim, harg]; simp
  · rw [hd0, mul_one]; dsimp only [zeroDelayProfileDeriv]
    rw [ite_eq_right_iff.mpr fun h ↦ (heA h).elim, harg]; simp

private lemma hasDerivAt_zeroDelayProfile (ε u : ℝ) :
    HasDerivAt (zeroDelayProfile ε) (zeroDelayProfileDeriv ε u) u := by
  have hd2 : ∀ s, HasDerivAt
      (fun r ↦ Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2) *
        Real.sin (r - ε + Real.arctan (Real.sinh ε / Real.cosh ε)))
      (Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2) *
        Real.cos (s - ε + Real.arctan (Real.sinh ε / Real.cosh ε))) s := fun s ↦
    ((((hasDerivAt_id' s).sub_const ε).add_const _).sin.const_mul _).congr_deriv (by ring)
  exact hasDerivAt_ite_le (c := ε) Real.hasDerivAt_sinh hd2
    (by rw [sub_self, zero_add, (zeroDelay_amp_trig ε).1])
    (by rw [sub_self, zero_add, (zeroDelay_amp_trig ε).2]) u

/-- Pointwise unit magnitude $|p_\varepsilon(t)| = 1$ for `zeroDelaySharpnessCoeff`. -/
@[simp, grind =]
theorem abs_zeroDelaySharpnessCoeff (ε t : ℝ) : |zeroDelaySharpnessCoeff ε t| = 1 := by
  simp only [zeroDelaySharpnessCoeff]; split_ifs <;> norm_num

/-- Essential supremum $\mathrm{ess\,sup}_{t \in \mathbb{R}} |p_\varepsilon(t)| = 1$ for
`zeroDelaySharpnessCoeff`. -/
theorem essSup_abs_zeroDelaySharpnessCoeff (ε : ℝ) :
    essSup (fun t ↦ |zeroDelaySharpnessCoeff ε t|) volume = 1 := by
  simp [abs_zeroDelaySharpnessCoeff, essSup_const']

/-- Upper bound $\mathrm{ess\,sup}_{t \in \mathbb{R}} |p_\varepsilon(t)| \le 1$ for
`zeroDelaySharpnessCoeff`. -/
theorem essSup_abs_zeroDelaySharpnessCoeff_le_one (ε : ℝ) :
    essSup (fun t ↦ |zeroDelaySharpnessCoeff ε t|) volume ≤ 1 :=
  (essSup_abs_zeroDelaySharpnessCoeff ε).le

/-- Evaluation of `zeroDelaySharpnessSol` on $[nA, nA + \varepsilon]$ for $\varepsilon \ge 0$. -/
theorem zeroDelaySharpnessSol_of_mem_Icc_left {ε t : ℝ} (hε : 0 ≤ ε) (n : ℕ)
    (ht : t ∈ Icc ((n : ℝ) * zeroDelaySharpnessPeriod ε)
      ((n : ℝ) * zeroDelaySharpnessPeriod ε + ε)) :
    zeroDelaySharpnessSol ε t =
      (-Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2)) ^ n *
        Real.sinh (t - (n : ℝ) * zeroDelaySharpnessPeriod ε) := by
  obtain ⟨hp0, hpA, _, _⟩ := zeroDelayProfile_endpoints hε
  have heA : ε < zeroDelaySharpnessPeriod ε := by
    linarith [Real.arctan_lt_pi_div_two (Real.sinh ε / Real.cosh ε), Real.pi_pos,
      zeroDelaySharpnessPeriod_def ε]
  rw [congrFun (zeroDelaySol_eq_floquetLift ε) t, floquetLift_on_Icc
    (zeroDelaySharpnessPeriod_pos hε) hp0 hpA n ⟨ht.1, by push_cast; linarith [ht.2]⟩]
  dsimp only [zeroDelayProfile]
  rw [ite_eq_left_iff.mpr fun h ↦ (h (by linarith [ht.2])).elim]

/-- Evaluation of `zeroDelaySharpnessSol` on $[nA + \varepsilon, (n + 1)A]$ for
$\varepsilon \ge 0$. -/
theorem zeroDelaySharpnessSol_of_mem_Icc_right {ε t : ℝ} (hε : 0 ≤ ε) (n : ℕ)
    (ht : t ∈ Icc ((n : ℝ) * zeroDelaySharpnessPeriod ε + ε)
      (((n + 1 : ℕ) : ℝ) * zeroDelaySharpnessPeriod ε)) :
    zeroDelaySharpnessSol ε t =
      (-1 : ℝ) ^ n * (Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2)) ^ (n + 1) *
        Real.sin (t - (n : ℝ) * zeroDelaySharpnessPeriod ε - ε +
          Real.arctan (Real.sinh ε / Real.cosh ε)) := by
  set R := Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2)
  have htrig : R * Real.sin (Real.arctan (Real.sinh ε / Real.cosh ε)) = Real.sinh ε :=
    (zeroDelay_amp_trig ε).1
  obtain ⟨hp0, hpA, _, _⟩ := zeroDelayProfile_endpoints hε
  rw [congrFun (zeroDelaySol_eq_floquetLift ε) t,
    floquetLift_on_Icc (zeroDelaySharpnessPeriod_pos hε) hp0 hpA n ⟨by linarith [ht.1], ht.2⟩]
  dsimp only [zeroDelayProfile]
  rcases ht.1.eq_or_lt with rfl | hgt
  · rw [show (n : ℝ) * zeroDelaySharpnessPeriod ε + ε - (n : ℝ) * zeroDelaySharpnessPeriod ε = ε by
      ring, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, neg_eq_neg_one_mul R, mul_pow,
      pow_succ R n, sub_self, zero_add,
      show (-1) ^ n * (R ^ n * R) * Real.sin (Real.arctan (Real.sinh ε / Real.cosh ε)) =
        (-1) ^ n * R ^ n * (R * Real.sin (Real.arctan (Real.sinh ε / Real.cosh ε))) by ring, htrig]
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr (by linarith) h).elim,
      neg_eq_neg_one_mul R, mul_pow, pow_succ R n]; ring

/-- At $t = 0$, `zeroDelaySharpnessSol ε 0 = 0` for every $\varepsilon \ge 0$. -/
@[simp, grind =]
theorem zeroDelaySharpnessSol_zero {ε : ℝ} (hε : 0 ≤ ε) : zeroDelaySharpnessSol ε 0 = 0 := by
  simp [zeroDelaySharpnessSol, hε]

/-- At $t = 0$, `deriv (zeroDelaySharpnessSol ε) 0 = 1` for every $\varepsilon \ge 0$. -/
theorem deriv_zeroDelaySharpnessSol_zero {ε : ℝ} (hε : 0 ≤ ε) :
    deriv (zeroDelaySharpnessSol ε) 0 = 1 := by
  obtain ⟨hp0, hpA, hd0, hdA⟩ := zeroDelayProfile_endpoints hε
  have hd := hasDerivAt_floquetLift (zeroDelaySharpnessPeriod_pos hε) Real.hasDerivAt_sinh
    (hasDerivAt_zeroDelayProfile ε) Real.sinh_zero hp0 hpA (by simp [hd0]) hdA 0
  rw [zeroDelaySol_eq_floquetLift, hd.deriv]; simp [floquetLift, hd0]

/-- For $\varepsilon \ge 0$, `zeroDelaySharpnessSol ε` solves $x''(t) + p_\varepsilon(t) x(t) = 0$
on $[0, +\infty)$ in the Carathéodory sense with zero delay. -/
theorem zeroDelaySharpnessSol_isDelayEqSolFrom {ε : ℝ} (hε : 0 ≤ ε) :
    IsDelayEqSolFrom (zeroDelaySharpnessCoeff ε) (fun _ ↦ 0) (zeroDelaySharpnessSol ε) 0 := by
  let A := zeroDelaySharpnessPeriod ε
  let R := Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2)
  let θ := Real.arctan (Real.sinh ε / Real.cosh ε)
  have hA : 0 < A := zeroDelaySharpnessPeriod_pos hε
  obtain ⟨hp0, hpA, hd0, hdA⟩ := zeroDelayProfile_endpoints hε
  have hac_φ' : AbsolutelyContinuousOnInterval (zeroDelayProfileDeriv ε) 0 A :=
    ac_ite_le (fun _ _ _ ↦ Real.contDiff_cosh.contDiffOn.absolutelyContinuousOnInterval)
      (fun _ _ _ ↦ (by fun_prop : ContDiff ℝ 1 fun u ↦ R * Real.cos (u - ε + θ))
        |>.contDiffOn.absolutelyContinuousOnInterval)
      (by rw [sub_self, zero_add]; exact (zeroDelay_amp_trig ε).2.symm) 0 A hA.le
  rw [zeroDelaySol_eq_floquetLift]
  refine isDelayEqSolFrom_floquetLift hA (memLp_periodic_sign A ε) (memLp_top_const 0)
    (fun _ ↦ le_rfl) Real.hasDerivAt_sinh Real.contDiff_cosh (hasDerivAt_zeroDelayProfile ε)
    hac_φ' Real.sinh_zero hp0 hpA (by simp [hd0]) hdA fun n ↦ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ (n : ℝ) * A + ε)]
    with t ht hne
  have hfl : ⌊t / A⌋₊ = n := nat_floor_div_eq_of_mem_Ico hA ⟨ht.1.le, ht.2⟩
  have ht0 : ¬ t < 0 := not_lt.mpr ((mul_nonneg (Nat.cast_nonneg n) hA.le).trans ht.1.le)
  rw [← zeroDelaySol_eq_floquetLift, sub_zero]
  let u := t - (n : ℝ) * A
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hu : u < ε := by dsimp [u]; linarith
    have hp_t : zeroDelaySharpnessCoeff ε t = -1 := by
      dsimp only [zeroDelaySharpnessCoeff]
      rw [ite_eq_right_iff.mpr fun h ↦ (ht0 h).elim, hfl,
        ite_eq_left_iff.mpr fun h ↦ (h hu.le).elim]
    refine ⟨Real.sinh u, (Real.hasDerivAt_cosh u).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Iio_mem_nhds hu] with s hs
      dsimp only [zeroDelayProfileDeriv]; exact ite_eq_left_iff.mpr fun h ↦ (h hs.le).elim
    · rw [hp_t, zeroDelaySharpnessSol_of_mem_Icc_left hε n ⟨ht.1.le, hlt.le⟩]; dsimp [u, R]; ring
  · have hu : ε < u := by dsimp [u]; linarith
    have hp_t : zeroDelaySharpnessCoeff ε t = 1 := by
      dsimp only [zeroDelaySharpnessCoeff]
      rw [ite_eq_right_iff.mpr fun h ↦ (ht0 h).elim, hfl,
        ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu h).elim]
    refine ⟨-R * Real.sin (u - ε + θ), (((((hasDerivAt_id u).sub_const ε).add_const θ).cos.const_mul
      R).congr_deriv (by dsimp only [id]; ring)).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Ioi_mem_nhds hu] with s hs
      dsimp only [zeroDelayProfileDeriv, R, θ]
      exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs h).elim
    · rw [hp_t, zeroDelaySharpnessSol_of_mem_Icc_right hε n ⟨hgt.le, ht.2.le⟩]
      dsimp [u, R, θ]; rw [neg_eq_neg_one_mul R, mul_pow, pow_succ R n]; ring

/-- For $\varepsilon \ge 0$ and every $n \in \mathbb{N}$, $[nA(\varepsilon), (n + 1)A(\varepsilon)]$
is a semicycle of `zeroDelaySharpnessSol ε` from $0$. -/
theorem zeroDelaySharpnessSol_isSemicycleFrom {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    IsSemicycleFrom (zeroDelaySharpnessSol ε) 0
      ((n : ℝ) * zeroDelaySharpnessPeriod ε) (((n + 1 : ℕ) : ℝ) * zeroDelaySharpnessPeriod ε) := by
  have hR : 0 < Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hp0, hpA, _, _⟩ := zeroDelayProfile_endpoints hε
  rw [zeroDelaySol_eq_floquetLift]
  refine isSemicycleFrom_floquetLift (zeroDelaySharpnessPeriod_pos hε) (neg_ne_zero.mpr hR.ne')
    hp0 hpA (fun u hu ↦ ?_) n
  simp only [zeroDelayProfile]; split_ifs with hle
  · exact (Real.sinh_pos_iff.mpr hu.1).ne'
  · have hθ0 : 0 ≤ Real.arctan (Real.sinh ε / Real.cosh ε) :=
      Real.arctan_nonneg.mpr (div_nonneg (Real.sinh_nonneg_iff.mpr hε) (Real.cosh_pos ε).le)
    exact mul_ne_zero hR.ne' (Real.sin_pos_of_mem_Ioo
      ⟨by linarith [not_le.mp hle], by linarith [hu.2, zeroDelaySharpnessPeriod_def ε]⟩).ne'

/-- For $\varepsilon \ge 0$, `zeroDelaySharpnessSol ε` is oscillatory from $0$. -/
theorem isOscillatoryFrom_zeroDelaySharpnessSol {ε : ℝ} (hε : 0 ≤ ε) :
    IsOscillatoryFrom (zeroDelaySharpnessSol ε) 0 :=
  isOscillatoryFrom_zero_of_period_zeros (zeroDelaySharpnessPeriod_pos hε) fun n ↦
    (zeroDelaySharpnessSol_isSemicycleFrom hε n).eq_zero_left

private lemma abs_zeroDelaySharpnessSol_peak {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    (n : ℝ) * zeroDelaySharpnessPeriod ε ≤
        ((n + 1 : ℕ) : ℝ) * zeroDelaySharpnessPeriod ε - Real.pi / 2 ∧
      |zeroDelaySharpnessSol ε (((n + 1 : ℕ) : ℝ) * zeroDelaySharpnessPeriod ε - Real.pi / 2)| =
        (Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2)) ^ (n + 1) := by
  let A := zeroDelaySharpnessPeriod ε
  have hmem : ((n + 1 : ℕ) : ℝ) * A - Real.pi / 2 ∈ Icc ((n : ℝ) * A + ε) (((n + 1 : ℕ) : ℝ) * A) :=
    ⟨by dsimp [A, zeroDelaySharpnessPeriod]; push_cast
        linarith [Real.arctan_lt_pi_div_two (Real.sinh ε / Real.cosh ε)],
     by linarith [Real.pi_pos]⟩
  refine ⟨by linarith [hmem.1], ?_⟩
  rw [zeroDelaySharpnessSol_of_mem_Icc_right hε n hmem,
    show ((n + 1 : ℕ) : ℝ) * A - Real.pi / 2 - (n : ℝ) * A - ε +
      Real.arctan (Real.sinh ε / Real.cosh ε) = Real.pi / 2 by
        dsimp [A, zeroDelaySharpnessPeriod]; push_cast; ring,
    Real.sin_pi_div_two, mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]

/-- At the critical period $\varepsilon = 0$ ($A = \pi$), `zeroDelaySharpnessSol 0` does not tend to
$0$ as $t \to +\infty$. -/
theorem not_tendsto_zeroDelaySharpnessSol_zero :
    ¬ Tendsto (zeroDelaySharpnessSol 0) atTop (𝓝 0) :=
  not_tendsto_atTop_zero_of_peaks fun N ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (N / Real.pi)
    obtain ⟨hle, habs⟩ := abs_zeroDelaySharpnessSol_peak (ε := 0) le_rfl n
    rw [zeroDelaySharpnessPeriod_zero] at hle habs
    exact ⟨_, ((div_lt_iff₀ Real.pi_pos).mp hn).le.trans hle, by rw [habs]; simp⟩

/-- For $\varepsilon > 0$ ($A(\varepsilon) > \pi$), `zeroDelaySharpnessSol ε` is unbounded on
$[0, +\infty)$. -/
theorem unbounded_zeroDelaySharpnessSol_of_pos {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ t ≥ 0, M < |zeroDelaySharpnessSol ε t| := by
  have hR : 1 < Real.sqrt (Real.sinh ε ^ 2 + Real.cosh ε ^ 2) := (Real.lt_sqrt zero_le_one).mpr
    (by nlinarith [Real.sinh_pos_iff.mpr hε, Real.one_lt_cosh.mpr hε.ne'])
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hR).eventually_gt_atTop M).exists
  obtain ⟨hle, habs⟩ := abs_zeroDelaySharpnessSol_peak hε.le n
  exact ⟨_, (mul_nonneg (Nat.cast_nonneg n) (zeroDelaySharpnessPeriod_pos hε.le).le).trans hle,
    by rw [habs]; exact hn.trans_le (pow_le_pow_right₀ hR.le n.le_succ)⟩

/-! ### Large-delay sharpness family: literal indexing disproof and `[nB, (n + 1)B]` repair -/

/-- Semicycle period $B(\varepsilon) = 2\sqrt{2} + 2\varepsilon$ for the large-delay sharpness
family. -/
noncomputable def largeDelaySharpnessPeriod (ε : ℝ) : ℝ := 2 * Real.sqrt 2 + 2 * ε

/-- Explicit formula for `largeDelaySharpnessPeriod`. -/
theorem largeDelaySharpnessPeriod_def (ε : ℝ) :
    largeDelaySharpnessPeriod ε = 2 * Real.sqrt 2 + 2 * ε := by rfl

/-- At $\varepsilon = 0$, the large-delay sharpness period equals $2\sqrt{2}$. -/
@[simp, grind =]
theorem largeDelaySharpnessPeriod_zero : largeDelaySharpnessPeriod 0 = 2 * Real.sqrt 2 := by
  simp [largeDelaySharpnessPeriod]

private lemma largeDelaySharpnessPeriod_pos {ε : ℝ} (hε : 0 ≤ ε) :
    0 < largeDelaySharpnessPeriod ε := by
  linarith [Real.sqrt_pos.mpr (zero_lt_two : (0 : ℝ) < 2), largeDelaySharpnessPeriod_def ε]

/-- Disproof on genuine Carathéodory solution and semicycle carriers of the literal
$[2nB, (2n + 1)B]$ interval indexing: for every $\varepsilon \ge 0$ and
$B = 2\sqrt{2} + 2\varepsilon$, no solution `IsDelayEqSolFrom p τ y 0` can simultaneously satisfy
the $n = 0$ terminal piece on $[\sqrt{2} + 2\varepsilon, B]$, the semicycle condition on $[B, 2B]$,
and the literal $n = 1$ initial piece on $[2B, 2B + \sqrt{2}]$. -/
theorem largeDelayLiteralIndexing_counterexample {ε : ℝ} (hε : 0 ≤ ε) :
    let B := largeDelaySharpnessPeriod ε
    ¬ ∃ p τ y : ℝ → ℝ,
      IsDelayEqSolFrom p τ y 0 ∧
      IsSemicycleFrom y 0 B (2 * B) ∧
      (∀ t ∈ Icc (Real.sqrt 2 + 2 * ε) B,
        y t = (1 + ε ^ 2) * (1 - (t - (Real.sqrt 2 + 2 * ε)) ^ 2 / 2)) ∧
      (∀ t ∈ Icc (2 * B) (2 * B + Real.sqrt 2),
        p t = -1 ∧ τ t = t - (2 * B - Real.sqrt 2)) ∧
      (∀ t ∈ Icc (2 * B) (2 * B + Real.sqrt 2),
        y t = -(1 + ε ^ 2) * (1 - (Real.sqrt 2 - (t - 2 * B)) ^ 2 / 2)) := by
  intro B ⟨p, τ, y, hsol, hsemi, hy0_end, hpτ1, hy1_start⟩
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hB : 0 < B := largeDelaySharpnessPeriod_pos hε
  let s₀ := 0 - maxDelay τ 0
  have hs₀ : s₀ ≤ 0 := by
    dsimp [s₀]; linarith [maxDelay_nonneg hsol.memLp_delay hsol.delay_nonneg 0]
  have hdB_sol : HasDerivAt y (deriv y B) B :=
    (hsol.hasDerivAt_of_gt (hs₀.trans_lt hB)).congr_deriv
      (hsol.derivWithin_eq_deriv_of_gt (hs₀.trans_lt hB))
  have hq₀_deriv : HasDerivAt (fun t ↦ (1 + ε ^ 2) * (1 - (t - (Real.sqrt 2 + 2 * ε)) ^ 2 / 2))
      (-(1 + ε ^ 2) * Real.sqrt 2) B :=
    (((((hasDerivAt_id B).sub_const (Real.sqrt 2 + 2 * ε)).fun_pow 2).div_const 2)
      |>.const_sub 1).const_mul (1 + ε ^ 2) |>.congr_deriv
        (by dsimp only [id, B, largeDelaySharpnessPeriod]; ring)
  have hlt_left : Real.sqrt 2 + 2 * ε < B := by dsimp [B, largeDelaySharpnessPeriod]; linarith
  have huniq := uniqueDiffOn_Icc hlt_left B ⟨hlt_left.le, le_rfl⟩
  have hdB_neg : deriv y B < 0 := by
    rw [(hdB_sol.hasDerivWithinAt.derivWithin huniq).symm.trans
      ((hq₀_deriv.hasDerivWithinAt.congr hy0_end (hy0_end B ⟨hlt_left.le, le_rfl⟩)).derivWithin
        huniq)]; nlinarith
  have hdB' : HasDerivWithinAt y (deriv y B) (Ioi B) B :=
    (hdB_sol.deriv ▸ hdB_sol).hasDerivWithinAt
  have hev : ∀ᶠ t in 𝓝[>] B, slope y B t < 0 :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : B ∉ Ioi B)).mp hdB' (Iio_mem_nhds hdB_neg)
  obtain ⟨t₁, hsl₀, ht₁⟩ := (hev.and (Ioo_mem_nhdsGT (by linarith : B < 2 * B))).exists
  have hsl : (t₁ - B)⁻¹ * (y t₁ - y B) < 0 := by simpa [slope_def_field, div_eq_inv_mul] using hsl₀
  rw [hsemi.eq_zero_left, sub_zero] at hsl
  have hy_neg_Ioo : ∀ t ∈ Ioo B (2 * B), y t < 0 :=
    (hsemi.pos_or_neg (hsol.continuousOn.mono fun _ hu ↦ hs₀.trans (hB.le.trans hu.1))).elim
      (fun hpos ↦ by linarith [hpos t₁ ht₁,
        neg_of_mul_neg_right hsl (inv_nonneg.mpr (by linarith [ht₁.1]))]) id
  have hy_del_neg : y (2 * B - Real.sqrt 2) < 0 :=
    hy_neg_Ioo _ ⟨by dsimp [B, largeDelaySharpnessPeriod]; linarith, by linarith⟩
  obtain ⟨t₀, ht₀, hd_dde⟩ := exists_mem_Ioo_of_ae_Ici (by positivity)
    (by linarith : 2 * B < 2 * B + Real.sqrt 2) hsol.ae_hasDerivAt
  let q₁' : ℝ → ℝ := fun u ↦ -(1 + ε ^ 2) * (Real.sqrt 2 - (u - 2 * B))
  have hdw_eq : derivWithin y (Ici s₀) =ᶠ[𝓝 t₀] q₁' := by
    filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with u hu
    rw [hsol.derivWithin_eq_deriv_of_gt (hs₀.trans_lt (by linarith [hu.1]))]
    have hq₁_d : HasDerivAt (fun r ↦ -(1 + ε ^ 2) * (1 - (Real.sqrt 2 - (r - 2 * B)) ^ 2 / 2))
        (q₁' u) u := ((((((hasDerivAt_const u (Real.sqrt 2)).fun_sub
          ((hasDerivAt_id' u).sub_const (2 * B))).fun_pow 2).div_const 2).const_sub 1).const_mul
            (-(1 + ε ^ 2))).congr_deriv (by dsimp only [q₁']; ring)
    refine (hq₁_d.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr using hy1_start r ⟨hr.1.le, hr.2.le⟩
  have hd_pos : HasDerivAt (derivWithin y (Ici s₀)) (1 + ε ^ 2) t₀ :=
    ((((hasDerivAt_const t₀ (Real.sqrt 2)).fun_sub ((hasDerivAt_id' t₀).sub_const (2 * B)))
      |>.const_mul (-(1 + ε ^ 2))).congr_deriv (by ring)).congr_of_eventuallyEq hdw_eq
  have h_eq : 1 + ε ^ 2 = -p t₀ * y (t₀ - τ t₀) := hd_pos.unique hd_dde
  obtain ⟨hp_t₀, hτ_t₀⟩ := hpτ1 t₀ ⟨ht₀.1.le, ht₀.2.le⟩
  rw [hp_t₀, show t₀ - τ t₀ = 2 * B - Real.sqrt 2 by rw [hτ_t₀]; ring, neg_neg, one_mul] at h_eq
  nlinarith

/-! ### Repaired `[nB, (n + 1)B]` large-delay sharpness family -/

/-- Sign-changing coefficient $p_\varepsilon(t) \in \{-1, 1\}$ of period $B(\varepsilon)$ on
$[0, +\infty)$ for the repaired large-delay sharpness family. -/
noncomputable def largeDelaySharpnessCoeff (ε t : ℝ) : ℝ :=
  if t < 0 then -1
  else if t - (⌊t / largeDelaySharpnessPeriod ε⌋₊ : ℝ) * largeDelaySharpnessPeriod ε ≤
    Real.sqrt 2 + ε then -1 else 1

/-- Explicit formula for `largeDelaySharpnessCoeff`. -/
theorem largeDelaySharpnessCoeff_def (ε t : ℝ) :
    largeDelaySharpnessCoeff ε t =
      if t < 0 then -1
      else if t - (⌊t / largeDelaySharpnessPeriod ε⌋₊ : ℝ) * largeDelaySharpnessPeriod ε ≤
        Real.sqrt 2 + ε then -1 else 1 := by rfl

/-- Piecewise-linear delay $\tau_\varepsilon(t) \ge 0$ of period $B(\varepsilon)$ on $[0, +\infty)$
for the repaired large-delay sharpness family, extended by $0$ on $(-\infty, 0)$. -/
noncomputable def largeDelaySharpnessDelay (ε t : ℝ) : ℝ :=
  if t < 0 then 0
  else
    let u := t - (⌊t / largeDelaySharpnessPeriod ε⌋₊ : ℝ) * largeDelaySharpnessPeriod ε
    if u ≤ Real.sqrt 2 then u + Real.sqrt 2
    else if u ≤ Real.sqrt 2 + 2 * ε then u - Real.sqrt 2
    else u - (Real.sqrt 2 + 2 * ε)

/-- Explicit formula for `largeDelaySharpnessDelay`. -/
theorem largeDelaySharpnessDelay_def (ε t : ℝ) :
    largeDelaySharpnessDelay ε t =
      if t < 0 then 0
      else
        let u := t - (⌊t / largeDelaySharpnessPeriod ε⌋₊ : ℝ) * largeDelaySharpnessPeriod ε
        if u ≤ Real.sqrt 2 then u + Real.sqrt 2
        else if u ≤ Real.sqrt 2 + 2 * ε then u - Real.sqrt 2
        else u - (Real.sqrt 2 + 2 * ε) := by rfl

/-- Explicit piecewise-quadratic oscillatory solution $y_\varepsilon(t)$ of
$y''(t) + p_\varepsilon(t) y(t - \tau_\varepsilon(t)) = 0$ with semicycles
$[nB(\varepsilon), (n + 1)B(\varepsilon)]$, extended $C^1$-smoothly by $\sqrt{2} t + t^2 / 2$ on
$(-\infty, 0)$. -/
noncomputable def largeDelaySharpnessSol (ε t : ℝ) : ℝ :=
  if t < 0 then Real.sqrt 2 * t + t ^ 2 / 2
  else
    let B := largeDelaySharpnessPeriod ε
    let n := ⌊t / B⌋₊
    let u := t - (n : ℝ) * B
    let c := (-(1 + ε ^ 2)) ^ n
    if u ≤ Real.sqrt 2 then c * (1 - (Real.sqrt 2 - u) ^ 2 / 2)
    else if u ≤ Real.sqrt 2 + ε then c * (1 + (u - Real.sqrt 2) ^ 2 / 2)
    else if u ≤ Real.sqrt 2 + 2 * ε then
      c * (1 + ε ^ 2 / 2 - (u - (Real.sqrt 2 + ε)) ^ 2 / 2 + ε * (u - (Real.sqrt 2 + ε)))
    else c * (1 + ε ^ 2) * (1 - (u - (Real.sqrt 2 + 2 * ε)) ^ 2 / 2)

/-- Explicit formula for `largeDelaySharpnessSol`. -/
theorem largeDelaySharpnessSol_def (ε t : ℝ) :
    largeDelaySharpnessSol ε t =
      if t < 0 then Real.sqrt 2 * t + t ^ 2 / 2
      else
        let B := largeDelaySharpnessPeriod ε
        let n := ⌊t / B⌋₊
        let u := t - (n : ℝ) * B
        let c := (-(1 + ε ^ 2)) ^ n
        if u ≤ Real.sqrt 2 then c * (1 - (Real.sqrt 2 - u) ^ 2 / 2)
        else if u ≤ Real.sqrt 2 + ε then c * (1 + (u - Real.sqrt 2) ^ 2 / 2)
        else if u ≤ Real.sqrt 2 + 2 * ε then
          c * (1 + ε ^ 2 / 2 - (u - (Real.sqrt 2 + ε)) ^ 2 / 2 + ε * (u - (Real.sqrt 2 + ε)))
        else c * (1 + ε ^ 2) * (1 - (u - (Real.sqrt 2 + 2 * ε)) ^ 2 / 2) := by rfl

private noncomputable def largeDelayProfile (ε u : ℝ) : ℝ :=
  if u ≤ Real.sqrt 2 then 1 - (Real.sqrt 2 - u) ^ 2 / 2
  else if u ≤ Real.sqrt 2 + ε then 1 + (u - Real.sqrt 2) ^ 2 / 2
  else if u ≤ Real.sqrt 2 + 2 * ε then
    1 + ε ^ 2 / 2 - (u - (Real.sqrt 2 + ε)) ^ 2 / 2 + ε * (u - (Real.sqrt 2 + ε))
  else (1 + ε ^ 2) * (1 - (u - (Real.sqrt 2 + 2 * ε)) ^ 2 / 2)

private noncomputable def largeDelayProfileDeriv (ε u : ℝ) : ℝ :=
  if u ≤ Real.sqrt 2 then Real.sqrt 2 - u
  else if u ≤ Real.sqrt 2 + ε then u - Real.sqrt 2
  else if u ≤ Real.sqrt 2 + 2 * ε then ε - (u - (Real.sqrt 2 + ε))
  else -(1 + ε ^ 2) * (u - (Real.sqrt 2 + 2 * ε))

private lemma largeDelaySol_eq_floquetLift (ε : ℝ) :
    largeDelaySharpnessSol ε = floquetLift (largeDelaySharpnessPeriod ε) (-(1 + ε ^ 2))
      (fun t ↦ Real.sqrt 2 * t + t ^ 2 / 2) (largeDelayProfile ε) := by
  ext t; simp only [largeDelaySharpnessSol, floquetLift, largeDelayProfile]
  split_ifs <;> ring

private lemma largeDelayProfile_endpoints {ε : ℝ} (hε : 0 ≤ ε) :
    largeDelayProfile ε 0 = 0 ∧ largeDelayProfile ε (largeDelaySharpnessPeriod ε) = 0 ∧
      largeDelayProfile ε (Real.sqrt 2) = 1 ∧
      largeDelayProfile ε (Real.sqrt 2 + 2 * ε) = 1 + ε ^ 2 ∧
      largeDelayProfileDeriv ε 0 = Real.sqrt 2 ∧
      largeDelayProfileDeriv ε (largeDelaySharpnessPeriod ε) =
        -(1 + ε ^ 2) * largeDelayProfileDeriv ε 0 := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let B := largeDelaySharpnessPeriod ε
  have hn1 : ¬ B ≤ Real.sqrt 2 := not_le.mpr (by dsimp [B, largeDelaySharpnessPeriod]; linarith)
  have hn2 : ¬ B ≤ Real.sqrt 2 + ε := not_le.mpr (by dsimp [B, largeDelaySharpnessPeriod]; linarith)
  have hn3 : ¬ B ≤ Real.sqrt 2 + 2 * ε :=
    not_le.mpr (by dsimp [B, largeDelaySharpnessPeriod]; linarith)
  have hsub : B - (Real.sqrt 2 + 2 * ε) = Real.sqrt 2 := by
    dsimp [B, largeDelaySharpnessPeriod]; ring
  have hp2 : largeDelayProfile ε (Real.sqrt 2 + 2 * ε) = 1 + ε ^ 2 := by
    rcases hε.eq_or_lt with rfl | hp
    · simp [largeDelayProfile]
    · simp only [largeDelayProfile, not_le.mpr (by linarith : Real.sqrt 2 < Real.sqrt 2 + 2 * ε),
        not_le.mpr (by linarith : Real.sqrt 2 + ε < Real.sqrt 2 + 2 * ε), le_rfl, ↓reduceIte]; ring
  exact ⟨by simp [largeDelayProfile, hsq2.le, hsq],
    by simp [largeDelayProfile, B, hn1, hn2, hn3, hsub, hsq], by simp [largeDelayProfile], hp2,
    by simp [largeDelayProfileDeriv, hsq2.le],
    by simp [largeDelayProfileDeriv, B, hn1, hn2, hn3, hsub, hsq2.le]⟩

private lemma hasDerivAt_largeDelayProfile {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    HasDerivAt (largeDelayProfile ε) (largeDelayProfileDeriv ε u) u := by
  have hd1 : ∀ s, HasDerivAt (fun r ↦ 1 - (Real.sqrt 2 - r) ^ 2 / 2) (Real.sqrt 2 - s) s :=
    fun s ↦ (((((hasDerivAt_const s (Real.sqrt 2)).fun_sub (hasDerivAt_id' s)).fun_pow 2)
      |>.div_const 2).const_sub 1).congr_deriv (by ring)
  have hd2 : ∀ s, HasDerivAt (fun r ↦ 1 + (r - Real.sqrt 2) ^ 2 / 2) (s - Real.sqrt 2) s :=
    fun s ↦ (((((hasDerivAt_id' s).sub_const (Real.sqrt 2)).fun_pow 2).div_const 2).const_add 1)
      |>.congr_deriv (by ring)
  have hd3 : ∀ s, HasDerivAt
      (fun r ↦ 1 + ε ^ 2 / 2 - (r - (Real.sqrt 2 + ε)) ^ 2 / 2 + ε * (r - (Real.sqrt 2 + ε)))
      (ε - (s - (Real.sqrt 2 + ε))) s := fun s ↦
    ((((((hasDerivAt_id' s).sub_const (Real.sqrt 2 + ε)).fun_pow 2).div_const 2)
      |>.const_sub (1 + ε ^ 2 / 2)).fun_add
        (((hasDerivAt_id' s).sub_const (Real.sqrt 2 + ε)).const_mul ε)).congr_deriv (by ring)
  have hd4 : ∀ s, HasDerivAt (fun r ↦ (1 + ε ^ 2) * (1 - (r - (Real.sqrt 2 + 2 * ε)) ^ 2 / 2))
      (-(1 + ε ^ 2) * (s - (Real.sqrt 2 + 2 * ε))) s :=
    fun s ↦ ((((((hasDerivAt_id' s).sub_const (Real.sqrt 2 + 2 * ε)).fun_pow 2).div_const 2)
      |>.const_sub 1).const_mul (1 + ε ^ 2)).congr_deriv (by ring)
  have h12 : Real.sqrt 2 ≤ Real.sqrt 2 + ε := by linarith
  have h23 : Real.sqrt 2 + ε ≤ Real.sqrt 2 + 2 * ε := by linarith
  have hd234 := hasDerivAt_ite_le (c := Real.sqrt 2 + ε) hd2
    (hasDerivAt_ite_le (c := Real.sqrt 2 + 2 * ε) hd3 hd4 (by ring) (by ring))
    (by rw [ite_eq_left_iff.mpr fun h ↦ (h h23).elim]; ring)
    (by rw [ite_eq_left_iff.mpr fun h ↦ (h h23).elim]; ring)
  exact hasDerivAt_ite_le (c := Real.sqrt 2) hd1 hd234
    (by rw [ite_eq_left_iff.mpr fun h ↦ (h h12).elim]; ring)
    (by rw [ite_eq_left_iff.mpr fun h ↦ (h h12).elim]) u

private lemma ac_largeDelayProfileDeriv {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ a b, a ≤ b → AbsolutelyContinuousOnInterval (largeDelayProfileDeriv ε) a b := by
  have hac_c1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : ∀ p q, p ≤ q →
      AbsolutelyContinuousOnInterval f p q :=
    fun _ _ _ ↦ hf.contDiffOn.absolutelyContinuousOnInterval
  have h12 : Real.sqrt 2 ≤ Real.sqrt 2 + ε := by linarith
  have h23 : Real.sqrt 2 + ε ≤ Real.sqrt 2 + 2 * ε := by linarith
  have hac234 := ac_ite_le (c := Real.sqrt 2 + ε)
    (hac_c1 (f := fun u ↦ u - Real.sqrt 2) (by fun_prop))
    (ac_ite_le (c := Real.sqrt 2 + 2 * ε)
      (hac_c1 (f := fun u ↦ ε - (u - (Real.sqrt 2 + ε))) (by fun_prop))
      (hac_c1 (f := fun u ↦ -(1 + ε ^ 2) * (u - (Real.sqrt 2 + 2 * ε))) (by fun_prop)) (by ring))
    (by rw [ite_eq_left_iff.mpr fun h ↦ (h h23).elim]; ring)
  exact ac_ite_le (c := Real.sqrt 2)
    (hac_c1 (f := fun u ↦ Real.sqrt 2 - u) (by fun_prop)) hac234
    (by rw [ite_eq_left_iff.mpr fun h ↦ (h h12).elim])

/-- Evaluation of `largeDelaySharpnessSol` on $[nB(\varepsilon), (n + 1)B(\varepsilon)]$ for
$\varepsilon \ge 0$. -/
theorem largeDelaySharpnessSol_of_mem_Icc {ε t : ℝ} (hε : 0 ≤ ε) (n : ℕ)
    (ht : t ∈ Icc ((n : ℝ) * largeDelaySharpnessPeriod ε)
      (((n + 1 : ℕ) : ℝ) * largeDelaySharpnessPeriod ε)) :
    let u := t - (n : ℝ) * largeDelaySharpnessPeriod ε
    let c := (-1 : ℝ) ^ n * (1 + ε ^ 2) ^ n
    largeDelaySharpnessSol ε t =
      if u ≤ Real.sqrt 2 then c * (1 - (Real.sqrt 2 - u) ^ 2 / 2)
      else if u ≤ Real.sqrt 2 + ε then c * (1 + (u - Real.sqrt 2) ^ 2 / 2)
      else if u ≤ Real.sqrt 2 + 2 * ε then
        c * (1 + ε ^ 2 / 2 - (u - (Real.sqrt 2 + ε)) ^ 2 / 2 + ε * (u - (Real.sqrt 2 + ε)))
      else (-1 : ℝ) ^ n * (1 + ε ^ 2) ^ (n + 1) * (1 - (u - (Real.sqrt 2 + 2 * ε)) ^ 2 / 2) := by
  obtain ⟨hp0, hpB, _, _, _, _⟩ := largeDelayProfile_endpoints hε
  dsimp only; rw [congrFun (largeDelaySol_eq_floquetLift ε) t,
    floquetLift_on_Icc (largeDelaySharpnessPeriod_pos hε) hp0 hpB n ht]
  dsimp only [largeDelayProfile]
  rw [neg_eq_neg_one_mul (1 + ε ^ 2), mul_pow, pow_succ (1 + ε ^ 2) n]
  split_ifs <;> ring

/-- Pointwise unit magnitude $|p_\varepsilon(t)| = 1$ for `largeDelaySharpnessCoeff`. -/
@[simp, grind =]
theorem abs_largeDelaySharpnessCoeff (ε t : ℝ) : |largeDelaySharpnessCoeff ε t| = 1 := by
  simp only [largeDelaySharpnessCoeff]; split_ifs <;> norm_num

/-- Essential supremum $\mathrm{ess\,sup}_{t \in \mathbb{R}} |p_\varepsilon(t)| = 1$ for
`largeDelaySharpnessCoeff`. -/
theorem essSup_abs_largeDelaySharpnessCoeff (ε : ℝ) :
    essSup (fun t ↦ |largeDelaySharpnessCoeff ε t|) volume = 1 := by
  simp [abs_largeDelaySharpnessCoeff, essSup_const']

/-- Upper bound $\mathrm{ess\,sup}_{t \in \mathbb{R}} |p_\varepsilon(t)| \le 1$ for
`largeDelaySharpnessCoeff`. -/
theorem essSup_abs_largeDelaySharpnessCoeff_le_one (ε : ℝ) :
    essSup (fun t ↦ |largeDelaySharpnessCoeff ε t|) volume ≤ 1 :=
  (essSup_abs_largeDelaySharpnessCoeff ε).le

private lemma largeDelaySharpnessDelay_bounds {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    0 ≤ largeDelaySharpnessDelay ε t ∧
      largeDelaySharpnessDelay ε t ≤ max (2 * Real.sqrt 2) (2 * ε) := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let B := largeDelaySharpnessPeriod ε
  have hB : 0 < B := largeDelaySharpnessPeriod_pos hε
  by_cases ht : t < 0
  · simp only [largeDelaySharpnessDelay, ht, ↓reduceIte]
    exact ⟨le_rfl, (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2).trans (le_max_left _ _)⟩
  · have ht0 : 0 ≤ t := not_lt.mp ht
    let u := t - (⌊t / B⌋₊ : ℝ) * B
    have hu0 : 0 ≤ u := sub_nonneg.mpr ((le_div_iff₀ hB).mp (Nat.floor_le (div_nonneg ht0 hB.le)))
    have huB : u < 2 * Real.sqrt 2 + 2 * ε := by
      have hlt := (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one (t / B))
      dsimp [u, B, largeDelaySharpnessPeriod] at hlt ⊢; linarith
    dsimp only [largeDelaySharpnessDelay]
    rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
    change 0 ≤ (if u ≤ Real.sqrt 2 then u + Real.sqrt 2 else if u ≤ Real.sqrt 2 + 2 * ε then
        u - Real.sqrt 2 else u - (Real.sqrt 2 + 2 * ε)) ∧
      (if u ≤ Real.sqrt 2 then u + Real.sqrt 2 else if u ≤ Real.sqrt 2 + 2 * ε then
        u - Real.sqrt 2 else u - (Real.sqrt 2 + 2 * ε)) ≤ max (2 * Real.sqrt 2) (2 * ε)
    split_ifs <;> exact ⟨by linarith,
      by first | exact (by linarith : _ ≤ 2 * Real.sqrt 2).trans (le_max_left _ _)
               | exact (by linarith : _ ≤ 2 * ε).trans (le_max_right _ _)⟩

private lemma memLp_largeDelaySharpnessDelay {ε : ℝ} (hε : 0 ≤ ε) :
    MemLp (largeDelaySharpnessDelay ε) ⊤ volume := by
  have hmu := measurable_localCoord (largeDelaySharpnessPeriod ε)
  exact memLp_top_of_bound
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite (measurableSet_le hmu measurable_const) (hmu.add_const _)
        (Measurable.ite (measurableSet_le hmu measurable_const) (hmu.sub_const _)
          (hmu.sub_const _)))).aestronglyMeasurable
    (max (2 * Real.sqrt 2) (2 * ε)) (.of_forall fun t ↦ by
      obtain ⟨h0, hle⟩ := largeDelaySharpnessDelay_bounds hε t
      rwa [Real.norm_eq_abs, abs_of_nonneg h0])

/-- For $\varepsilon \ge 0$, the tail maximum delay `maxDelay (largeDelaySharpnessDelay ε) 0`
equals $\max(2\sqrt{2}, 2\varepsilon)$. -/
theorem maxDelay_largeDelaySharpnessDelay {ε : ℝ} (hε : 0 ≤ ε) :
    maxDelay (largeDelaySharpnessDelay ε) 0 = max (2 * Real.sqrt 2) (2 * ε) := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let B := largeDelaySharpnessPeriod ε
  have hB : 0 < B := largeDelaySharpnessPeriod_pos hε
  have hlp := memLp_largeDelaySharpnessDelay hε
  have hnn : ∀ t, 0 ≤ largeDelaySharpnessDelay ε t :=
    fun t ↦ (largeDelaySharpnessDelay_bounds hε t).1
  refine le_antisymm ((maxDelay_le_iff hlp hnn (by positivity)).mpr
    (.of_forall fun t ↦ (largeDelaySharpnessDelay_bounds hε t).2)) (max_le ?_ ?_)
  · by_contra! hlt
    let a := max 0 (maxDelay (largeDelaySharpnessDelay ε) 0 - Real.sqrt 2)
    obtain ⟨t, ht, hle⟩ := exists_mem_Ioo_of_ae_Ici (a := a) (b := Real.sqrt 2)
      (le_max_left _ _) (max_lt hsq2 (by linarith)) (ae_le_maxDelay hlp 0)
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht.1.le
    have hfl : ⌊t / B⌋₊ = 0 := nat_floor_div_eq_of_mem_Ico hB
      ⟨by simp [ht0], by dsimp [B, largeDelaySharpnessPeriod]; push_cast; linarith [ht.2]⟩
    have hval : largeDelaySharpnessDelay ε t = t + Real.sqrt 2 := by
      simp [largeDelaySharpnessDelay, B, not_lt.mpr ht0, hfl, ht.2.le]
    linarith [show maxDelay (largeDelaySharpnessDelay ε) 0 - Real.sqrt 2 < t from
      (le_max_right 0 (maxDelay (largeDelaySharpnessDelay ε) 0 - Real.sqrt 2)).trans_lt ht.1]
  · rcases hε.eq_or_lt with rfl | hε_pos
    · simpa using maxDelay_nonneg hlp hnn 0
    · by_contra! hlt
      let m₀ := max 0 (maxDelay (largeDelaySharpnessDelay ε) 0)
      have hm₀_nn : 0 ≤ m₀ := le_max_left 0 _
      obtain ⟨t, ht, hle⟩ := exists_mem_Ioo_of_ae_Ici (a := Real.sqrt 2 + m₀)
        (b := Real.sqrt 2 + 2 * ε) (by positivity)
        (by linarith [max_lt (by positivity : 0 < 2 * ε) hlt]) (ae_le_maxDelay hlp 0)
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hfl : ⌊t / B⌋₊ = 0 := nat_floor_div_eq_of_mem_Ico hB
        ⟨by simp [ht0], by dsimp [B, largeDelaySharpnessPeriod]; push_cast; linarith [ht.2]⟩
      have hval : largeDelaySharpnessDelay ε t = t - Real.sqrt 2 := by
        simp [largeDelaySharpnessDelay, B, not_lt.mpr ht0, hfl,
          not_le.mpr (by linarith [ht.1] : Real.sqrt 2 < t), ht.2.le]
      linarith [show maxDelay (largeDelaySharpnessDelay ε) 0 ≤ m₀ from
        le_max_right 0 (maxDelay (largeDelaySharpnessDelay ε) 0), ht.1]

/-- For $0 \le \varepsilon \le \sqrt{2}$, `maxDelay (largeDelaySharpnessDelay ε) 0` equals
$2\sqrt{2}$. -/
theorem maxDelay_largeDelaySharpnessDelay_of_le_sqrt_two {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ Real.sqrt 2) : maxDelay (largeDelaySharpnessDelay ε) 0 = 2 * Real.sqrt 2 := by
  rw [maxDelay_largeDelaySharpnessDelay hε0, max_eq_left (by linarith)]

/-- History evaluation `largeDelaySharpnessSol ε (-√2) = -1`. -/
@[simp, grind =]
theorem largeDelaySharpnessSol_neg_sqrt_two (ε : ℝ) :
    largeDelaySharpnessSol ε (-Real.sqrt 2) = -1 := by
  have hlt : -Real.sqrt 2 < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr zero_lt_two)
  simp only [largeDelaySharpnessSol, hlt, ↓reduceIte, neg_sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_neg,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- Initial position `largeDelaySharpnessSol ε 0 = 0`. -/
@[simp, grind =]
theorem largeDelaySharpnessSol_zero (ε : ℝ) : largeDelaySharpnessSol ε 0 = 0 := by
  dsimp only [largeDelaySharpnessSol]
  rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr le_rfl h).elim]
  simp [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Initial velocity `deriv (largeDelaySharpnessSol ε) 0 = √2` for $\varepsilon \ge 0$. -/
theorem deriv_largeDelaySharpnessSol_zero {ε : ℝ} (hε : 0 ≤ ε) :
    deriv (largeDelaySharpnessSol ε) 0 = Real.sqrt 2 := by
  obtain ⟨hp0, hpB, _, _, hd0, hdB⟩ := largeDelayProfile_endpoints hε
  have hh : ∀ t, HasDerivAt (fun s ↦ Real.sqrt 2 * s + s ^ 2 / 2) (Real.sqrt 2 + t) t := fun t ↦
    (((hasDerivAt_id t).const_mul (Real.sqrt 2)).add
      (((hasDerivAt_id t).fun_pow 2).div_const 2)).congr_deriv (by dsimp only [id]; ring)
  have hd := hasDerivAt_floquetLift (largeDelaySharpnessPeriod_pos hε) hh
    (hasDerivAt_largeDelayProfile hε) (by norm_num) hp0 hpB (by simp [hd0]) hdB 0
  rw [largeDelaySol_eq_floquetLift, hd.deriv]; simp [floquetLift, hd0]

/-- For $\varepsilon \ge 0$, `largeDelaySharpnessSol ε` solves
$y''(t) + p_\varepsilon(t) y(t - \tau_\varepsilon(t)) = 0$ on $[0, +\infty)$ in the Carathéodory
sense. -/
theorem largeDelaySharpnessSol_isDelayEqSolFrom {ε : ℝ} (hε : 0 ≤ ε) :
    IsDelayEqSolFrom (largeDelaySharpnessCoeff ε) (largeDelaySharpnessDelay ε)
      (largeDelaySharpnessSol ε) 0 := by
  let B := largeDelaySharpnessPeriod ε
  have hB : 0 < B := largeDelaySharpnessPeriod_pos hε
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  obtain ⟨hp0, hpB, hp1, hp2, hd0, hdB⟩ := largeDelayProfile_endpoints hε
  have hh : ∀ t, HasDerivAt (fun s ↦ Real.sqrt 2 * s + s ^ 2 / 2) (Real.sqrt 2 + t) t := fun t ↦
    (((hasDerivAt_id t).const_mul (Real.sqrt 2)).add
      (((hasDerivAt_id t).fun_pow 2).div_const 2)).congr_deriv (by dsimp only [id]; ring)
  rw [largeDelaySol_eq_floquetLift]
  refine isDelayEqSolFrom_floquetLift hB (memLp_periodic_sign B (Real.sqrt 2 + ε))
    (memLp_largeDelaySharpnessDelay hε) (fun t ↦ (largeDelaySharpnessDelay_bounds hε t).1) hh
    (by fun_prop) (hasDerivAt_largeDelayProfile hε) (ac_largeDelayProfileDeriv hε 0 B hB.le)
    (by norm_num) hp0 hpB (by simp [hd0]) hdB fun n ↦ ?_
  let c₀ := (n : ℝ) * B
  let q := -(1 + ε ^ 2)
  have hne (r : ℝ) : ∀ᵐ t : ℝ, t ≠ r := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae
    (((hne (c₀ + Real.sqrt 2)).and (hne (c₀ + Real.sqrt 2 + ε))).and
      (hne (c₀ + Real.sqrt 2 + 2 * ε)))] with t ht ⟨⟨ht1, ht2⟩, ht3⟩
  have hfl : ⌊t / B⌋₊ = n := nat_floor_div_eq_of_mem_Ico hB ⟨ht.1.le, ht.2⟩
  have ht0 : ¬ t < 0 := not_lt.mpr ((mul_nonneg (Nat.cast_nonneg n) hB.le).trans ht.1.le)
  let u := t - c₀
  have hτ_u : largeDelaySharpnessDelay ε t = if u ≤ Real.sqrt 2 then u + Real.sqrt 2
      else if u ≤ Real.sqrt 2 + 2 * ε then u - Real.sqrt 2 else u - (Real.sqrt 2 + 2 * ε) := by
    dsimp only [largeDelaySharpnessDelay]; rw [ite_eq_right_iff.mpr fun h ↦ (ht0 h).elim, hfl]
  have hp_neg (hu_le : u ≤ Real.sqrt 2 + ε) : largeDelaySharpnessCoeff ε t = -1 := by
    dsimp only [largeDelaySharpnessCoeff]
    rw [ite_eq_right_iff.mpr fun h ↦ (ht0 h).elim, hfl, ite_eq_left_iff.mpr fun h ↦ (h hu_le).elim]
  have hp_pos (hu_gt : Real.sqrt 2 + ε < u) : largeDelaySharpnessCoeff ε t = 1 := by
    dsimp only [largeDelaySharpnessCoeff]
    rw [ite_eq_right_iff.mpr fun h ↦ (ht0 h).elim, hfl,
      ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu_gt h).elim]
  rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
  · have hu1 : u < Real.sqrt 2 := by dsimp [u]; linarith
    have hτ_t : t - largeDelaySharpnessDelay ε t = c₀ - Real.sqrt 2 := by
      rw [hτ_u, ite_eq_left_iff.mpr fun h ↦ (h hu1.le).elim]; dsimp [u]; ring
    have hy_del : floquetLift B q (fun s ↦ Real.sqrt 2 * s + s ^ 2 / 2) (largeDelayProfile ε)
        (c₀ - Real.sqrt 2) = -(q ^ n) := by
      rcases n with _ | m
      · rw [← congrFun (largeDelaySol_eq_floquetLift ε)]; simp [c₀]
      · have hm_eq : c₀ - Real.sqrt 2 = (m : ℝ) * B + (Real.sqrt 2 + 2 * ε) := by
          dsimp [c₀, B, largeDelaySharpnessPeriod]; push_cast; ring
        rw [floquetLift_on_Icc hB hp0 hpB m ⟨by rw [hm_eq]; linarith,
          by rw [hm_eq]; dsimp [B, largeDelaySharpnessPeriod]; push_cast; linarith⟩,
          show c₀ - Real.sqrt 2 - (m : ℝ) * B = Real.sqrt 2 + 2 * ε by rw [hm_eq]; ring, hp2]
        dsimp [q]; rw [pow_succ]; ring
    refine ⟨-1, (((hasDerivAt_const u (Real.sqrt 2)).sub (hasDerivAt_id u)).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_, by rw [hp_neg (by linarith), hτ_t, hy_del]; ring⟩
    filter_upwards [Iio_mem_nhds hu1] with s hs
    dsimp only [largeDelayProfileDeriv]; exact ite_eq_left_iff.mpr fun h ↦ (h hs.le).elim
  · have hy_c₁ : floquetLift B q (fun s ↦ Real.sqrt 2 * s + s ^ 2 / 2) (largeDelayProfile ε)
        (c₀ + Real.sqrt 2) = q ^ n := by
      rw [floquetLift_on_Icc hB hp0 hpB n
        ⟨by linarith, by dsimp [c₀, B, largeDelaySharpnessPeriod]; push_cast; linarith⟩,
        add_sub_cancel_left, hp1, mul_one]
    have hu_gt1 : Real.sqrt 2 < u := by dsimp [u]; linarith
    rcases lt_or_gt_of_ne ht2 with hlt2 | hgt2
    · have hu_lt2 : u < Real.sqrt 2 + ε := by dsimp [u]; linarith
      have hτ_t : t - largeDelaySharpnessDelay ε t = c₀ + Real.sqrt 2 := by
        rw [hτ_u, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu_gt1 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h (by linarith)).elim]; dsimp [u]; ring
      refine ⟨1, ((hasDerivAt_id u).sub_const (Real.sqrt 2)).congr_of_eventuallyEq ?_,
        by rw [hp_neg hu_lt2.le, hτ_t, hy_c₁]; ring⟩
      filter_upwards [Ioo_mem_nhds hu_gt1 hu_lt2] with s hs
      simp [largeDelayProfileDeriv, not_le.mpr hs.1, hs.2.le]
    · have hu_gt2 : Real.sqrt 2 + ε < u := by dsimp [u]; linarith
      rcases lt_or_gt_of_ne ht3 with hlt3 | hgt3
      · have hu_lt3 : u < Real.sqrt 2 + 2 * ε := by dsimp [u]; linarith
        have hτ_t : t - largeDelaySharpnessDelay ε t = c₀ + Real.sqrt 2 := by
          rw [hτ_u, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu_gt1 h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hu_lt3.le).elim]; dsimp [u]; ring
        refine ⟨-1, (((hasDerivAt_const u ε).sub
          ((hasDerivAt_id u).sub_const (Real.sqrt 2 + ε))).congr_deriv
            (by ring)).congr_of_eventuallyEq ?_, by rw [hp_pos hu_gt2, hτ_t, hy_c₁]; ring⟩
        filter_upwards [Ioo_mem_nhds hu_gt2 hu_lt3] with s hs
        simp [largeDelayProfileDeriv, not_le.mpr (by linarith [hs.1] : Real.sqrt 2 < s),
          not_le.mpr hs.1, hs.2.le]
      · have hu_gt3 : Real.sqrt 2 + 2 * ε < u := by dsimp [u]; linarith
        have hτ_t : t - largeDelaySharpnessDelay ε t = c₀ + Real.sqrt 2 + 2 * ε := by
          rw [hτ_u, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu_gt1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu_gt3 h).elim]; dsimp [u]; ring
        have hy_c₃ : floquetLift B q (fun s ↦ Real.sqrt 2 * s + s ^ 2 / 2) (largeDelayProfile ε)
            (c₀ + Real.sqrt 2 + 2 * ε) = q ^ n * (1 + ε ^ 2) := by
          rw [floquetLift_on_Icc hB hp0 hpB n
            ⟨by linarith, by dsimp [c₀, B, largeDelaySharpnessPeriod]; push_cast; linarith⟩,
            show c₀ + Real.sqrt 2 + 2 * ε - (n : ℝ) * B = Real.sqrt 2 + 2 * ε by dsimp [c₀]; ring,
            hp2]
        refine ⟨-(1 + ε ^ 2), ((((hasDerivAt_id' u).sub_const (Real.sqrt 2 + 2 * ε)).const_mul
          (-(1 + ε ^ 2))).congr_deriv (by ring)).congr_of_eventuallyEq ?_,
            by rw [hp_pos hu_gt2, hτ_t, hy_c₃]; ring⟩
        filter_upwards [Ioi_mem_nhds hu_gt3] with s hs
        simp [largeDelayProfileDeriv,
          not_le.mpr (by linarith [mem_Ioi.mp hs] : Real.sqrt 2 < s),
          not_le.mpr (by linarith [mem_Ioi.mp hs] : Real.sqrt 2 + ε < s),
          not_le.mpr (by linarith [mem_Ioi.mp hs] : Real.sqrt 2 + 2 * ε < s)]

/-- For $\varepsilon \ge 0$ and every $n \in \mathbb{N}$,
$[nB(\varepsilon), (n + 1)B(\varepsilon)]$ is a semicycle of `largeDelaySharpnessSol ε` from
$0$. -/
theorem largeDelaySharpnessSol_isSemicycleFrom {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    IsSemicycleFrom (largeDelaySharpnessSol ε) 0
      ((n : ℝ) * largeDelaySharpnessPeriod ε)
      (((n + 1 : ℕ) : ℝ) * largeDelaySharpnessPeriod ε) := by
  let B := largeDelaySharpnessPeriod ε
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hp0, hpB, _, _, _, _⟩ := largeDelayProfile_endpoints hε
  rw [largeDelaySol_eq_floquetLift]
  refine isSemicycleFrom_floquetLift (largeDelaySharpnessPeriod_pos hε) (by nlinarith) hp0 hpB
    (fun u hu ↦ ?_) n
  simp only [largeDelayProfile]; split_ifs with h1 h2 h3
  · linarith [show (Real.sqrt 2 - u) ^ 2 < 2 by nlinarith [hu.1]]
  · positivity
  · let w := u - (Real.sqrt 2 + ε)
    have hw : 0 ≤ w ∧ w ≤ ε := ⟨by dsimp [w]; linarith [not_le.mp h2], by dsimp [w]; linarith⟩
    change 1 + ε ^ 2 / 2 - w ^ 2 / 2 + ε * w ≠ 0; nlinarith [hw.1, hw.2]
  · let v := u - (Real.sqrt 2 + 2 * ε)
    have hv0 : 0 ≤ v := by dsimp [v]; linarith [not_le.mp h3]
    have hv_lt : v < Real.sqrt 2 := by
      dsimp [v, B, largeDelaySharpnessPeriod] at hu ⊢; linarith [hu.2]
    exact mul_ne_zero (by positivity) (by change 1 - v ^ 2 / 2 ≠ 0; nlinarith)

/-- For $\varepsilon \ge 0$, `largeDelaySharpnessSol ε` is oscillatory from $0$. -/
theorem isOscillatoryFrom_largeDelaySharpnessSol {ε : ℝ} (hε : 0 ≤ ε) :
    IsOscillatoryFrom (largeDelaySharpnessSol ε) 0 :=
  isOscillatoryFrom_zero_of_period_zeros (largeDelaySharpnessPeriod_pos hε) fun n ↦
    (largeDelaySharpnessSol_isSemicycleFrom hε n).eq_zero_left

private lemma abs_largeDelaySharpnessSol_peak {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    |largeDelaySharpnessSol ε ((n : ℝ) * largeDelaySharpnessPeriod ε + Real.sqrt 2)| =
      (1 + ε ^ 2) ^ n := by
  let B := largeDelaySharpnessPeriod ε
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  obtain ⟨hp0, hpB, hp1, _, _, _⟩ := largeDelayProfile_endpoints hε
  rw [congrFun (largeDelaySol_eq_floquetLift ε) _, floquetLift_on_Icc
    (largeDelaySharpnessPeriod_pos hε) hp0 hpB n
    ⟨by linarith, by dsimp [B, largeDelaySharpnessPeriod]; push_cast; linarith⟩,
    add_sub_cancel_left, hp1, mul_one, abs_pow, abs_neg, abs_of_pos (by positivity)]

/-- At the critical period $\varepsilon = 0$ ($B = 2\sqrt{2}$), `largeDelaySharpnessSol 0` does not
tend to $0$ as $t \to +\infty$. -/
theorem not_tendsto_largeDelaySharpnessSol_zero :
    ¬ Tendsto (largeDelaySharpnessSol 0) atTop (𝓝 0) := by
  have hB : 0 < largeDelaySharpnessPeriod 0 := largeDelaySharpnessPeriod_pos le_rfl
  refine not_tendsto_atTop_zero_of_peaks fun N ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (N / largeDelaySharpnessPeriod 0)
  refine ⟨(n : ℝ) * largeDelaySharpnessPeriod 0 + Real.sqrt 2,
    by linarith [(div_lt_iff₀ hB).mp hn, Real.sqrt_nonneg 2], ?_⟩
  simpa using (abs_largeDelaySharpnessSol_peak (ε := 0) le_rfl n).ge

/-- For $\varepsilon > 0$ ($B(\varepsilon) > 2\sqrt{2}$), `largeDelaySharpnessSol ε` is unbounded
on $[0, +\infty)$. -/
theorem unbounded_largeDelaySharpnessSol_of_pos {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ t ≥ 0, M < |largeDelaySharpnessSol ε t| := by
  have hone : 1 < 1 + ε ^ 2 := by nlinarith
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hone).eventually_gt_atTop M).exists
  exact ⟨(n : ℝ) * largeDelaySharpnessPeriod ε + Real.sqrt 2,
    add_nonneg (mul_nonneg (Nat.cast_nonneg n) (largeDelaySharpnessPeriod_pos hε.le).le)
      (Real.sqrt_nonneg 2), by rwa [abs_largeDelaySharpnessSol_peak hε.le n]⟩

/-! ### Periodic negative-coefficient boundary example at delay $\pi$ -/

/-- The periodic function $\sin t$ solves $y''(t) - y(t - \pi) = 0$ ($p \equiv -1$,
$\tau \equiv \pi$) on $[0, +\infty)$ in the Carathéodory sense. -/
theorem sin_isDelayEqSolFrom_neg_one_pi :
    IsDelayEqSolFrom (fun _ ↦ -1) (fun _ ↦ Real.pi) Real.sin 0 := by
  let s₀ := 0 - maxDelay (fun _ ↦ Real.pi) 0
  have hs₀ : s₀ = -Real.pi := by simp [s₀, maxDelay_const Real.pi_nonneg 0]
  have hdw : ∀ t ∈ Ici s₀, derivWithin Real.sin (Ici s₀) t = Real.cos t := fun t ht ↦
    (Real.hasDerivAt_sin t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici s₀ t ht)
  refine (isDelayEqSolFrom_iff (fun _ ↦ -1) (fun _ ↦ Real.pi) Real.sin 0).mpr
    ⟨memLp_top_const (-1), memLp_top_const Real.pi, fun _ ↦ Real.pi_nonneg, fun b hb ↦
      ⟨Real.contDiff_sin.contDiffOn.absolutelyContinuousOnInterval,
        Real.contDiff_cos.contDiffOn.absolutelyContinuousOnInterval.congr fun t ht ↦
          (hdw t (uIcc_of_le hb ▸ ht).1).symm⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hs₀_lt : s₀ < t := by rw [hs₀]; linarith [Real.pi_pos, mem_Ici.mp ht]
  refine ((show HasDerivAt Real.cos (-(-1 : ℝ) * Real.sin (t - Real.pi)) t by
    simpa [Real.sin_sub_pi] using Real.hasDerivAt_cos t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs₀_lt] with u hu using hdw u (mem_Ioi.mp hu).le

/-- Every interval $[n\pi, (n + 1)\pi]$ ($n \in \mathbb{N}$) is a semicycle of $\sin$ from $0$. -/
theorem sin_isSemicycleFrom_nat_mul_pi (n : ℕ) :
    IsSemicycleFrom Real.sin 0 ((n : ℝ) * Real.pi) (((n + 1 : ℕ) : ℝ) * Real.pi) :=
  (isSemicycleFrom_iff _ _ _ _).mpr
    ⟨mul_nonneg (Nat.cast_nonneg n) Real.pi_nonneg, by push_cast; linarith [Real.pi_pos],
      Real.sin_nat_mul_pi n, Real.sin_nat_mul_pi (n + 1), fun t ht ↦ by
        rw [show t = (t - (n : ℝ) * Real.pi) + (n : ℝ) * Real.pi by ring, Real.sin_add_nat_mul_pi]
        exact mul_ne_zero (pow_ne_zero n (by norm_num))
          (Real.sin_pos_of_mem_Ioo ⟨by linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩).ne'⟩

/-- The function $\sin$ is oscillatory from $0$. -/
theorem isOscillatoryFrom_sin_zero : IsOscillatoryFrom Real.sin 0 :=
  isOscillatoryFrom_zero_of_period_zeros Real.pi_pos Real.sin_nat_mul_pi

/-- The function $\sin$ does not tend to $0$ as $t \to +\infty$. -/
theorem not_tendsto_sin_atTop_zero : ¬ Tendsto Real.sin atTop (𝓝 0) :=
  not_tendsto_atTop_zero_of_peaks fun N ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (N / Real.pi)
    refine ⟨(n : ℝ) * Real.pi + Real.pi / 2,
      by linarith [(div_lt_iff₀ Real.pi_pos).mp hn, Real.pi_pos], ?_⟩
    rw [add_comm, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]; simp

/-- Combined negative-coefficient boundary witness at constant delay $\pi$: $\sin$ solves
$y''(t) - y(t - \pi) = 0$ on $[0, +\infty)$ with $\tau_m(0) = \pi$, is oscillatory from $0$, and
does not tend to $0$ at $+\infty$. -/
theorem sin_neg_one_pi_sharpness :
    IsDelayEqSolFrom (fun _ ↦ -1) (fun _ ↦ Real.pi) Real.sin 0 ∧
      maxDelay (fun _ ↦ Real.pi) 0 = Real.pi ∧
      IsOscillatoryFrom Real.sin 0 ∧
      ¬ Tendsto Real.sin atTop (𝓝 0) :=
  ⟨sin_isDelayEqSolFrom_neg_one_pi, maxDelay_const Real.pi_nonneg 0,
    isOscillatoryFrom_sin_zero, not_tendsto_sin_atTop_zero⟩

end Papers.arxiv_2306_13228
