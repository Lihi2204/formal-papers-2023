module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08180.CalculusPrelim
public import Papers.arxiv_2306_08180.GeneralizedAbelKernel
public import Papers.arxiv_2306_08180.WeaklySingularInversion

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Abel Equations and Solvability Theory

This module formalizes Section 3.2 of `arXiv:2306.08180v1` on top of
`GeneralizedAbelKernel`: Theorem 3.2, Corollaries 3.4 and 3.5, and the $L^2([0, 1])$
non-surjectivity counterexample.

## Main declarations

* Reduction: `generalizedAbel_eq_iteratedVolterraAntideriv`.
* Solvability & non-surjectivity: `generalizedAbel_injective_ae`,
  `generalizedAbel_injective_of_eqOn`, `generalizedAbel_eq_neumann_tsum`,
  `generalizedAbel_existsUnique_of_iteratedAntideriv`, `generalizedAbel_injective_ae_of_smooth`,
  `generalizedAbel_existsUnique_of_smooth`, `generalizedAbel_injective_ae_of_prod`,
  `generalizedAbel_existsUnique_of_prod`, `generalizedAbel_not_surjective_L2`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`):
  `\label{anti_volt}`, `\label{anti_volt_1}`
  (Theorem 3.2), `\label{corr1}` (Corollary 3.4), `\label{corr2}` (Corollary 3.5).

## Formalization Notes

* In `arXiv:2306.08180v1` (`Theorem 3.2`, `Corollary 3.4`, `Corollary 3.5`), existence assumes
  "$g(p)$ is known" without range hypotheses for $m \ge 1$; `generalizedAbel_not_surjective_L2`
  refutes $L^2$ surjectivity.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

private lemma mem_volterraOpenPSlice_of_offDiag {j : ℕ} (hj : j = 0 ∨ j = 1) {a b p ω : ℝ}
    (hpω : (p, ω) ∈ volterraOffDiag j a b) :
    ω ∈ Icc a b ∧ p ∈ volterraOpenPSlice j a b ω :=
  have hω := (volterraTriangle_subset_Icc_prod hj a b (mem_volterraOffDiag.mp hpω).1).2
  ⟨hω, (mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω).mp hpω⟩

private lemma continuousOn_sum {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {s : Finset ι} {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi))).congr fun _ _ ↦ by simp [Finset.sum_insert ha]

private lemma sum_range_succ_eq_zero_add_Icc {β : Type*} [AddCommMonoid β] (k : ℕ) (f : ℕ → β) :
    ∑ i ∈ Finset.range (k + 1), f i = f 0 + ∑ i ∈ Finset.Icc 1 k, f i := by
  have hset : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

/-! ### 4. Inductive kernel differentiation and $m$-fold antiderivative reduction -/

private lemma hasDerivAt_coeff_signed_sub_rpow {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b ω p : ℝ} (hω : ω ∈ Icc a b) (hp : p ∈ volterraOpenPSlice j a b ω) (c γ : ℝ) :
    HasDerivAt (fun r ↦ c * ((-1 : ℝ) ^ j * (r - ω)) ^ γ)
      ((c * γ * (-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j * (p - ω)) ^ (γ - 1)) p := by
  have hpos := pos_signed_sub_of_mem_volterraOffDiag hj
    ((mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω).mpr hp)
  have hlin : HasDerivAt (fun r ↦ (-1 : ℝ) ^ j * (r - ω)) ((-1 : ℝ) ^ j) p := by
    simpa using ((hasDerivAt_id p).sub_const ω).const_mul ((-1 : ℝ) ^ j)
  convert (hlin.rpow_const (Or.inl hpos.ne')).const_mul c using 1; ring

private lemma iteratedDerivWithin_signed_sub_rpow {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b ω : ℝ} (hω : ω ∈ Icc a b) (α : ℝ) (n : ℕ) :
    EqOn (iteratedDerivWithin n (fun r ↦ ((-1 : ℝ) ^ j * (r - ω)) ^ α)
        (volterraOpenPSlice j a b ω))
      (fun r ↦ (-1 : ℝ) ^ (j * n) * (∏ q ∈ Finset.range n, (α - (q : ℝ))) *
        ((-1 : ℝ) ^ j * (r - ω)) ^ (α - (n : ℝ)))
      (volterraOpenPSlice j a b ω) ∧
    DifferentiableOn ℝ (iteratedDerivWithin n (fun r ↦ ((-1 : ℝ) ^ j * (r - ω)) ^ α)
      (volterraOpenPSlice j a b ω)) (volterraOpenPSlice j a b ω) := by
  let s := volterraOpenPSlice j a b ω
  let f : ℝ → ℝ := fun r ↦ ((-1 : ℝ) ^ j * (r - ω)) ^ α
  induction n with
  | zero =>
    refine ⟨fun p _ ↦ by simp, fun p hp ↦ ?_⟩
    simpa [f] using
      (hasDerivAt_coeff_signed_sub_rpow hj hω hp 1 α).differentiableAt.differentiableWithinAt
  | succ n ih =>
    let coeff : ℝ := (-1 : ℝ) ^ (j * n) * ∏ q ∈ Finset.range n, (α - (q : ℝ))
    have heq : EqOn (iteratedDerivWithin (n + 1) f s)
        (fun r ↦ (-1 : ℝ) ^ (j * (n + 1)) * (∏ q ∈ Finset.range (n + 1), (α - (q : ℝ))) *
          ((-1 : ℝ) ^ j * (r - ω)) ^ (α - ((n + 1 : ℕ) : ℝ))) s := fun p hp ↦ by
      rw [iteratedDerivWithin_succ, derivWithin_congr ih.1 (ih.1 hp)]
      have hd_rhs : HasDerivAt (fun r ↦ coeff * ((-1 : ℝ) ^ j * (r - ω)) ^ (α - (n : ℝ)))
          ((-1 : ℝ) ^ (j * (n + 1)) * (∏ q ∈ Finset.range (n + 1), (α - (q : ℝ))) *
            ((-1 : ℝ) ^ j * (p - ω)) ^ (α - ((n + 1 : ℕ) : ℝ))) p := by
        convert hasDerivAt_coeff_signed_sub_rpow hj hω hp coeff (α - (n : ℝ)) using 1
        rw [Finset.prod_range_succ, mul_add, mul_one, pow_add]; push_cast
        rw [show α - (n : ℝ) - 1 = α - ((n : ℝ) + 1) by ring]
        dsimp only [coeff]; ring
      exact hd_rhs.hasDerivWithinAt.derivWithin (uniqueDiffOn_volterraOpenPSlice hj hω p hp)
    exact ⟨heq, fun p hp ↦ (hasDerivAt_coeff_signed_sub_rpow hj hω hp _ _).differentiableAt
      |>.differentiableWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq)
      (heq hp)⟩

private def abelIteratedKernel (j : ℕ) (a b : ℝ) (m : ℕ) (β : ℝ) (K : ℝ × ℝ → ℝ)
    (hK : HasGeneralizedAbelKernel j a b m K) (k : ℕ) (q : ℝ × ℝ) : ℝ :=
  ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ ((m - k : ℕ) - β) *
    (abelLeibnizCoeff j ((m : ℝ) - β) 0 k * K q + ((-1 : ℝ) ^ j * (q.1 - q.2)) *
      ∑ i ∈ Finset.Icc 1 k,
        abelLeibnizCoeff j ((m : ℝ) - β) i k * generalizedAbelScaledDeriv j a b m K hK i q)

private lemma abelIteratedKernel_zero_k (j : ℕ) (a b : ℝ) (m : ℕ) (β : ℝ) (K : ℝ × ℝ → ℝ)
    (hK : HasGeneralizedAbelKernel j a b m K) (q : ℝ × ℝ) :
    abelIteratedKernel j a b m β K hK 0 q = ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ ((m : ℝ) - β) * K q := by
  simp [abelIteratedKernel]

private lemma abelIteratedKernel_m_offDiag {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} {m : ℕ}
    (β : ℝ) {K : ℝ × ℝ → ℝ} (hK : HasGeneralizedAbelKernel j a b m K) {p ω : ℝ}
    (hpω : (p, ω) ∈ volterraOffDiag j a b) :
    abelIteratedKernel j a b m β K hK m (p, ω) =
      weaklySingularKernel j β (generalizedAbelReducedKernel j a b m β K hK) (p, ω) := by
  have hpos := pos_signed_sub_of_mem_volterraOffDiag hj hpω
  simp only [abelIteratedKernel, Nat.sub_self, CharP.cast_eq_zero, zero_sub,
    weaklySingularKernel_apply, generalizedAbelReducedKernel_apply]
  rw [Real.rpow_neg hpos.le, inv_mul_eq_div]

private lemma sub_sub_pos_of_lt {m k : ℕ} (hkm : k < m) {β : ℝ} (hβ1 : β < 1) :
    0 < ((m - k : ℕ) : ℝ) - β := by
  have : (1 : ℝ) ≤ (m - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hkm
  linarith

private lemma abelIteratedKernel_continuousOn {j : ℕ} {a b : ℝ} {m k : ℕ} (hkm : k < m)
    {β : ℝ} (hβ1 : β < 1) {K : ℝ × ℝ → ℝ} (hK : HasGeneralizedAbelKernel j a b m K) :
    ContinuousOn (abelIteratedKernel j a b m β K hK k) (volterraTriangle j a b) := by
  refine ContinuousOn.mul (((continuous_const.mul (continuous_fst.sub continuous_snd)).rpow_const
    fun _ ↦ Or.inr (sub_sub_pos_of_lt hkm hβ1).le).continuousOn)
      ((continuousOn_const.mul hK.continuousOn).add
      (((continuous_const.mul (continuous_fst.sub continuous_snd)).continuousOn).mul
        (continuousOn_sum fun i hi ↦ ?_)))
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  exact continuousOn_const.mul (generalizedAbelScaledDeriv_continuousOn hK (by omega))

private lemma abelIteratedKernel_diag {j : ℕ} {a b : ℝ} {m k : ℕ} (hkm : k < m) {β : ℝ}
    (hβ1 : β < 1) {K : ℝ × ℝ → ℝ} (hK : HasGeneralizedAbelKernel j a b m K) (ω : ℝ) :
    abelIteratedKernel j a b m β K hK k (ω, ω) = 0 := by
  simp [abelIteratedKernel, Real.zero_rpow (sub_sub_pos_of_lt hkm hβ1).ne']

private lemma iteratedDerivWithin_abelBase_eq {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    {m : ℕ} (β : ℝ) {K : ℝ × ℝ → ℝ} (hK : HasGeneralizedAbelKernel j a b m K)
    {k : ℕ} (hkm : k ≤ m) {p ω : ℝ} (hpω : (p, ω) ∈ volterraOffDiag j a b) :
    iteratedDerivWithin k
        (fun r ↦ ((-1 : ℝ) ^ j * (r - ω)) ^ ((m : ℝ) - β) * K (r, ω))
        (volterraOpenPSlice j a b ω) p =
      abelIteratedKernel j a b m β K hK k (p, ω) := by
  obtain ⟨hω, hp⟩ := mem_volterraOpenPSlice_of_offDiag hj hpω
  have hpos := pos_signed_sub_of_mem_volterraOffDiag hj hpω
  let s := volterraOpenPSlice j a b ω
  let α : ℝ := (m : ℝ) - β
  have hrpow_diff : IsTimesDifferentiableOn (m + 1)
      (fun r ↦ ((-1 : ℝ) ^ j * (r - ω)) ^ α) s :=
    isTimesDifferentiableOn_iff.mpr fun i _ ↦ (iteratedDerivWithin_signed_sub_rpow hj hω α i).2
  rw [iteratedDerivWithin_mul_of_isTimesDifferentiableOn (uniqueDiffOn_volterraOpenPSlice hj hω)
    (hrpow_diff.mono (by omega)) (((hasGeneralizedAbelKernel_iff.mp hK).2.1 ω hω).mono (by omega))
      hp,
    sum_range_succ_eq_zero_add_Icc k fun i ↦ (k.choose i : ℝ) *
      iteratedDerivWithin (k - i) (fun r ↦ ((-1 : ℝ) ^ j * (r - ω)) ^ α) s p *
      iteratedDerivWithin i (fun r ↦ K (r, ω)) s p,
    abelIteratedKernel, mul_add]
  refine congr_arg₂ (· + ·) ?_ ?_
  · rw [Nat.sub_zero, (iteratedDerivWithin_signed_sub_rpow hj hω α k).1 hp,
      show α - (k : ℝ) = ((m - k : ℕ) : ℝ) - β by dsimp only [α]; rw [Nat.cast_sub hkm]; ring,
      iteratedDerivWithin_zero]
    simp only [abelLeibnizCoeff_apply, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one]; ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    rw [(iteratedDerivWithin_signed_sub_rpow hj hω α (k - i)).1 hp,
      generalizedAbelScaledDeriv_eq_offDiag hK hi1 (by omega) hpω]
    dsimp only
    have hexp : α - ((k - i : ℕ) : ℝ) = (((m - k : ℕ) : ℝ) - β) + 1 + ((i - 1 : ℕ) : ℝ) := by
      dsimp only [α]; rw [Nat.cast_sub hkm, Nat.cast_sub hik, Nat.cast_sub hi1]; ring
    rw [hexp, Real.rpow_add hpos, Real.rpow_add hpos, Real.rpow_one, Real.rpow_natCast]
    simp only [abelLeibnizCoeff_apply]; ring

private lemma abelIteratedKernel_hasDerivWithinAt {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    {m : ℕ} (β : ℝ) {K : ℝ × ℝ → ℝ} (hK : HasGeneralizedAbelKernel j a b m K)
    {k : ℕ} (hkm : k < m) {p ω : ℝ} (hpω : (p, ω) ∈ volterraOffDiag j a b) :
    HasDerivWithinAt (fun r ↦ abelIteratedKernel j a b m β K hK k (r, ω))
      (abelIteratedKernel j a b m β K hK (k + 1) (p, ω)) (volterraOpenPSlice j a b ω) p := by
  obtain ⟨hω, hp⟩ := mem_volterraOpenPSlice_of_offDiag hj hpω
  let s := volterraOpenPSlice j a b ω
  let H₀ : ℝ → ℝ := fun r ↦ ((-1 : ℝ) ^ j * (r - ω)) ^ ((m : ℝ) - β) * K (r, ω)
  have hH₀_diff : IsTimesDifferentiableOn (m + 1) H₀ s :=
    (isTimesDifferentiableOn_iff.mpr fun i _ ↦
      (iteratedDerivWithin_signed_sub_rpow hj hω ((m : ℝ) - β) i).2).mul
      (uniqueDiffOn_volterraOpenPSlice hj hω) ((hasGeneralizedAbelKernel_iff.mp hK).2.1 ω hω)
  have hd : HasDerivWithinAt (iteratedDerivWithin k H₀ s)
      (iteratedDerivWithin (k + 1) H₀ s p) s p := by
    rw [iteratedDerivWithin_succ]
    exact (isTimesDifferentiableOn_iff.mp hH₀_diff k (by omega) p hp).hasDerivWithinAt
  have heq_s : EqOn (iteratedDerivWithin k H₀ s)
      (fun r ↦ abelIteratedKernel j a b m β K hK k (r, ω)) s := fun r hr ↦
    iteratedDerivWithin_abelBase_eq hj β hK hkm.le
      ((mk_mem_volterraOffDiag_iff_mem_volterraOpenPSlice hj hω).mpr hr)
  rw [← iteratedDerivWithin_abelBase_eq hj β hK (Nat.succ_le_of_lt hkm) hpω]
  exact hd.congr (fun r hr ↦ (heq_s hr).symm) (heq_s hp).symm

private lemma integrableOn_signed_sub_rpow_between {j : ℕ} (hj : j = 0 ∨ j = 1) {a b ω p β : ℝ}
    (hβ1 : β < 1) (hp : p ∈ Icc a b) (hω : ω ∈ volterraSlice j a b p) :
    IntegrableOn (fun r : ℝ ↦ ((-1 : ℝ) ^ j * (r - ω)) ^ (-β))
      (if j = 0 then Icc ω p else Icc p ω) volume ∧
      (∫ r in (if j = 0 then Icc ω p else Icc p ω), ((-1 : ℝ) ^ j * (r - ω)) ^ (-β)) ≤
        (b - a) ^ (1 - β) / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rcases hj with rfl | rfl
  · have hω' : a ≤ ω ∧ ω ≤ p := by simpa only [volterraSlice_zero, mem_Icc] using hω
    simp only [↓reduceIte, pow_zero, one_mul]
    have hint : IntervalIntegrable (fun r : ℝ ↦ (r - ω) ^ (-β)) volume ω p := by
      simpa only [zero_add, sub_add_cancel] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := p - ω) (r := -β) (by linarith)).comp_sub_right ω
    have hc := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (-β)) ω (a := ω) (b := p)
    simp only [sub_self] at hc
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hω'.2, hc,
      integral_rpow (Or.inl (by linarith)), show -β + 1 = 1 - β by ring,
      Real.zero_rpow h1β.ne', sub_zero]
    exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hω'.2).mp hint,
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr hω'.2)
        (by linarith [hω'.1, hp.2]) h1β.le) h1β.le⟩
  · have hω' : p ≤ ω ∧ ω ≤ b := by simpa only [volterraSlice_one, mem_Icc] using hω
    simp only [Nat.one_ne_zero, ↓reduceIte, pow_one, neg_one_mul, neg_sub]
    have hint : IntervalIntegrable (fun r : ℝ ↦ (ω - r) ^ (-β)) volume p ω := by
      simpa only [sub_zero, sub_sub_cancel] using IntervalIntegrable.symm
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ω - p) (r := -β)
          (by linarith)).comp_sub_left ω)
    have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-β)) ω (a := p) (b := ω)
    simp only [sub_self] at hc
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hω'.1, hc,
      integral_rpow (Or.inl (by linarith)), show -β + 1 = 1 - β by ring,
      Real.zero_rpow h1β.ne', sub_zero]
    exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hω'.1).mp hint,
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr hω'.1)
        (by linarith [hp.1, hω'.2]) h1β.le) h1β.le⟩

private lemma kernel_sub_diag_eq_setIntegral_singular {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ}
    (hβ1 : β < 1) {H L : ℝ × ℝ → ℝ} (hH : ContinuousOn H (volterraTriangle j a b))
    (hL : ContinuousOn L (volterraTriangle j a b)) (hdiag : ∀ ω ∈ Icc a b, H (ω, ω) = 0)
    (hd : ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
      HasDerivWithinAt (fun r ↦ H (r, ω)) (weaklySingularKernel j β L (p, ω))
        (volterraOpenPSlice j a b ω) p)
    {p ω : ℝ} (hp : p ∈ Icc a b) (hω : ω ∈ volterraSlice j a b p) :
    (-1 : ℝ) ^ j * H (p, ω) =
      ∫ r in (if j = 0 then Icc ω p else Icc p ω), weaklySingularKernel j β L (r, ω) := by
  have hω_Icc : ω ∈ Icc a b := volterraSlice_subset_Icc hj hp hω
  let colSet : Set ℝ := if j = 0 then Icc ω p else Icc p ω
  have hsub_tri : ∀ r ∈ colSet, (r, ω) ∈ volterraTriangle j a b := fun r hr ↦ by
    rcases hj with rfl | rfl
    · simp only [colSet, ↓reduceIte, mem_Icc] at hr
      exact mem_volterraTriangle_zero.mpr ⟨hω_Icc.1.trans hr.1, hr.2.trans hp.2, hω_Icc.1, hr.1⟩
    · simp only [colSet, Nat.one_ne_zero, ↓reduceIte, mem_Icc] at hr
      exact mem_volterraTriangle_one.mpr ⟨hp.1.trans hr.1, hr.2.trans hω_Icc.2, hr.2, hω_Icc.2⟩
  have hL_cont : ContinuousOn (fun r ↦ L (r, ω)) colSet :=
    hL.comp (continuous_id.prodMk continuous_const).continuousOn hsub_tri
  have hcol_m : MeasurableSet colSet := by rcases hj with rfl | rfl <;> exact measurableSet_Icc
  have hcol_c : IsCompact colSet := by rcases hj with rfl | rfl <;> exact isCompact_Icc
  obtain ⟨M, hM⟩ := hcol_c.exists_bound_of_continuousOn hL_cont
  have hint_col : IntegrableOn (fun r ↦ weaklySingularKernel j β L (r, ω)) colSet volume := by
    refine ((integrableOn_signed_sub_rpow_between hj hβ1 hp hω).1.bdd_mul
      (hL_cont.aestronglyMeasurable hcol_m)
      ((ae_restrict_mem hcol_m).mono fun r hr ↦ hM r hr)).congr ?_
    exact (ae_restrict_mem hcol_m).mono fun r hr ↦ by
      simp only [weaklySingularKernel_apply, div_eq_mul_inv,
        ← Real.rpow_neg (nonneg_signed_sub_of_mem_volterraTriangle hj (hsub_tri r hr))]
  have hH_cont : ContinuousOn (fun r ↦ H (r, ω)) colSet :=
    hH.comp (continuous_id.prodMk continuous_const).continuousOn hsub_tri
  rcases hj with rfl | rfl
  · have hω' : a ≤ ω ∧ ω ≤ p := by simpa only [volterraSlice_zero, mem_Icc] using hω
    simp only [colSet, pow_zero, one_mul, ↓reduceIte] at hint_col hH_cont hsub_tri ⊢
    rcases eq_or_lt_of_le hω'.2 with rfl | hlt
    · simp [hdiag ω hp]
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hH_cont
        (fun r hr ↦ (hd r ω (mem_volterraOffDiag.mpr ⟨hsub_tri r ⟨hr.1.le, hr.2.le⟩, hr.1.ne'⟩))
          |>.hasDerivAt (volterraOpenPSlice_zero hω'.1 ▸ Ioc_mem_nhds hr.1 (hr.2.trans_le hp.2)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr
          (hint_col.mono_set Ioc_subset_Icc_self))
      rwa [hdiag ω hω_Icc, sub_zero, intervalIntegral.integral_of_le hlt.le,
        ← integral_Icc_eq_integral_Ioc, eq_comm] at hftc
  · have hω' : p ≤ ω ∧ ω ≤ b := by simpa only [volterraSlice_one, mem_Icc] using hω
    simp only [colSet, pow_one, neg_one_mul, Nat.one_ne_zero, ↓reduceIte]
      at hint_col hH_cont hsub_tri ⊢
    rcases eq_or_lt_of_le hω'.1 with rfl | hlt
    · simp [hdiag p hp]
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hH_cont
        (fun r hr ↦ (hd r ω (mem_volterraOffDiag.mpr ⟨hsub_tri r ⟨hr.1.le, hr.2.le⟩, hr.2.ne⟩))
          |>.hasDerivAt (volterraOpenPSlice_one hω'.2 ▸ Ico_mem_nhds (hp.1.trans_lt hr.1) hr.2))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr
          (hint_col.mono_set Ioc_subset_Icc_self))
      rwa [hdiag ω hω_Icc, zero_sub, intervalIntegral.integral_of_le hlt.le,
        ← integral_Icc_eq_integral_Ioc, eq_comm] at hftc

private lemma slice_kernel_singular_eq_antideriv {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ}
    (hβ1 : β < 1) {H L : ℝ × ℝ → ℝ} (hH : ContinuousOn H (volterraTriangle j a b))
    (hL : ContinuousOn L (volterraTriangle j a b)) (hdiag : ∀ ω ∈ Icc a b, H (ω, ω) = 0)
    (hd : ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
      HasDerivWithinAt (fun r ↦ H (r, ω)) (weaklySingularKernel j β L (p, ω))
        (volterraOpenPSlice j a b ω) p)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) {p : ℝ} (hp : p ∈ Icc a b) :
    (∫ ω in volterraSlice j a b p, H (p, ω) * f ω) =
      (-1 : ℝ) ^ j * ∫ r in volterraSlice j a b p, weaklySingularVolterra j a b β L f r := by
  classical
  have : Fact ((volume.restrict (Icc a b)) univ < ⊤) := ⟨by simp⟩
  have hsub_p := volterraSlice_subset_Icc hj hp
  have hf_p : IntegrableOn f (volterraSlice j a b p) volume :=
    (memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))).mono_measure
      (Measure.restrict_mono hsub_p le_rfl)
  let μp : Measure ℝ := volume.restrict (volterraSlice j a b p)
  have : IsFiniteMeasure μp :=
    ⟨by simpa [μp] using isCompact_Icc.measure_lt_top.trans_le' (measure_mono hsub_p)⟩
  let S : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ∈ volterraSlice j a b p ∧ q.2 ∈ volterraSlice j a b q.1}
  have hS_eq : S = (volterraSlice j a b p ×ˢ univ) ∩ volterraTriangle j a b := by
    ext ⟨r, ω⟩; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true,
      mk_mem_volterraTriangle_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hsub_p h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hS_meas : MeasurableSet S := hS_eq ▸
    ((measurableSet_volterraSlice j a b p).prod MeasurableSet.univ).inter
      (measurableSet_volterraTriangle j a b)
  have hS_sub_tri : S ⊆ volterraTriangle j a b := hS_eq ▸ inter_subset_right
  have hS_sub_prod : S ⊆ volterraSlice j a b p ×ˢ volterraSlice j a b p := by
    rintro ⟨r, ω⟩ ⟨hr, hω⟩; refine ⟨hr, ?_⟩
    rcases hj with rfl | rfl
    · simp only [volterraSlice_zero, mem_Icc] at hr hω ⊢; exact ⟨hω.1, hω.2.trans hr.2⟩
    · simp only [volterraSlice_one, mem_Icc] at hr hω ⊢; exact ⟨hr.1.trans hω.1, hω.2⟩
  let colSet : ℝ → Set ℝ := fun ω ↦ if j = 0 then Icc ω p else Icc p ω
  have hcol_m : ∀ ω, MeasurableSet (colSet ω) := fun _ ↦ by
    rcases hj with rfl | rfl <;> exact measurableSet_Icc
  have hcol_iff : ∀ {ω r : ℝ}, ω ∈ volterraSlice j a b p → ((r, ω) ∈ S ↔ r ∈ colSet ω) := by
    intro ω r hω; rcases hj with rfl | rfl
    · rw [volterraSlice_zero, mem_Icc] at hω
      simp only [S, colSet, mem_ofPred_eq, volterraSlice_zero, mem_Icc, ↓reduceIte]
      exact ⟨fun ⟨hr, hωr⟩ ↦ ⟨hωr.2, hr.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hω.1.trans h1, h2⟩, hω.1, h1⟩⟩
    · rw [volterraSlice_one, mem_Icc] at hω
      simp only [S, colSet, mem_ofPred_eq, volterraSlice_one, mem_Icc, Nat.one_ne_zero, ↓reduceIte]
      exact ⟨fun ⟨hr, hωr⟩ ↦ ⟨hr.1, hωr.1⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hω.2⟩, h2, hω.2⟩⟩
  have hcol_sub : ∀ {ω : ℝ}, ω ∈ volterraSlice j a b p → colSet ω ⊆ volterraSlice j a b p :=
    fun hω _ hr ↦ ((hcol_iff hω).mpr hr).1
  let F : ℝ × ℝ → ℝ := S.indicator fun q ↦ weaklySingularKernel j β L q * f q.2
  have hslice_col : ∀ {ω : ℝ}, ω ∈ volterraSlice j a b p →
      (fun r ↦ F (r, ω)) =
        (colSet ω).indicator (fun r ↦ weaklySingularKernel j β L (r, ω) * f ω) := by
    intro ω hω; ext r; by_cases hr : r ∈ colSet ω <;> simp [F, hcol_iff hω, hr]
  obtain ⟨M₀, hM₀⟩ := (isCompact_volterraTriangle j a b).exists_bound_of_continuousOn hL
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hF_meas : AEStronglyMeasurable F (μp.prod μp) := by
    have hL_ind : AEStronglyMeasurable (S.indicator L) (μp.prod μp) := by
      rw [aestronglyMeasurable_indicator_iff hS_meas, show (μp.prod μp).restrict S =
          volume.restrict S by
        dsimp only [μp]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
          Measure.restrict_restrict_of_subset hS_sub_prod]]
      exact (hL.aestronglyMeasurable (measurableSet_volterraTriangle j a b)).mono_measure
        (Measure.restrict_mono hS_sub_tri le_rfl)
    have hrpow_m : Measurable (fun q : ℝ × ℝ ↦ ((-1 : ℝ) ^ j * (q.1 - q.2)) ^ (-β)) :=
      (measurable_const.mul (measurable_fst.sub measurable_snd)).pow_const (-β)
    refine ((hL_ind.mul hrpow_m.aestronglyMeasurable).mul hf_p.aestronglyMeasurable.comp_snd).congr
      (ae_of_all _ fun q ↦ ?_)
    by_cases hq : q ∈ S
    · simp [F, hq, weaklySingularKernel_apply, div_eq_mul_inv,
        ← Real.rpow_neg (nonneg_signed_sub_of_mem_volterraTriangle hj (hS_sub_tri hq))]
    · simp [F, hq]
  have hF_int : Integrable F (μp.prod μp) := by
    let B₀ : ℝ := (b - a) ^ (1 - β) / (1 - β)
    refine ⟨hF_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hF_meas.eNorm]
    have hcol : ∀ᵐ ω ∂μp, (∫⁻ r, ‖F (r, ω)‖ₑ ∂μp) ≤ ENNReal.ofReal (M * B₀) * ‖f ω‖ₑ := by
      filter_upwards [ae_restrict_mem (measurableSet_volterraSlice j a b p)] with ω hω_slice
      obtain ⟨hint_rpow, hval_rpow⟩ := integrableOn_signed_sub_rpow_between hj hβ1 hp hω_slice
      have hnorm_eq : (fun r ↦ ‖F (r, ω)‖ₑ) =
          (colSet ω).indicator (fun r ↦ ‖weaklySingularKernel j β L (r, ω) * f ω‖ₑ) := by
        ext r; rw [congr_fun (hslice_col hω_slice) r]; by_cases hr : r ∈ colSet ω <;> simp [hr]
      have hbd : ∀ᵐ r ∂(volume.restrict (colSet ω)),
          ‖weaklySingularKernel j β L (r, ω) * f ω‖ₑ ≤
            ENNReal.ofReal (M * ((-1 : ℝ) ^ j * (r - ω)) ^ (-β)) * ‖f ω‖ₑ := by
        refine (ae_restrict_mem (hcol_m ω)).mono fun r hr ↦ ?_
        have hr_S := (hcol_iff hω_slice).mpr hr
        have hnn := nonneg_signed_sub_of_mem_volterraTriangle hj (hS_sub_tri hr_S)
        have hL_le : |L (r, ω)| ≤ M :=
          (Real.norm_eq_abs (L (r, ω)) ▸ hM₀ (r, ω) (hS_sub_tri hr_S)).trans (le_max_left M₀ 0)
        rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, weaklySingularKernel_apply, div_eq_mul_inv,
          ← Real.rpow_neg hnn, abs_mul, abs_of_nonneg (Real.rpow_nonneg hnn _)]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hL_le (Real.rpow_nonneg hnn _))) bot_le
      calc ∫⁻ r, ‖F (r, ω)‖ₑ ∂μp
          = ∫⁻ r in colSet ω, ‖weaklySingularKernel j β L (r, ω) * f ω‖ₑ := by
            rw [hnorm_eq, lintegral_indicator (hcol_m ω)]
            dsimp only [μp]; rw [Measure.restrict_restrict_of_subset (hcol_sub hω_slice)]
        _ ≤ ∫⁻ r in colSet ω, ENNReal.ofReal (M * ((-1 : ℝ) ^ j * (r - ω)) ^ (-β)) * ‖f ω‖ₑ :=
            lintegral_mono_ae hbd
        _ = (∫⁻ r in colSet ω, ENNReal.ofReal (M * ((-1 : ℝ) ^ j * (r - ω)) ^ (-β))) * ‖f ω‖ₑ :=
            lintegral_mul_const' _ _ eNorm_ne_top
        _ ≤ ENNReal.ofReal (M * B₀) * ‖f ω‖ₑ := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [← ofReal_integral_eq_lintegral_ofReal (hint_rpow.const_mul M)
              ((ae_restrict_mem (hcol_m ω)).mono fun r hr ↦ mul_nonneg hM0
                (Real.rpow_nonneg (nonneg_signed_sub_of_mem_volterraTriangle hj
                  (hS_sub_tri ((hcol_iff hω_slice).mpr hr))) _)), integral_const_mul]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hval_rpow hM0)
    calc ∫⁻ ω, ∫⁻ r, ‖F (r, ω)‖ₑ ∂μp ∂μp
        ≤ ∫⁻ ω, ENNReal.ofReal (M * B₀) * ‖f ω‖ₑ ∂μp := lintegral_mono_ae hcol
      _ = ENNReal.ofReal (M * B₀) * ∫⁻ ω, ‖f ω‖ₑ ∂μp :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_p.hasFiniteIntegral
  have hfubini := (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)
  have hrhs_fub : (∫ r, (∫ ω, F (r, ω) ∂μp) ∂μp) =
      ∫ r in volterraSlice j a b p, weaklySingularVolterra j a b β L f r := by
    refine setIntegral_congr_fun (measurableSet_volterraSlice j a b p) fun r hr ↦ ?_
    have hslice_eq : (fun ω ↦ F (r, ω)) =
        (volterraSlice j a b r).indicator (fun ω ↦ weaklySingularKernel j β L (r, ω) * f ω) := by
      ext ω; by_cases hω : ω ∈ volterraSlice j a b r <;> simp [F, S, hr, hω]
    rw [hslice_eq, integral_indicator (measurableSet_volterraSlice j a b r),
      Measure.restrict_restrict_of_subset
        (fun ω hω ↦ (hS_sub_prod (show (r, ω) ∈ S from ⟨hr, hω⟩)).2),
      weaklySingularVolterra_apply]
  have hlhs_fub : (∫ ω, (∫ r, F (r, ω) ∂μp) ∂μp) =
      (-1 : ℝ) ^ j * ∫ ω in volterraSlice j a b p, H (p, ω) * f ω := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_volterraSlice j a b p) fun ω hω ↦ ?_
    dsimp only [μp]
    rw [hslice_col hω, integral_indicator (hcol_m ω),
      Measure.restrict_restrict_of_subset (hcol_sub hω), integral_mul_const,
      ← kernel_sub_diag_eq_setIntegral_singular hj hβ1 hH hL hdiag hd hp hω]; ring
  rw [hlhs_fub, hrhs_fub] at hfubini
  have hj_sq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rcases hj with rfl | rfl <;> norm_num
  calc (∫ ω in volterraSlice j a b p, H (p, ω) * f ω)
      = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * ∫ ω in volterraSlice j a b p, H (p, ω) * f ω := by
        rw [hj_sq, one_mul]
    _ = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ∫ ω in volterraSlice j a b p, H (p, ω) * f ω) := by ring
    _ = (-1 : ℝ) ^ j * ∫ r in volterraSlice j a b p, weaklySingularVolterra j a b β L f r := by
        rw [hfubini]

/-- **Indefinite-integral reduction**: for `j = 0` or
`j = 1`, `a ≤ b`, `m : ℕ`, `β ∈ [0, 1)`, and `K` satisfying `HasGeneralizedAbelKernel j a b m K`,
every `f ∈ L^2([a, b])` satisfies the `m`-fold antiderivative identity
`generalizedAbelOperator j a b (m - β) K f p =`
`iteratedVolterraAntideriv j a b m (weaklySingularVolterra j a b β L_α f) p`
for every `p ∈ Icc a b`. -/
theorem generalizedAbel_eq_iteratedVolterraAntideriv {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ}
    (hab : a ≤ b) {m : ℕ} (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasGeneralizedAbelKernel j a b m K) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) {p : ℝ} (hp : p ∈ Icc a b) :
    generalizedAbelOperator j a b ((m : ℝ) - β) K f p =
      iteratedVolterraAntideriv j a b m
        (weaklySingularVolterra j a b β (generalizedAbelReducedKernel j a b m β K hK) f) p := by
  let L := generalizedAbelReducedKernel j a b m β K hK
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · simp only [Nat.cast_zero, zero_sub, iteratedVolterraAntideriv_zero,
      generalizedAbelReducedKernel_zero_m]
    exact generalizedAbelOperator_neg_eq_weaklySingularVolterra hj a b β K f p
  · have hstep_tail : ∀ d : ℕ, d ≤ m - 1 → ∀ r ∈ Icc a b,
        (∫ ω in volterraSlice j a b r,
            abelIteratedKernel j a b m β K hK (m - 1 - d) (r, ω) * f ω) =
          iteratedVolterraAntideriv j a b (d + 1) (weaklySingularVolterra j a b β L f) r := by
      intro d hd; induction d with
      | zero =>
        intro r hr
        rw [Nat.sub_zero, zero_add, iteratedVolterraAntideriv_succ_apply,
          iteratedVolterraAntideriv_zero]
        have hlt : m - 1 < m := Nat.sub_lt hm zero_lt_one
        refine slice_kernel_singular_eq_antideriv hj hβ1
          (abelIteratedKernel_continuousOn hlt hβ1 hK)
          (generalizedAbelReducedKernel_continuousOn β hK)
          (fun ω _ ↦ abelIteratedKernel_diag hlt hβ1 hK ω) (fun x ω hxω ↦ ?_) hf hr
        have hraw := abelIteratedKernel_hasDerivWithinAt hj β hK hlt hxω
        rwa [Nat.sub_add_cancel hm, abelIteratedKernel_m_offDiag hj β hK hxω] at hraw
      | succ d ih =>
        intro r hr
        have hlt_prev : m - 1 - (d + 1) < m := by omega
        have hlt_next : m - 1 - d < m := by omega
        have hred := weaklySingularVolterra_zero_eq_antideriv_of_hasDerivWithinAt hj hab
          (abelIteratedKernel_continuousOn hlt_prev hβ1 hK)
          (abelIteratedKernel_continuousOn hlt_next hβ1 hK)
          (fun x ω hxω ↦ by
            rw [← show m - 1 - (d + 1) + 1 = m - 1 - d by omega]
            exact abelIteratedKernel_hasDerivWithinAt hj β hK hlt_prev hxω) hf hr
        simp only [weaklySingularVolterra_zero_beta] at hred
        have hzero_diag : (fun x ↦ abelIteratedKernel j a b m β K hK (m - 1 - (d + 1)) (x, x) *
              f x + (-1 : ℝ) ^ j * ∫ ω in volterraSlice j a b x,
                abelIteratedKernel j a b m β K hK (m - 1 - d) (x, ω) * f ω) =
            fun x ↦ (-1 : ℝ) ^ j * ∫ ω in volterraSlice j a b x,
              abelIteratedKernel j a b m β K hK (m - 1 - d) (x, ω) * f ω := by
          ext x; rw [abelIteratedKernel_diag hlt_prev hβ1 hK x, zero_mul, zero_add]
        rw [hred, hzero_diag, integral_const_mul, iteratedVolterraAntideriv_succ_apply]
        exact congrArg _ <| setIntegral_congr_fun (measurableSet_volterraSlice j a b r) fun x hx ↦
          ih (Nat.le_of_succ_le hd) x (volterraSlice_subset_Icc hj hr hx)
    have hfinal := hstep_tail (m - 1) le_rfl p hp
    rw [Nat.sub_self (m - 1), Nat.sub_add_cancel hm] at hfinal
    rw [generalizedAbelOperator_apply]
    exact (setIntegral_congr_fun (measurableSet_volterraSlice j a b p) fun ω _ ↦
      by rw [abelIteratedKernel_zero_k]).trans hfinal


/-! ### 5. Main public theorems: Theorem 3.2, Corollaries 3.4 & 3.5, and non-surjectivity -/

/-- **Theorem 3.2 (`\label{anti_volt_thm}`, uniqueness)**: for `j = 0` or `j = 1`, `a ≤ b`,
`m : ℕ`, `β ∈ [0, 1)`, `K` satisfying `HasGeneralizedAbelKernel j a b m K` with `K (p, p) ≠ 0` on
`[a, b]`, if `generalizedAbelOperator j a b (m - β) K` agrees a.e. on `[a, b]` on `f₁, f₂ ∈ L^2`,
then `f₁ =ᵐ[Icc a b] f₂`. -/
theorem generalizedAbel_injective_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ} (hab : a ≤ b)
    {m : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasGeneralizedAbelKernel j a b m K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b)))
    (heq : generalizedAbelOperator j a b ((m : ℝ) - β) K f₁ =ᵐ[volume.restrict (Icc a b)]
      generalizedAbelOperator j a b ((m : ℝ) - β) K f₂) :
    f₁ =ᵐ[volume.restrict (Icc a b)] f₂ := by
  let L := generalizedAbelReducedKernel j a b m β K hK
  have hL := hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel hj β hK
  have hiter_eq : iteratedVolterraAntideriv j a b m (weaklySingularVolterra j a b β L f₁) =ᵐ[
      volume.restrict (Icc a b)]
      iteratedVolterraAntideriv j a b m (weaklySingularVolterra j a b β L f₂) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, heq] with p hp hp_eq
    rw [← generalizedAbel_eq_iteratedVolterraAntideriv hj hab hβ1 hK hf₁ hp,
      ← generalizedAbel_eq_iteratedVolterraAntideriv hj hab hβ1 hK hf₂ hp, hp_eq]
  exact weaklySingularVolterra_injective_ae hj hab hβ0 hβ1 hL
    (fun p hp ↦ generalizedAbelReducedKernel_diag_ne_zero j a b m hβ1 hK (hdiag p hp)) hf₁ hf₂
    (iteratedVolterraAntideriv_injective_ae hj m
      (weaklySingularVolterra_integrableOn_Icc hj hab hβ1 hL.continuousOn hf₁)
      (weaklySingularVolterra_integrableOn_Icc hj hab hβ1 hL.continuousOn hf₂) hiter_eq)

/-- Pointwise-on-`Icc` uniqueness corollary of `generalizedAbel_injective_ae`. -/
theorem generalizedAbel_injective_of_eqOn {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ} (hab : a ≤ b)
    {m : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasGeneralizedAbelKernel j a b m K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b)))
    (heq : EqOn (generalizedAbelOperator j a b ((m : ℝ) - β) K f₁)
      (generalizedAbelOperator j a b ((m : ℝ) - β) K f₂) (Icc a b)) :
    f₁ =ᵐ[volume.restrict (Icc a b)] f₂ :=
  generalizedAbel_injective_ae hj hab hβ0 hβ1 hK hdiag hf₁ hf₂
    ((ae_restrict_mem measurableSet_Icc).mono heq)

/-- **Theorem 3.2 (`\label{anti_volt_thm}`, explicit Neumann-series inversion)**: if
`generalizedAbelOperator j a b (m - β) K f =ᵐ[Icc a b] iteratedVolterraAntideriv j a b m g₀`
where `g₀, rhs ∈ L^2([a, b])` satisfy the Theorem 3.1 antiderivative condition for
`L_α = generalizedAbelReducedKernel j a b m β K hK`, then `f` equals Tricomi's alternating
Neumann series for `L_α` applied to `rhs`. -/
theorem generalizedAbel_eq_neumann_tsum {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ} (hab : a ≤ b)
    {m : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasGeneralizedAbelKernel j a b m K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {f g₀ rhs : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b)))
    (hg₀ : MemLp g₀ 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hg : iteratedVolterraAntideriv j a b m g₀ =ᵐ[volume.restrict (Icc a b)]
      generalizedAbelOperator j a b ((m : ℝ) - β) K f)
    (hantideriv : (if β = 0 then g₀ else abelTransform j a b β g₀) =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p,
        (if β = 0 then generalizedAbelReducedKernel j a b m β K hK (r, r)
          else abelTransformKernel β (generalizedAbelReducedKernel j a b m β K hK) (r, r)) *
          rhs r) :
    hf.toLp f = ∑' k : ℕ, (-1 : ℝ) ^ k •
      ((volterraTriangleIntegralCLM hj a b
        (continuousVolterraKernelL2 j a b
          (normalizedVolterraKernel j β (generalizedAbelReducedKernel j a b m β K hK)
            (volterraFstDeriv j a b (generalizedAbelReducedKernel j a b m β K hK)
              (hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel hj β hK)))
          (continuousOn_normalizedVolterraKernel hj hβ0 hβ1
            (hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel hj β hK)
            (fun p hp ↦ generalizedAbelReducedKernel_diag_ne_zero j a b m hβ1 hK
              (hdiag p hp))))) ^ k)
      (hrhs.toLp rhs) := by
  let L := generalizedAbelReducedKernel j a b m β K hK
  have hL := hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel hj β hK
  have : Fact ((volume.restrict (Icc a b)) univ < ⊤) := ⟨by simp⟩
  have hg₀_int : IntegrableOn g₀ (Icc a b) volume :=
    memLp_one_iff_integrable.mp (hg₀.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hiter_eq : iteratedVolterraAntideriv j a b m g₀ =ᵐ[volume.restrict (Icc a b)]
      iteratedVolterraAntideriv j a b m (weaklySingularVolterra j a b β L f) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hg] with p hp hp_eq
    rw [hp_eq, generalizedAbel_eq_iteratedVolterraAntideriv hj hab hβ1 hK hf hp]
  exact weaklySingularVolterra_eq_neumann_tsum hj hab hβ0 hβ1 hL
    (fun p hp ↦ generalizedAbelReducedKernel_diag_ne_zero j a b m hβ1 hK (hdiag p hp)) hf hrhs
    (iteratedVolterraAntideriv_injective_ae hj m hg₀_int
      (weaklySingularVolterra_integrableOn_Icc hj hab hβ1 hL.continuousOn hf) hiter_eq)
    hantideriv

/-- **Theorem 3.2 (`\label{anti_volt_thm}`, existence and uniqueness on the $m$-fold antiderivative
range)**: if `g =ᵐ[Icc a b] iteratedVolterraAntideriv j a b m g₀` with `g₀, rhs ∈ L^2([a, b])`
satisfying the Theorem 3.1 antiderivative condition for
`L_α = generalizedAbelReducedKernel j a b m β K hK`, then there exists a unique `f ∈ L^2([a, b])`
solving `generalizedAbelOperator j a b (m - β) K f =ᵐ[Icc a b] g`. -/
theorem generalizedAbel_existsUnique_of_iteratedAntideriv {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b β : ℝ} (hab : a ≤ b) {m : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasGeneralizedAbelKernel j a b m K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {g g₀ rhs : ℝ → ℝ} (hg₀ : MemLp g₀ 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hg : g =ᵐ[volume.restrict (Icc a b)] iteratedVolterraAntideriv j a b m g₀)
    (hantideriv : (if β = 0 then g₀ else abelTransform j a b β g₀) =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p,
        (if β = 0 then generalizedAbelReducedKernel j a b m β K hK (r, r)
          else abelTransformKernel β (generalizedAbelReducedKernel j a b m β K hK) (r, r)) *
          rhs r) :
    ∃! f : Lp ℝ 2 (volume.restrict (Icc a b)),
      generalizedAbelOperator j a b ((m : ℝ) - β) K f =ᵐ[volume.restrict (Icc a b)] g := by
  obtain ⟨f₀, hf₀_ws, _⟩ := weaklySingularVolterra_existsUnique_of_antideriv hj hab hβ0 hβ1
    (hasContinuousFstDerivOnVolterra_generalizedAbelReducedKernel hj β hK)
    (fun p hp ↦ generalizedAbelReducedKernel_diag_ne_zero j a b m hβ1 hK (hdiag p hp))
    hg₀ hrhs hantideriv
  have hf₀_abel :
      generalizedAbelOperator j a b ((m : ℝ) - β) K f₀ =ᵐ[volume.restrict (Icc a b)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      iteratedVolterraAntideriv_congr_ae hj m hf₀_ws, hg] with p hp hp_iter hp_g
    rw [generalizedAbel_eq_iteratedVolterraAntideriv hj hab hβ1 hK (Lp.memLp f₀) hp, hp_iter,
      ← hp_g]
  refine ⟨f₀, hf₀_abel, fun f hf ↦ ?_⟩
  rw [Lp.ext_iff]
  exact generalizedAbel_injective_ae hj hab hβ0 hβ1 hK hdiag (Lp.memLp f) (Lp.memLp f₀)
    (hf.trans hf₀_abel.symm)

/-- **Corollary 3.4 (`\label{corr1}`, uniqueness)**: if `K` satisfies `HasSmoothVolterraDerivs`
of order `m` on `volterraTriangle j a b` and `K (p, p) ≠ 0` on `[a, b]`, then
`generalizedAbelOperator j a b (m - β) K` is injective on `L^2([a, b])`. -/
theorem generalizedAbel_injective_ae_of_smooth {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ}
    (hab : a ≤ b) {m : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasSmoothVolterraDerivs j a b m K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b)))
    (heq : generalizedAbelOperator j a b ((m : ℝ) - β) K f₁ =ᵐ[volume.restrict (Icc a b)]
      generalizedAbelOperator j a b ((m : ℝ) - β) K f₂) :
    f₁ =ᵐ[volume.restrict (Icc a b)] f₂ :=
  generalizedAbel_injective_ae hj hab hβ0 hβ1 hK.toHasGeneralizedAbelKernel hdiag hf₁ hf₂ heq

/-- **Corollary 3.4 (`\label{corr1}`, existence and uniqueness on the $m$-fold antiderivative
range)** for kernels satisfying `HasSmoothVolterraDerivs j a b m K`. -/
theorem generalizedAbel_existsUnique_of_smooth {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ}
    (hab : a ≤ b) {m : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasSmoothVolterraDerivs j a b m K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {g g₀ rhs : ℝ → ℝ} (hg₀ : MemLp g₀ 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hg : g =ᵐ[volume.restrict (Icc a b)] iteratedVolterraAntideriv j a b m g₀)
    (hantideriv : (if β = 0 then g₀ else abelTransform j a b β g₀) =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p,
        (if β = 0 then
            generalizedAbelReducedKernel j a b m β K hK.toHasGeneralizedAbelKernel (r, r)
          else abelTransformKernel β
            (generalizedAbelReducedKernel j a b m β K hK.toHasGeneralizedAbelKernel) (r, r)) *
          rhs r) :
    ∃! f : Lp ℝ 2 (volume.restrict (Icc a b)),
      generalizedAbelOperator j a b ((m : ℝ) - β) K f =ᵐ[volume.restrict (Icc a b)] g :=
  generalizedAbel_existsUnique_of_iteratedAntideriv hj hab hβ0 hβ1 hK.toHasGeneralizedAbelKernel
    hdiag hg₀ hrhs hg hantideriv

/-- **Corollary 3.5 (`\label{corr2}`, uniqueness)**: if `K₁` satisfies
`HasGeneralizedAbelKernel j a b m K₁`, each `Ks i` (`i ∈ s`) satisfies
`HasSmoothVolterraDerivs j a b m (Ks i)`, and the product `K₁ * ∏ i ∈ s, Ks i` is nonzero on the
diagonal, then the generalized Abel operator with product kernel is injective on `L^2([a, b])`. -/
theorem generalizedAbel_injective_ae_of_prod {ι : Type*} {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b β : ℝ} (hab : a ≤ b) {m : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : Finset ι)
    {K₁ : ℝ × ℝ → ℝ} {Ks : ι → ℝ × ℝ → ℝ} (hK₁ : HasGeneralizedAbelKernel j a b m K₁)
    (hKs : ∀ i ∈ s, HasSmoothVolterraDerivs j a b m (Ks i))
    (hdiag : ∀ p ∈ Icc a b, K₁ (p, p) * ∏ i ∈ s, Ks i (p, p) ≠ 0)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b)))
    (heq : generalizedAbelOperator j a b ((m : ℝ) - β)
        (fun q ↦ K₁ q * ∏ i ∈ s, Ks i q) f₁ =ᵐ[volume.restrict (Icc a b)]
      generalizedAbelOperator j a b ((m : ℝ) - β)
        (fun q ↦ K₁ q * ∏ i ∈ s, Ks i q) f₂) :
    f₁ =ᵐ[volume.restrict (Icc a b)] f₂ :=
  generalizedAbel_injective_ae hj hab hβ0 hβ1
    (hK₁.mul_smooth hj (HasSmoothVolterraDerivs.finset_prod hj hKs)) hdiag hf₁ hf₂ heq

/-- **Corollary 3.5 (`\label{corr2}`, existence and uniqueness on the $m$-fold antiderivative
range)** for product kernels `K₁ * ∏ i ∈ s, Ks i`. -/
theorem generalizedAbel_existsUnique_of_prod {ι : Type*} {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b β : ℝ} (hab : a ≤ b) {m : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : Finset ι)
    {K₁ : ℝ × ℝ → ℝ} {Ks : ι → ℝ × ℝ → ℝ} (hK₁ : HasGeneralizedAbelKernel j a b m K₁)
    (hKs : ∀ i ∈ s, HasSmoothVolterraDerivs j a b m (Ks i))
    (hdiag : ∀ p ∈ Icc a b, K₁ (p, p) * ∏ i ∈ s, Ks i (p, p) ≠ 0)
    {g g₀ rhs : ℝ → ℝ} (hg₀ : MemLp g₀ 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hg : g =ᵐ[volume.restrict (Icc a b)] iteratedVolterraAntideriv j a b m g₀)
    (hantideriv : (if β = 0 then g₀ else abelTransform j a b β g₀) =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p,
        (if β = 0 then generalizedAbelReducedKernel j a b m β
            (fun q ↦ K₁ q * ∏ i ∈ s, Ks i q)
            (hK₁.mul_smooth hj (HasSmoothVolterraDerivs.finset_prod hj hKs)) (r, r)
          else abelTransformKernel β (generalizedAbelReducedKernel j a b m β
            (fun q ↦ K₁ q * ∏ i ∈ s, Ks i q)
            (hK₁.mul_smooth hj (HasSmoothVolterraDerivs.finset_prod hj hKs))) (r, r)) *
          rhs r) :
    ∃! f : Lp ℝ 2 (volume.restrict (Icc a b)),
      generalizedAbelOperator j a b ((m : ℝ) - β) (fun q ↦ K₁ q * ∏ i ∈ s, Ks i q) f =ᵐ[
        volume.restrict (Icc a b)] g :=
  generalizedAbel_existsUnique_of_iteratedAntideriv hj hab hβ0 hβ1
    (hK₁.mul_smooth hj (HasSmoothVolterraDerivs.finset_prod hj hKs)) hdiag hg₀ hrhs hg hantideriv

/-- **Range erratum counterexample (`README.md#formalization-notes`)**: even under all hypotheses of
Theorem 3.2 and
Corollary 3.4 (`j = 0`, `a = 0`, `b = 1`, `m = 1`, `β = 0`, `K ≡ 1`), `generalizedAbelOperator` is
not surjective onto `L^2([0, 1])`: `g ≡ 1` lies in `L^2([0, 1])`, yet there exists no
`f ∈ L^2([0, 1])` with `generalizedAbelOperator 0 0 1 1 (fun _ ↦ 1) f =ᵐ[Icc 0 1] 1`. -/
theorem generalizedAbel_not_surjective_L2 :
    HasSmoothVolterraDerivs 0 0 1 1 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≠ 0) ∧
    MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ¬ ∃ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
      generalizedAbelOperator 0 0 1 1 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) f =ᵐ[volume.restrict
        (Icc (0 : ℝ) 1)] (fun _ ↦ (1 : ℝ)) := by
  refine ⟨HasSmoothVolterraDerivs.const (Or.inl rfl) 0 1 1 1, fun _ _ ↦ one_ne_zero, ?_, ?_⟩
  · have : Fact ((volume.restrict (Icc (0 : ℝ) 1)) univ < ⊤) := ⟨by simp⟩
    exact memLp_const (1 : ℝ)
  · rintro ⟨f, hf, heq⟩
    have heqOn := eqOn_Icc_of_continuousOn_of_ae_eq (by norm_num : (0 : ℝ) < 1)
      (continuousOn_generalizedAbelOperator (Or.inl rfl) zero_le_one continuousOn_const hf)
      continuousOn_const heq
    have h0 : generalizedAbelOperator 0 0 1 (1 : ℝ) (fun _ : ℝ × ℝ ↦ (1 : ℝ)) f 0 = 0 := by
      simp only [generalizedAbelOperator_apply, volterraSlice_zero, Icc_self,
        Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure]
    linarith [heqOn ⟨le_rfl, zero_le_one⟩, h0]

end Papers.arxiv_2306_08180

end
end
