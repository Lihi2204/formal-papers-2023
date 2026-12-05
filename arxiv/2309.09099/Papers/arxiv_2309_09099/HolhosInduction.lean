module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, "Simultaneous approximation by
   operators of exponential type", arXiv:2309.09099, https://arxiv.org/abs/2309.09099v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ExponentialType.Sikkema
public import Papers.arxiv_2309_09099.HolhosCalculus
public import Papers.arxiv_2309_09099.HolhosOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Inductive Derivative Step for Simultaneous Asymptotic Expansions

Internal inductive engine proving Eq. (`\ref{assertion-j}`) of Ulrich Abel,
*"Simultaneous approximation by operators of exponential type"* (`arXiv:2309.09099v1`, Section 4):
for `0 ≤ j ≤ r`, the `j`-th derivative of `(S_n f)(x)` expands as
`∑_{s = 0}^{2(q + r - j)} (μ_{n, s}(x) f^(s)(x) / s!)^(j) + o(n^{-(q + r - j)})`.

## Main declarations

* `Papers.arxiv_2309_09099.holhos_simultaneous_induction`: strong induction on the derivative
  order `j ≤ r` establishing Eq. (`\ref{assertion-j}`).

## Source correspondence

* `main.tex` (`arXiv:2309.09099v1`, Section 4,
  Eq. (`\ref{assertion-j}`) and Eq. (`\ref{formula-Snf-derivative-m+1}`)).

## Formalization Notes

* Requires the first-moment derivative growth condition `μ_{n, 1}^{(k)}(x) = O(n⁻¹)` omitted in
  Section 3; see `README.md#formalization-notes` Item 1.
-/

@[expose] public section

namespace Papers.arxiv_2309_09099

open Filter Set Asymptotics ContinuousMap PositiveLinearMap
open scoped ContDiff Nat Topology Polynomial

/-- Strong induction on `j ≤ r` proving Eq. (`\ref{assertion-j}`) of Theorem
`\ref{th-asymptotic-simultan}` for Holhoș-type operator sequences. -/
theorem holhos_simultaneous_induction
    {I : Set ℝ} (hconv : Convex ℝ I) (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I)
    {phi : ℝ → ℝ} {lam : ℕ → ℝ}
    {S : ℕ → polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hS : IsHolhosExpTypeSeq I phi lam S)
    {α β : ℝ} (hα : 0 < α) (hlam_lo : ∀ᶠ n : ℕ in atTop, α * (n : ℝ) ≤ lam n)
    (hlam_hi : ∀ᶠ n : ℕ in atTop, lam n ≤ β * (n : ℝ))
    {N r : ℕ} (hrN : r ≤ N)
    (hmu1 : ∀ k : ℕ,
      (fun n : ℕ ↦ iteratedDerivWithin k ((S n).polyCentralMomentFun 1) I x)
        =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) :
    ∀ j ≤ r, ∀ (m : ℕ) (f : ℝ → ℝ)
      (hf_cont : ContinuousOn f (closure I))
      (hf_growth : Real.IsPolyGrowthOn (closure I) m f),
      HasIteratedDerivOrderWithinAt (2 * N) f (closure I) x →
      (fun n : ℕ ↦
        iteratedDerivWithin j ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x -
          ∑ s ∈ Finset.range (2 * (N - j) + 1),
            iteratedDerivWithin j
              (fun y ↦ (S n).polyCentralMomentFun s y *
                (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
        =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (N - j))⁻¹ := by
  have hu_clos : UniqueDiffOn ℝ (closure I) := by
    by_cases hsub : I.Subsingleton
    · exfalso
      have hI_eq : I = {x} :=
        Set.Subset.antisymm (fun y hy ↦ hsub hy hx) (Set.singleton_subset_iff.mpr hx)
      have hux : UniqueDiffWithinAt ℝ {x} x := hI_eq ▸ hu x hx
      have h1 : derivWithin (fun t : ℝ ↦ t) {x} x = 1 :=
        (hasDerivWithinAt_id x {x}).derivWithin hux
      have h0 : derivWithin (fun _ : ℝ ↦ x) {x} x = 0 :=
        (hasDerivWithinAt_const x {x} x).derivWithin hux
      have heq : derivWithin (fun t : ℝ ↦ t) {x} x = derivWithin (fun _ : ℝ ↦ x) {x} x :=
        derivWithin_congr (fun _ hy ↦ Set.mem_singleton_iff.mp hy) rfl
      linarith
    · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
      have hint : (interior I).Nonempty := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a + b) / 2, mem_interior.mpr ⟨Set.Ioo a b,
            Set.Ioo_subset_Icc_self.trans (hconv.ordConnected.out ha hb),
            isOpen_Ioo, ⟨by linarith, by linarith⟩⟩⟩
        · exact ⟨(b + a) / 2, mem_interior.mpr ⟨Set.Ioo b a,
            Set.Ioo_subset_Icc_self.trans (hconv.ordConnected.out hb ha),
            isOpen_Ioo, ⟨by linarith, by linarith⟩⟩⟩
      exact fun y hy ↦ uniqueDiffWithinAt_closure.mpr (uniqueDiffWithinAt_convex hconv hint hy)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj m f hf_cont hf_growth hf_deriv
    match j with
    | 0 =>
      have hm_decay : ∀ s : ℕ,
          (fun n : ℕ ↦ (S n).polyCentralMomentFun s x) =O[atTop]
            fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹ := fun s ↦
        hS.polyCentralMomentFun_isBigO hu hx hα hlam_lo (fun k _ ↦ hmu1 k) (Smax := s) le_rfl
      have hsikk := sikkema_asymptotic_of_isPolyGrowthOn hconv hx hm_decay (N - 0)
        hf_cont hf_growth (hf_deriv.mono_order (by omega) (subset_closure hx))
      have hderiv_eq : ∀ s ≤ 2 * (N - 0),
          iteratedDerivWithin s f (closure I) x = iteratedDerivWithin s f I x := fun s hs ↦
        ((hasIteratedDerivOrderWithinAt_mono_set subset_closure hu hx
          (hf_deriv.mono_order (by omega) (subset_closure hx))).2).symm
      refine hsikk.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      simp only [iteratedDerivWithin_zero]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hderiv_eq s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), mul_comm]
    | d + 1 =>
      let P : ℕ := N - (d + 1)
      have hf_I : HasIteratedDerivOrderWithinAt (2 * N) f I x :=
        (hasIteratedDerivOrderWithinAt_mono_set subset_closure hu hx hf_deriv).1
      have h_ih_f : ∀ i ≤ d,
          (fun n : ℕ ↦
            iteratedDerivWithin i ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x -
              ∑ s ∈ Finset.range (2 * P + 3),
                iteratedDerivWithin i
                  (fun y ↦ (S n).polyCentralMomentFun s y *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
            =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := by
        intro i hi
        have hstep := ih i (by omega) (by omega) m f hf_cont hf_growth hf_deriv
        have hstep' := isLittleO_inv_pow_of_ge (by omega : P + 1 ≤ N - i) hstep
        have heq_sum : ∀ n : ℕ,
            (∑ s ∈ Finset.range (2 * (N - i) + 1),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) -
            (∑ s ∈ Finset.range (2 * P + 3),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) =
            ∑ s ∈ Finset.Ico (2 * P + 3) (2 * (N - i) + 1),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x := fun n ↦ by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 * P + 3 ≤ 2 * (N - i) + 1)]
          ring
        have htail :
            (fun n : ℕ ↦ ∑ s ∈ Finset.Ico (2 * P + 3) (2 * (N - i) + 1),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
              =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := by
          refine isLittleO_of_isBigO_succ ?_
          rw [show (fun n : ℕ ↦ ∑ s ∈ Finset.Ico (2 * P + 3) (2 * (N - i) + 1),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) =
              ∑ s ∈ Finset.Ico (2 * P + 3) (2 * (N - i) + 1), fun n : ℕ ↦
                iteratedDerivWithin i
                  (fun y ↦ (S n).polyCentralMomentFun s y *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x by
            ext n; simp]
          refine Asymptotics.IsBigO.sum fun s hs ↦ ?_
          have hs_lo : 2 * P + 3 ≤ s := (Finset.mem_Ico.mp hs).1
          have hs_hi : s ≤ 2 * (N - i) := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2
          have hfs : HasIteratedDerivOrderWithinAt i
              (fun y ↦ iteratedDerivWithin s f I y / (s.factorial : ℝ)) I x :=
            ((hf_I.mono_order (by omega : i + s ≤ 2 * N) hx).iteratedDerivWithin).div_const _
          have hbig_s := isBigO_iteratedDerivWithin_mul_smooth_of_isBigO hu hx
            ((eventually_ge_atTop 1).mono fun _ hn ↦ hS.contDiffOn_polyCentralMomentFun hu hn s)
            hfs fun k _ ↦ hS.iteratedDerivWithin_polyCentralMomentFun_isBigO hu hx hα hlam_lo
              (fun l _ ↦ hmu1 l) (Smax := s) (K := i) le_rfl (by omega)
          exact isBigO_inv_pow_mono_aux (by omega : P + 1 + 1 ≤ (s + 1) / 2) hbig_s
        refine (hstep'.add htail).congr' (Eventually.of_forall fun n ↦ ?_)
          (Eventually.of_forall fun _ ↦ rfl)
        linarith [heq_sum n]
      let ef : ℝ → ℝ := fun t ↦ t * f t
      have hef_cont : ContinuousOn ef (closure I) := continuous_id.continuousOn.mul hf_cont
      have hef_growth : Real.IsPolyGrowthOn (closure I) (1 + m) ef :=
        (Real.isPolyGrowthOn_id (closure I)).mul hf_growth
      have hef_deriv : HasIteratedDerivOrderWithinAt (2 * N) ef (closure I) x :=
        (HasIteratedDerivOrderWithinAt.of_contDiffOn hu_clos (subset_closure hx)
          (contDiff_id.contDiffOn)).mul hu_clos (subset_closure hx) hf_deriv
      have hef_F : ofPolyGrowthOn hef_cont hef_growth =
          polyGrowthMonomial (closure I) 1 * ofPolyGrowthOn hf_cont hf_growth := by
        apply Subtype.ext; ext t; simp [ef]
      have hef_I : HasIteratedDerivOrderWithinAt (2 * N) ef I x :=
        (hasIteratedDerivOrderWithinAt_mono_set subset_closure hu hx hef_deriv).1
      have h_ih_ef : ∀ i ≤ d,
          (fun n : ℕ ↦
            iteratedDerivWithin i
              (fun y ↦ (S n).evalOn
                (polyGrowthCenterShift (closure I) y * ofPolyGrowthOn hf_cont hf_growth) y) I x -
              ∑ s ∈ Finset.range (2 * P + 2),
                iteratedDerivWithin i
                  (fun y ↦ (S n).polyCentralMomentFun (s + 1) y *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
            =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := by
        intro i hi
        have hef_step := ih i (by omega) (by omega) (1 + m) ef hef_cont hef_growth hef_deriv
        have hef_step' := isLittleO_inv_pow_of_ge (by omega : P + 1 ≤ N - i) hef_step
        have heq_ef_sum : ∀ n : ℕ,
            (∑ s ∈ Finset.range (2 * (N - i) + 1),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s ef I y / (s.factorial : ℝ))) I x) -
            (∑ s ∈ Finset.range (2 * P + 3),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s ef I y / (s.factorial : ℝ))) I x) =
            ∑ s ∈ Finset.Ico (2 * P + 3) (2 * (N - i) + 1),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s ef I y / (s.factorial : ℝ))) I x := fun n ↦ by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 * P + 3 ≤ 2 * (N - i) + 1)]
          ring
        have htail_ef :
            (fun n : ℕ ↦ ∑ s ∈ Finset.Ico (2 * P + 3) (2 * (N - i) + 1),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s ef I y / (s.factorial : ℝ))) I x)
              =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := by
          refine isLittleO_of_isBigO_succ ?_
          rw [show (fun n : ℕ ↦ ∑ s ∈ Finset.Ico (2 * P + 3) (2 * (N - i) + 1),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s ef I y / (s.factorial : ℝ))) I x) =
              ∑ s ∈ Finset.Ico (2 * P + 3) (2 * (N - i) + 1), fun n : ℕ ↦
                iteratedDerivWithin i
                  (fun y ↦ (S n).polyCentralMomentFun s y *
                    (iteratedDerivWithin s ef I y / (s.factorial : ℝ))) I x by
            ext n; simp]
          refine Asymptotics.IsBigO.sum fun s hs ↦ ?_
          have hs_lo : 2 * P + 3 ≤ s := (Finset.mem_Ico.mp hs).1
          have hs_hi : s ≤ 2 * (N - i) := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2
          have hefs : HasIteratedDerivOrderWithinAt i
              (fun y ↦ iteratedDerivWithin s ef I y / (s.factorial : ℝ)) I x :=
            ((hef_I.mono_order (by omega : i + s ≤ 2 * N) hx).iteratedDerivWithin).div_const _
          have hbig_s := isBigO_iteratedDerivWithin_mul_smooth_of_isBigO hu hx
            ((eventually_ge_atTop 1).mono fun _ hn ↦ hS.contDiffOn_polyCentralMomentFun hu hn s)
            hefs fun k _ ↦ hS.iteratedDerivWithin_polyCentralMomentFun_isBigO hu hx hα hlam_lo
              (fun l _ ↦ hmu1 l) (Smax := s) (K := i) le_rfl (by omega)
          exact isBigO_inv_pow_mono_aux (by omega : P + 1 + 1 ≤ (s + 1) / 2) hbig_s
        have hef_trunc :
            (fun n : ℕ ↦
              iteratedDerivWithin i ((S n).evalOn (ofPolyGrowthOn hef_cont hef_growth)) I x -
                ∑ s ∈ Finset.range (2 * P + 3),
                  iteratedDerivWithin i
                    (fun y ↦ (S n).polyCentralMomentFun s y *
                      (iteratedDerivWithin s ef I y / (s.factorial : ℝ))) I x)
              =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := by
          refine (hef_step'.add htail_ef).congr' (Eventually.of_forall fun n ↦ ?_)
            (Eventually.of_forall fun _ ↦ rfl)
          linarith [heq_ef_sum n]
        have hy_step :
            (fun n : ℕ ↦
              iteratedDerivWithin i
                (fun y ↦ y * (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) I x -
                ∑ s ∈ Finset.range (2 * P + 3),
                  iteratedDerivWithin i
                    (fun y ↦ (S n).polyCentralMomentFun s y *
                      (y * iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
              =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := by
          have hcomb := ((h_ih_f i hi).const_mul_left x).add
            ((h_ih_f (i - 1) (by omega)).const_mul_left (i : ℝ))
          refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hSn_smooth : HasIteratedDerivOrderWithinAt i
              ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x :=
            HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((hS.contDiffOn_evalOn hu hn _).of_le (by simp))
          have hlhs := iteratedDerivWithin_id_mul_of_hasIteratedDerivOrderWithinAt hu hx hSn_smooth
          have hrhs : ∀ s ∈ Finset.range (2 * P + 3),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (y * iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x =
              x * iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x +
              (i : ℝ) * iteratedDerivWithin (i - 1)
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x := fun s hs ↦ by
            have hs_le : s ≤ 2 * P + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            have hfs : HasIteratedDerivOrderWithinAt i
                (fun y ↦ iteratedDerivWithin s f I y / (s.factorial : ℝ)) I x :=
              ((hf_I.mono_order (by omega : i + s ≤ 2 * N) hx).iteratedDerivWithin).div_const _
            have hmul_div : (fun y ↦ (S n).polyCentralMomentFun s y *
                (y * iteratedDerivWithin s f I y / (s.factorial : ℝ))) =
                fun y ↦ (S n).polyCentralMomentFun s y *
                  (y * (iteratedDerivWithin s f I y / (s.factorial : ℝ))) := by
              ext y; ring
            rw [hmul_div]
            exact iteratedDerivWithin_id_mul_product_eq hu hx
              (hS.contDiffOn_polyCentralMomentFun hu hn s) hfs
          rw [hlhs, Finset.sum_congr rfl hrhs, Finset.sum_add_distrib]
          simp_rw [← Finset.mul_sum]
          ring
        refine (hef_trunc.sub hy_step).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [eventually_ge_atTop 1] with n hn
        have h_eval_shift :
            (fun y ↦ (S n).evalOn
              (polyGrowthCenterShift (closure I) y * ofPolyGrowthOn hf_cont hf_growth) y) =ᶠ[𝓝[I] x]
            (fun y ↦ (S n).evalOn (ofPolyGrowthOn hef_cont hef_growth) y -
              y * (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) := by
          refine Eventually.of_forall fun y ↦ ?_
          dsimp only
          rw [hef_F, polyGrowthCenterShift_mul_eq_sub, (S n).evalOn_sub, (S n).evalOn_smul]
        rw [iteratedDerivWithin_congr_eventuallyEq h_eval_shift
          (h_eval_shift.self_of_nhdsWithin hx)]
        have hef_smooth := hS.contDiffOn_evalOn hu hn (ofPolyGrowthOn hef_cont hef_growth)
        have hf_smooth := hS.contDiffOn_evalOn hu hn (ofPolyGrowthOn hf_cont hf_growth)
        rw [show (fun y ↦ (S n).evalOn (ofPolyGrowthOn hef_cont hef_growth) y -
              y * (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) =
            fun y ↦ (S n).evalOn (ofPolyGrowthOn hef_cont hef_growth) y -
              id y * (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y from rfl,
          iteratedDerivWithin_sub_of_hasIteratedDerivOrderWithinAt hu hx
            (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx (hef_smooth.of_le (by simp)))
            (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((contDiffOn_id.mul hf_smooth).of_le (by simp)))]
        have hdiff_sums :
            (∑ s ∈ Finset.range (2 * P + 3),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s ef I y / (s.factorial : ℝ))) I x) -
            (∑ s ∈ Finset.range (2 * P + 3),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (y * iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) =
            ∑ s ∈ Finset.range (2 * P + 2),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun (s + 1) y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x := by
          rw [← Finset.sum_sub_distrib, show 2 * P + 3 = (2 * P + 2) + 1 by omega,
            Finset.sum_range_succ']
          have h0 : iteratedDerivWithin i
              (fun y ↦ (S n).polyCentralMomentFun 0 y *
                (iteratedDerivWithin 0 ef I y / ((0 : ℕ).factorial : ℝ))) I x -
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun 0 y *
                  (y * iteratedDerivWithin 0 f I y / ((0 : ℕ).factorial : ℝ))) I x = 0 := by
            simp [ef]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hs_le : s ≤ 2 * P + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rcases eq_or_ne i 0 with rfl | hi_ne
          · simp only [iteratedDerivWithin_zero]
            have hid_s1 := iteratedDerivWithin_id_mul_of_hasIteratedDerivOrderWithinAt hu hx
              (hf_I.mono_order (by omega : s + 1 ≤ 2 * N) hx)
            rw [show iteratedDerivWithin (s + 1) ef I x =
                x * iteratedDerivWithin (s + 1) f I x +
                  ((s + 1 : ℕ) : ℝ) * iteratedDerivWithin s f I x by
              simpa [ef, Nat.add_sub_cancel] using hid_s1]
            have hs1_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hfac_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
            rw [Nat.factorial_succ, Nat.cast_mul]; field_simp; ring
          · have hmu_s1 :
                HasIteratedDerivOrderWithinAt i ((S n).polyCentralMomentFun (s + 1)) I x :=
              HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
                ((hS.contDiffOn_polyCentralMomentFun hu hn (s + 1)).of_le (by simp))
            have hef_s1 : HasIteratedDerivOrderWithinAt i
                (fun y ↦ iteratedDerivWithin (s + 1) ef I y / ((s + 1).factorial : ℝ)) I x :=
              ((hef_I.mono_order (by omega : i + (s + 1) ≤ 2 * N) hx).iteratedDerivWithin).div_const
                _
            have hf_s1 : HasIteratedDerivOrderWithinAt i
                (fun y ↦ y * iteratedDerivWithin (s + 1) f I y / ((s + 1).factorial : ℝ)) I x := by
              have h1 := (hasIteratedDerivOrderWithinAt_id hu hx).mul hu hx
                ((hf_I.mono_order (by omega : i + (s + 1) ≤ 2 * N) hx).iteratedDerivWithin)
              exact ((HasIteratedDerivOrderWithinAt.congr_of_eqOn (fun y _ ↦ by ring) hx).mp
                (h1.div_const _))
            rw [← iteratedDerivWithin_sub_of_hasIteratedDerivOrderWithinAt hu hx
              (hmu_s1.mul hu hx hef_s1) (hmu_s1.mul hu hx hf_s1)]
            have hev_f : ∀ᶠ y in 𝓝[I] x, HasIteratedDerivOrderWithinAt (s + 1) f I y :=
              eventually_hasIteratedDerivOrderWithinAt_of_add_succ (j := i - 1) hx
                (hf_I.mono_order (by omega : (i - 1) + 1 + (s + 1) ≤ 2 * N) hx)
            have hev_eq :
                (fun y ↦ (S n).polyCentralMomentFun (s + 1) y *
                    (iteratedDerivWithin (s + 1) ef I y / ((s + 1).factorial : ℝ)) -
                  (S n).polyCentralMomentFun (s + 1) y *
                    (y * iteratedDerivWithin (s + 1) f I y / ((s + 1).factorial : ℝ)))
                =ᶠ[𝓝[I] x]
                (fun y ↦ (S n).polyCentralMomentFun (s + 1) y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) := by
              filter_upwards [eventually_mem_nhdsWithin, hev_f] with y hy hfy
              have hid_s1 := iteratedDerivWithin_id_mul_of_hasIteratedDerivOrderWithinAt hu hy hfy
              rw [show iteratedDerivWithin (s + 1) ef I y =
                  y * iteratedDerivWithin (s + 1) f I y +
                    ((s + 1 : ℕ) : ℝ) * iteratedDerivWithin s f I y by
                simpa [ef, Nat.add_sub_cancel] using hid_s1]
              have hs1_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hfac_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
              rw [Nat.factorial_succ, Nat.cast_mul]; field_simp; ring
            exact iteratedDerivWithin_congr_eventuallyEq hev_eq (hev_eq.self_of_nhdsWithin hx)
        change iteratedDerivWithin i ((S n).evalOn (ofPolyGrowthOn hef_cont hef_growth)) I x -
            ∑ s ∈ Finset.range (2 * P + 3),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s ef I y / (s.factorial : ℝ))) I x -
          (iteratedDerivWithin i
              (fun y ↦ y * (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) I x -
            ∑ s ∈ Finset.range (2 * P + 3),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (y * iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) =
          iteratedDerivWithin i ((S n).evalOn (ofPolyGrowthOn hef_cont hef_growth)) I x -
            iteratedDerivWithin i
              (fun y ↦ y * (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) I x -
            ∑ s ∈ Finset.range (2 * P + 2),
              iteratedDerivWithin i
                (fun y ↦ (S n).polyCentralMomentFun (s + 1) y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x
        linarith [hdiff_sums]
      have h_ih_mu1 : ∀ i ≤ d,
          (fun n : ℕ ↦
            iteratedDerivWithin i
              (fun y ↦ (S n).polyCentralMomentFun 1 y *
                (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) I x -
              ∑ s ∈ Finset.range (2 * P + 2),
                iteratedDerivWithin i
                  (fun y ↦ ((S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
            =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := by
        intro i hi
        have hleib_op : ∀ᶠ n : ℕ in atTop,
            iteratedDerivWithin i
              (fun y ↦ (S n).polyCentralMomentFun 1 y *
                (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) I x =
            ∑ k ∈ Finset.range (i + 1),
              (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
                iteratedDerivWithin k ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          rw [iteratedDerivWithin_mul_of_hasIteratedDerivOrderWithinAt hu hx
            (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((hS.contDiffOn_polyCentralMomentFun hu hn 1).of_le (by simp)))
            (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((hS.contDiffOn_evalOn hu hn _).of_le (by simp))),
            ← Finset.sum_flip]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Nat.choose_symm hki, Nat.sub_sub_self hki]
        have hmain_k : ∀ k ∈ Finset.range (i + 1),
            (fun n : ℕ ↦
              (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
                (iteratedDerivWithin k ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x -
                  ∑ s ∈ Finset.range (2 * (N - k) + 1),
                    iteratedDerivWithin k
                      (fun y ↦ (S n).polyCentralMomentFun s y *
                        (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x))
              =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := fun k hk ↦ by
          have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hihk := ih k (by omega) (by omega) m f hf_cont hf_growth hf_deriv
          have hprod := (hmu1 (i - k)).mul_isLittleO hihk
          refine isLittleO_inv_pow_of_ge (by omega : P + 1 ≤ 1 + (N - k))
            ((hprod.const_mul_left (i.choose k : ℝ)).congr'
              (Eventually.of_forall fun _ ↦ by ring)
              (Eventually.of_forall fun n ↦ by dsimp only; rw [pow_add, mul_inv]))
        have hsum_k :
            (fun n : ℕ ↦ ∑ k ∈ Finset.range (i + 1),
              (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
                (iteratedDerivWithin k ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x -
                  ∑ s ∈ Finset.range (2 * (N - k) + 1),
                    iteratedDerivWithin k
                      (fun y ↦ (S n).polyCentralMomentFun s y *
                        (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x))
              =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := by
          rw [show (fun n : ℕ ↦ ∑ k ∈ Finset.range (i + 1),
              (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
                (iteratedDerivWithin k ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x -
                  ∑ s ∈ Finset.range (2 * (N - k) + 1),
                    iteratedDerivWithin k
                      (fun y ↦ (S n).polyCentralMomentFun s y *
                        (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)) =
              ∑ k ∈ Finset.range (i + 1), fun n : ℕ ↦
                (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
                  (iteratedDerivWithin k ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x -
                    ∑ s ∈ Finset.range (2 * (N - k) + 1),
                      iteratedDerivWithin k
                        (fun y ↦ (S n).polyCentralMomentFun s y *
                          (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) by
            ext n; simp]
          exact Asymptotics.IsLittleO.sum fun k hk ↦ hmain_k k hk
        have htail_k : ∀ k ∈ Finset.range (i + 1),
            (fun n : ℕ ↦
              (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
                ∑ s ∈ Finset.Ico (2 * P + 2) (2 * (N - k) + 1),
                  iteratedDerivWithin k
                    (fun y ↦ (S n).polyCentralMomentFun s y *
                      (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
              =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := fun k hk ↦ by
          have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          refine isLittleO_of_isBigO_succ ?_
          have hsum_s :
              (fun n : ℕ ↦ ∑ s ∈ Finset.Ico (2 * P + 2) (2 * (N - k) + 1),
                iteratedDerivWithin k
                  (fun y ↦ (S n).polyCentralMomentFun s y *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
                =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := by
            rw [show (fun n : ℕ ↦ ∑ s ∈ Finset.Ico (2 * P + 2) (2 * (N - k) + 1),
                iteratedDerivWithin k
                  (fun y ↦ (S n).polyCentralMomentFun s y *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) =
                ∑ s ∈ Finset.Ico (2 * P + 2) (2 * (N - k) + 1), fun n : ℕ ↦
                  iteratedDerivWithin k
                    (fun y ↦ (S n).polyCentralMomentFun s y *
                      (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x by
              ext n; simp]
            refine Asymptotics.IsBigO.sum fun s hs ↦ ?_
            have hs_lo : 2 * P + 2 ≤ s := (Finset.mem_Ico.mp hs).1
            have hs_hi : s ≤ 2 * (N - k) := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2
            have hfs : HasIteratedDerivOrderWithinAt k
                (fun y ↦ iteratedDerivWithin s f I y / (s.factorial : ℝ)) I x :=
              ((hf_I.mono_order (by omega : k + s ≤ 2 * N) hx).iteratedDerivWithin).div_const _
            have hbig_s := isBigO_iteratedDerivWithin_mul_smooth_of_isBigO hu hx
              ((eventually_ge_atTop 1).mono fun _ hn ↦ hS.contDiffOn_polyCentralMomentFun hu hn s)
              hfs fun l _ ↦ hS.iteratedDerivWithin_polyCentralMomentFun_isBigO hu hx hα hlam_lo
                (fun r' _ ↦ hmu1 r') (Smax := s) (K := k) le_rfl (by omega)
            exact isBigO_inv_pow_mono_aux (by omega : P + 1 ≤ (s + 1) / 2) hbig_s
          have hprod := (hmu1 (i - k)).mul hsum_s
          refine (hprod.const_mul_left (i.choose k : ℝ)).congr'
            (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun n ↦ ?_)
          dsimp only; rw [show P + 1 + 1 = 1 + (P + 1) by omega, pow_add, mul_inv]; ring
        have htail_sum :
            (fun n : ℕ ↦ ∑ k ∈ Finset.range (i + 1),
              (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
                ∑ s ∈ Finset.Ico (2 * P + 2) (2 * (N - k) + 1),
                  iteratedDerivWithin k
                    (fun y ↦ (S n).polyCentralMomentFun s y *
                      (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
              =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (P + 1))⁻¹ := by
          rw [show (fun n : ℕ ↦ ∑ k ∈ Finset.range (i + 1),
              (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
                ∑ s ∈ Finset.Ico (2 * P + 2) (2 * (N - k) + 1),
                  iteratedDerivWithin k
                    (fun y ↦ (S n).polyCentralMomentFun s y *
                      (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) =
              ∑ k ∈ Finset.range (i + 1), fun n : ℕ ↦
                (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
                  ∑ s ∈ Finset.Ico (2 * P + 2) (2 * (N - k) + 1),
                    iteratedDerivWithin k
                      (fun y ↦ (S n).polyCentralMomentFun s y *
                        (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x by
            ext n; simp]
          exact Asymptotics.IsLittleO.sum fun k hk ↦ htail_k k hk
        refine (hsum_k.add htail_sum).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [hleib_op, eventually_ge_atTop 1] with n hleib hn
        rw [hleib]
        have hrecomb :
            (∑ k ∈ Finset.range (i + 1),
              (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
                ∑ s ∈ Finset.range (2 * P + 2),
                  iteratedDerivWithin k
                    (fun y ↦ (S n).polyCentralMomentFun s y *
                      (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) =
            ∑ s ∈ Finset.range (2 * P + 2),
              iteratedDerivWithin i
                (fun y ↦ ((S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hs_le : s ≤ 2 * P + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hmu1_pt : HasIteratedDerivOrderWithinAt i ((S n).polyCentralMomentFun 1) I x :=
            HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((hS.contDiffOn_polyCentralMomentFun hu hn 1).of_le (by simp))
          have hmus_pt : HasIteratedDerivOrderWithinAt i ((S n).polyCentralMomentFun s) I x :=
            HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((hS.contDiffOn_polyCentralMomentFun hu hn s).of_le (by simp))
          have hfs_pt : HasIteratedDerivOrderWithinAt i
              (fun y ↦ iteratedDerivWithin s f I y / (s.factorial : ℝ)) I x :=
            ((hf_I.mono_order (by omega : i + s ≤ 2 * N) hx).iteratedDerivWithin).div_const _
          rw [show (fun y ↦ ((S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
              (iteratedDerivWithin s f I y / (s.factorial : ℝ))) =
              fun y ↦ (S n).polyCentralMomentFun 1 y * ((S n).polyCentralMomentFun s y *
                (iteratedDerivWithin s f I y / (s.factorial : ℝ))) by ext y; ring,
            iteratedDerivWithin_mul_of_hasIteratedDerivOrderWithinAt hu hx hmu1_pt
              (hmus_pt.mul hu hx hfs_pt),
            ← Finset.sum_flip]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Nat.choose_symm hki, Nat.sub_sub_self hki]
        have hsplit_k : ∀ k ∈ Finset.range (i + 1),
            (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
              (iteratedDerivWithin k ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x -
                ∑ s ∈ Finset.range (2 * (N - k) + 1),
                  iteratedDerivWithin k
                    (fun y ↦ (S n).polyCentralMomentFun s y *
                      (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) +
            (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
              ∑ s ∈ Finset.Ico (2 * P + 2) (2 * (N - k) + 1),
                iteratedDerivWithin k
                  (fun y ↦ (S n).polyCentralMomentFun s y *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x =
            (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
              iteratedDerivWithin k ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x -
            (i.choose k : ℝ) * iteratedDerivWithin (i - k) ((S n).polyCentralMomentFun 1) I x *
              ∑ s ∈ Finset.range (2 * P + 2),
                iteratedDerivWithin k
                  (fun y ↦ (S n).polyCentralMomentFun s y *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x := fun k hk ↦ by
          have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 * P + 2 ≤ 2 * (N - k) + 1)]
          ring
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit_k, Finset.sum_sub_distrib,
          hrecomb]
      have hlam_bigO : (fun n : ℕ ↦ lam n) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
        refine Asymptotics.IsBigO.of_bound β ?_
        filter_upwards [hlam_hi, eventually_ge_atTop 1] with n hn_hi hn1
        have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlam_pos : 0 < lam n := hS.scale_pos hn1
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlam_pos, abs_of_pos hn_pos]
        exact hn_hi
      have h_step_d : ∀ i ≤ d,
          (fun n : ℕ ↦
            (d.choose i : ℝ) * iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x *
              (iteratedDerivWithin i
                (fun y ↦ (S n).evalOn
                  (polyGrowthCenterShift (closure I) y * ofPolyGrowthOn hf_cont hf_growth) y) I x -
                iteratedDerivWithin i
                  (fun y ↦ (S n).polyCentralMomentFun 1 y *
                    (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) I x) -
            (d.choose i : ℝ) * iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x *
              ∑ s ∈ Finset.range (2 * P + 2),
                iteratedDerivWithin i
                  (fun y ↦ ((S n).polyCentralMomentFun (s + 1) y -
                    (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)
            =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ P)⁻¹ := fun i hi ↦ by
        have hinv_phi_eq : ∀ n : ℕ,
            iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x =
              lam n * iteratedDerivWithin (d - i) (fun y ↦ (phi y)⁻¹) I x := fun n ↦ by
          rw [show (fun y ↦ lam n / phi y) = fun y ↦ lam n * (phi y)⁻¹ by ext y; ring,
            iteratedDerivWithin_const_mul_field]
        have hsub_i := (h_ih_ef i hi).sub (h_ih_mu1 i hi)
        have hmul := hlam_bigO.mul_isLittleO
          (hsub_i.const_mul_left ((d.choose i : ℝ) *
            iteratedDerivWithin (d - i) (fun y ↦ (phi y)⁻¹) I x))
        refine hmul.congr' ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with n hn
          rw [hinv_phi_eq n]
          have hsum_sub :
              (∑ s ∈ Finset.range (2 * P + 2),
                iteratedDerivWithin i
                  (fun y ↦ (S n).polyCentralMomentFun (s + 1) y *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) -
              (∑ s ∈ Finset.range (2 * P + 2),
                iteratedDerivWithin i
                  (fun y ↦ ((S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) =
              ∑ s ∈ Finset.range (2 * P + 2),
                iteratedDerivWithin i
                  (fun y ↦ ((S n).polyCentralMomentFun (s + 1) y -
                    (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hs_le : s ≤ 2 * P + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            have hmu_s1 :
                HasIteratedDerivOrderWithinAt i ((S n).polyCentralMomentFun (s + 1)) I x :=
              HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
                ((hS.contDiffOn_polyCentralMomentFun hu hn (s + 1)).of_le (by simp))
            have hmu_1s : HasIteratedDerivOrderWithinAt i
                (fun y ↦ (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) I x :=
              HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
                (((hS.contDiffOn_polyCentralMomentFun hu hn 1).mul
                  (hS.contDiffOn_polyCentralMomentFun hu hn s)).of_le (by simp))
            have hfs : HasIteratedDerivOrderWithinAt i
                (fun y ↦ iteratedDerivWithin s f I y / (s.factorial : ℝ)) I x :=
              ((hf_I.mono_order (by omega : i + s ≤ 2 * N) hx).iteratedDerivWithin).div_const _
            rw [← iteratedDerivWithin_sub_of_hasIteratedDerivOrderWithinAt hu hx
              (hmu_s1.mul hu hx hfs) (hmu_1s.mul hu hx hfs)]
            have heq_y :
                (fun y ↦ (S n).polyCentralMomentFun (s + 1) y *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ)) -
                  ((S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) =
                fun y ↦ ((S n).polyCentralMomentFun (s + 1) y -
                  (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ)) := by ext y; ring
            rw [heq_y]
          simp_rw [mul_assoc] at hsum_sub ⊢
          rw [← hsum_sub]; ring
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [pow_succ, mul_inv]; field_simp
      have h_total_d :
          (fun n : ℕ ↦ ∑ i ∈ Finset.range (d + 1),
            ((d.choose i : ℝ) * iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x *
              (iteratedDerivWithin i
                (fun y ↦ (S n).evalOn
                  (polyGrowthCenterShift (closure I) y * ofPolyGrowthOn hf_cont hf_growth) y) I x -
                iteratedDerivWithin i
                  (fun y ↦ (S n).polyCentralMomentFun 1 y *
                    (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) I x) -
            (d.choose i : ℝ) * iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x *
              ∑ s ∈ Finset.range (2 * P + 2),
                iteratedDerivWithin i
                  (fun y ↦ ((S n).polyCentralMomentFun (s + 1) y -
                    (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x))
            =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ P)⁻¹ := by
        rw [show (fun n : ℕ ↦ ∑ i ∈ Finset.range (d + 1),
            ((d.choose i : ℝ) * iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x *
              (iteratedDerivWithin i
                (fun y ↦ (S n).evalOn
                  (polyGrowthCenterShift (closure I) y * ofPolyGrowthOn hf_cont hf_growth) y) I x -
                iteratedDerivWithin i
                  (fun y ↦ (S n).polyCentralMomentFun 1 y *
                    (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) I x) -
            (d.choose i : ℝ) * iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x *
              ∑ s ∈ Finset.range (2 * P + 2),
                iteratedDerivWithin i
                  (fun y ↦ ((S n).polyCentralMomentFun (s + 1) y -
                    (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x)) =
            ∑ i ∈ Finset.range (d + 1), fun n : ℕ ↦
              (d.choose i : ℝ) * iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x *
                (iteratedDerivWithin i
                  (fun y ↦ (S n).evalOn
                    (polyGrowthCenterShift (closure I) y *
                      ofPolyGrowthOn hf_cont hf_growth) y) I x -
                  iteratedDerivWithin i
                    (fun y ↦ (S n).polyCentralMomentFun 1 y *
                      (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) I x) -
              (d.choose i : ℝ) * iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x *
                ∑ s ∈ Finset.range (2 * P + 2),
                  iteratedDerivWithin i
                    (fun y ↦ ((S n).polyCentralMomentFun (s + 1) y -
                      (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                      (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x by
          ext n; simp]
        exact Asymptotics.IsLittleO.sum fun i hi ↦
          h_step_d i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have h_boundary :
          (fun n : ℕ ↦
            iteratedDerivWithin d
              (fun y ↦ derivWithin ((S n).polyCentralMomentFun (2 * P + 1)) I y *
                (iteratedDerivWithin (2 * P + 1) f I y / ((2 * P + 1).factorial : ℝ))) I x)
            =o[atTop] fun n : ℕ ↦ ((n : ℝ) ^ P)⁻¹ := by
        refine isLittleO_of_isBigO_succ ?_
        have hfs : HasIteratedDerivOrderWithinAt d
            (fun y ↦ iteratedDerivWithin (2 * P + 1) f I y / ((2 * P + 1).factorial : ℝ)) I x :=
          ((hf_I.mono_order (by omega : d + (2 * P + 1) ≤ 2 * N) hx).iteratedDerivWithin).div_const
            _
        exact isBigO_iteratedDerivWithin_mul_smooth_of_isBigO hu hx
          ((eventually_ge_atTop 1).mono fun _ hn ↦
            (hS.contDiffOn_polyCentralMomentFun hu hn (2 * P + 1)).derivWithin hu (by simp))
          hfs fun k hk ↦ by
            have hdec := hS.iteratedDerivWithin_polyCentralMomentFun_isBigO hu hx hα hlam_lo
              (fun l _ ↦ hmu1 l) (Smax := 2 * P + 1) (K := d + 1)
              le_rfl (by omega : k + 1 ≤ d + 1)
            refine hdec.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
            · dsimp only; rw [← iteratedDerivWithin_succ']
            · dsimp only; rw [show (2 * P + 1 + 1) / 2 = P + 1 by omega]
      refine (h_total_d.add h_boundary).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hF_smooth := hS.contDiffOn_evalOn hu hn (ofPolyGrowthOn hf_cont hf_growth)
      have hshift_smooth := hS.contDiffOn_centerShift_pow_mul hu hn 1
        (ofPolyGrowthOn hf_cont hf_growth)
      have hmu1_smooth := hS.contDiffOn_polyCentralMomentFun hu hn 1
      have hlam_phi_smooth : ContDiffOn ℝ ∞ (fun y ↦ lam n / phi y) I :=
        contDiffOn_const.div (hS.contDiffOn_profile.of_le (by simp))
          fun _ hy ↦ hS.profile_ne_zero hy
      have hderiv_lhs :
          iteratedDerivWithin (d + 1) ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I x =
            ∑ i ∈ Finset.range (d + 1),
              (d.choose i : ℝ) * iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x *
                (iteratedDerivWithin i
                  (fun y ↦ (S n).evalOn
                    (polyGrowthCenterShift (closure I) y *
                      ofPolyGrowthOn hf_cont hf_growth) y) I x -
                  iteratedDerivWithin i
                    (fun y ↦ (S n).polyCentralMomentFun 1 y *
                      (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) I x) := by
        have hev_deriv : derivWithin ((S n).evalOn (ofPolyGrowthOn hf_cont hf_growth)) I =ᶠ[𝓝[I] x]
            fun y ↦ (lam n / phi y) *
              ((S n).evalOn
                (polyGrowthCenterShift (closure I) y * ofPolyGrowthOn hf_cont hf_growth) y -
                (S n).polyCentralMomentFun 1 y *
                  (S n).evalOn (ofPolyGrowthOn hf_cont hf_growth) y) := by
          filter_upwards [eventually_mem_nhdsWithin] with y hy
          exact hS.derivWithin_evalOn hu hn (ofPolyGrowthOn hf_cont hf_growth) hy
        have hshift_smooth' : ContDiffOn ℝ ∞
            (fun x ↦ (S n).evalOn
              (polyGrowthCenterShift (closure I) x * ofPolyGrowthOn hf_cont hf_growth) x) I := by
          simpa only [pow_one] using hshift_smooth
        rw [iteratedDerivWithin_succ',
          iteratedDerivWithin_congr_eventuallyEq hev_deriv (hev_deriv.self_of_nhdsWithin hx),
          iteratedDerivWithin_mul_of_hasIteratedDerivOrderWithinAt hu hx
            (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx (hlam_phi_smooth.of_le (by simp)))
            (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((hshift_smooth'.sub (hmu1_smooth.mul hF_smooth)).of_le (by simp))),
          ← Finset.sum_flip]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.choose_symm hid, Nat.sub_sub_self hid,
          iteratedDerivWithin_sub_of_hasIteratedDerivOrderWithinAt hu hx
            (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx (hshift_smooth'.of_le (by simp)))
            (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((hmu1_smooth.mul hF_smooth).of_le (by simp)))]
      have hrec_sum :
          (∑ i ∈ Finset.range (d + 1),
            (d.choose i : ℝ) * iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x *
              ∑ s ∈ Finset.range (2 * P + 2),
                iteratedDerivWithin i
                  (fun y ↦ ((S n).polyCentralMomentFun (s + 1) y -
                    (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) =
          ∑ s ∈ Finset.range (2 * P + 2),
            iteratedDerivWithin d
              (fun y ↦ ((s : ℝ) * (S n).polyCentralMomentFun (s - 1) y +
                derivWithin ((S n).polyCentralMomentFun s) I y) *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_le : s ≤ 2 * P + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hmu_diff_smooth : ContDiffOn ℝ ∞ (fun y ↦
            ((S n).polyCentralMomentFun (s + 1) y -
              (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y)) I :=
          (hS.contDiffOn_polyCentralMomentFun hu hn (s + 1)).sub
            (hmu1_smooth.mul (hS.contDiffOn_polyCentralMomentFun hu hn s))
        have hfs : HasIteratedDerivOrderWithinAt d
            (fun y ↦ iteratedDerivWithin s f I y / (s.factorial : ℝ)) I x :=
          ((hf_I.mono_order (by omega : d + s ≤ 2 * N) hx).iteratedDerivWithin).div_const _
        have hleib_s := iteratedDerivWithin_mul_of_hasIteratedDerivOrderWithinAt hu hx
          (HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx (hlam_phi_smooth.of_le (by simp)))
          ((HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
            (hmu_diff_smooth.of_le (by simp))).mul hu hx hfs)
        rw [← Finset.sum_flip] at hleib_s
        have hleib_s' :
            (∑ i ∈ Finset.range (d + 1),
              (d.choose i : ℝ) * iteratedDerivWithin (d - i) (fun y ↦ lam n / phi y) I x *
                iteratedDerivWithin i
                  (fun y ↦ ((S n).polyCentralMomentFun (s + 1) y -
                    (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                    (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) =
            iteratedDerivWithin d
              (fun y ↦ (lam n / phi y) *
                (((S n).polyCentralMomentFun (s + 1) y -
                  (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ)))) I x := by
          rw [hleib_s]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Nat.choose_symm hid, Nat.sub_sub_self hid]
        rw [hleib_s']
        have hev_rec :
            (fun y ↦ (lam n / phi y) *
              (((S n).polyCentralMomentFun (s + 1) y -
                (S n).polyCentralMomentFun 1 y * (S n).polyCentralMomentFun s y) *
                (iteratedDerivWithin s f I y / (s.factorial : ℝ)))) =ᶠ[𝓝[I] x]
            (fun y ↦ ((s : ℝ) * (S n).polyCentralMomentFun (s - 1) y +
              derivWithin ((S n).polyCentralMomentFun s) I y) *
                (iteratedDerivWithin s f I y / (s.factorial : ℝ))) := by
          filter_upwards [eventually_mem_nhdsWithin] with y hy
          rw [← mul_assoc, hS.centralMoment_recurrence hu hn s hy]
        exact iteratedDerivWithin_congr_eventuallyEq hev_rec (hev_rec.self_of_nhdsWithin hx)
      have htelescope :
          (∑ s ∈ Finset.range (2 * P + 2),
            iteratedDerivWithin d
              (fun y ↦ ((s : ℝ) * (S n).polyCentralMomentFun (s - 1) y +
                derivWithin ((S n).polyCentralMomentFun s) I y) *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) =
          (∑ s ∈ Finset.range (2 * P + 1),
            iteratedDerivWithin (d + 1)
              (fun y ↦ (S n).polyCentralMomentFun s y *
                (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) +
          iteratedDerivWithin d
            (fun y ↦ derivWithin ((S n).polyCentralMomentFun (2 * P + 1)) I y *
              (iteratedDerivWithin (2 * P + 1) f I y / ((2 * P + 1).factorial : ℝ))) I x := by
        have hsplit : ∀ s ∈ Finset.range (2 * P + 2),
            iteratedDerivWithin d
              (fun y ↦ ((s : ℝ) * (S n).polyCentralMomentFun (s - 1) y +
                derivWithin ((S n).polyCentralMomentFun s) I y) *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x =
            iteratedDerivWithin d
              (fun y ↦ (s : ℝ) * (S n).polyCentralMomentFun (s - 1) y *
                (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x +
            iteratedDerivWithin d
              (fun y ↦ derivWithin ((S n).polyCentralMomentFun s) I y *
                (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x := fun s hs ↦ by
          have hs_le : s ≤ 2 * P + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hmus1 : HasIteratedDerivOrderWithinAt d ((S n).polyCentralMomentFun (s - 1)) I x :=
            HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((hS.contDiffOn_polyCentralMomentFun hu hn (s - 1)).of_le (by simp))
          have hmus_d : HasIteratedDerivOrderWithinAt d
              (derivWithin ((S n).polyCentralMomentFun s) I) I x :=
            HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((hS.contDiffOn_polyCentralMomentFun hu hn s).derivWithin (m := d) hu (by simp))
          have hfs : HasIteratedDerivOrderWithinAt d
              (fun y ↦ iteratedDerivWithin s f I y / (s.factorial : ℝ)) I x :=
            ((hf_I.mono_order (by omega : d + s ≤ 2 * N) hx).iteratedDerivWithin).div_const _
          have hadd := iteratedDerivWithin_add_of_hasIteratedDerivOrderWithinAt hu hx
            ((hmus1.const_mul (s : ℝ)).mul hu hx hfs) (hmus_d.mul hu hx hfs)
          rw [← hadd]
          have heq_s :
              (fun y ↦ (s : ℝ) * (S n).polyCentralMomentFun (s - 1) y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ)) +
                derivWithin ((S n).polyCentralMomentFun s) I y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) =
              fun y ↦ ((s : ℝ) * (S n).polyCentralMomentFun (s - 1) y +
                derivWithin ((S n).polyCentralMomentFun s) I y) *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ)) := by ext y; ring
          rw [heq_s]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
          show 2 * P + 2 = (2 * P + 1) + 1 by omega]
        conv_lhs =>
          arg 1
          rw [Finset.sum_range_succ']
        conv_lhs =>
          arg 2
          rw [Finset.sum_range_succ]
        have hzero0 : iteratedDerivWithin d
            (fun y ↦ ((0 : ℕ) : ℝ) * (S n).polyCentralMomentFun (0 - 1) y *
              (iteratedDerivWithin 0 f I y / ((0 : ℕ).factorial : ℝ))) I x = 0 := by simp
        rw [hzero0, add_zero]
        have hcomb : ∀ s ∈ Finset.range (2 * P + 1),
            iteratedDerivWithin d
              (fun y ↦ derivWithin ((S n).polyCentralMomentFun s) I y *
                (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x +
            iteratedDerivWithin d
              (fun y ↦ ((s + 1 : ℕ) : ℝ) * (S n).polyCentralMomentFun (s + 1 - 1) y *
                (iteratedDerivWithin (s + 1) f I y / ((s + 1).factorial : ℝ))) I x =
            iteratedDerivWithin (d + 1)
              (fun y ↦ (S n).polyCentralMomentFun s y *
                (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x := fun s hs ↦ by
          have hs_le : s ≤ 2 * P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hmus : HasIteratedDerivOrderWithinAt d ((S n).polyCentralMomentFun s) I x :=
            HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((hS.contDiffOn_polyCentralMomentFun hu hn s).of_le (by simp))
          have hmus_d : HasIteratedDerivOrderWithinAt d
              (derivWithin ((S n).polyCentralMomentFun s) I) I x :=
            HasIteratedDerivOrderWithinAt.of_contDiffOn hu hx
              ((hS.contDiffOn_polyCentralMomentFun hu hn s).derivWithin (m := d) hu (by simp))
          have hfs : HasIteratedDerivOrderWithinAt d
              (fun y ↦ iteratedDerivWithin s f I y / (s.factorial : ℝ)) I x :=
            ((hf_I.mono_order (by omega : d + s ≤ 2 * N) hx).iteratedDerivWithin).div_const _
          have hfs1 : HasIteratedDerivOrderWithinAt d
              (fun y ↦ iteratedDerivWithin (s + 1) f I y / ((s + 1).factorial : ℝ)) I x :=
            ((hf_I.mono_order (by omega : d + (s + 1) ≤ 2 * N) hx).iteratedDerivWithin).div_const _
          have hadd := iteratedDerivWithin_add_of_hasIteratedDerivOrderWithinAt hu hx
            (hmus_d.mul hu hx hfs) ((hmus.const_mul ((s + 1 : ℕ) : ℝ)).mul hu hx hfs1)
          simp only [Nat.add_sub_cancel]
          rw [← hadd, iteratedDerivWithin_succ' (n := d)]
          have hev_f : ∀ᶠ y in 𝓝[I] x, HasIteratedDerivOrderWithinAt (s + 1) f I y :=
            eventually_hasIteratedDerivOrderWithinAt_of_add_succ (j := d) hx
              (hf_I.mono_order (by omega : d + 1 + (s + 1) ≤ 2 * N) hx)
          have hev_prod :
              (fun y ↦ derivWithin ((S n).polyCentralMomentFun s) I y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ)) +
                ((s + 1 : ℕ) : ℝ) * (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin (s + 1) f I y / ((s + 1).factorial : ℝ)))
              =ᶠ[𝓝[I] x]
              derivWithin (fun y ↦ (S n).polyCentralMomentFun s y *
                (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I := by
            filter_upwards [eventually_mem_nhdsWithin, hev_f] with y hy hfy
            have hdy_mu : HasDerivWithinAt ((S n).polyCentralMomentFun s)
                (derivWithin ((S n).polyCentralMomentFun s) I y) I y :=
              ((hS.contDiffOn_polyCentralMomentFun hu hn s).differentiableOn
                (by simp) y hy).hasDerivWithinAt
            have hdy_f : HasDerivWithinAt
                (fun z ↦ iteratedDerivWithin s f I z / (s.factorial : ℝ))
                (iteratedDerivWithin (s + 1) f I y / (s.factorial : ℝ)) I y := by
              have h1 : HasIteratedDerivOrderWithinAt 1 (iteratedDerivWithin s f I) I y := by
                rw [add_comm] at hfy
                exact hfy.iteratedDerivWithin
              have h2 := h1.hasDerivWithinAt.div_const (s.factorial : ℝ)
              rw [← iteratedDerivWithin_succ] at h2
              exact h2
            rw [(hdy_mu.fun_mul hdy_f).derivWithin (hu y hy)]
            have hs1_ne : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hfac_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
            rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
          exact iteratedDerivWithin_congr_eventuallyEq hev_prod (hev_prod.self_of_nhdsWithin hx)
        have hsum_pair :
            (∑ s ∈ Finset.range (2 * P + 1),
              iteratedDerivWithin d
                (fun y ↦ derivWithin ((S n).polyCentralMomentFun s) I y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x) +
            (∑ s ∈ Finset.range (2 * P + 1),
              iteratedDerivWithin d
                (fun y ↦ ((s + 1 : ℕ) : ℝ) * (S n).polyCentralMomentFun (s + 1 - 1) y *
                  (iteratedDerivWithin (s + 1) f I y / ((s + 1).factorial : ℝ))) I x) =
            ∑ s ∈ Finset.range (2 * P + 1),
              iteratedDerivWithin (d + 1)
                (fun y ↦ (S n).polyCentralMomentFun s y *
                  (iteratedDerivWithin s f I y / (s.factorial : ℝ))) I x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl hcomb
        linarith [hsum_pair]
      rw [Finset.sum_sub_distrib, hderiv_lhs, hrec_sum, htelescope]
      have hP_eq : 2 * (N - (d + 1)) + 1 = 2 * P + 1 := rfl
      rw [hP_eq]
      ring

end Papers.arxiv_2309_09099
