module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar, Ayyaneh Dallaki, Javad
   Baradaran, "On abstract results of operator representation of frames in Hilbert spaces",
   arXiv:2301.06183 (v1), https://arxiv.org/abs/2301.06183. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Papers.arxiv_2301_06183.Defs
public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Operator Representation of Frames in Hilbert Spaces: Preliminary Results

Formalization and proofs under standard Lean axioms of the cited preliminary results in
Section 1 of Cheshmavar, Dallaki, and Baradaran (*On abstract results of operator representation
of frames in Hilbert spaces*, `arXiv:2301.06183v1`).

## Main declarations

- `Papers.arxiv_2301_06183.linearIndependent_iff_exists_linearMap_iterate`:
  Christensen–Hasannasab (2019) characterization of sequences spanning an infinite-dimensional
  subspace that admit a linear forward-shift representation (Proposition 1.2).
- `Papers.arxiv_2301_06183.isClosed_range_of_isHilbertFrame_iterate`:
  Christensen–Hasannasab (2019) closed-range theorem for bounded operators generating a cyclic
  frame (Proposition 1.3).
- `Papers.arxiv_2301_06183.tendsto_adjoint_pow_zero_of_isHilbertFrame_iterate`:
  Aldroubi–Petrosyan (2016) strong stability `(T^*)^n φ → 0` for cyclic frame generators
  (Theorem 1.4).
- `Papers.arxiv_2301_06183.isHilbertFrame_of_casazzaChristensen_perturbation`:
  Casazza–Christensen (1997) frame perturbation theorem (Theorem 1.5).

## Source correspondence

From `main.tex` (`arXiv:2301.06183v1`, Section 1):

- Proposition 1.2 (`main.tex:172–182`): `linearIndependent_iff_exists_linearMap_iterate`.
- Proposition 1.3 (`main.tex:186–190`): `isClosed_range_of_isHilbertFrame_iterate`.
- Theorem 1.4 (`main.tex:193–198`): `tendsto_adjoint_pow_zero_of_isHilbertFrame_iterate`.
- Theorem 1.5 (`main.tex:201–218`): `isHilbertFrame_of_casazzaChristensen_perturbation`.

## Formalization notes

None in this module.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2301_06183

section Prop1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Proposition 1.2 (`main.tex:172–182`, Christensen–Hasannasab 2019)**: for a sequence
`f : ℕ → H` whose linear span `Submodule.span ℂ (Set.range f)` is infinite-dimensional, `f` is
`ℂ`-linearly independent iff there exists a `ℂ`-linear operator
`T : Submodule.span ℂ (Set.range f) →ₗ[ℂ] H` shifting `f k` to `f (k + 1)` for every `k : ℕ`. -/
theorem linearIndependent_iff_exists_linearMap_iterate {f : ℕ → H}
    (hinf : ¬ FiniteDimensional ℂ (Submodule.span ℂ (Set.range f))) :
    LinearIndependent ℂ f ↔
      ∃ T : Submodule.span ℂ (Set.range f) →ₗ[ℂ] H,
        ∀ k : ℕ, f (k + 1) = T ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩ := by
  classical
  refine ⟨fun hli ↦ ?_, fun ⟨T, hT⟩ ↦ ?_⟩
  · let b : Module.Basis ℕ ℂ (Submodule.span ℂ (Set.range f)) := Module.Basis.span hli
    refine ⟨b.constr ℂ (fun k : ℕ ↦ f (k + 1)), fun k ↦ ?_⟩
    have hbk : b k = ⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩ := Module.Basis.span_apply hli k
    rw [← hbk, Module.Basis.constr_basis]
  · by_contra hdep
    rw [not_linearIndependent_iff] at hdep
    obtain ⟨s, g₀, hsum0, i₀, hi₀s, hgi₀⟩ := hdep
    let g : ℕ → ℂ := fun i ↦ if i ∈ s then g₀ i else 0
    have hsum_g : ∑ i ∈ s, g i • f i = 0 := by
      rw [← hsum0]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [g, hi]
    let s₀ : Finset ℕ := s.filter (fun i ↦ g i ≠ 0)
    have hs₀ : s₀.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀s, by simp [g, hi₀s, hgi₀]⟩⟩
    let N : ℕ := s₀.max' hs₀
    have hN_mem : N ∈ s₀ := Finset.max'_mem s₀ hs₀
    have hgN : g N ≠ 0 := (Finset.mem_filter.mp hN_mem).2
    have hleN : ∀ i : ℕ, g i ≠ 0 → i ≤ N := fun i hgi ↦ by
      have his : i ∈ s := by by_contra hns; simp [g, hns] at hgi
      exact Finset.le_max' s₀ i (Finset.mem_filter.mpr ⟨his, hgi⟩)
    have hs_eq_s₀ : ∑ i ∈ s, g i • f i = ∑ i ∈ s₀, g i • f i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ s) fun i his hns₀ ↦ ?_
      have hgi0 : g i = 0 := by
        by_contra hne; exact hns₀ (Finset.mem_filter.mpr ⟨his, hne⟩)
      simp [hgi0]
    have hrange_eq_s₀ : ∑ i ∈ Finset.range (N + 1), g i • f i = ∑ i ∈ s₀, g i • f i := by
      symm
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hleN i (Finset.mem_filter.mp hi).2))) fun i _ hns₀ ↦ ?_
      have hgi0 : g i = 0 := by
        by_contra hne
        have his : i ∈ s := by by_contra hns; simp [g, hns] at hne
        exact hns₀ (Finset.mem_filter.mpr ⟨his, hne⟩)
      simp [hgi0]
    have hrange_sum : ∑ i ∈ Finset.range (N + 1), g i • f i = 0 := by
      rw [hrange_eq_s₀, ← hs_eq_s₀, hsum_g]
    rw [Finset.sum_range_succ] at hrange_sum
    let V : Submodule ℂ H := Submodule.span ℂ (f '' (Finset.range N : Set ℕ))
    have hfN_mem : f N ∈ V := by
      have heq : f N = ∑ i ∈ Finset.range N, (-(g N)⁻¹ * g i) • f i := by
        have h1 : g N • f N = -(∑ i ∈ Finset.range N, g i • f i) :=
          eq_neg_of_add_eq_zero_right hrange_sum
        calc f N = ((g N)⁻¹ * g N) • f N := by rw [inv_mul_cancel₀ hgN, one_smul]
          _ = (g N)⁻¹ • (g N • f N) := mul_smul _ _ _
          _ = (g N)⁻¹ • (-(∑ i ∈ Finset.range N, g i • f i)) := by rw [h1]
          _ = ∑ i ∈ Finset.range N, (-(g N)⁻¹ * g i) • f i := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, ← neg_smul, neg_mul]
      rw [heq]
      refine Submodule.sum_mem V fun i hi ↦ Submodule.smul_mem V _ ?_
      exact Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
    have hT_maps : ∀ (x : H) (hx : x ∈ Submodule.span ℂ (Set.range f)),
        x ∈ V → T ⟨x, hx⟩ ∈ V := by
      intro x hx hxV
      induction hxV using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        have hiN : i < N := Finset.mem_range.mp hi
        have hTi : T ⟨f i, hx⟩ = f (i + 1) := (hT i).symm
        rw [hTi]
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hiN) with hlt | heq
        · exact Submodule.subset_span ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), rfl⟩
        · rw [Nat.succ_eq_add_one] at heq; rw [heq]; exact hfN_mem
      | zero =>
        have h0 : (⟨0, hx⟩ : Submodule.span ℂ (Set.range f)) = 0 := rfl
        rw [h0, map_zero]
        exact V.zero_mem
      | add u v hu hv ihu ihv =>
        have hu_sp : u ∈ Submodule.span ℂ (Set.range f) :=
          Submodule.span_mono (Set.image_subset_range _ _) hu
        have hv_sp : v ∈ Submodule.span ℂ (Set.range f) :=
          Submodule.span_mono (Set.image_subset_range _ _) hv
        have hadd : (⟨u + v, hx⟩ : Submodule.span ℂ (Set.range f)) =
            ⟨u, hu_sp⟩ + ⟨v, hv_sp⟩ := rfl
        rw [hadd, map_add]
        exact V.add_mem (ihu hu_sp) (ihv hv_sp)
      | smul c u hu ihu =>
        have hu_sp : u ∈ Submodule.span ℂ (Set.range f) :=
          Submodule.span_mono (Set.image_subset_range _ _) hu
        have hsmul : (⟨c • u, hx⟩ : Submodule.span ℂ (Set.range f)) =
            c • ⟨u, hu_sp⟩ := rfl
        rw [hsmul, map_smul]
        exact V.smul_mem c (ihu hu_sp)
    have hall : ∀ m : ℕ, f m ∈ V := by
      intro m
      induction m with
      | zero =>
        rcases eq_or_ne N 0 with hN0 | hN0
        · rw [hN0] at hfN_mem; exact hfN_mem
        · exact Submodule.subset_span
            ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN0)), rfl⟩
      | succ k ih =>
        rw [hT k]
        exact hT_maps (f k) (Submodule.subset_span ⟨k, rfl⟩) ih
    have hle : Submodule.span ℂ (Set.range f) ≤ V :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hall)
    have : FiniteDimensional ℂ V :=
      FiniteDimensional.span_of_finite ℂ ((Finset.range N).finite_toSet.image f)
    exact hinf (Submodule.finiteDimensional_of_le hle)

end Prop1

section Prop2AndThm1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma synthesisCLM_comp_unilateralRightShift {T : H →L[ℂ] H} {φ : H} {B : ℝ}
    (hv : IsBesselFamily ℂ (fun k : ℕ ↦ (T ^ k) φ) B) :
    T.comp hv.synthesisCLM = hv.synthesisCLM.comp unilateralRightShift := by
  ext c
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h1 : HasSum (fun k : ℕ ↦ c k • (T ^ (k + 1)) φ) (T (hv.synthesisCLM c)) := by
    have h0 := T.hasSum (hv.hasSum_synthesisCLM c)
    simpa only [map_smul, ← mul_apply_eq_comp, ← pow_succ'] using h0
  have h2 : HasSum (fun k : ℕ ↦ (unilateralRightShift c) k • (T ^ k) φ)
      (hv.synthesisCLM (unilateralRightShift c)) :=
    hv.hasSum_synthesisCLM (unilateralRightShift c)
  have h3 : HasSum (fun k : ℕ ↦ c k • (T ^ (k + 1)) φ)
      (hv.synthesisCLM (unilateralRightShift c)) := by
    have h2' := (hasSum_nat_add_iff' 1
      (f := fun k : ℕ ↦ (unilateralRightShift c : ℕ → ℂ) k • (T ^ k) φ)).mpr h2
    simpa using h2'
  exact h1.unique h3

private def shiftLeftFun (x : ℕ → ℂ) (n : ℕ) : ℂ := x (n + 1)

private lemma memℓp_shiftLeftFun {x : lp (fun _ : ℕ ↦ ℂ) 2} :
    Memℓp (shiftLeftFun x) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  rw [h2]; simp_rw [Real.rpow_two]
  have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  exact hx.comp_injective (add_left_injective 1)

private lemma range_unilateralRightShift_eq_ker :
    Set.range unilateralRightShift =
      (LinearMap.ker (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0 :
        lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  ext d
  simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  change (∃ c, unilateralRightShift c = d) ↔ d 0 = 0
  refine ⟨?_, fun hd0 ↦ ?_⟩
  · rintro ⟨c, rfl⟩; simp
  · refine ⟨⟨shiftLeftFun d, memℓp_shiftLeftFun⟩, ?_⟩
    ext n
    cases n with
    | zero => simpa using hd0.symm
    | succ m => simp [shiftLeftFun]

/-- **Proposition 1.3 (`main.tex:186–190`, Christensen–Hasannasab 2019)**: if `{T^k φ}_{k=0}^∞`
is a Hilbert frame for `H` for some `T ∈ B(H)` and `φ ∈ H`, then `T` has closed range. -/
theorem isClosed_range_of_isHilbertFrame_iterate {T : H →L[ℂ] H} {φ : H} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) φ) A B) :
    IsClosed (Set.range T) := by
  let hv := hf.isBesselFamily
  let U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H := hv.synthesisCLM
  have hU_surj : Function.Surjective U :=
    hv.exists_isHilbertFrame_iff_surjective_synthesisCLM.mp ⟨A, B, hf⟩
  have hcomm : T.comp U = U.comp unilateralRightShift :=
    synthesisCLM_comp_unilateralRightShift hv
  have hrange : Set.range T = U '' Set.range unilateralRightShift := by
    calc Set.range T = Set.range (T.comp U) := by
          ext y; simp only [Set.mem_range, ContinuousLinearMap.comp_apply]
          exact ⟨fun ⟨x, hx⟩ ↦ let ⟨c, hc⟩ := hU_surj x; ⟨c, hc ▸ hx⟩, fun ⟨c, hc⟩ ↦ ⟨U c, hc⟩⟩
      _ = Set.range (U.comp unilateralRightShift) := by rw [hcomm]
      _ = U '' Set.range unilateralRightShift := Set.range_comp U unilateralRightShift
  rw [hrange, range_unilateralRightShift_eq_ker]
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0
  let W : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := LinearMap.ker (e0 : _ →ₗ[ℂ] ℂ)
  let K : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := LinearMap.ker (U : _ →ₗ[ℂ] H)
  change IsClosed (U '' (W : Set (lp (fun _ : ℕ ↦ ℂ) 2)))
  by_cases hKW : K ≤ W
  · have hpre : U ⁻¹' (U '' (W : Set _)) = (W : Set _) := by
      ext c
      simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
      refine ⟨fun ⟨w, hwW, hUw⟩ ↦ ?_, fun hcW ↦ ⟨c, hcW, rfl⟩⟩
      have hdiff : c - w ∈ K := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hUw, sub_self]
      have hsub : c = w + (c - w) := (add_sub_cancel w c).symm
      rw [hsub]
      exact W.add_mem hwW (hKW hdiff)
    have hW_closed : IsClosed (W : Set (lp (fun _ : ℕ ↦ ℂ) 2)) :=
      ContinuousLinearMap.isClosed_ker e0
    have hquot : Topology.IsQuotientMap U :=
      (U.isOpenMap hU_surj).isQuotientMap U.continuous hU_surj
    rw [← hquot.isClosed_preimage, hpre]
    exact hW_closed
  · obtain ⟨k, hkK, hkW⟩ := IsConcreteLE.not_le_iff_exists.mp hKW
    have hk0 : k 0 ≠ 0 := by
      change ¬ ((e0 k : ℂ) = 0) at hkW
      exact hkW
    have hUk : U k = 0 := by
      simpa [K, LinearMap.mem_ker] using hkK
    have huniv : U '' (W : Set _) = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      obtain ⟨c, rfl⟩ := hU_surj y
      let a : ℂ := c 0 / k 0
      refine ⟨c - a • k, ?_, ?_⟩
      · change (c - a • k) 0 = 0
        rw [lp.coeFn_sub, lp.coeFn_smul]
        simp [a, div_mul_cancel₀ _ hk0]
      · rw [map_sub, map_smul, hUk, smul_zero, sub_zero]
    rw [huniv]
    exact isClosed_univ

private lemma inner_pow_adjoint_right (T : H →L[ℂ] H) (n : ℕ) (x y : H) :
    ⟪x, (T.adjoint ^ n) y⟫_ℂ = ⟪(T ^ n) x, y⟫_ℂ := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right, ih,
      ← mul_apply_eq_comp, ← pow_succ]

/-- **Theorem 1.4 (`main.tex:193–198`, Aldroubi–Petrosyan 2016)**: if `{T^n f}_{n=0}^∞` is a frame
for `H`, then `(T^*)^n φ → 0` as `n → ∞` for every `φ ∈ H`. -/
theorem tendsto_adjoint_pow_zero_of_isHilbertFrame_iterate {T : H →L[ℂ] H} {f : H} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (fun n : ℕ ↦ (T ^ n) f) A B) (φ : H) :
    Tendsto (fun n : ℕ ↦ (T.adjoint ^ n) φ) atTop (𝓝 0) := by
  obtain ⟨hA, _, hbound⟩ := isHilbertFrame_iff.mp hf
  have hsum0 : Summable (fun m : ℕ ↦ ‖⟪(T ^ m) f, φ⟫_ℂ‖ ^ 2) := by
    simpa using (hbound φ).1
  have htail : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, ‖⟪(T ^ (n + k)) f, φ⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    have hdiff : ∀ n : ℕ, (∑' k : ℕ, ‖⟪(T ^ (n + k)) f, φ⟫_ℂ‖ ^ 2) =
        (∑' m : ℕ, ‖⟪(T ^ m) f, φ⟫_ℂ‖ ^ 2) - ∑ m ∈ Finset.range n, ‖⟪(T ^ m) f, φ⟫_ℂ‖ ^ 2 := by
      intro n
      have hhs := (hasSum_nat_add_iff' n (f := fun m : ℕ ↦ ‖⟪(T ^ m) f, φ⟫_ℂ‖ ^ 2)).mpr
        hsum0.hasSum
      simp_rw [Nat.add_comm _ n] at hhs
      exact hhs.tsum_eq
    simp_rw [hdiff]
    have hlim0 : Tendsto (fun n : ℕ ↦ (∑' m : ℕ, ‖⟪(T ^ m) f, φ⟫_ℂ‖ ^ 2) -
        ∑ m ∈ Finset.range n, ‖⟪(T ^ m) f, φ⟫_ℂ‖ ^ 2) atTop
        (𝓝 ((∑' m : ℕ, ‖⟪(T ^ m) f, φ⟫_ℂ‖ ^ 2) - ∑' m : ℕ, ‖⟪(T ^ m) f, φ⟫_ℂ‖ ^ 2)) :=
      tendsto_const_nhds.sub hsum0.hasSum.tendsto_sum_nat
    simpa using hlim0
  have hle : ∀ n : ℕ, ‖(T.adjoint ^ n) φ‖ ^ 2 ≤
      A⁻¹ * ∑' k : ℕ, ‖⟪(T ^ (n + k)) f, φ⟫_ℂ‖ ^ 2 := by
    intro n
    rw [le_inv_mul_iff₀ hA]
    have hn := (hbound ((T.adjoint ^ n) φ)).2.1
    have hshift : ∀ k : ℕ, ‖⟪(T ^ k) f, (T.adjoint ^ n) φ⟫_ℂ‖ ^ 2 =
        ‖⟪(T ^ (n + k)) f, φ⟫_ℂ‖ ^ 2 := fun k ↦ by
      rw [inner_pow_adjoint_right, ← mul_apply_eq_comp, ← pow_add]
    simpa only [hshift] using hn
  have hnorm_sq : Tendsto (fun n : ℕ ↦ ‖(T.adjoint ^ n) φ‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hle (by simpa using htail.const_mul A⁻¹)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖(T.adjoint ^ n) φ‖ ^ 2)) atTop
      (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

end Prop2AndThm1

section Thm2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma nearby_invertible_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {R₁ R₂ : E →L[ℂ] E} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ x : E, c₀ * ‖x‖ ≤ ‖R₁ x‖)
    (hbij : Function.Bijective R₁)
    (hdiff : ‖R₂ - R₁‖ < c₀) :
    Function.Bijective R₂ := by
  let e : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective R₁
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have he_symm_norm : ‖(e.symm : E →L[ℂ] E)‖ ≤ c₀⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc₀.le) fun y ↦ ?_
    change ‖e.symm y‖ ≤ c₀⁻¹ * ‖y‖
    rw [le_inv_mul_iff₀ hc₀]
    simpa [e] using hlow (e.symm y)
  let delta : E →L[ℂ] E := (e.symm : E →L[ℂ] E).comp (R₂ - R₁)
  have hdelta_lt : ‖delta‖ < 1 := by
    calc ‖delta‖ ≤ ‖(e.symm : E →L[ℂ] E)‖ * ‖R₂ - R₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ c₀⁻¹ * ‖R₂ - R₁‖ := mul_le_mul_of_nonneg_right he_symm_norm (norm_nonneg _)
      _ < c₀⁻¹ * c₀ := mul_lt_mul_of_pos_left hdiff (inv_pos.mpr hc₀)
      _ = 1 := inv_mul_cancel₀ hc₀.ne'
  let u : (E →L[ℂ] E)ˣ := Units.oneSub (-delta) (by simpa using hdelta_lt)
  have hu_eq : (u : E →L[ℂ] E) = (e.symm : E →L[ℂ] E).comp R₂ := by
    ext x
    simp only [u, Units.val_oneSub, sub_neg_eq_add, add_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, delta, sub_apply, map_sub]
    have hex : e.symm (R₁ x) = x := e.symm_apply_apply x
    change x + (e.symm (R₂ x) - e.symm (R₁ x)) = e.symm (R₂ x)
    rw [hex]; abel
  have hu_bij : Function.Bijective (u : E →L[ℂ] E) :=
    (ContinuousLinearMap.isUnit_iff_bijective).mp u.isUnit
  rw [hu_eq] at hu_bij
  exact ⟨fun x y hxy ↦ hu_bij.1 (by simp [hxy]),
    fun y ↦ let ⟨x, hx⟩ := hu_bij.2 (e.symm y); ⟨x, e.symm.injective hx⟩⟩

/-- **Theorem 1.5 (`main.tex:201–218`, Casazza–Christensen 1997)**: if `{f_k}_{k=0}^∞` is an
`(A, B)`-frame for `H` and `{g_k}_{k=0}^∞` satisfies the finite-sum perturbation bound with
`0 ≤ λ₁, λ₂, μ` and `max (λ₁ + μ / √A) λ₂ < 1`, then `{g_k}_{k=0}^∞` is a Hilbert frame for `H`
with frame bounds `A * (1 - (λ₁ + λ₂ + μ / √A) / (1 + λ₂)) ^ 2` and
`B * (1 + (λ₁ + λ₂ + μ / √B) / (1 - λ₂)) ^ 2`. -/
theorem isHilbertFrame_of_casazzaChristensen_perturbation
    {f g : ℕ → H} {A B lam1 lam2 mu : ℝ}
    (hf : IsHilbertFrame ℂ f A B)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hmu : 0 ≤ mu)
    (hmax : max (lam1 + mu / Real.sqrt A) lam2 < 1)
    (hpert : ∀ (n : ℕ) (c : ℕ → ℂ),
      ‖∑ k ∈ Finset.range n, c k • (f k - g k)‖ ≤
        lam1 * ‖∑ k ∈ Finset.range n, c k • f k‖ +
        lam2 * ‖∑ k ∈ Finset.range n, c k • g k‖ +
        mu * Real.sqrt (∑ k ∈ Finset.range n, ‖c k‖ ^ 2)) :
    IsHilbertFrame ℂ g
      (A * (1 - (lam1 + lam2 + mu / Real.sqrt A) / (1 + lam2)) ^ 2)
      (B * (1 + (lam1 + lam2 + mu / Real.sqrt B) / (1 - lam2)) ^ 2) := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have hB : 0 < B := hA.trans_le hAB
  have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsqrtB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have halpha_lt : lam1 + mu / Real.sqrt A < 1 := (le_max_left _ _).trans_lt hmax
  have hlam2_lt : lam2 < 1 := (le_max_right _ _).trans_lt hmax
  have h1lam2 : 0 < 1 - lam2 := sub_pos.mpr hlam2_lt
  have h1plam2 : 0 < 1 + lam2 := by linarith
  -- Step 1: Upper Bessel bound for `g`.
  let CB : ℝ := ((1 + lam1) * Real.sqrt B + mu) / (1 - lam2)
  have hCB_nonneg : 0 ≤ CB := by positivity
  have hfin_g : ∀ (n : ℕ) (c : ℕ → ℂ),
      ‖∑ k ∈ Finset.range n, c k • g k‖ ≤
        CB * Real.sqrt (∑ k ∈ Finset.range n, ‖c k‖ ^ 2) := by
    intro n c
    have hf_bound : ‖∑ k ∈ Finset.range n, c k • f k‖ ≤
        Real.sqrt B * Real.sqrt (∑ k ∈ Finset.range n, ‖c k‖ ^ 2) := by
      let clp : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ k ∈ Finset.range n, lp.single 2 k (c k)
      have hsyn := hf.isBesselFamily.synthesisCLM_sum_single (Finset.range n) c
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hcnorm : ‖clp‖ = Real.sqrt (∑ k ∈ Finset.range n, ‖c k‖ ^ 2) := by
        have hn := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by rw [h2]; positivity)
          c (Finset.range n)
        rw [h2] at hn
        have hsq : ‖clp‖ ^ 2 = ∑ k ∈ Finset.range n, ‖c k‖ ^ 2 := by
          simpa [clp, Real.rpow_two] using hn
        rw [← hsq, Real.sqrt_sq (norm_nonneg clp)]
      rw [← hsyn, ← hcnorm]
      exact (hf.isBesselFamily.synthesisCLM.le_opNorm clp).trans
        (mul_le_mul_of_nonneg_right hf.isBesselFamily.norm_synthesisCLM_le (norm_nonneg clp))
    have htri : ‖∑ k ∈ Finset.range n, c k • g k‖ ≤
        ‖∑ k ∈ Finset.range n, c k • f k‖ + ‖∑ k ∈ Finset.range n, c k • (f k - g k)‖ := by
      have heq : (∑ k ∈ Finset.range n, c k • g k) =
          (∑ k ∈ Finset.range n, c k • f k) - ∑ k ∈ Finset.range n, c k • (f k - g k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_sub, sub_sub_cancel]
      rw [heq]; exact norm_sub_le _ _
    have hp := hpert n c
    have hlin : (1 - lam2) * ‖∑ k ∈ Finset.range n, c k • g k‖ ≤
        ((1 + lam1) * Real.sqrt B + mu) * Real.sqrt (∑ k ∈ Finset.range n, ‖c k‖ ^ 2) := by
      nlinarith
    dsimp only [CB]
    rw [div_mul_eq_mul_div, le_div_iff₀' h1lam2]
    exact hlin
  have hg_bessel : IsBesselFamily ℂ g (CB ^ 2) := by
    refine isBesselFamily_iff.mpr ⟨sq_nonneg CB, fun x ↦ ?_⟩
    have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, ‖⟪g k, x⟫_ℂ‖ ^ 2 ≤ CB ^ 2 * ‖x‖ ^ 2 := by
      intro n
      set S := ∑ k ∈ Finset.range n, ‖⟪g k, x⟫_ℂ‖ ^ 2
      by_cases hS : S = 0
      · rw [hS]; positivity
      have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS)
      let w := ∑ k ∈ Finset.range n, ⟪g k, x⟫_ℂ • g k
      have hre : RCLike.re ⟪w, x⟫_ℂ = S := by
        simp only [w, S, sum_inner, inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow, map_sum,
          RCLike.ofReal_re]
      have h1 : S ≤ CB * Real.sqrt S * ‖x‖ := by
        calc S = RCLike.re ⟪w, x⟫_ℂ := hre.symm
          _ ≤ ‖w‖ * ‖x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm w x)
          _ ≤ (CB * Real.sqrt S) * ‖x‖ := mul_le_mul_of_nonneg_right (hfin_g n _) (norm_nonneg x)
      have h2 : S * S ≤ S * (CB ^ 2 * ‖x‖ ^ 2) := by
        calc S * S = S ^ 2 := (sq S).symm
          _ ≤ (CB * Real.sqrt S * ‖x‖) ^ 2 := pow_le_pow_left₀ hS_pos.le h1 2
          _ = CB ^ 2 * (Real.sqrt S ^ 2) * ‖x‖ ^ 2 := by ring
          _ = S * (CB ^ 2 * ‖x‖ ^ 2) := by rw [Real.sq_sqrt hS_pos.le]; ring
      exact le_of_mul_le_mul_left h2 hS_pos
    have hfin : ∀ F : Finset ℕ, ∑ k ∈ F, ‖⟪g k, x⟫_ℂ‖ ^ 2 ≤ CB ^ 2 * ‖x‖ ^ 2 := fun F ↦ by
      obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range F
      exact (Finset.sum_le_sum_of_subset_of_nonneg hn fun _ _ _ ↦ sq_nonneg _).trans (hpart n)
    have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  -- Step 2: Pass perturbation inequality to all `c : ℓ²(ℕ, ℂ)` and construct homotopy `R t`.
  let Uf := hf.isBesselFamily.synthesisCLM
  let Ug := hg_bessel.synthesisCLM
  have hpert_lp : ∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
      ‖Uf c - Ug c‖ ≤ lam1 * ‖Uf c‖ + lam2 * ‖Ug c‖ + mu * ‖c‖ := by
    intro c
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hlim_lhs : Tendsto (fun n : ℕ ↦ ‖∑ k ∈ Finset.range n, c k • (f k - g k)‖)
        atTop (𝓝 ‖Uf c - Ug c‖) := by
      have hsub : ∀ n : ℕ, (∑ k ∈ Finset.range n, c k • (f k - g k)) =
          (∑ k ∈ Finset.range n, c k • f k) - ∑ k ∈ Finset.range n, c k • g k := fun n ↦ by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ smul_sub _ _ _
      simp_rw [hsub]
      exact ((hf.isBesselFamily.hasSum_synthesisCLM c).tendsto_sum_nat.sub
        (hg_bessel.hasSum_synthesisCLM c).tendsto_sum_nat).norm
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        lam1 * ‖∑ k ∈ Finset.range n, c k • f k‖ +
        lam2 * ‖∑ k ∈ Finset.range n, c k • g k‖ +
        mu * Real.sqrt (∑ k ∈ Finset.range n, ‖c k‖ ^ 2))
        atTop (𝓝 (lam1 * ‖Uf c‖ + lam2 * ‖Ug c‖ + mu * ‖c‖)) := by
      have hc_sum : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ‖c k‖ ^ 2) atTop (𝓝 (‖c‖ ^ 2)) := by
        have hn := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) c
        rw [h2] at hn; simpa [Real.rpow_two] using hn.tendsto_sum_nat
      have hc_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (∑ k ∈ Finset.range n, ‖c k‖ ^ 2))
          atTop (𝓝 ‖c‖) := by
        have hcomp : Tendsto (fun n : ℕ ↦ Real.sqrt (∑ k ∈ Finset.range n, ‖c k‖ ^ 2))
            atTop (𝓝 (Real.sqrt (‖c‖ ^ 2))) :=
          (Real.continuous_sqrt.tendsto (‖c‖ ^ 2)).comp hc_sum
        simpa [Real.sqrt_sq (norm_nonneg c)] using hcomp
      exact ((tendsto_const_nhds.mul
        (hf.isBesselFamily.hasSum_synthesisCLM c).tendsto_sum_nat.norm).add
        (tendsto_const_nhds.mul (hg_bessel.hasSum_synthesisCLM c).tendsto_sum_nat.norm)).add
        (tendsto_const_nhds.mul hc_sqrt)
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ hpert n c)
  let Tf_dual := hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM
  let R : ℝ → (H →L[ℂ] H) := fun t ↦ ((1 - t : ℂ) • Uf + (t : ℂ) • Ug).comp Tf_dual
  have hR0 : R 0 = ContinuousLinearMap.id ℂ H := by
    ext x
    simp [R, Uf, Tf_dual]
  let alpha : ℝ := lam1 + mu / Real.sqrt A
  let c0 : ℝ := min (1 - alpha) (1 - lam2) / (1 + lam2)
  have hc0_pos : 0 < c0 := by
    have : 0 < min (1 - alpha) (1 - lam2) := lt_min (sub_pos.mpr halpha_lt) h1lam2
    exact div_pos this h1plam2
  have hR_comb : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ x : H,
      (1 - (t * alpha + (1 - t) * lam2)) * ‖x‖ ≤ (1 + lam2) * ‖R t x‖ := by
    intro t ht0 ht1 x
    rcases eq_or_ne t 0 with rfl | ht_ne
    · rw [hR0, ContinuousLinearMap.id_apply]
      nlinarith [norm_nonneg x]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_ne)
      let c := Tf_dual x
      have hUfc : Uf c = x := hf.synthesisCLM_dualFamily_analysisCLM x
      have hcnorm : ‖c‖ ≤ Real.sqrt (A⁻¹) * ‖x‖ :=
        hf.norm_dualFamily_analysisCLM_apply_le x
      have hmu_c : mu * ‖c‖ ≤ (mu / Real.sqrt A) * ‖x‖ := by
        calc mu * ‖c‖ ≤ mu * (Real.sqrt (A⁻¹) * ‖x‖) :=
              mul_le_mul_of_nonneg_left hcnorm hmu
          _ = (mu / Real.sqrt A) * ‖x‖ := by
              rw [Real.sqrt_inv, div_eq_mul_inv]; ring
      have hRtx : R t x = ((1 - t : ℂ) • x) + ((t : ℂ) • Ug c) := by
        simp [R, c, hUfc]
      have hUgc_eq : (t : ℂ) • Ug c = R t x - ((1 - t : ℂ) • x) := by
        rw [hRtx]; abel
      have hdiff_eq : (t : ℂ) • (Uf c - Ug c) = x - R t x := by
        rw [smul_sub, hUfc, hUgc_eq]
        have h1t : (t : ℂ) • x + (1 - (t : ℂ)) • x = x := by
          rw [← add_smul, add_sub_cancel, one_smul]
        calc (t : ℂ) • x - (R t x - (1 - (t : ℂ)) • x) =
              ((t : ℂ) • x + (1 - (t : ℂ)) • x) - R t x := by abel
          _ = x - R t x := by rw [h1t]
      have hnorm_t : ∀ v : H, ‖(t : ℂ) • v‖ = t * ‖v‖ := fun v ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
      have hstep1 : ‖x - R t x‖ ≤ t * (alpha * ‖x‖ + lam2 * ‖Ug c‖) := by
        rw [← hdiff_eq, hnorm_t]
        refine mul_le_mul_of_nonneg_left ?_ ht0
        calc ‖Uf c - Ug c‖ ≤ lam1 * ‖Uf c‖ + lam2 * ‖Ug c‖ + mu * ‖c‖ := hpert_lp c
          _ ≤ lam1 * ‖x‖ + lam2 * ‖Ug c‖ + (mu / Real.sqrt A) * ‖x‖ := by
              rw [hUfc]; linarith
          _ = alpha * ‖x‖ + lam2 * ‖Ug c‖ := by simp only [alpha]; ring
      have hUg_bound : t * ‖Ug c‖ ≤ ‖R t x‖ + (1 - t) * ‖x‖ := by
        rw [← hnorm_t, hUgc_eq]
        calc ‖R t x - (1 - (t : ℂ)) • x‖ ≤ ‖R t x‖ + ‖(1 - (t : ℂ)) • x‖ := norm_sub_le _ _
          _ = ‖R t x‖ + (1 - t) * ‖x‖ := by
              have h1t_cast : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
              rw [h1t_cast, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
      have hlow_x : ‖x‖ - ‖R t x‖ ≤ ‖x - R t x‖ := norm_sub_norm_le x (R t x)
      nlinarith
  have hR_low : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ x : H, c0 * ‖x‖ ≤ ‖R t x‖ := by
    intro t ht0 ht1 x
    have hcomb := hR_comb t ht0 ht1 x
    have hconv_le : t * alpha + (1 - t) * lam2 ≤ max alpha lam2 := by
      nlinarith [le_max_left alpha lam2, le_max_right alpha lam2]
    have hmin_le : min (1 - alpha) (1 - lam2) ≤ 1 - (t * alpha + (1 - t) * lam2) := by
      have h1 : 1 - max alpha lam2 = min (1 - alpha) (1 - lam2) := by
        rcases le_total alpha lam2 with h | h
        · rw [max_eq_right h, min_eq_right (sub_le_sub_left h 1)]
        · rw [max_eq_left h, min_eq_left (sub_le_sub_left h 1)]
      linarith
    have hmul : min (1 - alpha) (1 - lam2) * ‖x‖ ≤ (1 + lam2) * ‖R t x‖ :=
      (mul_le_mul_of_nonneg_right hmin_le (norm_nonneg x)).trans hcomb
    dsimp only [c0]
    rw [div_mul_eq_mul_div, div_le_iff₀' h1plam2]
    exact hmul
  -- Step 3: Conclude `R 1 = Ug.comp Tf_dual` is bijective by continuation from `R 0 = id`.
  have hR1_bij : Function.Bijective (R 1) := by
    let D : ℝ := ‖(Ug - Uf).comp Tf_dual‖
    obtain ⟨M, hM⟩ := exists_nat_gt (D / c0)
    let N : ℕ := M + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hstep_norm : ‖((1 / (N : ℝ) : ℝ) : ℂ) • ((Ug - Uf).comp Tf_dual)‖ < c0 := by
      have h1N : ‖((1 / (N : ℝ) : ℝ) : ℂ)‖ = 1 / (N : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [norm_smul, h1N]
      have hD_lt : D < (N : ℝ) * c0 := by
        have h1 : D / c0 < (N : ℝ) := hM.trans (by exact_mod_cast Nat.lt_succ_self M)
        exact (div_lt_iff₀ hc0_pos).mp h1
      calc (1 / (N : ℝ)) * D < (1 / (N : ℝ)) * ((N : ℝ) * c0) :=
            mul_lt_mul_of_pos_left hD_lt (by positivity)
        _ = c0 := by field_simp
    have hind : ∀ k : ℕ, k ≤ N → Function.Bijective (R ((k : ℝ) / (N : ℝ))) := by
      intro k hk
      induction k with
      | zero => simpa [hR0] using Function.bijective_id
      | succ m ih =>
        have hmN : (m : ℝ) / (N : ℝ) ≤ 1 :=
          (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hk)
        have hm0 : 0 ≤ (m : ℝ) / (N : ℝ) := by positivity
        have hdiff_eq : R (((m + 1 : ℕ) : ℝ) / (N : ℝ)) - R ((m : ℝ) / (N : ℝ)) =
            ((1 / (N : ℝ) : ℝ) : ℂ) • ((Ug - Uf).comp Tf_dual) := by
          ext x
          simp only [R, sub_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply]
          push_cast
          module
        refine nearby_invertible_step hc0_pos (hR_low _ hm0 hmN)
          (ih (Nat.le_of_succ_le hk)) ?_
        rw [hdiff_eq]; exact hstep_norm
    have h1 := hind N le_rfl
    rwa [div_self hN_pos.ne'] at h1
  -- Step 4: Deduce quantitative synthesis bound for `Ug` and conclude frame bounds.
  let eR : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective (R 1)
    (LinearMap.ker_eq_bot.mpr hR1_bij.1) (LinearMap.range_eq_top.mpr hR1_bij.2)
  let K : ℝ := (1 + lam2) / ((1 - alpha) * Real.sqrt A)
  have hK_pos : 0 < K := div_pos h1plam2 (mul_pos (sub_pos.mpr halpha_lt) hsqrtA)
  have hsurj_bound : ∀ y : H, ∃ c : lp (fun _ : ℕ ↦ ℂ) 2, Ug c = y ∧ ‖c‖ ≤ K * ‖y‖ := by
    intro y
    let x := eR.symm y
    refine ⟨Tf_dual x, ?_, ?_⟩
    · have hx : R 1 x = y := eR.apply_symm_apply y
      simpa [R] using hx
    · have hcomb1 := hR_comb 1 zero_le_one le_rfl x
      have hRx : R 1 x = y := eR.apply_symm_apply y
      rw [hRx] at hcomb1
      have hx_norm : ‖x‖ ≤ ((1 + lam2) / (1 - alpha)) * ‖y‖ := by
        have h1 : (1 - alpha) * ‖x‖ ≤ (1 + lam2) * ‖y‖ := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr halpha_lt)]
        linarith
      calc ‖Tf_dual x‖ ≤ Real.sqrt (A⁻¹) * ‖x‖ := hf.norm_dualFamily_analysisCLM_apply_le x
        _ = (Real.sqrt A)⁻¹ * ‖x‖ := by rw [Real.sqrt_inv]
        _ ≤ (Real.sqrt A)⁻¹ * (((1 + lam2) / (1 - alpha)) * ‖y‖) :=
            mul_le_mul_of_nonneg_left hx_norm (by positivity)
        _ = K * ‖y‖ := by simp only [K]; field_simp
  have hframe0 := hg_bessel.isHilbertFrame_of_exists_synthesis_bound hK_pos hsurj_bound
  obtain ⟨hA0, _, hbnd0⟩ := isHilbertFrame_iff.mp hframe0
  let A_target : ℝ := A * (1 - (lam1 + lam2 + mu / Real.sqrt A) / (1 + lam2)) ^ 2
  let B_target : ℝ := B * (1 + (lam1 + lam2 + mu / Real.sqrt B) / (1 - lam2)) ^ 2
  have hA_eq : K⁻¹ ^ 2 = A_target := by
    have h1 : 1 - (lam1 + lam2 + mu / Real.sqrt A) / (1 + lam2) = (1 - alpha) / (1 + lam2) := by
      simp only [alpha]; field_simp; ring
    simp only [A_target, h1, K]
    rw [inv_div, div_pow, mul_pow, Real.sq_sqrt hA.le]
    field_simp
  have hB_eq : CB ^ 2 = B_target := by
    have h1 : 1 + (lam1 + lam2 + mu / Real.sqrt B) / (1 - lam2) =
        ((1 + lam1) * Real.sqrt B + mu) / ((1 - lam2) * Real.sqrt B) := by
      field_simp; ring
    simp only [B_target, h1, CB]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hB.le]
    field_simp
  have hA_pos : 0 < A_target := by rw [← hA_eq]; exact hA0
  have hAB_target : A_target ≤ B_target := by
    have hlow_le1 : 1 - (lam1 + lam2 + mu / Real.sqrt A) / (1 + lam2) ≤ 1 := by
      have : 0 ≤ (lam1 + lam2 + mu / Real.sqrt A) / (1 + lam2) := by positivity
      linarith
    have hlow_nonneg : 0 ≤ 1 - (lam1 + lam2 + mu / Real.sqrt A) / (1 + lam2) := by
      have h1 : 1 - (lam1 + lam2 + mu / Real.sqrt A) / (1 + lam2) =
          (1 - alpha) / (1 + lam2) := by
        simp only [alpha]; field_simp; ring
      rw [h1]; exact div_nonneg (sub_nonneg.mpr halpha_lt.le) h1plam2.le
    have hhigh_ge1 : 1 ≤ 1 + (lam1 + lam2 + mu / Real.sqrt B) / (1 - lam2) := by
      have : 0 ≤ (lam1 + lam2 + mu / Real.sqrt B) / (1 - lam2) := by positivity
      linarith
    have hAt : A_target ≤ A := by
      calc A_target = A * (1 - (lam1 + lam2 + mu / Real.sqrt A) / (1 + lam2)) ^ 2 := rfl
        _ ≤ A * 1 ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlow_nonneg hlow_le1 2) hA.le
        _ = A := by ring
    have hBt : B ≤ B_target := by
      calc B = B * 1 ^ 2 := by ring
        _ ≤ B * (1 + (lam1 + lam2 + mu / Real.sqrt B) / (1 - lam2)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hhigh_ge1 2) hB.le
        _ = B_target := rfl
    exact hAt.trans (hAB.trans hBt)
  refine isHilbertFrame_iff.mpr ⟨hA_pos, hAB_target, fun x ↦ ⟨hg_bessel.summable x, ?_, ?_⟩⟩
  · change A_target * ‖x‖ ^ 2 ≤ _; rw [← hA_eq]; exact (hbnd0 x).2.1
  · change _ ≤ B_target * ‖x‖ ^ 2; rw [← hB_eq]; exact hg_bessel.tsum_le x

end Thm2

end Papers.arxiv_2301_06183
