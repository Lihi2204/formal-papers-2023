module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.StieltjesTransform
public import PaperLib.Probability.Distributions.Semicircular
public import TauCeti.Probability.Distributions.Semicircle.Moments
public import TauCeti.Probability.FreeProbability.Cumulant.BoxedConvolution.Basic
public import TauCeti.Probability.FreeProbability.FreeProduct.Positive
public import TauCeti.Probability.FreeProbability.Law.Basic
public import TauCeti.Probability.FreeProbability.Semicircular.Law

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Homogeneous Erdős–Rényi Limit and Rank-1 Free Multiplicative Convolution

Formalizes two central examples of `arXiv:2312.02805v1` under standard Lean axioms:

1. **Example 1 (Homogeneous Erdős–Rényi random graph, `main.tex:692-701`)**: for `f ≡ 1`,
   `ierHomDensity H (fun _ _ ↦ 1) μ_w = 1`, `denseMomentSeq (fun _ _ ↦ 1) μ_w` recovers the
   Catalan semicircular moments, `denseLSD (fun _ _ ↦ 1) μ_w` equals
   `ProbabilityTheory.semicircularProbMeasure` (and `TauCeti.Probability.semicircleReal 0 1`),
   `sparseMomentSeq` has the explicit `SS(2m)` power expansion in `λ^(l - m)`, and both the even
   moments and the sparse limiting measure converge to the semicircular law as `λ → ∞`.
2. **Example 2.3 (Rank-1 factorization `f(x, y) = r(x) r(y)` and `μ_s ⊠ μ_{r(W)}`,
   `main.tex:331-334`)**: for `r : ℝ → ℝ` continuous and bounded in `[0, M_r]` on `[0, ∞)`,
   `ierHomDensity (partitionGraph π) (rankOneKernel r) μ_w` factors over the Kreweras complement
   `π.kreweras` for every `π ∈ NC_2(2m)`, and the moments of `denseLSD (rankOneKernel r) μ_w`
   equal the free-product moments `ψ ((B * S * B) ^ n) = ψ ((S * R) ^ n)` of a semicircular
   element `S` and `R = B ^ 2` with law `μ_{r(W)}` via `PowerSeries.boxedConvolution`.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`):
* Section 2.1, Example 2.3 (`main.tex:331-334`): `rankOneKernel`, `isIERKernel_rankOneKernel`,
  `ierHomDensity_partitionGraph_rankOneKernel`, `integral_pow_two_mul_denseLSD_rankOneKernel`,
  `rankOneFreeProdState`, `eq_denseLSD_rankOneKernel_of_forall_integral_pow_eq`,
  `denseLSD_rankOneKernel_const_one`.
* Section 2.3, Example 1 (`main.tex:692-701`): `isIERKernel_const_one`,
  `isLipschitzIERKernel_const_one`, `denseMomentSeq_const_one`,
  `denseLSD_const_one_eq_semicircularProbMeasure`, `sparseMomentSeq_even_const_one`,
  `tendsto_integral_pow_two_mul_sparseLSD_const_one`, `tendsto_sparseLSD_const_one_atTop`.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2312_02805

/-! ### 1. Example 1: Homogeneous Erdős–Rényi random graph (`f ≡ 1`) -/

/-- The constant kernel `f(x, y) = 1` satisfies `IsIERKernel`. -/
theorem isIERKernel_const_one : IsIERKernel (fun _ _ ↦ 1) := by
  rw [isIERKernel_def]
  exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ zero_le_one, continuousOn_const,
    ⟨1, zero_lt_one, fun _ _ _ _ ↦ le_rfl⟩⟩

/-- The constant kernel `f(x, y) = 1` satisfies `IsLipschitzIERKernel` with constant `0`. -/
theorem isLipschitzIERKernel_const_one : IsLipschitzIERKernel (fun _ _ ↦ 1) := by
  rw [isLipschitzIERKernel_def]
  exact ⟨isIERKernel_const_one, ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩⟩

/-- For the homogeneous kernel `f ≡ 1`, every homomorphism density `t(H, 1, μ_w)` equals `1`. -/
theorem ierHomDensity_const_one {V : Type*} [Fintype V] (H : SimpleGraph V)
    (μ_w : ProbabilityMeasure ℝ) :
    ierHomDensity H (fun _ _ ↦ 1) μ_w = 1 := by
  classical
  rw [ierHomDensity_def]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
    Finset.prod_eq_one fun e _ ↦ ?_)).trans (by simp)
  induction e using Sym2.ind with | _ _ _ => norm_num

/-- In the homogeneous case `f ≡ 1`, `denseMomentSeq` recovers the semicircular Catalan moments. -/
theorem denseMomentSeq_const_one (μ_w : ProbabilityMeasure ℝ) (k : ℕ) :
    denseMomentSeq (fun _ _ ↦ 1) μ_w k = if Even k then (catalan (k / 2) : ℝ) else 0 := by
  rcases k.even_or_odd' with ⟨m, rfl | rfl⟩
  · rw [denseMomentSeq_two_mul, ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul m) h),
      Nat.mul_div_cancel_left m two_pos]
    simp_rw [ierHomDensity_const_one]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_noncrossingPairingFinset]
  · rw [denseMomentSeq_of_odd _ _ ⟨m, rfl⟩,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_two_mul_add_one m))]

/-- Helper identifying `ProbabilityTheory.semicircularMeasure` with
`TauCeti.Probability.semicircleReal 0 1`. -/
theorem semicircularMeasure_eq_semicircleReal :
    ProbabilityTheory.semicircularMeasure = TauCeti.Probability.semicircleReal 0 1 := by
  rw [ProbabilityTheory.semicircularMeasure_def,
    TauCeti.Probability.semicircleReal_eq_withDensity 0 zero_lt_one]
  congr 1
  ext t
  rw [ProbabilityTheory.semicircularDensity_eq]
  norm_num [NNReal.coe_one]

/-- When `f ≡ 1`, the dense limiting spectral distribution `denseLSD (fun _ _ ↦ 1) μ_w` equals
`ProbabilityTheory.semicircularProbMeasure`. -/
theorem denseLSD_const_one_eq_semicircularProbMeasure {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    denseLSD (fun _ _ ↦ 1) μ_w = ProbabilityTheory.semicircularProbMeasure := by
  refine (eq_denseLSD_of_forall_integral_pow_eq isIERKernel_const_one hμ
    (ν := ProbabilityTheory.semicircularProbMeasure) fun k ↦ ?_).symm
  rw [ProbabilityTheory.coe_semicircularProbMeasure]
  exact ⟨ProbabilityTheory.integrable_pow_semicircularMeasure k, by
    rw [ProbabilityTheory.integral_pow_semicircularMeasure, denseMomentSeq_const_one]⟩

/-- When `f ≡ 1`, the underlying measure of `denseLSD (fun _ _ ↦ 1) μ_w` equals
`TauCeti.Probability.semicircleReal 0 1`. -/
theorem coe_denseLSD_const_one_eq_semicircleReal {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    (denseLSD (fun _ _ ↦ 1) μ_w : Measure ℝ) = TauCeti.Probability.semicircleReal 0 1 := by
  let μs : ProbabilityMeasure ℝ := ⟨TauCeti.Probability.semicircleReal 0 1, inferInstance⟩
  have heq : μs = denseLSD (fun _ _ ↦ 1) μ_w := by
    refine eq_denseLSD_of_forall_integral_pow_eq isIERKernel_const_one hμ fun k ↦ ?_
    refine ⟨TauCeti.Probability.integrable_pow_semicircleReal 0 1 k, ?_⟩
    rcases k.even_or_odd' with ⟨m, rfl | rfl⟩
    · simp [μs, denseMomentSeq_const_one,
        TauCeti.Probability.integral_pow_two_mul_semicircleReal_zero]
    · simp [μs, denseMomentSeq_const_one,
        TauCeti.Probability.integral_pow_two_mul_add_one_semicircleReal_zero]
  exact congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ)) heq.symm

/-- **Example 1 (`main.tex:694`)**: for `f ≡ 1` and `m > 0`, the `(2 * m)`-th moment of the
sparse Erdős–Rényi limiting measure expands into `catalan m` plus lower-order powers of `λ⁻¹`
indexed by special symmetric partitions with `l ∈ [1, m - 1]` blocks. -/
theorem sparseMomentSeq_even_const_one (μ_w : ProbabilityMeasure ℝ) (lam : ℝ)
    {m : ℕ} (hm : 0 < m) :
    sparseMomentSeq (fun _ _ ↦ 1) μ_w lam (2 * m) =
      (catalan m : ℝ) + ∑ l ∈ Finset.Icc 1 (m - 1), lam ^ ((l : ℤ) - (m : ℤ)) *
        (((specialSymmetricFinset (2 * m)).filter fun π ↦ #π.parts = l).card : ℝ) := by
  rw [sparseMomentSeq_even_eq_noncrossing_add _ μ_w lam hm]
  simp_rw [ierHomDensity_const_one, mul_one]
  congr 1
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_noncrossingPairingFinset]
  · refine (Finset.sum_bij (fun l _ ↦ l + 1)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl ⊢; omega)
      (fun a _ b _ h ↦ by omega)
      (fun l hl ↦ ⟨l - 1, by rw [Finset.mem_Icc] at hl ⊢; omega, by
        rw [Finset.mem_Icc] at hl; omega⟩)
      (fun l hl ↦ ?_)).symm
    have hfil : ((specialSymmetricFinset (2 * m) \ noncrossingPairingFinset (2 * m)).filter
        fun π ↦ (gammaPi π).parts.card = l + 1) =
        (specialSymmetricFinset (2 * m)).filter fun π ↦ #π.parts = l := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hss, _⟩, hcard⟩
        rw [card_gammaPi_parts (by omega) hss] at hcard
        exact ⟨hss, by omega⟩
      · rintro ⟨hss, hcard⟩
        refine ⟨⟨hss, fun hnc ↦ ?_⟩, ?_⟩
        · have hnc' := filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset m ▸ hnc
          have := (Finset.mem_filter.mp hnc').2
          rw [Finset.mem_Icc] at hl
          omega
        · rw [card_gammaPi_parts (by omega) hss, hcard]
    rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring

/-- **Example 1 (`main.tex:696`)**: for `f ≡ 1`, the `(2 * m)`-th moment of `sparseLSD` converges
to the `(2 * m)`-th moment of `ProbabilityTheory.semicircularProbMeasure` as `λ → ∞`. -/
theorem tendsto_integral_pow_two_mul_sparseLSD_const_one {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (m : ℕ) :
    Tendsto
      (fun lam : ℝ ↦ ∫ x : ℝ, x ^ (2 * m) ∂(sparseLSD (fun _ _ ↦ 1) μ_w lam : Measure ℝ))
      atTop
      (𝓝 (∫ x : ℝ, x ^ (2 * m) ∂(ProbabilityTheory.semicircularProbMeasure : Measure ℝ))) := by
  have hlim : Tendsto (fun lam : ℝ ↦ sparseMomentSeq (fun _ _ ↦ 1) μ_w lam (2 * m)) atTop
      (𝓝 (denseMomentSeq (fun _ _ ↦ 1) μ_w (2 * m))) :=
    tendsto_sparseMomentSeq_atTop (fun _ _ ↦ 1) μ_w (2 * m)
  rw [denseMomentSeq_const_one, ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul m) h),
    Nat.mul_div_cancel_left m two_pos] at hlim
  rw [ProbabilityTheory.coe_semicircularProbMeasure,
    ProbabilityTheory.integral_pow_two_mul_semicircularMeasure]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact (integral_pow_sparseLSD isIERKernel_const_one hμ hlam (2 * m)).symm

/-- **Example 1 (`main.tex:697`)**: in the homogeneous case `f ≡ 1`, `sparseLSD` converges weakly
to `ProbabilityTheory.semicircularProbMeasure` as `λ → ∞`. -/
theorem tendsto_sparseLSD_const_one_atTop {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    Tendsto (fun lam : ℝ ↦ sparseLSD (fun _ _ ↦ 1) μ_w lam) atTop
      (𝓝 ProbabilityTheory.semicircularProbMeasure) :=
  denseLSD_const_one_eq_semicircularProbMeasure hμ ▸
    tendsto_sparseLSD_atTop isIERKernel_const_one hμ

/-! ### 2. Example 2.3: Rank-1 factorization and Kreweras moment formula -/

/-- Rank-1 multiplicative connectivity kernel `f(x, y) = r(x) * r(y)`. -/
def rankOneKernel (r : ℝ → ℝ) (x y : ℝ) : ℝ := r x * r y

theorem rankOneKernel_def (r : ℝ → ℝ) (x y : ℝ) : rankOneKernel r x y = r x * r y := by rfl

@[simp]
theorem rankOneKernel_apply (r : ℝ → ℝ) (x y : ℝ) : rankOneKernel r x y = r x * r y := by rfl

/-- If `r` is continuous, non-negative, and bounded by `M_r > 0` on `[0, ∞)`, then
`rankOneKernel r` satisfies `IsIERKernel`. -/
theorem isIERKernel_rankOneKernel {r : ℝ → ℝ} (hr_cont : ContinuousOn r (Set.Ici 0))
    (hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ r x) {M_r : ℝ} (hMr_pos : 0 < M_r)
    (hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → r x ≤ M_r) :
    IsIERKernel (rankOneKernel r) := by
  rw [isIERKernel_def]
  refine ⟨fun x y _ _ ↦ mul_comm (r x) (r y),
    fun x y hx hy ↦ mul_nonneg (hr_nn hx) (hr_nn hy), ?_,
    ⟨M_r ^ 2, sq_pos_of_pos hMr_pos, fun x y hx hy ↦ ?_⟩⟩
  · exact (hr_cont.comp
      (continuousOn_fst : ContinuousOn Prod.fst (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
      fun _ hp ↦ hp.1).mul
      (hr_cont.comp
        (continuousOn_snd : ContinuousOn Prod.snd (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
        fun _ hp ↦ hp.2)
  · rw [rankOneKernel_apply, sq]
    exact mul_le_mul (hr_le hx) (hr_le hy) (hr_nn hy) hMr_pos.le

private lemma prod_sym2_mul_eq_prod_pow_filter {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (g : V → ℝ) :
    (∏ e ∈ E, Sym2.lift ⟨fun a b ↦ g a * g b, fun _ _ ↦ mul_comm _ _⟩ e) =
      ∏ v : V, g v ^ (E.filter fun e ↦ v ∈ e).card := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | insert e E he ih =>
    have hdiag : ¬ e.IsDiag := hE e (Finset.mem_insert_self e E)
    have ih' := ih fun e' he' ↦ hE e' (Finset.mem_insert_of_mem he')
    rw [Finset.prod_insert he, ih']
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hdiag
      simp only [Sym2.lift_mk]
      have hdeg (v : V) : (Finset.filter (fun e' ↦ v ∈ e') (insert s(a, b) E)).card =
          (Finset.filter (fun e' ↦ v ∈ e') E).card + (if v = a ∨ v = b then 1 else 0) := by
        by_cases hv : v ∈ s(a, b)
        · have hveq : v = a ∨ v = b := by simpa [Sym2.mem_iff] using hv
          have hfil : Finset.filter (fun e' ↦ v ∈ e') (insert s(a, b) E) =
              insert s(a, b) (Finset.filter (fun e' ↦ v ∈ e') E) := by
            ext e'; simp only [Finset.mem_filter, Finset.mem_insert]; aesop
          rw [hfil, Finset.card_insert_of_notMem (fun h ↦ he (Finset.mem_filter.mp h).1),
            ite_eq_left_iff.mpr fun h ↦ absurd hveq h]
        · have hvne : ¬ (v = a ∨ v = b) := by simpa [Sym2.mem_iff] using hv
          have hfil : Finset.filter (fun e' ↦ v ∈ e') (insert s(a, b) E) =
              Finset.filter (fun e' ↦ v ∈ e') E := by
            ext e'; simp only [Finset.mem_filter, Finset.mem_insert]; aesop
          rw [hfil, ite_eq_right_iff.mpr fun h ↦ absurd h hvne, add_zero]
      simp_rw [hdeg]
      have hsplit : ∀ v : V, g v ^ ((Finset.filter (fun e' ↦ v ∈ e') E).card +
          (if v = a ∨ v = b then 1 else 0)) =
          g v ^ (Finset.filter (fun e' ↦ v ∈ e') E).card *
            (if v = a ∨ v = b then g v else 1) := fun v ↦ by
        split_ifs <;> simp [pow_succ]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      have hprod_ab : (∏ v : V, if v = a ∨ v = b then g v else 1) = g a * g b := by
        have hpart : ∀ v : V, (if v = a ∨ v = b then g v else 1) =
            (if v = a then g v else 1) * (if v = b then g v else 1) := fun v ↦ by
          by_cases hva : v = a
          · subst hva; simp [hab]
          · by_cases hvb : v = b <;> simp [hva, hvb, hab.symm]
        simp_rw [hpart, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rw [hprod_ab, mul_comm]

private lemma prod_edgeFinset_rankOne {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (g : V → ℝ) :
    (∏ e ∈ H.edgeFinset, Sym2.lift ⟨fun a b ↦ g a * g b, fun _ _ ↦ mul_comm _ _⟩ e) =
      ∏ v : V, g v ^ H.degree v := by
  classical
  have hno : ∀ e ∈ H.edgeFinset, ¬ e.IsDiag := fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he
      simpa [Sym2.mk_isDiag_iff] using H.ne_of_adj he
  rw [prod_sym2_mul_eq_prod_pow_filter H.edgeFinset hno g]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← H.incidenceFinset_eq_filter, H.card_incidenceFinset_eq_degree]

/-- For any noncrossing pairing `π ∈ NC_2(2 * m)`, the homomorphism density
`ierHomDensity (partitionGraph π) (rankOneKernel r) μ_w` factors over the Kreweras complement
`π.kreweras` as `∏ B ∈ π.kreweras.parts, ∫ x, r(x)^(#B) dμ_w(x)`. -/
theorem ierHomDensity_partitionGraph_rankOneKernel (r : ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ)
    {m : ℕ} {π : Finpartition (Finset.univ : Finset (Fin (2 * m)))}
    (hπ : π ∈ noncrossingPairingFinset (2 * m)) :
    ierHomDensity (partitionGraph π) (rankOneKernel r) μ_w =
      ∏ B ∈ π.kreweras.parts, ∫ x : ℝ, (r x) ^ (#B) ∂(μ_w : Measure ℝ) := by
  classical
  rw [ierHomDensity_def]
  have hprod : (fun x : (gammaPi π).parts → ℝ ↦ ∏ e ∈ (partitionGraph π).edgeFinset,
      Sym2.lift ⟨fun a b ↦ (rankOneKernel r (x a) (x b) + rankOneKernel r (x b) (x a)) / 2,
        fun _ _ ↦ by ring⟩ e) =
      fun x : (gammaPi π).parts → ℝ ↦ ∏ U : (gammaPi π).parts,
        (r (x U)) ^ ((partitionGraph π).degree U) := by
    ext x
    have hfac : ∀ e ∈ (partitionGraph π).edgeFinset,
        Sym2.lift ⟨fun a b ↦ (rankOneKernel r (x a) (x b) + rankOneKernel r (x b) (x a)) / 2,
          fun _ _ ↦ by ring⟩ e =
        Sym2.lift ⟨fun a b ↦ r (x a) * r (x b), fun _ _ ↦ mul_comm _ _⟩ e := fun e _ ↦ by
      induction e using Sym2.ind with
      | _ a b => simp only [Sym2.lift_mk, rankOneKernel_apply]; ring
    rw [Finset.prod_congr rfl hfac, prod_edgeFinset_rankOne]
  rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod
    (fun (U : (gammaPi π).parts) (x : ℝ) ↦ (r x) ^ ((partitionGraph π).degree U))]
  have hdeg : (∏ U : (gammaPi π).parts,
      ∫ x : ℝ, (r x) ^ ((partitionGraph π).degree U) ∂(μ_w : Measure ℝ)) =
      ∏ U ∈ (gammaPi π).parts, ∫ x : ℝ, (r x) ^ (#U) ∂(μ_w : Measure ℝ) := by
    rw [← Finset.prod_coe_sort (gammaPi π).parts fun U ↦ ∫ x : ℝ, (r x) ^ (#U) ∂(μ_w : Measure ℝ)]
    exact Finset.prod_congr rfl fun U _ ↦ by
      rw [degree_partitionGraph_eq_card_of_mem_noncrossingPairingFinset hπ U]
  rw [hdeg]
  exact prod_card_parts_gammaPi_eq_kreweras hπ fun d ↦ ∫ x : ℝ, (r x) ^ d ∂(μ_w : Measure ℝ)

/-- **Example 2.3 (Kreweras moment formula, `main.tex:332, 755`)**: for any rank-1 kernel
`f(x, y) = r(x) r(y)`, the `(2 * m)`-th moment of `denseLSD (rankOneKernel r) μ_w` is the sum
over `π ∈ NC_2(2 * m)` of the Kreweras-block moment products `∏ B ∈ π.kreweras.parts, E[r(W)^|B|]`.
-/
theorem integral_pow_two_mul_denseLSD_rankOneKernel {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ r x)
    {M_r : ℝ} (hMr_pos : 0 < M_r) (hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → r x ≤ M_r)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) ∂(denseLSD (rankOneKernel r) μ_w : Measure ℝ) =
      ∑ π ∈ noncrossingPairingFinset (2 * m),
        ∏ B ∈ π.kreweras.parts, ∫ x : ℝ, (r x) ^ (#B) ∂(μ_w : Measure ℝ) := by
  rw [integral_pow_two_mul_denseLSD_eq_noncrossing
    (isIERKernel_rankOneKernel hr_cont hr_nn hMr_pos hr_le) hμ m]
  exact Finset.sum_congr rfl fun π hπ ↦ ierHomDensity_partitionGraph_rankOneKernel r μ_w hπ

/-! ### 3. Free-product realization `μ_s ⊠ μ_{r(W)}` via `BoxedConvolution` -/

/-- Two-factor C*-algebra family `(C([-2, 2], ℂ), C([0, M_r], ℂ))` for the free-product
realization of `μ_s ⊠ μ_{r(W)}`. -/
@[expose]
def RankOneFactor (M_r : ℝ) : Bool → Type
  | false => C(Set.Icc (-2 : ℝ) 2, ℂ)
  | true => C(Set.Icc (0 : ℝ) M_r, ℂ)

instance instCommRingRankOneFactor (M_r : ℝ) (b : Bool) :
    CommRing (RankOneFactor M_r b) :=
  match b with
  | false => inferInstanceAs (CommRing C(Set.Icc (-2 : ℝ) 2, ℂ))
  | true => inferInstanceAs (CommRing C(Set.Icc (0 : ℝ) M_r, ℂ))

instance instAlgebraRankOneFactor (M_r : ℝ) (b : Bool) :
    Algebra ℂ (RankOneFactor M_r b) :=
  match b with
  | false => inferInstanceAs (Algebra ℂ C(Set.Icc (-2 : ℝ) 2, ℂ))
  | true => inferInstanceAs (Algebra ℂ C(Set.Icc (0 : ℝ) M_r, ℂ))

instance instStarRingRankOneFactor (M_r : ℝ) (b : Bool) :
    StarRing (RankOneFactor M_r b) :=
  match b with
  | false => inferInstanceAs (StarRing C(Set.Icc (-2 : ℝ) 2, ℂ))
  | true => inferInstanceAs (StarRing C(Set.Icc (0 : ℝ) M_r, ℂ))

instance instStarModuleRankOneFactor (M_r : ℝ) (b : Bool) :
    StarModule ℂ (RankOneFactor M_r b) :=
  match b with
  | false => inferInstanceAs (StarModule ℂ C(Set.Icc (-2 : ℝ) 2, ℂ))
  | true => inferInstanceAs (StarModule ℂ C(Set.Icc (0 : ℝ) M_r, ℂ))

private lemma semicircleReal_Icc_two_compl :
    TauCeti.Probability.semicircleReal 0 1 (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
  simpa only [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, mul_one, Set.ofPred_mem_eq] using
    mem_ae_iff.1 (TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1)

private lemma isProbabilityMeasure_comap_Icc {K : Set ℝ} (hK : MeasurableSet K)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ Kᶜ = 0) :
    IsProbabilityMeasure (μ.comap ((↑) : K → ℝ)) :=
  (MeasurableEmbedding.subtype_coe hK).isProbabilityMeasure_comap
    (by simpa [Subtype.range_coe] using ae_iff.2 hsupp)

private lemma measurable_r_clamp {r : ℝ → ℝ} (hr_cont : ContinuousOn r (Set.Ici 0)) :
    Measurable fun x : ℝ ↦ r (max x 0) :=
  (hr_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0).measurable

private lemma map_r_clamp_Icc_compl {r : ℝ → ℝ} (hr_cont : ContinuousOn r (Set.Ici 0))
    (hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ r x) {M_r : ℝ} (hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → r x ≤ M_r)
    (μ_w : ProbabilityMeasure ℝ) :
    ((μ_w : Measure ℝ).map fun x ↦ r (max x 0)) (Set.Icc (0 : ℝ) M_r)ᶜ = 0 := by
  rw [Measure.map_apply (measurable_r_clamp hr_cont) measurableSet_Icc.compl]
  have hemp : (fun x : ℝ ↦ r (max x 0)) ⁻¹' (Set.Icc (0 : ℝ) M_r)ᶜ = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
      not_not]
    exact ⟨hr_nn (le_max_right x 0), hr_le (le_max_right x 0)⟩
  simp [hemp]

/-- Semicircular factor state `ψ_s` on `C(Set.Icc (-2 : ℝ) 2, ℂ)`. -/
def rankOneSemicircleState (M_r : ℝ) :
    TauCeti.StarPositiveFunctional (RankOneFactor M_r false) :=
  let _ : IsProbabilityMeasure
      ((TauCeti.Probability.semicircleReal 0 1).comap ((↑) : Set.Icc (-2 : ℝ) 2 → ℝ)) :=
    isProbabilityMeasure_comap_Icc measurableSet_Icc semicircleReal_Icc_two_compl
  let φ : C(Set.Icc (-2 : ℝ) 2, ℂ) →ₚ[ℂ] ℂ := ContinuousMap.integralPositiveLinearMap
    ((TauCeti.Probability.semicircleReal 0 1).comap ((↑) : Set.Icc (-2 : ℝ) 2 → ℝ))
  TauCeti.StarPositiveFunctional.ofPositiveLinearMap (C := C(Set.Icc (-2 : ℝ) 2, ℂ)) φ

/-- Weight-law factor state `ψ_r` on `C(Set.Icc (0 : ℝ) M_r, ℂ)` induced by `μ_{r(W)}`. -/
def rankOneWeightState {r : ℝ → ℝ} (hr_cont : ContinuousOn r (Set.Ici 0))
    (hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ r x) {M_r : ℝ} (hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → r x ≤ M_r)
    (μ_w : ProbabilityMeasure ℝ) :
    TauCeti.StarPositiveFunctional (RankOneFactor M_r true) :=
  let μ_r : Measure ℝ := (μ_w : Measure ℝ).map fun x ↦ r (max x 0)
  let _ : IsProbabilityMeasure (μ_r.comap ((↑) : Set.Icc (0 : ℝ) M_r → ℝ)) :=
    isProbabilityMeasure_comap_Icc measurableSet_Icc (map_r_clamp_Icc_compl hr_cont hr_nn hr_le μ_w)
  let φ : C(Set.Icc (0 : ℝ) M_r, ℂ) →ₚ[ℂ] ℂ :=
    ContinuousMap.integralPositiveLinearMap (μ_r.comap ((↑) : Set.Icc (0 : ℝ) M_r → ℝ))
  TauCeti.StarPositiveFunctional.ofPositiveLinearMap (C := C(Set.Icc (0 : ℝ) M_r, ℂ)) φ

private lemma rankOneSemicircleState_one (M_r : ℝ) : rankOneSemicircleState M_r 1 = 1 := by
  let _ : IsProbabilityMeasure
      ((TauCeti.Probability.semicircleReal 0 1).comap ((↑) : Set.Icc (-2 : ℝ) 2 → ℝ)) :=
    isProbabilityMeasure_comap_Icc measurableSet_Icc semicircleReal_Icc_two_compl
  let φ : C(Set.Icc (-2 : ℝ) 2, ℂ) →ₚ[ℂ] ℂ := ContinuousMap.integralPositiveLinearMap
    ((TauCeti.Probability.semicircleReal 0 1).comap ((↑) : Set.Icc (-2 : ℝ) 2 → ℝ))
  change (TauCeti.StarPositiveFunctional.ofPositiveLinearMap (C := C(Set.Icc (-2 : ℝ) 2, ℂ)) φ)
      (1 : C(Set.Icc (-2 : ℝ) 2, ℂ)) = 1
  rw [TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply,
    ContinuousMap.integralPositiveLinearMap_one, probReal_univ]
  norm_num

private lemma rankOneWeightState_one {r : ℝ → ℝ} (hr_cont : ContinuousOn r (Set.Ici 0))
    (hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ r x) {M_r : ℝ} (hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → r x ≤ M_r)
    (μ_w : ProbabilityMeasure ℝ) :
    rankOneWeightState hr_cont hr_nn hr_le μ_w 1 = 1 := by
  let μ_r : Measure ℝ := (μ_w : Measure ℝ).map fun x ↦ r (max x 0)
  let _ : IsProbabilityMeasure (μ_r.comap ((↑) : Set.Icc (0 : ℝ) M_r → ℝ)) :=
    isProbabilityMeasure_comap_Icc measurableSet_Icc (map_r_clamp_Icc_compl hr_cont hr_nn hr_le μ_w)
  let φ : C(Set.Icc (0 : ℝ) M_r, ℂ) →ₚ[ℂ] ℂ :=
    ContinuousMap.integralPositiveLinearMap (μ_r.comap ((↑) : Set.Icc (0 : ℝ) M_r → ℝ))
  change (TauCeti.StarPositiveFunctional.ofPositiveLinearMap (C := C(Set.Icc (0 : ℝ) M_r, ℂ)) φ)
      (1 : C(Set.Icc (0 : ℝ) M_r, ℂ)) = 1
  rw [TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply,
    ContinuousMap.integralPositiveLinearMap_one, probReal_univ]
  norm_num

/-- Free-product state `ψ = ψ_s ∗ ψ_r` on `LinearAlgebra.FreeProduct ℂ (RankOneFactor M_r)`. -/
def rankOneFreeProdFunctional {r : ℝ → ℝ} (hr_cont : ContinuousOn r (Set.Ici 0))
    (hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ r x) {M_r : ℝ} (hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → r x ≤ M_r)
    (μ_w : ProbabilityMeasure ℝ) :
    TauCeti.StarPositiveFunctional (LinearAlgebra.FreeProduct ℂ (RankOneFactor M_r)) :=
  TauCeti.freeProductPositiveFunctional
    (fun b ↦ match b with
      | false => rankOneSemicircleState M_r
      | true => rankOneWeightState hr_cont hr_nn hr_le μ_w)
    (fun b ↦ match b with
      | false => rankOneSemicircleState_one M_r
      | true => rankOneWeightState_one hr_cont hr_nn hr_le μ_w)

private def rankOneSemicircleCoord (M_r : ℝ) : RankOneFactor M_r false :=
  ((ContinuousMap.restrict (Set.Icc (-2 : ℝ) 2) (ContinuousMap.id ℝ)).realToRCLike ℂ :
    C(Set.Icc (-2 : ℝ) 2, ℂ))

private def rankOneWeightCoord (M_r : ℝ) : RankOneFactor M_r true :=
  ((ContinuousMap.restrict (Set.Icc (0 : ℝ) M_r) (ContinuousMap.id ℝ)).realToRCLike ℂ :
    C(Set.Icc (0 : ℝ) M_r, ℂ))

private def rankOneSqrtWeightCoord (M_r : ℝ) : RankOneFactor M_r true :=
  (⟨fun t ↦ (Real.sqrt t.1 : ℂ), by fun_prop⟩ : C(Set.Icc (0 : ℝ) M_r, ℂ))

/-- Semicircular coordinate element `s ∈ C([-2, 2], ℂ)` inside the free product. -/
def rankOneSemicircleElem (M_r : ℝ) :
    LinearAlgebra.FreeProduct ℂ (RankOneFactor M_r) :=
  LinearAlgebra.FreeProduct.ι ℂ (RankOneFactor M_r) false (rankOneSemicircleCoord M_r)

/-- Weight coordinate element `r(W) ∈ C([0, M_r], ℂ)` inside the free product. -/
def rankOneWeightElem (M_r : ℝ) :
    LinearAlgebra.FreeProduct ℂ (RankOneFactor M_r) :=
  LinearAlgebra.FreeProduct.ι ℂ (RankOneFactor M_r) true (rankOneWeightCoord M_r)

/-- Square-root weight element `√r(W) ∈ C([0, M_r], ℂ)` inside the free product. -/
def rankOneSqrtWeightElem (M_r : ℝ) :
    LinearAlgebra.FreeProduct ℂ (RankOneFactor M_r) :=
  LinearAlgebra.FreeProduct.ι ℂ (RankOneFactor M_r) true (rankOneSqrtWeightCoord M_r)

private lemma rankOneSqrtWeightElem_sq (M_r : ℝ) :
    rankOneSqrtWeightElem M_r * rankOneSqrtWeightElem M_r = rankOneWeightElem M_r := by
  rw [rankOneSqrtWeightElem, rankOneWeightElem, ← map_mul]
  congr 1
  change (⟨fun t ↦ (Real.sqrt t.1 : ℂ), by fun_prop⟩ : C(Set.Icc (0 : ℝ) M_r, ℂ)) *
      ⟨fun t ↦ (Real.sqrt t.1 : ℂ), by fun_prop⟩ =
    (ContinuousMap.restrict (Set.Icc (0 : ℝ) M_r) (ContinuousMap.id ℝ)).realToRCLike ℂ
  ext t
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt t.2.1]

private lemma isSemicircular_rankOneSemicircleElem {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ r x)
    {M_r : ℝ} (hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → r x ≤ M_r) (μ_w : ProbabilityMeasure ℝ) :
    TauCeti.IsSemicircular
      (rankOneFreeProdFunctional hr_cont hr_nn hr_le μ_w).toLinearMap
      (rankOneSemicircleElem M_r) 1 := by
  let _ : IsProbabilityMeasure
      ((TauCeti.Probability.semicircleReal 0 1).comap ((↑) : Set.Icc (-2 : ℝ) 2 → ℝ)) :=
    isProbabilityMeasure_comap_Icc measurableSet_Icc semicircleReal_Icc_two_compl
  let φ_s : C(Set.Icc (-2 : ℝ) 2, ℂ) →ₚ[ℂ] ℂ := ContinuousMap.integralPositiveLinearMap
    ((TauCeti.Probability.semicircleReal 0 1).comap ((↑) : Set.Icc (-2 : ℝ) 2 → ℝ))
  let s₀ : C(Set.Icc (-2 : ℝ) 2, ℂ) :=
    (ContinuousMap.restrict (Set.Icc (-2 : ℝ) 2) (ContinuousMap.id ℝ)).realToRCLike ℂ
  have hs₀ : TauCeti.IsSemicircular φ_s.toLinearMap s₀ 1 :=
    (PositiveLinearMap.law_eq_semicircleReal_iff φ_s
      (ContinuousMap.isSelfAdjoint_realToRCLike ℂ) 1).1
      (PositiveLinearMap.law_integralPositiveLinearMap_comap_restrict_id
        semicircleReal_Icc_two_compl)
  have hι (n : ℕ) :
      rankOneFreeProdFunctional hr_cont hr_nn hr_le μ_w ((rankOneSemicircleElem M_r) ^ n) =
        φ_s (s₀ ^ n) := by
    rw [rankOneSemicircleElem, ← map_pow, rankOneFreeProdFunctional,
      TauCeti.freeProductPositiveFunctional_ι]
    change (TauCeti.StarPositiveFunctional.ofPositiveLinearMap (C := C(Set.Icc (-2 : ℝ) 2, ℂ))
      φ_s) (s₀ ^ n) = φ_s (s₀ ^ n)
    exact TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply φ_s (s₀ ^ n)
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · change rankOneFreeProdFunctional hr_cont hr_nn hr_le μ_w
        ((rankOneSemicircleElem M_r) ^ (2 * k)) = _
    rw [hι (2 * k)]
    simpa using hs₀.apply_pow_two_mul k
  · change rankOneFreeProdFunctional hr_cont hr_nn hr_le μ_w
        ((rankOneSemicircleElem M_r) ^ (2 * k + 1)) = 0
    rw [hι (2 * k + 1)]
    simpa using hs₀.apply_pow_two_mul_add_one k

private lemma rankOneFreeProdFunctional_weight_pow {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ r x)
    {M_r : ℝ} (hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → r x ≤ M_r)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (k : ℕ) :
    rankOneFreeProdFunctional hr_cont hr_nn hr_le μ_w ((rankOneWeightElem M_r) ^ k) =
      ((∫ x : ℝ, (r x) ^ k ∂(μ_w : Measure ℝ) : ℝ) : ℂ) := by
  let μ_r : Measure ℝ := (μ_w : Measure ℝ).map fun x ↦ r (max x 0)
  let _ : IsProbabilityMeasure (μ_r.comap ((↑) : Set.Icc (0 : ℝ) M_r → ℝ)) :=
    isProbabilityMeasure_comap_Icc measurableSet_Icc (map_r_clamp_Icc_compl hr_cont hr_nn hr_le μ_w)
  let φ_r : C(Set.Icc (0 : ℝ) M_r, ℂ) →ₚ[ℂ] ℂ :=
    ContinuousMap.integralPositiveLinearMap (μ_r.comap ((↑) : Set.Icc (0 : ℝ) M_r → ℝ))
  let r₀ : C(Set.Icc (0 : ℝ) M_r, ℂ) :=
    (ContinuousMap.restrict (Set.Icc (0 : ℝ) M_r) (ContinuousMap.id ℝ)).realToRCLike ℂ
  have hlaw : PositiveLinearMap.law φ_r r₀ = μ_r :=
    PositiveLinearMap.law_integralPositiveLinearMap_comap_restrict_id
      (map_r_clamp_Icc_compl hr_cont hr_nn hr_le μ_w)
  have hpow : φ_r (r₀ ^ k) = ((∫ y : ℝ, y ^ k ∂μ_r : ℝ) : ℂ) := by
    rw [← hlaw]
    exact (PositiveLinearMap.ofReal_integral_pow_law φ_r
      (ContinuousMap.isSelfAdjoint_realToRCLike ℂ) k).symm
  have hmap : ∫ y : ℝ, y ^ k ∂μ_r = ∫ x : ℝ, (r (max x 0)) ^ k ∂(μ_w : Measure ℝ) :=
    MeasureTheory.integral_map (measurable_r_clamp hr_cont).aemeasurable (by fun_prop)
  have hcongr : ∫ x : ℝ, (r (max x 0)) ^ k ∂(μ_w : Measure ℝ) =
      ∫ x : ℝ, (r x) ^ k ∂(μ_w : Measure ℝ) := by
    refine integral_congr_ae ?_
    have hae : ∀ᵐ x : ℝ ∂(μ_w : Measure ℝ), 0 ≤ x :=
      ae_iff.mpr (by convert hμ using 2; ext x; simp)
    exact hae.mono fun x hx ↦ by dsimp only; rw [max_eq_left hx]
  have hι : rankOneFreeProdFunctional hr_cont hr_nn hr_le μ_w ((rankOneWeightElem M_r) ^ k) =
      φ_r (r₀ ^ k) := by
    rw [rankOneWeightElem, ← map_pow, rankOneFreeProdFunctional,
      TauCeti.freeProductPositiveFunctional_ι]
    change (TauCeti.StarPositiveFunctional.ofPositiveLinearMap (C := C(Set.Icc (0 : ℝ) M_r, ℂ))
      φ_r) (r₀ ^ k) = φ_r (r₀ ^ k)
    exact TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply φ_r (r₀ ^ k)
  calc rankOneFreeProdFunctional hr_cont hr_nn hr_le μ_w ((rankOneWeightElem M_r) ^ k)
      = φ_r (r₀ ^ k) := hι
    _ = ((∫ y : ℝ, y ^ k ∂μ_r : ℝ) : ℂ) := hpow
    _ = ((∫ x : ℝ, (r x) ^ k ∂(μ_w : Measure ℝ) : ℝ) : ℂ) := by rw [hmap, hcongr]

private lemma rankOneFreeProdFunctional_mul_comm {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ r x)
    {M_r : ℝ} (hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → r x ≤ M_r) (μ_w : ProbabilityMeasure ℝ)
    (x y : LinearAlgebra.FreeProduct ℂ (RankOneFactor M_r)) :
    rankOneFreeProdFunctional hr_cont hr_nn hr_le μ_w (x * y) =
      rankOneFreeProdFunctional hr_cont hr_nn hr_le μ_w (y * x) := by
  rw [rankOneFreeProdFunctional, TauCeti.freeProductPositiveFunctional_apply,
    TauCeti.freeProductPositiveFunctional_apply]
  refine TauCeti.freeProductExpectation_mul_comm _ _ (fun b a₁ a₂ ↦ ?_) x y
  cases b
  · simp [mul_comm a₁ a₂]
  · simp [mul_comm a₁ a₂]

private lemma pow_BSB_succ (M_r : ℝ) (k : ℕ) :
    (rankOneSqrtWeightElem M_r * rankOneSemicircleElem M_r * rankOneSqrtWeightElem M_r) ^ (k + 1) =
      rankOneSqrtWeightElem M_r *
        ((rankOneSemicircleElem M_r * rankOneWeightElem M_r) ^ k * rankOneSemicircleElem M_r) *
        rankOneSqrtWeightElem M_r := by
  induction k with
  | zero => simp [pow_one]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ (rankOneSemicircleElem M_r * rankOneWeightElem M_r) k]
    calc (rankOneSqrtWeightElem M_r *
            ((rankOneSemicircleElem M_r * rankOneWeightElem M_r) ^ k * rankOneSemicircleElem M_r) *
            rankOneSqrtWeightElem M_r) *
          (rankOneSqrtWeightElem M_r * rankOneSemicircleElem M_r * rankOneSqrtWeightElem M_r)
        = rankOneSqrtWeightElem M_r *
            ((rankOneSemicircleElem M_r * rankOneWeightElem M_r) ^ k *
              (rankOneSemicircleElem M_r *
                (rankOneSqrtWeightElem M_r * rankOneSqrtWeightElem M_r)) *
              rankOneSemicircleElem M_r) *
            rankOneSqrtWeightElem M_r := by simp only [mul_assoc]
      _ = _ := by rw [rankOneSqrtWeightElem_sq]

/-- **Example 2.3 (`main.tex:331-334`, free multiplicative convolution `μ_s ⊠ μ_{r(W)}`)**:
every moment of `denseLSD (rankOneKernel r) μ_w` equals the real part of the free-product moment
`ψ ((B * S * B) ^ n)`, and matches `ψ ((S * R) ^ n)` and the boxed convolution of the free
cumulant series of `S` with the moment series of `R`. -/
theorem rankOneFreeProdState {r : ℝ → ℝ} (hr_cont : ContinuousOn r (Set.Ici 0))
    (hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ r x) {M_r : ℝ} (hMr_pos : 0 < M_r)
    (hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → r x ≤ M_r) {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (n : ℕ) :
    let ψ := rankOneFreeProdFunctional hr_cont hr_nn hr_le μ_w
    let S := rankOneSemicircleElem M_r
    let R := rankOneWeightElem M_r
    let B := rankOneSqrtWeightElem M_r
    (∫ x : ℝ, x ^ n ∂(denseLSD (rankOneKernel r) μ_w : Measure ℝ) = (ψ ((B * S * B) ^ n)).re) ∧
      ψ ((B * S * B) ^ n) = ψ ((S * R) ^ n) ∧
      ψ ((S * R) ^ n) = PowerSeries.coeff n
        ((TauCeti.freeCumulantSeries ψ.toLinearMap S).boxedConvolution
          (TauCeti.momentSeries ψ.toLinearMap R)) := by
  intro ψ S R B
  have htr : ψ ((B * S * B) ^ n) = ψ ((S * R) ^ n) := by
    cases n with
    | zero => simp
    | succ k =>
      rw [pow_BSB_succ, mul_assoc B, rankOneFreeProdFunctional_mul_comm]
      simp only [mul_assoc]
      rw [rankOneSqrtWeightElem_sq, ← pow_succ]
  have hfree : TauCeti.IsFreelyIndependentElements ψ.toLinearMap
      (Bool.rec
        (motive := fun _ ↦ LinearAlgebra.FreeProduct ℂ (RankOneFactor M_r))
        S R) := by
    let a : ∀ b : Bool, RankOneFactor M_r b :=
      Bool.rec (motive := RankOneFactor M_r)
        (rankOneSemicircleCoord M_r) (rankOneWeightCoord M_r)
    have hψ_eq : ψ.toLinearMap = TauCeti.freeProductExpectation
        (fun b ↦ match b with
          | false => (rankOneSemicircleState M_r).toLinearMap
          | true => (rankOneWeightState hr_cont hr_nn hr_le μ_w).toLinearMap)
        (fun b ↦ match b with
          | false => rankOneSemicircleState_one M_r
          | true => rankOneWeightState_one hr_cont hr_nn hr_le μ_w) := by
      dsimp [ψ, rankOneFreeProdFunctional]
      rw [TauCeti.freeProductPositiveFunctional_toLinearMap]
      congr 1; funext b; cases b <;> rfl
    have hι := TauCeti.isFreelyIndependentElements_ι
      (fun b ↦ match b with
        | false => (rankOneSemicircleState M_r).toLinearMap
        | true => (rankOneWeightState hr_cont hr_nn hr_le μ_w).toLinearMap)
      (fun b ↦ match b with
        | false => rankOneSemicircleState_one M_r
        | true => rankOneWeightState_one hr_cont hr_nn hr_le μ_w)
      a
    have ha : (fun b : Bool ↦ LinearAlgebra.FreeProduct.ι ℂ (RankOneFactor M_r) b (a b)) =
        Bool.rec (motive := fun _ ↦ LinearAlgebra.FreeProduct ℂ (RankOneFactor M_r)) S R := by
      funext b; cases b <;> rfl
    rw [hψ_eq, ← ha]
    exact hι
  have hbox : ψ ((S * R) ^ n) = PowerSeries.coeff n
      ((TauCeti.freeCumulantSeries ψ.toLinearMap S).boxedConvolution
        (TauCeti.momentSeries ψ.toLinearMap R)) := by
    have hms := hfree.momentSeries_mul (TauCeti.freeProductPositiveFunctional_one _ _)
      (i := false) (j := true) Bool.false_ne_true
    simpa [TauCeti.coeff_momentSeries] using congrArg (PowerSeries.coeff n) hms
  have hs_semi := isSemicircular_rankOneSemicircleElem hr_cont hr_nn hr_le μ_w
  have hcmom : ((∫ x : ℝ, x ^ n ∂(denseLSD (rankOneKernel r) μ_w : Measure ℝ) : ℝ) : ℂ) =
      PowerSeries.coeff n ((TauCeti.freeCumulantSeries ψ.toLinearMap S).boxedConvolution
        (TauCeti.momentSeries ψ.toLinearMap R)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [ψ, rankOneFreeProdFunctional]
    · rw [PowerSeries.coeff_boxedConvolution hn_pos.ne']
      have hκ : ∀ k : ℕ, k ≠ 0 →
          PowerSeries.coeff k (TauCeti.freeCumulantSeries ψ.toLinearMap S) =
            if k = 2 then (1 : ℂ) else 0 := fun k hk ↦ by
        have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
        rw [TauCeti.coeff_freeCumulantSeries, hs_semi.freeCumulant_const Finset.univ_nonempty,
          Finset.card_univ, Fintype.card_fin]
      rcases n.even_or_odd' with ⟨m, rfl | rfl⟩
      · rw [integral_pow_two_mul_denseLSD_rankOneKernel hr_cont hr_nn hMr_pos hr_le hμ m]
        have hsum_eq :
            (∑ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (2 * m))),
              (∏ B ∈ π.1.parts, PowerSeries.coeff #B (TauCeti.freeCumulantSeries ψ.toLinearMap S)) *
              ∏ B ∈ (TauCeti.NoncrossingPartition.kreweras π).1.parts,
                PowerSeries.coeff #B (TauCeti.momentSeries ψ.toLinearMap R)) =
            ∑ π ∈ noncrossingPairingFinset (2 * m),
              ∏ B ∈ π.kreweras.parts,
                ((∫ x : ℝ, (r x) ^ (#B) ∂(μ_w : Measure ℝ) : ℝ) : ℂ) := by
          have hfilter :
              (∑ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (2 * m))),
                (∏ B ∈ π.1.parts,
                  PowerSeries.coeff #B (TauCeti.freeCumulantSeries ψ.toLinearMap S)) *
                ∏ B ∈ (TauCeti.NoncrossingPartition.kreweras π).1.parts,
                  PowerSeries.coeff #B (TauCeti.momentSeries ψ.toLinearMap R)) =
              ∑ π ∈ Finset.univ.filter (fun π : TauCeti.NoncrossingPartition
                  (Finset.univ : Finset (Fin (2 * m))) ↦ π.1.IsPairing),
                ∏ B ∈ π.1.kreweras.parts,
                  ((∫ x : ℝ, (r x) ^ (#B) ∂(μ_w : Measure ℝ) : ℝ) : ℂ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            have hprod_k :
                (∏ B ∈ π.1.parts,
                  PowerSeries.coeff #B (TauCeti.freeCumulantSeries ψ.toLinearMap S)) =
                if π.1.IsPairing then 1 else 0 := by
              have hfac : ∀ B ∈ π.1.parts,
                  PowerSeries.coeff #B (TauCeti.freeCumulantSeries ψ.toLinearMap S) =
                    if #B = 2 then 1 else 0 := fun B hB ↦
                hκ #B (π.1.nonempty_of_mem_parts hB).card_pos.ne'
              rw [Finset.prod_congr rfl hfac, Finset.prod_boole]
              by_cases hp : π.1.IsPairing
              · simp only [hp, ↓reduceIte, ite_eq_left_iff]
                exact fun h ↦ absurd (Finpartition.isPairing_iff.mp hp) h
              · have hnot : ¬ ∀ B ∈ π.1.parts, #B = 2 := by
                  rwa [← Finpartition.isPairing_iff]
                simp [hp, hnot]
            rw [hprod_k]
            split_ifs with hp
            · rw [one_mul, TauCeti.NoncrossingPartition.coe_kreweras]
              refine Finset.prod_congr rfl fun B _ ↦ ?_
              rw [TauCeti.coeff_momentSeries]
              exact rankOneFreeProdFunctional_weight_pow hr_cont hr_nn hr_le hμ #B
            · simp
          rw [hfilter]
          refine Finset.sum_bij (fun π _ ↦ π.1)
            (fun π hπ ↦ by
              rw [Finset.mem_filter] at hπ
              exact mem_noncrossingPairingFinset.mpr ⟨π.2, hπ.2⟩)
            (fun a _ b _ h ↦ Subtype.ext h)
            (fun π hπ ↦ by
              rw [mem_noncrossingPairingFinset] at hπ
              exact ⟨⟨π, hπ.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        simp only [Complex.ofReal_sum, Complex.ofReal_prod]
        exact hsum_eq.symm
      · rw [integral_pow_two_mul_add_one_denseLSD
          (isIERKernel_rankOneKernel hr_cont hr_nn hMr_pos hr_le) hμ m, Complex.ofReal_zero]
        symm
        refine Finset.sum_eq_zero fun π _ ↦ ?_
        have hnot_pair : ∃ B ∈ π.1.parts, #B ≠ 2 := by
          by_contra! hall
          have hsum := π.1.sum_card_parts
          rw [Finset.card_univ, Fintype.card_fin] at hsum
          have hev : ∑ B ∈ π.1.parts, #B = 2 * #π.1.parts := by
            rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_comm]
          omega
        obtain ⟨B, hB, hB2⟩ := hnot_pair
        have hB0 : #B ≠ 0 := (π.1.nonempty_of_mem_parts hB).card_pos.ne'
        rw [Finset.prod_eq_zero hB
          (by rw [hκ #B hB0, ite_eq_right_iff.mpr fun h ↦ absurd h hB2]), zero_mul]
  have hreal : ∫ x : ℝ, x ^ n ∂(denseLSD (rankOneKernel r) μ_w : Measure ℝ) =
      (ψ ((B * S * B) ^ n)).re := by
    have heq := hcmom.trans (hbox.symm.trans htr.symm)
    simpa only [Complex.ofReal_re] using congrArg Complex.re heq
  exact ⟨hreal, htr, hbox⟩

/-- Moment-determinate uniqueness for the rank-1 free multiplicative convolution realization: any
probability measure `ν` on `ℝ` with finite polynomial moments matching `(ψ ((B * S * B) ^ n)).re`
equals `denseLSD (rankOneKernel r) μ_w`. -/
theorem eq_denseLSD_rankOneKernel_of_forall_integral_pow_eq {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ r x)
    {M_r : ℝ} (hMr_pos : 0 < M_r) (hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → r x ≤ M_r)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {ν : ProbabilityMeasure ℝ}
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) (ν : Measure ℝ) ∧
      ∫ x : ℝ, x ^ n ∂(ν : Measure ℝ) =
        (rankOneFreeProdFunctional hr_cont hr_nn hr_le μ_w
          ((rankOneSqrtWeightElem M_r * rankOneSemicircleElem M_r *
            rankOneSqrtWeightElem M_r) ^ n)).re) :
    ν = denseLSD (rankOneKernel r) μ_w := by
  have hf := isIERKernel_rankOneKernel hr_cont hr_nn hMr_pos hr_le
  refine eq_denseLSD_of_forall_integral_pow_eq hf hμ fun n ↦ ?_
  refine ⟨(hν n).1, ?_⟩
  rw [(hν n).2, ← (rankOneFreeProdState hr_cont hr_nn hMr_pos hr_le hμ n).1,
    integral_pow_denseLSD hf hμ n]

/-- **Example 2.3 (special case `r ≡ 1`, `main.tex:333`)**: when `r ≡ 1`,
`denseLSD (rankOneKernel fun _ ↦ 1) μ_w` equals `ProbabilityTheory.semicircularProbMeasure`. -/
theorem denseLSD_rankOneKernel_const_one {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    denseLSD (rankOneKernel fun _ ↦ 1) μ_w = ProbabilityTheory.semicircularProbMeasure := by
  have hkern : rankOneKernel (fun _ ↦ 1) = fun _ _ ↦ 1 := by
    ext x y; simp [rankOneKernel]
  rw [hkern]
  exact denseLSD_const_one_eq_semicircularProbMeasure hμ

end Papers.arxiv_2312_02805

end
