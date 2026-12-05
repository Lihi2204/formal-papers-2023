module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2306_00847.Basic
public import Papers.arxiv_2306_00847.LocalUbiquityDivergence
public import Papers.arxiv_2306_00847.TransferenceAndWeyl
public import Papers.arxiv_2306_00847.UbiquityAndMain

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.NumberTheory.Real.Irrational

/-!
# Exact Dyadic Local Ubiquity, Unconditional Main Theorem, and Witnesses for `arXiv:2306.00847v2`

This module establishes the unconditional exact-scale local ubiquity theorem along the return
sequence `ℓ_i = returnSeq A ε i` (`u_i = 2^{ℓ_i}`), deduces Theorem 1.3
unconditionally via `bdv_local_ubiquity_full_measure_of_not_summable`, proves the eventual
equivalence for `IsBadlyApproximableMatrix`, formalizes the counterexample to the unrelaxed
`lim sup` annulus equality in Subsection 3.1, and provides a `2 × 2` badly approximable witness.
All results use only standard Lean axioms.

## Main declarations

* `exactDyadicUbiquityFn`, `exactDyadicUpperSeq`, `exactDyadicLowerSeq`: exact dyadic ubiquity
  radius function `(ε / 2) * r^(-n/m)` and scales `u_i = 2^{ℓ_i}`, `l_i = ⌊(1 / 36) 2^{ℓ_i}⌋₊`.
* `localUbiquity_exact_dyadic_of_returnSet_infinite`: exact-scale local ubiquity and
  `u`-regularity along `L(ε)`.
* `kurzweil_nonSingular_hausdorffMeasure_eq`,
  `exists_returnSet_kurzweil_hausdorffMeasure_eq_of_isNonSingularMatrix`: unconditional
  Hausdorff measure divergence theorem.
* `isBadlyApproximableMatrix_iff_eventually_ge`, `isBadlyApproximableMatrix_iff_liminf_pos`:
  eventual and `lim inf` characterizations of `IsBadlyApproximableMatrix`.
* `limsup_dyadicAnnulusBallUnion_ne_torusPsiApproximableSet_counterexample`: counterexample to
  unrelaxed annulus `lim sup` equality.
* `witness_badlyApproximable_2x2`: unconditional `2 × 2` badly approximable witness `√2 • I₂`.

## Source correspondence

* `main.tex` (`\label{thm_main}`, lines 472–477):
  `kurzweil_nonSingular_hausdorffMeasure_eq` and
  `exists_returnSet_kurzweil_hausdorffMeasure_eq_of_isNonSingularMatrix`.
* `main.tex` (`\label{subsec3.1}`, lines 583–594):
  `limsup_dyadicAnnulusBallUnion_ne_torusPsiApproximableSet_counterexample` exhibits the
  strict containment failure without consecutive annulus overlap `l_{i+1} ≤ u_i`.

## Formalization notes

Working directly at the exact dyadic scale `u_i = 2^{ℓ_i}` and `l_i = ⌊(1 / 36) 2^{ℓ_i}⌋₊`
avoids the unguarded `2^{ℓ_i} ↦ ⌊(1/2)(ε^(-m) + 1) 2^{ℓ_i}⌋₊` scale shift of Section 4,
making Theorem 1.3 unconditional for all `ε > 0`. In Subsection 3.1, `main.tex:593` writes
`W_A(ψ) = limsup_i Δ_l^u(ψ, i)` assuming only `l_i < u_i` and `l_i → ∞`;
`limsup_dyadicAnnulusBallUnion_ne_torusPsiApproximableSet_counterexample` proves that equality
requires consecutive annulus overlap (`l_{i+1} ≤ u_i`), while the inclusion
`limsup_i Δ_l^u(ψ, i) ⊆ W_A(ψ)` holds unconditionally (`UbiquityCore.lean`).
-/

public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Topology
open Filter Function MeasureTheory Set

noncomputable section

/-! ### Exact Dyadic Ubiquity Sequence Definitions -/

/-- Exact dyadic ubiquity radius function `ρ(r) = (ε / 2) * r ^ (-n / m)`. -/
@[expose] def exactDyadicUbiquityFn (m n : ℕ) (ε r : ℝ) : ℝ :=
  (ε / 2) * r ^ (-(n : ℝ) / (m : ℝ))

theorem exactDyadicUbiquityFn_def (m n : ℕ) (ε : ℝ) :
    exactDyadicUbiquityFn m n ε = fun r ↦ (ε / 2) * r ^ (-(n : ℝ) / (m : ℝ)) := rfl

@[simp] theorem exactDyadicUbiquityFn_apply (m n : ℕ) (ε r : ℝ) :
    exactDyadicUbiquityFn m n ε r = (ε / 2) * r ^ (-(n : ℝ) / (m : ℝ)) := rfl

/-- Exact dyadic upper scale sequence `u_i = 2 ^ (returnSeq A ε i)`. -/
@[expose] def exactDyadicUpperSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (i : ℕ) : ℕ := 2 ^ returnSeq A ε i

theorem exactDyadicUpperSeq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    exactDyadicUpperSeq A ε = fun i ↦ 2 ^ returnSeq A ε i := rfl

@[simp] theorem exactDyadicUpperSeq_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (i : ℕ) : exactDyadicUpperSeq A ε i = 2 ^ returnSeq A ε i := rfl

/-- Exact dyadic lower scale sequence `l_i = ⌊(1 / 36) * 2 ^ (returnSeq A ε i)⌋₊`. -/
@[expose] def exactDyadicLowerSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (i : ℕ) : ℕ := ⌊(1 / 36 : ℝ) * (2 : ℝ) ^ returnSeq A ε i⌋₊

theorem exactDyadicLowerSeq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    exactDyadicLowerSeq A ε = fun i ↦ ⌊(1 / 36 : ℝ) * (2 : ℝ) ^ returnSeq A ε i⌋₊ := rfl

@[simp] theorem exactDyadicLowerSeq_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (i : ℕ) : exactDyadicLowerSeq A ε i = ⌊(1 / 36 : ℝ) * (2 : ℝ) ^ returnSeq A ε i⌋₊ := rfl

/-! ### Helper Lemmas for Exact-Scale Local Ubiquity -/

private lemma torusMeasure_ball_shrink_le {m : ℕ} (x₀ : UnitAddTorus (Fin m))
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (4 : ℝ)⁻¹ ^ m * (torusMeasure m).real (Metric.ball x₀ r₀) ≤
      (2 * min (r₀ / 2) (1 / 8)) ^ m := by
  rw [show 2 * min (r₀ / 2) (1 / 8) = min r₀ (1 / 4) by
    rw [mul_min_of_nonneg _ _ (by norm_num)]; congr 1 <;> ring]
  rcases lt_or_ge r₀ (1 / 2) with hr₀_half | hr₀_ge
  · rw [measureReal_def, torusMeasure_ball x₀ hr₀ hr₀_half,
      ENNReal.toReal_ofReal (by positivity), ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    exact (by ring : (4 : ℝ)⁻¹ * (2 * r₀) = r₀ / 2) ▸ le_min (by linarith) (by linarith)
  · have hle1 : (torusMeasure m).real (Metric.ball x₀ r₀) ≤ 1 := by
      simpa [measureReal_def] using
        measureReal_mono (μ := torusMeasure m) (Set.subset_univ (Metric.ball x₀ r₀))
    refine le_trans (mul_le_mul_of_nonneg_left hle1 (by positivity)) ?_
    rw [mul_one, show (4 : ℝ)⁻¹ ^ m = (1 / 4 : ℝ) ^ m by norm_num]
    exact pow_le_pow_left₀ (by positivity) (le_min (by linarith) le_rfl) m

private lemma pairwiseDisjoint_ball_of_mem_returnSet {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} {ℓ : ℕ} (hℓ : ℓ ∈ returnSet A ε)
    {N : ℕ} (hN : 2 * N < 2 ^ ℓ) (S : Finset (Fin n → ℤ))
    (hS : ∀ q ∈ S, ‖q‖ ≤ (N : ℝ)) :
    (S : Set (Fin n → ℤ)).PairwiseDisjoint
      (fun q ↦ Metric.ball (torusProj (A *ᵥ (fun j ↦ (q j : ℝ))))
        (exactDyadicUbiquityFn m n ε (2 ^ ℓ))) := by
  intro q₁ hq₁ q₂ hq₂ hne
  refine Metric.ball_disjoint_ball ?_
  have hq_norm : ‖q₁ - q₂‖ < (2 : ℝ) ^ ℓ := (norm_sub_le q₁ q₂).trans_lt (by
    have h2 : ((2 * N : ℕ) : ℝ) < ((2 ^ ℓ : ℕ) : ℝ) := Nat.cast_lt.mpr hN
    push_cast at h2; linarith [hS q₁ hq₁, hS q₂ hq₂])
  have hdist := hℓ.2 (q₁ - q₂) (sub_ne_zero.mpr hne) hq_norm
  rw [show (fun j ↦ ((q₁ - q₂) j : ℝ)) = (fun j ↦ (q₁ j : ℝ)) - (fun j ↦ (q₂ j : ℝ)) by
    ext j; simp, Matrix.mulVec_sub, ← dist_torusProj_eq] at hdist
  linarith [show exactDyadicUbiquityFn m n ε (2 ^ ℓ) + exactDyadicUbiquityFn m n ε (2 ^ ℓ) =
      ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) by
    simp only [exactDyadicUbiquityFn_apply]
    rw [← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_mul zero_le_two, mul_comm]; ring]

private lemma tendsto_exactDyadicLowerSeq_atTop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hinf : (returnSet A ε).Infinite) :
    Tendsto (exactDyadicLowerSeq A ε) atTop atTop := by
  have h2ℓ : Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ (returnSeq A ε i)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_returnSeq_atTop hinf)
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨I, hI⟩ := tendsto_atTop_atTop.mp h2ℓ (36 * (b : ℝ))
  exact ⟨I, fun i hi ↦ Nat.le_floor (by linarith [hI i hi])⟩

private lemma exactDyadic_ball_density_eventually {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hrank : HasMaximalTransposeRank A)
    {ε : ℝ} (hε : 0 < ε) (hinf : (returnSet A ε).Infinite)
    (x₀ : UnitAddTorus (Fin m)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀,
      (ε ^ m / ((2 : ℝ) ^ (n + 2) * (4 : ℝ) ^ m)) *
          (torusMeasure m).real (Metric.ball x₀ r₀) ≤
        (torusMeasure m).real
          (Metric.ball x₀ r₀ ∩
            dyadicAnnulusUbiquityUnion A (exactDyadicUbiquityFn m n ε)
              (exactDyadicLowerSeq A ε) (exactDyadicUpperSeq A ε) i) := by
  classical
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hα_pos : 0 < (n : ℝ) / (m : ℝ) := div_pos (Nat.cast_pos.mpr hn) hmR
  set ℓ := returnSeq A ε
  set u := exactDyadicUpperSeq A ε
  set l := exactDyadicLowerSeq A ε
  set ρ := exactDyadicUbiquityFn m n ε
  set r₁ : ℝ := min (r₀ / 2) (1 / 8)
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_half : r₁ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let ballBox : ℕ → Finset (Fin n → ℤ) := fun K ↦
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(K : ℤ)) K).filter
      fun q ↦ torusProj (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r₁
  have hmem_ballBox : ∀ {K : ℕ} {q : Fin n → ℤ}, q ∈ ballBox K ↔
      ‖q‖ ≤ (K : ℝ) ∧ torusProj (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r₁ := fun {K q} ↦ by
    simp only [ballBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg K)]
    refine and_congr_left' (forall_congr' fun j ↦ ?_)
    rw [← abs_le, Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast]; exact Int.cast_le.symm
  have hK₀ : ∃ K₀ : ℕ, ∀ K ≥ K₀,
      (1 / 2 : ℝ) * ((2 * K + 1 : ℕ) : ℝ) ^ n * (2 * r₁) ^ m ≤ ((ballBox K).card : ℝ) ∧
      ((ballBox K).card : ℝ) ≤ (3 / 2 : ℝ) * ((2 * K + 1 : ℕ) : ℝ) ^ n * (2 * r₁) ^ m := by
    set μ : ℝ := (2 * r₁) ^ m
    have hμ_pos : 0 < μ := by positivity
    have hweyl := weyl_uniform_distribution_ball hm hn hrank x₀ hr₁_pos
    rw [← torusMeasure_def, measureReal_def, torusMeasure_ball x₀ hr₁_pos hr₁_half,
      ENNReal.toReal_ofReal (by positivity)] at hweyl
    have hcard_eq : ∀ K : ℕ, (({q ∈ (Fintype.piFinset (fun _ : Fin n ↦
        Finset.Icc (-(K : ℤ)) K) : Set (Fin n → ℤ)) |
        (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m)) ∈
          Metric.ball x₀ r₁}).ncard : ℝ) = ((ballBox K).card : ℝ) := fun K ↦ by
      rw [← Set.ncard_coe_finset]; congr 2; ext q
      simp only [ballBox, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]; rfl
    simp_rw [hcard_eq] at hweyl
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hweyl (μ / 2) (by positivity))
    refine ⟨K₀, fun K hK ↦ ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.mp (by simpa [Real.dist_eq] using hK₀ K hK)
    have hden_pos : (0 : ℝ) < (2 * (K : ℝ) + 1) ^ n := by positivity
    have h1' : (1 / 2 : ℝ) * μ ≤ ((ballBox K).card : ℝ) / (2 * (K : ℝ) + 1) ^ n := by linarith
    have h2' : ((ballBox K).card : ℝ) / (2 * (K : ℝ) + 1) ^ n ≤ (3 / 2 : ℝ) * μ := by linarith
    exact ⟨by push_cast; linarith [(le_div_iff₀ hden_pos).mp h1'],
      by push_cast; linarith [(div_le_iff₀ hden_pos).mp h2']⟩
  obtain ⟨K₀, hK₀⟩ := hK₀
  have hℓ_tend : Tendsto ℓ atTop atTop := tendsto_returnSeq_atTop hinf
  let N : ℕ → ℕ := fun i ↦ 2 ^ (ℓ i - 1) - 1
  have hN_tend : Tendsto N atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ by
    obtain ⟨I, hI⟩ := tendsto_atTop_atTop.mp hℓ_tend (b + 2)
    exact ⟨I, fun i hi ↦ by
      have : b + 1 ≤ 2 ^ (ℓ i - 1) :=
        (by have := hI i hi; omega : b + 1 ≤ ℓ i - 1).trans Nat.lt_two_pow_self.le
      dsimp only [N]; omega⟩
  have hρu_tend : Tendsto (fun i : ℕ ↦ ρ (u i)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (ε / 2) * r ^ (-((n : ℝ) / (m : ℝ)))) atTop (𝓝 0) := by
      rw [← mul_zero (ε / 2)]; exact (tendsto_rpow_neg_atTop hα_pos).const_mul (ε / 2)
    have h2ℓ : Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ (ℓ i)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hℓ_tend
    simp only [ρ, u, exactDyadicUbiquityFn_apply, exactDyadicUpperSeq_apply, Nat.cast_pow,
      Nat.cast_ofNat, neg_div]
    exact h1.comp h2ℓ
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp
    ((hℓ_tend.eventually (eventually_ge_atTop 6)).and
      (((tendsto_exactDyadicLowerSeq_atTop A hinf).eventually (eventually_ge_atTop K₀)).and
        ((hN_tend.eventually (eventually_ge_atTop K₀)).and
          (hρu_tend.eventually (gt_mem_nhds (by positivity : 0 < min (r₀ / 2) (1 / 2)))))))
  refine ⟨i₀, fun i hi ↦ ?_⟩
  obtain ⟨hℓ6, hlK, hNK, hρ_lt⟩ := hi₀ i hi
  have h2pow_sub : 2 * 2 ^ (ℓ i - 1) = 2 ^ (ℓ i) := by
    conv_rhs => rw [show ℓ i = (ℓ i - 1) + 1 by omega, pow_succ']
  have h2N1_eq : 2 * N i + 1 = 2 ^ (ℓ i) - 1 := by
    have : 1 ≤ 2 ^ (ℓ i - 1) := Nat.one_le_two_pow; dsimp only [N]; omega
  have h2N_lt : 2 * N i < 2 ^ (ℓ i) := by omega
  have hN_le_u : N i ≤ u i :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have hl_le_N : l i ≤ N i := by
    have hl_real : (l i : ℝ) ≤ (1 / 36 : ℝ) * (2 : ℝ) ^ (ℓ i) := Nat.floor_le (by positivity)
    have hN_real : (N i : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (ℓ i) - 1 := by
      have h2pow : (2 : ℝ) * ((2 ^ (ℓ i - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ i) := by
        exact_mod_cast h2pow_sub
      dsimp only [N]; rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one]; linarith
    exact_mod_cast (by
      have : (64 : ℝ) ≤ (2 : ℝ) ^ (ℓ i) := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hℓ6 : 2 ^ 6 ≤ 2 ^ (ℓ i))
      linarith : (l i : ℝ) < (N i : ℝ)).le
  set S_ann := ballBox (N i) \ ballBox (l i)
  have hSub : ballBox (l i) ⊆ ballBox (N i) := fun q hq ↦ by
    rw [hmem_ballBox] at hq ⊢; exact ⟨hq.1.trans (Nat.cast_le.mpr hl_le_N), hq.2⟩
  have hSN_lb : (1 / (2 : ℝ) ^ (n + 1)) * ((2 : ℝ) ^ (ℓ i)) ^ n * (2 * r₁) ^ m ≤
      ((ballBox (N i)).card : ℝ) := by
    have h2N1_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (ℓ i) ≤ ((2 * N i + 1 : ℕ) : ℝ) := by
      rw [h2N1_eq, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (ℓ i) := by
        exact_mod_cast Nat.le_self_pow (by omega : ℓ i ≠ 0) 2
      linarith
    have hpow_ge : (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ (ℓ i)) ^ n ≤ ((2 * N i + 1 : ℕ) : ℝ) ^ n := by
      rw [one_div, ← inv_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [← one_div]; exact h2N1_ge) n
    rw [show (1 / (2 : ℝ) ^ (n + 1)) * ((2 : ℝ) ^ (ℓ i)) ^ n * (2 * r₁) ^ m = (1 / 2 : ℝ) *
        ((1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ (ℓ i)) ^ n) * (2 * r₁) ^ m by rw [pow_succ]; ring]
    exact le_trans (by gcongr) (hK₀ (N i) hNK).1
  have hSl_ub : ((ballBox (l i)).card : ℝ) ≤
      (1 / (2 : ℝ) ^ (n + 2)) * ((2 : ℝ) ^ (ℓ i)) ^ n * (2 * r₁) ^ m := by
    have h2l1_le : ((2 * l i + 1 : ℕ) : ℝ) ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ (ℓ i) := by
      have hl_le : (l i : ℝ) ≤ (1 / 36 : ℝ) * (2 : ℝ) ^ (ℓ i) := Nat.floor_le (by positivity)
      have : (36 : ℝ) ≤ (2 : ℝ) ^ (ℓ i) := by
        have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hℓ6
        norm_num at hp; exact_mod_cast (by omega : 36 ≤ 2 ^ (ℓ i))
      push_cast; linarith
    have h6 : (1 / 6 : ℝ) ^ n ≤ 1 / 6 := by
      simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 6) (by norm_num) hn
    calc ((ballBox (l i)).card : ℝ)
        ≤ (3 / 2 : ℝ) * ((2 * l i + 1 : ℕ) : ℝ) ^ n * (2 * r₁) ^ m := (hK₀ (l i) hlK).2
      _ ≤ (3 / 2 : ℝ) * ((1 / 12 : ℝ) * (2 : ℝ) ^ (ℓ i)) ^ n * (2 * r₁) ^ m := by gcongr
      _ = (3 / 2 : ℝ) * ((1 / 6 : ℝ) ^ n * ((1 / 2 : ℝ) * (2 : ℝ) ^ (ℓ i)) ^ n) *
            (2 * r₁) ^ m := by rw [← mul_pow]; congr 3; ring
      _ ≤ (3 / 2 : ℝ) * ((1 / 6 : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (ℓ i)) ^ n) *
            (2 * r₁) ^ m := by gcongr
      _ = (1 / (2 : ℝ) ^ (n + 2)) * ((2 : ℝ) ^ (ℓ i)) ^ n * (2 * r₁) ^ m := by
            rw [mul_pow, one_div (2 : ℝ), inv_pow, show n + 2 = n + 1 + 1 by omega,
              pow_succ, pow_succ]; ring
  have hSann_lb : (1 / (2 : ℝ) ^ (n + 2)) * ((2 : ℝ) ^ (ℓ i)) ^ n * (2 * r₁) ^ m ≤
      (S_ann.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hSub, Nat.cast_sub (Finset.card_le_card hSub)]
    have hhalf2 : (1 / (2 : ℝ) ^ (n + 1) : ℝ) = 2 * (1 / (2 : ℝ) ^ (n + 2)) := by
      rw [pow_succ' (2 : ℝ) (n + 1)]; ring
    rw [hhalf2] at hSN_lb; linarith
  have hSann_mem : ∀ q ∈ S_ann, (l i : ℝ) < ‖q‖ ∧ ‖q‖ ≤ (N i : ℝ) ∧
      torusProj (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r₁ := fun q hq ↦ by
    rw [Finset.mem_sdiff, hmem_ballBox, hmem_ballBox] at hq
    exact ⟨by by_contra! hle; exact hq.2 ⟨hle, hq.1.2⟩, hq.1.1, hq.1.2⟩
  let xq : (Fin n → ℤ) → UnitAddTorus (Fin m) := fun q ↦ torusProj (A *ᵥ (fun j ↦ (q j : ℝ)))
  have hdisj : (S_ann : Set (Fin n → ℤ)).PairwiseDisjoint
      (fun q ↦ Metric.ball (xq q) (ρ (u i))) := by
    simpa only [u, exactDyadicUpperSeq_apply, Nat.cast_pow, Nat.cast_ofNat] using
      pairwiseDisjoint_ball_of_mem_returnSet (returnSeq_mem hinf i) h2N_lt S_ann
        fun q hq ↦ (hSann_mem q hq).2.1
  have hsub_union : (⋃ q ∈ S_ann, Metric.ball (xq q) (ρ (u i))) ⊆
      Metric.ball x₀ r₀ ∩ dyadicAnnulusUbiquityUnion A ρ l u i := by
    refine iUnion₂_subset fun q hq y hy ↦ ⟨?_, mem_dyadicAnnulusUbiquityUnion_iff.mpr
      ⟨q, ⟨(hSann_mem q hq).1, (hSann_mem q hq).2.1.trans (Nat.cast_le.mpr hN_le_u)⟩,
        by rw [dist_comm]; exact Metric.mem_ball.mp hy⟩⟩
    have hqx₀ := (hSann_mem q hq).2.2
    rw [Metric.mem_ball] at hy hqx₀ ⊢
    linarith [dist_triangle y (xq q) x₀, hρ_lt.trans_le (min_le_left (r₀ / 2) (1 / 2)),
      (min_le_left (r₀ / 2) (1 / 8) : r₁ ≤ r₀ / 2)]
  have hρ_pos : 0 < ρ (u i) :=
    mul_pos (half_pos hε) (Real.rpow_pos_of_pos (by simp [u]) _)
  have hρ_half : ρ (u i) < 1 / 2 := hρ_lt.trans_le (min_le_right _ _)
  have hball_vol : ∀ q ∈ S_ann,
      (torusMeasure m).real (Metric.ball (xq q) (ρ (u i))) =
        ε ^ m * (((2 : ℝ) ^ (ℓ i)) ^ n)⁻¹ := fun q _ ↦ by
    rw [measureReal_def, torusMeasure_ball (xq q) hρ_pos hρ_half,
      ENNReal.toReal_ofReal (by positivity),
      show 2 * ρ (u i) = ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ i : ℝ)) by
        simp only [ρ, u, exactDyadicUbiquityFn_apply, exactDyadicUpperSeq_apply, Nat.cast_pow,
          Nat.cast_ofNat]
        rw [← Real.rpow_natCast (2 : ℝ) (ℓ i), ← Real.rpow_mul zero_le_two, mul_comm]; ring,
      mul_pow]
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _) m, ← Real.rpow_mul zero_le_two,
      show -(n : ℝ) / (m : ℝ) * (ℓ i : ℝ) * (m : ℝ) = -((ℓ i : ℝ) * (n : ℝ)) by
        field_simp [hmR.ne'],
      Real.rpow_neg zero_le_two, Real.rpow_mul zero_le_two, Real.rpow_natCast, Real.rpow_natCast]
  have hunion_meas :
      (S_ann.card : ℝ) * (ε ^ m * (((2 : ℝ) ^ (ℓ i)) ^ n)⁻¹) ≤
        (torusMeasure m).real (Metric.ball x₀ r₀ ∩ dyadicAnnulusUbiquityUnion A ρ l u i) := by
    have hm1 := measure_mono (μ := torusMeasure m) hsub_union
    rw [measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)] at hm1
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hball_vol]
    simp_rw [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hm1
  have h2ℓn_ne : (((2 : ℝ) ^ (ℓ i)) ^ n : ℝ) ≠ 0 := by positivity
  calc (ε ^ m / ((2 : ℝ) ^ (n + 2) * (4 : ℝ) ^ m)) *
        (torusMeasure m).real (Metric.ball x₀ r₀)
      = (ε ^ m / (2 : ℝ) ^ (n + 2)) *
          ((4 : ℝ)⁻¹ ^ m * (torusMeasure m).real (Metric.ball x₀ r₀)) := by rw [inv_pow]; ring
    _ ≤ (ε ^ m / (2 : ℝ) ^ (n + 2)) * (2 * r₁) ^ m := by
          gcongr; exact torusMeasure_ball_shrink_le x₀ hr₀
    _ = ((1 / (2 : ℝ) ^ (n + 2)) * ((2 : ℝ) ^ (ℓ i)) ^ n * (2 * r₁) ^ m) *
          (ε ^ m * (((2 : ℝ) ^ (ℓ i)) ^ n)⁻¹) := by field_simp [h2ℓn_ne]
    _ ≤ (torusMeasure m).real (Metric.ball x₀ r₀ ∩ dyadicAnnulusUbiquityUnion A ρ l u i) :=
        le_trans (by gcongr) hunion_meas

/-! ### Exact-Scale Local Ubiquity and Unconditional Theorem 1.3 -/

/-- Along the return sequence `ℓ_i = returnSeq A ε i` (`u_i = 2^{ℓ_i}`), the matrix `A` is
locally ubiquitous relative to `ρ(r) = (ε / 2) r^{-n/m}`, and `ρ` is `u`-regular. -/
theorem localUbiquity_exact_dyadic_of_returnSet_infinite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε)
    (hinf : (returnSet A ε).Infinite) :
    IsLocallyUbiquitous A (exactDyadicUbiquityFn m n ε) (exactDyadicLowerSeq A ε)
      (exactDyadicUpperSeq A ε) ∧
    IsURegular (exactDyadicUbiquityFn m n ε) (exactDyadicUpperSeq A ε) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hα_pos : 0 < (n : ℝ) / (m : ℝ) := div_pos (Nat.cast_pos.mpr hn) hmR
  have hrank : HasMaximalTransposeRank A := hasMaximalTransposeRank_of_isNonSingularMatrix
    hm hn ((isNonSingularMatrix_iff_exists_infinite_returnSet A).mpr ⟨ε, hε, hinf⟩)
  set ℓ := returnSeq A ε
  set u := exactDyadicUpperSeq A ε
  set ρ := exactDyadicUbiquityFn m n ε
  have hreg : IsURegular ρ u := by
    refine ⟨(2 : ℝ) ^ (-((n : ℝ) / (m : ℝ))), Real.rpow_pos_of_pos zero_lt_two _,
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα_pos), 0, fun i _ ↦ ?_⟩
    have hu_pos : (0 : ℝ) < (u i : ℝ) := by simp [u]
    refine ⟨mul_pos (half_pos hε) (Real.rpow_pos_of_pos hu_pos _), ?_⟩
    have hstep : 2 * (u i : ℝ) ≤ (u (i + 1) : ℝ) := by
      have hpow : (2 : ℝ) ^ (ℓ i + 1) ≤ (2 : ℝ) ^ (ℓ (i + 1)) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num)
          (returnSeq_strictMono hinf (Nat.lt_succ_self i))
      simp only [u, exactDyadicUpperSeq_apply, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
        at hpow ⊢; linarith
    simp only [ρ, exactDyadicUbiquityFn_apply]; rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [neg_div, ← Real.mul_rpow zero_le_two hu_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hstep (neg_nonpos.mpr hα_pos.le)
  refine ⟨⟨?_, ?_, tendsto_exactDyadicLowerSeq_atTop A hinf, ?_⟩, hreg⟩
  · dsimp only [ρ]; rw [exactDyadicUbiquityFn_def]; simp_rw [neg_div]
    rw [← mul_zero (ε / 2)]; exact (tendsto_rpow_neg_atTop hα_pos).const_mul (ε / 2)
  · intro i; simp only [u, exactDyadicLowerSeq_apply, exactDyadicUpperSeq_apply]
    rw [Nat.floor_lt (by positivity)]
    have : (0 : ℝ) < (2 : ℝ) ^ (ℓ i) := by positivity
    push_cast; linarith
  · exact ⟨ε ^ m / ((2 : ℝ) ^ (n + 2) * (4 : ℝ) ^ m), by positivity,
      exactDyadic_ball_density_eventually hm hn hrank hε hinf⟩

/-- **Unconditional Hausdorff measure divergence (`\label{thm_main}`, `main.tex:472–477`)**:
for `1 ≤ m, n`, any matrix `A ∈ M_{m,n}(ℝ)` with infinite `ε`-return set `L(ε)`, any decreasing
positive weight `ψ`, and `0 ≤ s ≤ m`, if `∑_{i=0}^∞ 2^{ℓ_i n} ψ(2^{ℓ_i})^s = ∞` along
`ℓ_i = returnSeq A ε i`, then `μH[s](W_A(ψ)) = μH[s]([0, 1]^m)`. -/
theorem kurzweil_nonSingular_hausdorffMeasure_eq
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) (hinf : (returnSet A ε).Infinite)
    {ψ : ℝ → ℝ} (hψ : IsDecreasingWeight ψ) {s : ℝ} (hs₀ : 0 ≤ s) (hsm : s ≤ (m : ℝ))
    (hnot_sum : ¬Summable (fun i : ℕ ↦
      (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) *
        (ψ ((2 : ℝ) ^ (returnSeq A ε i))) ^ s)) :
    μH[s] (psiApproximableSet A ψ) = μH[s] (Set.Icc (0 : Fin m → ℝ) 1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨hub, hreg⟩ := localUbiquity_exact_dyadic_of_returnSet_infinite hm hn A hε hinf
  refine bdv_local_ubiquity_full_measure_of_not_summable hm A hψ hub hreg hs₀ hsm fun hsum ↦
    hnot_sum ((hsum.mul_left ((ε / 2) ^ m)).congr fun i ↦ ?_)
  have hC_pos : 0 < (ε / 2) ^ m := by positivity
  simp only [exactDyadicUpperSeq_apply, exactDyadicUbiquityFn_apply, Nat.cast_pow, Nat.cast_ofNat]
  rw [show ((ε / 2) * ((2 : ℝ) ^ (returnSeq A ε i)) ^ (-(n : ℝ) / (m : ℝ))) ^ m =
      (ε / 2) ^ m * ((2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)))⁻¹ by
    rw [mul_pow]; congr 1
    rw [← Real.rpow_natCast (2 : ℝ) (returnSeq A ε i), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast ((2 : ℝ) ^ _) m, ← Real.rpow_mul zero_le_two,
      show (returnSeq A ε i : ℝ) * (-(n : ℝ) / (m : ℝ)) * (m : ℝ) =
        -((returnSeq A ε i : ℝ) * (n : ℝ)) by field_simp [hmR.ne'],
      Real.rpow_neg zero_le_two]]
  field_simp [hC_pos.ne']

/-- Existential form of the main Hausdorff measure divergence theorem: every non-singular matrix
`A ∈ M_{m,n}(ℝ)` (`m, n ≥ 1`) admits `ε > 0` with infinite `ε`-return set `L(ε)` such that
divergence along `ℓ_i = returnSeq A ε i` forces full `s`-dimensional Hausdorff measure
`μH[s] (psiApproximableSet A ψ) = μH[s] ([0, 1]^m)`. -/
theorem exists_returnSet_kurzweil_hausdorffMeasure_eq_of_isNonSingularMatrix
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hns : IsNonSingularMatrix A) :
    ∃ ε > 0, (returnSet A ε).Infinite ∧
      ∀ {ψ : ℝ → ℝ}, IsDecreasingWeight ψ → ∀ {s : ℝ}, 0 ≤ s → s ≤ (m : ℝ) →
        ¬Summable (fun i : ℕ ↦
          (2 : ℝ) ^ ((returnSeq A ε i : ℝ) * (n : ℝ)) *
            (ψ ((2 : ℝ) ^ (returnSeq A ε i))) ^ s) →
        μH[s] (psiApproximableSet A ψ) = μH[s] (Set.Icc (0 : Fin m → ℝ) 1) := by
  obtain ⟨ε, hε, hinf⟩ := (isNonSingularMatrix_iff_exists_infinite_returnSet A).mp hns
  exact ⟨ε, hε, hinf, fun {_} hψ {_} hs₀ hsm hnot_sum ↦
    kurzweil_nonSingular_hausdorffMeasure_eq hm hn A hε hinf hψ hs₀ hsm hnot_sum⟩

/-! ### Eventual Equivalence for Badly Approximable Matrices -/

private lemma pi_int_norm_ge_one {n : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0) : (1 : ℝ) ≤ ‖q‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
  exact (by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hj :
    (1 : ℝ) ≤ ‖q j‖).trans (norm_le_pi_norm q j)

private lemma intCast_smul_norm {n : ℕ} (k : ℕ) (q : Fin n → ℤ) :
    ‖(k : ℤ) • q‖ = (k : ℝ) * ‖q‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hcoord : ∀ j, ‖((k : ℤ) • q) j‖ = (k : ℝ) * ‖q j‖ := fun j ↦ by
      simp [Int.norm_eq_abs]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦
      hcoord j ▸ mul_le_mul_of_nonneg_left (norm_le_pi_norm q j) hk_pos.le) ?_
    rw [← le_div_iff₀' hk_pos, pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hk_pos.le)]
    exact fun j ↦ (le_div_iff₀' hk_pos).mpr (hcoord j ▸ norm_le_pi_norm ((k : ℤ) • q) j)

/-- Faithfulness equivalence for `IsBadlyApproximableMatrix`: requiring the Diophantine lower
bound `c ≤ ‖q‖^(n/m) ‖A q‖_ℤ` for all sufficiently large `‖q‖ ≥ R` is equivalent to requiring
it for all nonzero `q ∈ ℤⁿ`. -/
theorem isBadlyApproximableMatrix_iff_eventually_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsBadlyApproximableMatrix A ↔
      ∃ c > 0, ∃ R : ℝ, ∀ q : Fin n → ℤ, R ≤ ‖q‖ →
        c ≤ ‖q‖ ^ ((n : ℝ) / (m : ℝ)) * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) := by
  refine ⟨fun ⟨c, hc, hbad⟩ ↦
    ⟨c, hc, 1, fun q hq ↦ hbad q (norm_ne_zero_iff.mp (by linarith))⟩, ?_⟩
  rintro ⟨c, hc, R, hR⟩
  let f : (Fin n → ℤ) → ℝ := fun q ↦
    ‖q‖ ^ ((n : ℝ) / (m : ℝ)) * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)))
  have hpos : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < f q := by
    intro q₀ hq₀; by_contra! hle
    have hf0 : f q₀ = 0 := le_antisymm hle
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg q₀) _) (distIntVec_nonneg _))
    have hproj0 : torusProj (A *ᵥ (fun j ↦ (q₀ j : ℝ))) = 0 :=
      norm_eq_zero.mp ((mul_eq_zero.mp hf0).resolve_left
        (Real.rpow_pos_of_pos (by linarith [pi_int_norm_ge_one hq₀]) _).ne')
    obtain ⟨k, hk⟩ := exists_nat_ge (max R 1)
    have hq_norm : R ≤ ‖(k : ℤ) • q₀‖ := intCast_smul_norm k q₀ ▸
      ((le_max_left R 1).trans hk).trans (le_mul_of_one_le_right (by positivity)
        (pi_int_norm_ge_one hq₀))
    have hq_proj : torusProj (A *ᵥ (fun j ↦ (((k : ℤ) • q₀) j : ℝ))) = 0 := by
      rw [show (fun j ↦ (((k : ℤ) • q₀) j : ℝ)) = (k : ℝ) • (fun j ↦ (q₀ j : ℝ)) by
          ext j; simp, Matrix.mulVec_smul]
      ext i; simp only [torusProj_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul,
        (by simpa [torusProj_apply] using congr_fun hproj0 i :
          (((A *ᵥ (fun j ↦ (q₀ j : ℝ))) i : ℝ) : UnitAddCircle) = 0), smul_zero]
    have hcq := hR ((k : ℤ) • q₀) hq_norm
    simp only [distIntVec_def, hq_proj, norm_zero, mul_zero] at hcq; linarith
  let M : ℕ := Nat.ceil (max R 0)
  let S_small : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(M : ℤ)) M).filter (· ≠ 0)
  have hout : ∀ q : Fin n → ℤ, q ≠ 0 → q ∉ S_small → c ≤ f q := by
    intro q hq hnot; refine hR q ?_; by_contra! hlt
    refine hnot (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_Icc.mpr (abs_le.mp ?_), hq⟩)
    have hj : ‖q j‖ ≤ (M : ℝ) :=
      (norm_le_pi_norm q j).trans (hlt.le.trans ((le_max_left R 0).trans (Nat.le_ceil _)))
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast] at hj; exact_mod_cast hj
  by_cases hne : S_small.Nonempty
  · refine ⟨min c (S_small.inf' hne f), lt_min hc ((Finset.lt_inf'_iff hne).mpr fun q hq ↦
      hpos q (Finset.mem_filter.mp hq).2), fun q hq ↦ ?_⟩
    by_cases hmem : q ∈ S_small
    · exact (min_le_right _ _).trans (Finset.inf'_le f hmem)
    · exact (min_le_left _ _).trans (hout q hq hmem)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨c, hc, fun q hq ↦ hout q hq (hne ▸ Finset.notMem_empty q)⟩

/-- Literal `lim inf` characterization of badly approximable matrices:
`A ∈ M_{m,n}(ℝ)` (`m, n ≥ 1`) is badly approximable if and only if
`liminf_{‖q‖ → ∞} ‖q‖^(n/m) ‖A q‖_ℤ > 0`. -/
theorem isBadlyApproximableMatrix_iff_liminf_pos {m n : ℕ} (_hm : 1 ≤ m) (_hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsBadlyApproximableMatrix A ↔
      0 < Filter.liminf
        (fun q : Fin n → ℤ ↦
          ENNReal.ofReal (‖q‖ ^ ((n : ℝ) / (m : ℝ)) * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)))))
        (Filter.comap norm Filter.atTop) := by
  let g : (Fin n → ℤ) → ℝ := fun q ↦
    ‖q‖ ^ ((n : ℝ) / (m : ℝ)) * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)))
  rw [isBadlyApproximableMatrix_iff_eventually_ge A]
  constructor
  · rintro ⟨c, hc, R, hR⟩
    have hev : ∀ᶠ q : Fin n → ℤ in Filter.comap norm Filter.atTop,
        ENNReal.ofReal c ≤ ENNReal.ofReal (g q) := by
      rw [Filter.eventually_comap]
      refine eventually_atTop.mpr ⟨R, fun r hr q hq ↦ ENNReal.ofReal_le_ofReal (hR q (hq ▸ hr))⟩
    exact (ENNReal.ofReal_pos.mpr hc).trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev)
  · intro hpos
    obtain ⟨c, hc0, hc_pos, hc_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
    have hc : 0 < c := ENNReal.ofReal_pos.mp hc_pos
    have hev := Filter.eventually_lt_of_lt_liminf hc_lt (by isBoundedDefault)
    rw [Filter.eventually_comap] at hev
    obtain ⟨R, hR⟩ := eventually_atTop.mp hev
    refine ⟨c, hc, R, fun q hq ↦ ?_⟩
    have hlt := hR ‖q‖ hq q rfl
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mp hlt).le

/-! ### Subsection 3.1 Annulus-Overlap Counterexample and `2 × 2` Badly Approximable Witness -/

/-- **Formal counterexample to unrelaxed annulus `lim sup` equality (`\label{subsec3.1}`,
`main.tex:593`)**: without consecutive annulus overlap (`l (i + 1) ≤ u i`),
`torusPsiApproximableSet A ψ` need not equal `Filter.limsup (dyadicAnnulusBallUnion A ψ l u) atTop`,
even when `l` and `u` are strictly increasing with `0 < l i < u i` and `l i → ∞`. -/
theorem limsup_dyadicAnnulusBallUnion_ne_torusPsiApproximableSet_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (ψ : ℝ → ℝ) (l u : ℕ → ℕ),
      StrictMono l ∧ StrictMono u ∧ (∀ i, 0 < l i ∧ l i < u i) ∧
      Tendsto l atTop atTop ∧ IsDecreasingWeight ψ ∧
      torusPsiApproximableSet A ψ ≠ Filter.limsup (dyadicAnnulusBallUnion A ψ l u) atTop := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
  let l : ℕ → ℕ := fun i ↦ 4 * i + 1
  let u : ℕ → ℕ := fun i ↦ 4 * i + 2
  refine ⟨A, fun _ ↦ 1 / 8, l, u, fun a b hab ↦ by dsimp [l]; omega,
    fun a b hab ↦ by dsimp [u]; omega, fun i ↦ by dsimp [l, u]; omega,
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun i hi ↦ by dsimp [l]; omega⟩,
    ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ by norm_num⟩, ?_⟩
  have hcoe_int : ∀ z : ℤ, ((z : ℝ) : UnitAddCircle) = 0 := fun z ↦ by
    rw [← zsmul_one z, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero]
  let x : UnitAddTorus (Fin 1) := torusProj (fun _ ↦ (1 / 2 : ℝ))
  intro heq
  have hx_in : x ∈ torusPsiApproximableSet A (fun _ ↦ 1 / 8) := by
    rw [torusPsiApproximableSet_def, mem_ofPred_eq]
    let f : ℕ → (Fin 1 → ℤ) := fun k _ ↦ 2 * (k : ℤ) + 1
    refine (Set.infinite_range_of_injective (fun a b hab ↦ by
      have := congr_fun hab 0; dsimp [f] at this; omega : Function.Injective f)).mono ?_
    rintro _ ⟨k, rfl⟩
    have hproj : torusProj (A *ᵥ (fun j ↦ (f k j : ℝ))) = x := by
      ext i; fin_cases i
      simp only [A, f, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_one, torusProj_apply, x]
      rw [show (1 / 2 : ℝ) * (2 * (k : ℝ) + 1) = 1 / 2 + ((k : ℤ) : ℝ) by push_cast; ring,
        AddCircle.coe_add, hcoe_int k, add_zero]
    rw [mem_ofPred_eq, hproj, dist_self]; norm_num
  have hx_not : x ∉ Filter.limsup (dyadicAnnulusBallUnion A (fun _ ↦ 1 / 8) l u) atTop := by
    intro hx_lim
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx_lim
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion,
      mem_dyadicAnnulusBallUnion_iff] at hx_lim
    obtain ⟨i, _, q, ⟨hql, hqu⟩, hdist⟩ := hx_lim 0
    have hq_norm : ‖q‖ = (((q 0).natAbs : ℕ) : ℝ) := by
      rw [Pi.norm_def]; simp [coe_nnNorm, Int.norm_eq_abs, Int.cast_abs]
    have hnat_eq : (q 0).natAbs = 4 * i + 2 := by
      have : 4 * i + 1 < (q 0).natAbs ∧ (q 0).natAbs ≤ 4 * i + 2 :=
        ⟨by exact_mod_cast hq_norm ▸ hql, by exact_mod_cast hq_norm ▸ hqu⟩
      omega
    obtain ⟨m, hm⟩ : ∃ m : ℤ, q 0 = 2 * m := by
      rcases Int.natAbs_eq_iff.mp hnat_eq with hpos | hneg <;>
        [exact ⟨2 * (i : ℤ) + 1, by omega⟩; exact ⟨-(2 * (i : ℤ) + 1), by omega⟩]
    have hproj0 : torusProj (A *ᵥ (fun j ↦ (q j : ℝ))) = 0 := by
      ext j; fin_cases j
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, hm, Int.cast_mul, Int.cast_ofNat,
        torusProj_apply, Pi.zero_apply]
      rw [show (1 / 2 : ℝ) * (2 * (m : ℝ)) = (m : ℝ) by ring, hcoe_int m]
    rw [hproj0, dist_zero_left, show ‖x‖ = ‖((1 / 2 : ℝ) : UnitAddCircle)‖ by
        simp [x, Pi.norm_def, coe_nnNorm],
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by norm_num),
      abs_of_pos (by norm_num)] at hdist
    norm_num at hdist
  exact hx_not (heq ▸ hx_in)

private lemma sqrt_two_rat_approx_lb (a p : ℤ) (ha : a ≠ 0) :
    1 / (4 * |(a : ℝ)|) ≤ |(a : ℝ) * Real.sqrt 2 - (p : ℝ)| := by
  have haR : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have ha_ne : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  set d : ℝ := (a : ℝ) * Real.sqrt 2 - (p : ℝ)
  have hd_ne : d ≠ 0 := fun hd0 ↦ irrational_sqrt_two.ne_rat (p / a)
    (by push_cast; field_simp [ha_ne]; linarith)
  have hN_eq : ((2 * a ^ 2 - p ^ 2 : ℤ) : ℝ) = d * ((a : ℝ) * Real.sqrt 2 + (p : ℝ)) := by
    dsimp only [d]; push_cast
    rw [show (2 : ℝ) * (a : ℝ) ^ 2 = (a : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 by
      rw [Real.sq_sqrt (by norm_num)]; ring]; ring
  have hN_ne : (2 * a ^ 2 - p ^ 2 : ℤ) ≠ 0 := fun hN0 ↦ by
    rw [hN0, Int.cast_zero] at hN_eq
    exact hd_ne (mul_eq_zero.mp hN_eq.symm |>.resolve_right fun hsum ↦
      irrational_sqrt_two.ne_rat (-p / a)
        (by push_cast; field_simp [ha_ne]; linarith [eq_neg_of_add_eq_zero_left hsum]))
  have hN_abs : (1 : ℝ) ≤ |d| * |(a : ℝ) * Real.sqrt 2 + (p : ℝ)| := by
    simpa [hN_eq, abs_mul] using
      (by exact_mod_cast Int.one_le_abs hN_ne : (1 : ℝ) ≤ |((2 * a ^ 2 - p ^ 2 : ℤ) : ℝ)|)
  rcases le_total |d| (1 / 2) with hd_le | hd_ge
  · have hsum_le : |(a : ℝ) * Real.sqrt 2 + (p : ℝ)| ≤ 4 * |(a : ℝ)| := by
      rw [show (a : ℝ) * Real.sqrt 2 + (p : ℝ) = 2 * ((a : ℝ) * Real.sqrt 2) - d by
        dsimp only [d]; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num),
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [abs_nonneg (a : ℝ),
        (by rw [Real.sqrt_lt' (by norm_num)]; norm_num : Real.sqrt 2 < 3 / 2)]
    exact (div_le_iff₀ (by positivity)).mpr
      (hN_abs.trans (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg d)))
  · exact ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)).trans hd_ge

/-- Non-vacuity witness (`m = n = 2`): the scalar matrix `√2 • I₂` is badly approximable,
non-singular, has maximal transpose rank `4`, and satisfies `returnSet A ε = Set.Ici 1`
(infinite) for a positive `ε`. -/
theorem witness_badlyApproximable_2x2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ),
      IsBadlyApproximableMatrix A ∧
      IsNonSingularMatrix A ∧
      HasMaximalTransposeRank A ∧
      ∃ ε > 0, (returnSet A ε).Infinite ∧ returnSet A ε = Set.Ici 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hbad : IsBadlyApproximableMatrix A := by
    refine ⟨1 / 4, by norm_num, fun q hq ↦ ?_⟩
    obtain ⟨i, hi_le⟩ : ∃ i : Fin 2, ∀ j : Fin 2, |(q j : ℝ)| ≤ |(q i : ℝ)| :=
      (le_total |(q 0 : ℝ)| |(q 1 : ℝ)|).elim
        (fun h ↦ ⟨1, fun j ↦ by fin_cases j <;> simp [h]⟩)
        (fun h ↦ ⟨0, fun j ↦ by fin_cases j <;> simp [h]⟩)
    have hi_norm : ‖q‖ = |(q i : ℝ)| := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ ?_)
        (by simpa [Int.norm_eq_abs] using norm_le_pi_norm q i)
      simpa [Int.norm_eq_abs] using hi_le j
    have hqi_ne : q i ≠ 0 := by
      intro h0; have := pi_int_norm_ge_one hq
      rw [h0, Int.cast_zero, abs_zero] at hi_norm; linarith
    have hdist_le : |(q i : ℝ) * Real.sqrt 2 -
        (round ((A *ᵥ (fun j ↦ (q j : ℝ))) i) : ℝ)| ≤
        distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) := by
      rw [distIntVec_eq_sup', show (q i : ℝ) * Real.sqrt 2 = (A *ᵥ (fun j ↦ (q j : ℝ))) i by
        simp only [A, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
          mul_comm]]
      exact Finset.le_sup' (f := fun j : Fin 2 ↦
        |(A *ᵥ (fun k ↦ (q k : ℝ))) j - round ((A *ᵥ (fun k ↦ (q k : ℝ))) j)|)
        (Finset.mem_univ i)
    have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le zero_lt_one (pi_int_norm_ge_one hq)
    rw [show ‖q‖ ^ (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = ‖q‖ by norm_num,
      show (1 / 4 : ℝ) = ‖q‖ * (1 / (4 * ‖q‖)) by field_simp [hq_pos.ne']]
    exact mul_le_mul_of_nonneg_left
      (hi_norm ▸ (sqrt_two_rat_approx_lb (q i) _ hqi_ne).trans hdist_le) hq_pos.le
  obtain ⟨ε, hε, hret⟩ := (isBadlyApproximableMatrix_iff_exists_returnSet_eq_Ici A).mp hbad
  exact ⟨A, hbad, hbad.isNonSingularMatrix, hasMaximalTransposeRank_of_isNonSingularMatrix
      (by norm_num) (by norm_num) hbad.isNonSingularMatrix,
    ε, hε, hret ▸ Set.Ici_infinite 1, hret⟩

end

end Papers.arxiv_2306_00847
