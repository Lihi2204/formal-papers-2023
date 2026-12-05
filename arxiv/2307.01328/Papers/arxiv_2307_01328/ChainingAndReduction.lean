module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Alvarez, Cristine Pinto, "A maximal
   inequality for local empirical processes under weak dependence", arXiv:2307.01328 (v1),
   https://arxiv.org/abs/2307.01328. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01328.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Statistics.TimeSeries.MixingCovariance

/-!
# Dyadic Chaining, Mixing Covariance Bounds, and Local-to-Uniform Reduction

Formalizes the unconditional mathematical components of Luis Alvarez and Cristine Pinto, *"A maximal
inequality for local empirical processes under weak dependence"* (`arXiv:2307.01328v1`):

1. **Multiscale dyadic chaining (`lemma_maximal`, Step 1)**:
   - Dyadic projection refinement $\Pi_l(u) \in \{\Pi_{l-1}(u), \Pi_{l-1}(u) + 2^{-l}\}$ and
     telescoping bound
     $|Z_n(\Pi_L(u), f) - Z_n(\Pi_K(u), f)| \le \sum_{l = K+1}^L \Delta_l(f)$.
   - Fine-cell monotonicity bound for nonnegative $M$-bounded functions $f$ and
     $\mathrm{Unif}[0, 1]$ variables $U_i$, yielding
     $|Z_n(u, f) - Z_n(\Pi_K(u), f)| \le
     2 \sum_{l = K+1}^{\lceil \log_2 n \rceil} \Delta_l(f) + M / \sqrt{n}$ for $n \ge 2$.
2. **Rio-type covariance inequality under exponential $\alpha$-mixing (`lemma_maximal`, Step 3)**:
   - Cell increment variables
     $Y_{i,l}(k, f) = n^{-1/2} f(Z_i)\mathbf{1}_{[(k-1)/2^l, k/2^l]}(U_i)$
     satisfy $|\mathrm{Cov}_P(Y_{i,l}(k, f), Y_{s,l}(k, f))| \le \frac{4 M^2}{n}
     \min(\exp(-2 c |s - i|), 2^{-l})$.
3. **Local-to-uniform reduction (`theorem_main`, Appendix A)**:
   - Three-way interval decomposition $[x - h, x + h] = (x, x + h] \sqcup [x - h, x) \sqcup \{x\}$.
   - CDF increment bound $G(x + h) - G(x) \le M_g h$ under bounded Lebesgue density
     $0 \le g \le M_g$.
   - Centering invariance under constant envelope shifts $f \mapsto f + M$.

## Main declarations

- `Papers.arxiv_2307_01328.dyadicProj_step_cases`
- `Papers.arxiv_2307_01328.abs_uniformLocalizedProcess_dyadicProj_sub_le`
- `Papers.arxiv_2307_01328.abs_uniformLocalizedProcess_sub_dyadicProj_le`
- `Papers.arxiv_2307_01328.abs_uniformLocalizedProcess_chaining_le`
- `Papers.arxiv_2307_01328.dyadicCellVar`
- `Papers.arxiv_2307_01328.abs_covariance_dyadicCellVar_le`
- `Papers.arxiv_2307_01328.indicator_Icc_split`
- `Papers.arxiv_2307_01328.cdf_increment_le_density_sup_mul`
- `Papers.arxiv_2307_01328.centeredLocalEmpiricalProcess_add_const`

## Source correspondence

- `document.tex` (`\label{app_proof_main}`, lines 207–238):
  `dyadicProj_step_cases`, `abs_uniformLocalizedProcess_dyadicProj_step_le`,
  `abs_uniformLocalizedProcess_dyadicProj_sub_le`,
  `abs_uniformLocalizedProcess_sub_dyadicProj_le`, `abs_uniformLocalizedProcess_chaining_le`,
  `dyadicCellVar`, `abs_covariance_dyadicCellVar_le`.
- `document.tex` (`\label{app_proof_main}`, lines 278–327):
  `indicator_Icc_split`, `cdf_increment_le_density_sup_mul`,
  `centeredLocalEmpiricalProcess_add_const`.
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2307_01328

section DyadicChaining

variable {Ω 𝒵 : Type*}

private lemma floor_two_mul_cases (y : ℝ) :
    ⌊2 * y⌋ = 2 * ⌊y⌋ ∨ ⌊2 * y⌋ = 2 * ⌊y⌋ + 1 := by
  have hlo : (2 * ⌊y⌋ : ℤ) ≤ ⌊2 * y⌋ := by
    rw [Int.le_floor]; push_cast; linarith [Int.floor_le y]
  have hhi : ⌊2 * y⌋ < (2 * ⌊y⌋ + 2 : ℤ) := by
    rw [Int.floor_lt]; push_cast; linarith [Int.lt_floor_add_one y]
  omega

/-- Single-level dyadic projection refinement: for any $u \in [0, 1]$ and $l \ge 1$, either
$\Pi_l(u) = \Pi_{l-1}(u)$ or there exists $k \in \{1, \dots, 2^l\}$ such that
$\Pi_{l-1}(u) = (k - 1)/2^l$ and $\Pi_l(u) = k/2^l$. -/
theorem dyadicProj_step_cases {l : ℕ} (hl : 1 ≤ l) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    dyadicProj l u = dyadicProj (l - 1) u ∨
      ∃ k ∈ Finset.Icc 1 (2 ^ l),
        dyadicProj (l - 1) u = ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ l ∧
          dyadicProj l u = (k : ℝ) / (2 : ℝ) ^ l := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpow : (2 : ℝ) ^ (m + 1) * u = 2 * ((2 : ℝ) ^ m * u) := by ring
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hm_nonneg : (0 : ℤ) ≤ ⌊(2 : ℝ) ^ m * u⌋ := Int.floor_nonneg.mpr (mul_nonneg h2m.le hu.1)
  rcases floor_two_mul_cases ((2 : ℝ) ^ m * u) with h0 | h1
  · left
    rw [dyadicProj_def, dyadicProj_def, hpow, h0]
    push_cast
    rw [pow_succ']
    field_simp
  · right
    have hu_lt1 : u < 1 := by
      by_contra hge
      have hu1 : u = 1 := le_antisymm hu.2 (not_lt.mp hge)
      subst hu1
      have hfl : ⌊(2 : ℝ) ^ m * 1⌋ = (2 : ℤ) ^ m := by
        rw [mul_one, show (2 : ℝ) ^ m = ((2 ^ m : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast]
      have hfl2 : ⌊2 * ((2 : ℝ) ^ m * 1)⌋ = 2 * (2 : ℤ) ^ m := by
        rw [mul_one, show 2 * (2 : ℝ) ^ m = ((2 * (2 ^ m : ℤ) : ℤ) : ℝ) by push_cast; rfl,
          Int.floor_intCast]
      omega
    have hm_lt : ⌊(2 : ℝ) ^ m * u⌋ < (2 : ℤ) ^ m := by
      rw [Int.floor_lt]; push_cast
      nlinarith
    set q : ℕ := Int.toNat ⌊(2 : ℝ) ^ m * u⌋
    have hq_cast : (q : ℤ) = ⌊(2 : ℝ) ^ m * u⌋ := Int.toNat_of_nonneg hm_nonneg
    have hq_lt : q < 2 ^ m := by exact_mod_cast (hq_cast ▸ hm_lt : (q : ℤ) < (2 : ℤ) ^ m)
    refine ⟨2 * q + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [pow_succ']; omega⟩, ?_, ?_⟩
    · rw [dyadicProj_def, ← hq_cast, Nat.add_sub_cancel, pow_succ']
      push_cast
      field_simp
    · rw [dyadicProj_def, hpow, h1, ← hq_cast]
      push_cast
      rfl

/-- Single-step dyadic increment bound $|Z_n(\Pi_l(u), f) - Z_n(\Pi_{l-1}(u), f)| \le \Delta_l(f)$
for $u \in [0, 1]$ and $l \ge 1$. -/
theorem abs_uniformLocalizedProcess_dyadicProj_step_le [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (n : ℕ) {l : ℕ} (hl : 1 ≤ l)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (f : 𝒵 → ℝ) (ω : Ω) :
    |uniformLocalizedProcess P U Z n (dyadicProj l u) f ω -
      uniformLocalizedProcess P U Z n (dyadicProj (l - 1) u) f ω| ≤
      dyadicIncrement P U Z n l f ω := by
  rcases dyadicProj_step_cases hl hu with heq | ⟨k, hk, hkm1, hk0⟩
  · rw [heq, sub_self, abs_zero]
    exact dyadicIncrement_nonneg P U Z n l f ω
  · rw [hk0, hkm1, abs_sub_comm, dyadicIncrement_def]
    exact Finset.le_sup' (f := fun j ↦
      |uniformLocalizedProcess P U Z n (((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ l) f ω -
        uniformLocalizedProcess P U Z n ((j : ℝ) / (2 : ℝ) ^ l) f ω|) hk

/-- Telescoping dyadic projection bound
$|Z_n(\Pi_L(u), f) - Z_n(\Pi_K(u), f)| \le \sum_{l \in \mathrm{Ioc}\,K\,L} \Delta_l(f)$
for $u \in [0, 1]$ and $K \le L$. -/
theorem abs_uniformLocalizedProcess_dyadicProj_sub_le [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (n : ℕ) {K L : ℕ} (hKL : K ≤ L)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (f : 𝒵 → ℝ) (ω : Ω) :
    |uniformLocalizedProcess P U Z n (dyadicProj L u) f ω -
      uniformLocalizedProcess P U Z n (dyadicProj K u) f ω| ≤
      ∑ l ∈ Finset.Ioc K L, dyadicIncrement P U Z n l f ω := by
  induction L, hKL using Nat.le_induction with
  | base =>
    simp
  | succ M hKM ih =>
    have hIoc : Finset.Ioc K (M + 1) = insert (M + 1) (Finset.Ioc K M) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : M + 1 ∉ Finset.Ioc K M := by simp only [Finset.mem_Ioc]; omega
    rw [hIoc, Finset.sum_insert hnotmem, add_comm]
    have hstep :=
      abs_uniformLocalizedProcess_dyadicProj_step_le P U Z n (by omega : 1 ≤ 1 + M) hu f ω
    simp only [Nat.add_sub_cancel_left] at hstep
    calc
      |uniformLocalizedProcess P U Z n (dyadicProj (1 + M) u) f ω -
        uniformLocalizedProcess P U Z n (dyadicProj K u) f ω|
          ≤ |uniformLocalizedProcess P U Z n (dyadicProj (1 + M) u) f ω -
              uniformLocalizedProcess P U Z n (dyadicProj M u) f ω| +
            |uniformLocalizedProcess P U Z n (dyadicProj M u) f ω -
              uniformLocalizedProcess P U Z n (dyadicProj K u) f ω| :=
            abs_sub_le _ _ _
      _ ≤ dyadicIncrement P U Z n (1 + M) f ω +
            ∑ l ∈ Finset.Ioc K M, dyadicIncrement P U Z n l f ω :=
          add_le_add hstep ih

private lemma integral_Iic_indicator_mul_mono [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : Measurable U) {g : Ω → ℝ} (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hg_int : Integrable g P) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ∫ ω, (Set.Iic r₁).indicator (fun _ ↦ (1 : ℝ)) (U ω) * g ω ∂P ≤
      ∫ ω, (Set.Iic r₂).indicator (fun _ ↦ (1 : ℝ)) (U ω) * g ω ∂P := by
  have hint1 : Integrable (fun ω ↦ (Set.Iic r₁).indicator (fun _ ↦ (1 : ℝ)) (U ω) * g ω) P := by
    have h_eq : (fun ω ↦ (Set.Iic r₁).indicator (fun _ ↦ (1 : ℝ)) (U ω) * g ω) =
        (U ⁻¹' Set.Iic r₁).indicator g := by
      ext ω; by_cases hω : U ω ≤ r₁ <;> simp [hω]
    rw [h_eq]
    exact hg_int.indicator (hU measurableSet_Iic)
  have hint2 : Integrable (fun ω ↦ (Set.Iic r₂).indicator (fun _ ↦ (1 : ℝ)) (U ω) * g ω) P := by
    have h_eq : (fun ω ↦ (Set.Iic r₂).indicator (fun _ ↦ (1 : ℝ)) (U ω) * g ω) =
        (U ⁻¹' Set.Iic r₂).indicator g := by
      ext ω; by_cases hω : U ω ≤ r₂ <;> simp [hω]
    rw [h_eq]
    exact hg_int.indicator (hU measurableSet_Iic)
  refine integral_mono hint1 hint2 fun ω ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hr)
      (fun _ ↦ zero_le_one) (U ω))
    (hg_nonneg ω)

/-- Fine-cell remainder bound (`lemma_maximal`, eq. on line 212): for a nonnegative $M$-bounded
function $f$ and $\mathrm{Unif}[0, 1]$ variables $U_i$ (having interval expectation bound
$\mathbb{E}[\mathbf{1}_{(\Pi_L(u), \Pi_L(u) + 2^{-L}]}(U_i)] \le 2^{-L}$), for $u \in [0, 1]$ and
$L \ge 1$,
$|Z_n(u, f) - Z_n(\Pi_L(u), f)| \le \Delta_L(f) + M \sqrt{n} / 2^L$. -/
theorem abs_uniformLocalizedProcess_sub_dyadicProj_le [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵} (n L : ℕ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {f : 𝒵 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_nonneg : ∀ z, 0 ≤ f z)
    (hU_meas : ∀ i < n, Measurable (U i))
    (hfZ_int : ∀ i < n, Integrable (fun ω' ↦ f (Z i ω')) P)
    (hU_cell : ∀ i < n, ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ L),
      ∫ ω', (Set.Iic ((k : ℝ) / (2 : ℝ) ^ L)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P -
      ∫ ω', (Set.Iic (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
        f (Z i ω') ∂P ≤ M / (2 : ℝ) ^ L)
    (ω : Ω) :
    |uniformLocalizedProcess P U Z n u f ω -
      uniformLocalizedProcess P U Z n (dyadicProj L u) f ω| ≤
      dyadicIncrement P U Z n L f ω + M * Real.sqrt (n : ℝ) / (2 : ℝ) ^ L := by
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  set m : ℤ := ⌊(2 : ℝ) ^ L * u⌋
  have hm_nn : (0 : ℤ) ≤ m := Int.floor_nonneg.mpr (mul_nonneg h2L.le hu.1)
  have hm_le : m ≤ (2 : ℤ) ^ L := by
    rw [Int.floor_le_iff]; push_cast; nlinarith [hu.2]
  set q : ℕ := Int.toNat m
  have hq_cast : (q : ℤ) = m := Int.toNat_of_nonneg hm_nn
  have hq_le : q ≤ 2 ^ L := by exact_mod_cast (hq_cast ▸ hm_le : (q : ℤ) ≤ (2 : ℤ) ^ L)
  have hpiL : dyadicProj L u = (q : ℝ) / (2 : ℝ) ^ L := by
    have hq_fl : (q : ℤ) = ⌊(2 : ℝ) ^ L * u⌋ := hq_cast
    rw [dyadicProj_def, ← hq_fl]; push_cast; rfl
  rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
  · have hu1 : u = 1 := by
      refine le_antisymm hu.2 ?_
      have hle := dyadicProj_le L u
      rw [hpiL, hq_eq, Nat.cast_pow, Nat.cast_ofNat, div_self h2L.ne'] at hle
      exact hle
    rw [hpiL, hu1, hq_eq, Nat.cast_pow, Nat.cast_ofNat, div_self h2L.ne', sub_self, abs_zero]
    exact add_nonneg (dyadicIncrement_nonneg P U Z n L f ω) (by positivity)
  · set k : ℕ := q + 1
    have hk_mem : k ∈ Finset.Icc (1 : ℕ) (2 ^ L) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hkm1 : ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L = dyadicProj L u := by
      simp only [k, Nat.add_sub_cancel, hpiL]
    have hu_lt_k : u < (k : ℝ) / (2 : ℝ) ^ L := by
      have hlt := lt_dyadicProj_add L u
      rw [hpiL] at hlt
      have hstep : (q : ℝ) / (2 : ℝ) ^ L + ((2 : ℝ) ^ L)⁻¹ = (k : ℝ) / (2 : ℝ) ^ L := by
        simp only [k]; push_cast; field_simp
      linarith
    have hpi_le_u : dyadicProj L u ≤ u := dyadicProj_le L u
    have hscale : (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) * (M / (2 : ℝ) ^ L)) =
        M * Real.sqrt (n : ℝ) / (2 : ℝ) ^ L := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        calc
          (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) * (M / (2 : ℝ) ^ L))
              = (Real.sqrt (n : ℝ))⁻¹ *
                  ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (M / (2 : ℝ) ^ L)) := by
                rw [hsq]
          _ = M * Real.sqrt (n : ℝ) / (2 : ℝ) ^ L := by
                field_simp [hsqrt_ne]
    have hdiff_lo : -(M * Real.sqrt (n : ℝ) / (2 : ℝ) ^ L) ≤
        uniformLocalizedProcess P U Z n u f ω -
          uniformLocalizedProcess P U Z n (dyadicProj L u) f ω := by
      rw [uniformLocalizedProcess_def, uniformLocalizedProcess_def, ← mul_sub,
        ← Finset.sum_sub_distrib]
      have hsum_lo : -(n : ℝ) * (M / (2 : ℝ) ^ L) ≤
          ∑ i ∈ Finset.range n,
            (((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) -
              ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P) -
            ((Set.Iic (dyadicProj L u)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) -
              ∫ ω', (Set.Iic (dyadicProj L u)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
                f (Z i ω') ∂P)) := by
        have hconst : -(n : ℝ) * (M / (2 : ℝ) ^ L) =
            ∑ _ ∈ Finset.range n, -(M / (2 : ℝ) ^ L) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        rw [hconst]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have hemp_mono :
            (Set.Iic (dyadicProj L u)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) ≤
            (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) :=
          mul_le_mul_of_nonneg_right
            (Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hpi_le_u)
              (fun _ ↦ zero_le_one) (U i ω))
            (hf_nonneg (Z i ω))
        have hexp_le :
            ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P -
            ∫ ω', (Set.Iic (dyadicProj L u)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
              f (Z i ω') ∂P ≤ M / (2 : ℝ) ^ L := by
          rw [← hkm1]
          exact (sub_le_sub_right
            (integral_Iic_indicator_mul_mono (hU_meas i hi') (fun ω' ↦ hf_nonneg (Z i ω'))
              (hfZ_int i hi') hu_lt_k.le) _).trans (hU_cell i hi' k hk_mem)
        linarith
      calc
        -(M * Real.sqrt (n : ℝ) / (2 : ℝ) ^ L)
            = (Real.sqrt (n : ℝ))⁻¹ * (-(n : ℝ) * (M / (2 : ℝ) ^ L)) := by
              rw [← hscale]; ring
        _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n,
              (((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) -
                ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P) -
              ((Set.Iic (dyadicProj L u)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) -
                ∫ ω', (Set.Iic (dyadicProj L u)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
                  f (Z i ω') ∂P)) :=
              mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hdiff_upper_k :
        uniformLocalizedProcess P U Z n u f ω -
          uniformLocalizedProcess P U Z n ((k : ℝ) / (2 : ℝ) ^ L) f ω ≤
          M * Real.sqrt (n : ℝ) / (2 : ℝ) ^ L := by
      rw [uniformLocalizedProcess_def, uniformLocalizedProcess_def, ← mul_sub,
        ← Finset.sum_sub_distrib]
      have hsum_hi :
          ∑ i ∈ Finset.range n,
            (((Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) -
              ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P) -
            ((Set.Iic ((k : ℝ) / (2 : ℝ) ^ L)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) -
              ∫ ω', (Set.Iic ((k : ℝ) / (2 : ℝ) ^ L)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
                f (Z i ω') ∂P)) ≤
            (n : ℝ) * (M / (2 : ℝ) ^ L) := by
        have hconst : (n : ℝ) * (M / (2 : ℝ) ^ L) =
            ∑ _ ∈ Finset.range n, M / (2 : ℝ) ^ L := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hconst]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have hemp_mono :
            (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) ≤
            (Set.Iic ((k : ℝ) / (2 : ℝ) ^ L)).indicator (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω) :=
          mul_le_mul_of_nonneg_right
            (Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hu_lt_k.le)
              (fun _ ↦ zero_le_one) (U i ω))
            (hf_nonneg (Z i ω))
        have hmono_int :
            ∫ ω', (Set.Iic (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
              f (Z i ω') ∂P ≤
            ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P := by
          rw [hkm1]
          exact integral_Iic_indicator_mul_mono (hU_meas i hi') (fun ω' ↦ hf_nonneg (Z i ω'))
            (hfZ_int i hi') hpi_le_u
        have hexp_le :
            ∫ ω', (Set.Iic ((k : ℝ) / (2 : ℝ) ^ L)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
              f (Z i ω') ∂P -
            ∫ ω', (Set.Iic u).indicator (fun _ ↦ (1 : ℝ)) (U i ω') * f (Z i ω') ∂P ≤
              M / (2 : ℝ) ^ L :=
          (sub_le_sub_left hmono_int _).trans (hU_cell i hi' k hk_mem)
        linarith
      rw [← hscale]
      exact mul_le_mul_of_nonneg_left hsum_hi (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hcell_inc :
        uniformLocalizedProcess P U Z n ((k : ℝ) / (2 : ℝ) ^ L) f ω -
          uniformLocalizedProcess P U Z n (dyadicProj L u) f ω ≤
          dyadicIncrement P U Z n L f ω := by
      rw [← hkm1]
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm, dyadicIncrement_def]
      exact Finset.le_sup' (f := fun j ↦
        |uniformLocalizedProcess P U Z n (((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ L) f ω -
          uniformLocalizedProcess P U Z n ((j : ℝ) / (2 : ℝ) ^ L) f ω|) hk_mem
    have hdiff_hi :
        uniformLocalizedProcess P U Z n u f ω -
          uniformLocalizedProcess P U Z n (dyadicProj L u) f ω ≤
          dyadicIncrement P U Z n L f ω + M * Real.sqrt (n : ℝ) / (2 : ℝ) ^ L := by
      linarith
    rw [abs_le]
    refine ⟨?_, hdiff_hi⟩
    linarith [dyadicIncrement_nonneg P U Z n L f ω]

/-- Full Step 1 dyadic chaining bound (`lemma_maximal`, eq. on line 222): for $n \ge 2$,
$K < L = \lceil \log_2 n \rceil$, and $u \in [0, 1]$,
$|Z_n(u, f) - Z_n(\Pi_K(u), f)| \le
2 \sum_{l \in \mathrm{Ioc}\,K\,L} \Delta_l(f) + M / \sqrt{n}$. -/
theorem abs_uniformLocalizedProcess_chaining_le [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵} {n : ℕ} (hn : 2 ≤ n)
    {K : ℕ} (hK : K < upperLevel n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {f : 𝒵 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf_nonneg : ∀ z, 0 ≤ f z)
    (hU_meas : ∀ i < n, Measurable (U i))
    (hfZ_int : ∀ i < n, Integrable (fun ω' ↦ f (Z i ω')) P)
    (hU_cell : ∀ i < n, ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ upperLevel n),
      ∫ ω', (Set.Iic ((k : ℝ) / (2 : ℝ) ^ upperLevel n)).indicator (fun _ ↦ (1 : ℝ)) (U i ω') *
        f (Z i ω') ∂P -
      ∫ ω', (Set.Iic (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ upperLevel n)).indicator (fun _ ↦ (1 : ℝ))
        (U i ω') * f (Z i ω') ∂P ≤ M / (2 : ℝ) ^ upperLevel n)
    (ω : Ω) :
    |uniformLocalizedProcess P U Z n u f ω -
      uniformLocalizedProcess P U Z n (dyadicProj K u) f ω| ≤
      2 * ∑ l ∈ Finset.Ioc K (upperLevel n), dyadicIncrement P U Z n l f ω +
        M / Real.sqrt (n : ℝ) := by
  set L : ℕ := upperLevel n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le_2L : (n : ℝ) ≤ (2 : ℝ) ^ L := by
    have hceil : Real.logb 2 (n : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
    calc
      (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
          (Real.rpow_logb zero_lt_two (by norm_num) hn_pos).symm
      _ ≤ (2 : ℝ) ^ (L : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hceil
      _ = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
  have hrem : M * Real.sqrt (n : ℝ) / (2 : ℝ) ^ L ≤ M / Real.sqrt (n : ℝ) := by
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [div_le_div_iff₀ h2L_pos hsqrt_pos]
    calc
      M * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)
          = M * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = M * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      _ ≤ M * (2 : ℝ) ^ L := mul_le_mul_of_nonneg_left hn_le_2L hM
  have h1 := abs_uniformLocalizedProcess_sub_dyadicProj_le n L hu hM hf_nonneg
    hU_meas hfZ_int hU_cell ω
  have h2 := abs_uniformLocalizedProcess_dyadicProj_sub_le P U Z n hK.le hu f ω
  have hmemL : L ∈ Finset.Ioc K L := Finset.mem_Ioc.mpr ⟨hK, le_rfl⟩
  have hle_sum : dyadicIncrement P U Z n L f ω ≤
      ∑ l ∈ Finset.Ioc K L, dyadicIncrement P U Z n l f ω :=
    Finset.single_le_sum (fun l _ ↦ dyadicIncrement_nonneg P U Z n l f ω) hmemL
  calc
    |uniformLocalizedProcess P U Z n u f ω -
      uniformLocalizedProcess P U Z n (dyadicProj K u) f ω|
        ≤ |uniformLocalizedProcess P U Z n u f ω -
            uniformLocalizedProcess P U Z n (dyadicProj L u) f ω| +
          |uniformLocalizedProcess P U Z n (dyadicProj L u) f ω -
            uniformLocalizedProcess P U Z n (dyadicProj K u) f ω| :=
          abs_sub_le _ _ _
    _ ≤ (dyadicIncrement P U Z n L f ω + M * Real.sqrt (n : ℝ) / (2 : ℝ) ^ L) +
          ∑ l ∈ Finset.Ioc K L, dyadicIncrement P U Z n l f ω :=
        add_le_add h1 h2
    _ ≤ 2 * ∑ l ∈ Finset.Ioc K L, dyadicIncrement P U Z n l f ω + M / Real.sqrt (n : ℝ) := by
        linarith

end DyadicChaining

section MixingCovariance

variable {Ω 𝒵 : Type*}

/-- Cell-localized summand $Y_{i,l}(k, f) = n^{-1/2} f(Z_i)\mathbf{1}_{[(k-1)/2^l, k/2^l]}(U_i)$
in `lemma_maximal` (`document.tex`, line 236). -/
noncomputable def dyadicCellVar (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (n l k : ℕ)
    (f : 𝒵 → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ *
    ((Set.Icc (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ l) ((k : ℝ) / (2 : ℝ) ^ l)).indicator
      (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω))

/-- Definitional expansion of `dyadicCellVar`. -/
lemma dyadicCellVar_def (U : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵) (n l k : ℕ)
    (f : 𝒵 → ℝ) (i : ℕ) (ω : Ω) :
    dyadicCellVar U Z n l k f i ω =
      (Real.sqrt (n : ℝ))⁻¹ *
        ((Set.Icc (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ l) ((k : ℝ) / (2 : ℝ) ^ l)).indicator
          (fun _ ↦ (1 : ℝ)) (U i ω) * f (Z i ω)) := rfl

/-- Rio-type covariance bound (`lemma_maximal`, eq. on line 238) via Ibragimov–Davydov:
for $M$-bounded measurable $f$, cell probability $\le 2^{-l}$, and exponential $\alpha$-mixing
$\alpha_{(U, Z)}(d) \le \exp(-2 c d)$, for $i \le s$ and $n \ge 1$,
$|\mathrm{Cov}_P(Y_{i,l}(k, f), Y_{s,l}(k, f))| \le \frac{4 M^2}{n}
\min(\exp(-2 c (s - i)), 2^{-l})$. -/
theorem abs_covariance_dyadicCellVar_le [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hU_meas : ∀ j, Measurable (U j)) (hZ_meas : ∀ j, Measurable (Z j))
    {c : ℝ} (hmix : HasExpAlphaMixing P U Z c)
    {f : 𝒵 → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ z, |f z| ≤ M)
    {n : ℕ} (hn : 1 ≤ n) (l k : ℕ)
    (hcell : ∀ j, P.real {ω | U j ω ∈
      Set.Icc (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ l) ((k : ℝ) / (2 : ℝ) ^ l)} ≤ ((2 : ℝ) ^ l)⁻¹)
    {i s : ℕ} (his : i ≤ s) :
    |cov[dyadicCellVar U Z n l k f i, dyadicCellVar U Z n l k f s; P]| ≤
      (4 * M ^ 2 / (n : ℝ)) * min (Real.exp (-2 * c * ((s - i : ℕ) : ℝ))) (((2 : ℝ) ^ l)⁻¹) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  set B : ℝ := (Real.sqrt (n : ℝ))⁻¹ * M
  have hB_nn : 0 ≤ B := by positivity
  have hB_sq : B * B = M ^ 2 / (n : ℝ) := by
    dsimp [B]
    calc
      (Real.sqrt (n : ℝ))⁻¹ * M * ((Real.sqrt (n : ℝ))⁻¹ * M)
          = M ^ 2 * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹) := by
            rw [mul_inv]; ring
      _ = M ^ 2 / (n : ℝ) := by rw [hsq, div_eq_mul_inv]
  set I : Set ℝ := Set.Icc (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ l) ((k : ℝ) / (2 : ℝ) ^ l)
  have hY_meas : ∀ j, Measurable (dyadicCellVar U Z n l k f j) := fun j ↦
    measurable_const.mul
      (((measurable_const.indicator measurableSet_Icc).comp (hU_meas j)).mul
        (hf_meas.comp (hZ_meas j)))
  have hY_bound : ∀ j ω, |dyadicCellVar U Z n l k f j ω| ≤ B := fun j ω ↦ by
    rw [dyadicCellVar_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), abs_mul]
    have hind_le : |I.indicator (fun _ ↦ (1 : ℝ)) (U j ω)| ≤ 1 := by
      by_cases hω : U j ω ∈ I <;> simp [hω]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul hind_le (hf_bound (Z j ω)) (abs_nonneg _) zero_le_one).trans_eq (one_mul M))
      (inv_nonneg.mpr hsqrt_pos.le)
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 4 * M ^ 2 / (n : ℝ))]
  refine le_min ?_ ?_
  · have hXi_past : StronglyMeasurable[ProbabilityTheory.natPastSigma (fun j ω ↦ (U j ω, Z j ω)) i]
        (dyadicCellVar U Z n l k f i) := by
      have hcoord : Measurable[ProbabilityTheory.natPastSigma (fun j ω ↦ (U j ω, Z j ω)) i]
          (fun ω ↦ (U i ω, Z i ω)) :=
        ProbabilityTheory.measurable_natPastSigma_self (fun j ω ↦ (U j ω, Z j ω)) i
      have hφ : Measurable (fun p : ℝ × 𝒵 ↦
          (Real.sqrt (n : ℝ))⁻¹ * (I.indicator (fun _ ↦ (1 : ℝ)) p.1 * f p.2)) :=
        measurable_const.mul
          (((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
            (hf_meas.comp measurable_snd))
      exact (hφ.comp hcoord).stronglyMeasurable
    have hXs_fut : StronglyMeasurable[ProbabilityTheory.natFutureSigma (fun j ω ↦ (U j ω, Z j ω))
        (i + (s - i))] (dyadicCellVar U Z n l k f s) := by
      have hs_eq : i + (s - i) = s := Nat.add_sub_of_le his
      rw [hs_eq]
      have hcoord : Measurable[ProbabilityTheory.natFutureSigma (fun j ω ↦ (U j ω, Z j ω)) s]
          (fun ω ↦ (U s ω, Z s ω)) :=
        ProbabilityTheory.measurable_natFutureSigma_self (fun j ω ↦ (U j ω, Z j ω)) s
      have hφ : Measurable (fun p : ℝ × 𝒵 ↦
          (Real.sqrt (n : ℝ))⁻¹ * (I.indicator (fun _ ↦ (1 : ℝ)) p.1 * f p.2)) :=
        measurable_const.mul
          (((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
            (hf_meas.comp measurable_snd))
      exact (hφ.comp hcoord).stronglyMeasurable
    have hjoint_meas : ∀ j, Measurable (fun ω ↦ (U j ω, Z j ω)) := fun j ↦
      (hU_meas j).prodMk (hZ_meas j)
    have hid := ProbabilityTheory.abs_covariance_le_four_mul_alphaMixing (μ := P)
      (ProbabilityTheory.natPastSigma_le hjoint_meas i)
      (ProbabilityTheory.natFutureSigma_le hjoint_meas (i + (s - i)))
      hXi_past hXs_fut
      (ae_of_all _ (hY_bound i)) (ae_of_all _ (hY_bound s))
    have hα := (ProbabilityTheory.alphaMixing_natPastSigma_natFutureSigma_le
      (fun j ω ↦ (U j ω, Z j ω)) P i (s - i)).trans (hmix.2 (s - i))
    calc
      |cov[dyadicCellVar U Z n l k f i, dyadicCellVar U Z n l k f s; P]|
          ≤ 4 * ProbabilityTheory.alphaMixing
              (ProbabilityTheory.natPastSigma (fun j ω ↦ (U j ω, Z j ω)) i)
              (ProbabilityTheory.natFutureSigma (fun j ω ↦ (U j ω, Z j ω)) (i + (s - i))) P *
              B * B := hid
      _ ≤ 4 * Real.exp (-2 * c * ((s - i : ℕ) : ℝ)) * B * B := by
            gcongr
      _ = (4 * M ^ 2 / (n : ℝ)) * Real.exp (-2 * c * ((s - i : ℕ) : ℝ)) := by
            calc
              4 * Real.exp (-2 * c * ((s - i : ℕ) : ℝ)) * B * B
                  = 4 * (B * B) * Real.exp (-2 * c * ((s - i : ℕ) : ℝ)) := by ring
              _ = (4 * M ^ 2 / (n : ℝ)) * Real.exp (-2 * c * ((s - i : ℕ) : ℝ)) := by
                  rw [hB_sq]; ring
  · have hYi_int : Integrable (dyadicCellVar U Z n l k f i) P :=
      Integrable.of_bound (hY_meas i).aestronglyMeasurable B (ae_of_all _ (hY_bound i))
    have hYs_int : Integrable (dyadicCellVar U Z n l k f s) P :=
      Integrable.of_bound (hY_meas s).aestronglyMeasurable B (ae_of_all _ (hY_bound s))
    have hYis_int : Integrable (fun ω ↦ dyadicCellVar U Z n l k f i ω *
        dyadicCellVar U Z n l k f s ω) P :=
      Integrable.of_bound ((hY_meas i).mul (hY_meas s)).aestronglyMeasurable (B * B)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hY_bound i ω) (hY_bound s ω) (abs_nonneg _) hB_nn)
    have h1_int : Integrable (fun ω ↦
        dyadicCellVar U Z n l k f i ω * dyadicCellVar U Z n l k f s ω -
          dyadicCellVar U Z n l k f i ω * P[dyadicCellVar U Z n l k f s]) P :=
      hYis_int.sub (hYi_int.mul_const _)
    have h2_int : Integrable (fun ω ↦
        P[dyadicCellVar U Z n l k f i] * dyadicCellVar U Z n l k f s ω -
          P[dyadicCellVar U Z n l k f i] * P[dyadicCellVar U Z n l k f s]) P :=
      (hYs_int.const_mul _).sub (integrable_const _)
    have hcov_eq : cov[dyadicCellVar U Z n l k f i, dyadicCellVar U Z n l k f s; P] =
        (∫ ω, dyadicCellVar U Z n l k f i ω * dyadicCellVar U Z n l k f s ω ∂P) -
          (∫ ω, dyadicCellVar U Z n l k f i ω ∂P) *
            (∫ ω, dyadicCellVar U Z n l k f s ω ∂P) := by
      calc
        cov[dyadicCellVar U Z n l k f i, dyadicCellVar U Z n l k f s; P]
            = ∫ ω, ((dyadicCellVar U Z n l k f i ω * dyadicCellVar U Z n l k f s ω -
                dyadicCellVar U Z n l k f i ω * P[dyadicCellVar U Z n l k f s]) -
              (P[dyadicCellVar U Z n l k f i] * dyadicCellVar U Z n l k f s ω -
                P[dyadicCellVar U Z n l k f i] * P[dyadicCellVar U Z n l k f s])) ∂P := by
              rw [ProbabilityTheory.covariance]; congr 1 with ω; ring
        _ = (∫ ω, dyadicCellVar U Z n l k f i ω * dyadicCellVar U Z n l k f s ω ∂P) -
              (∫ ω, dyadicCellVar U Z n l k f i ω ∂P) *
                (∫ ω, dyadicCellVar U Z n l k f s ω ∂P) := by
              rw [integral_sub h1_int h2_int,
                  integral_sub hYis_int (hYi_int.mul_const _), integral_mul_const,
                  integral_sub (hYs_int.const_mul _) (integrable_const _), integral_const_mul,
                  integral_const, probReal_univ, one_smul]
              ring
    have habs_int : ∀ j, ∫ ω, |dyadicCellVar U Z n l k f j ω| ∂P ≤ B * ((2 : ℝ) ^ l)⁻¹ := by
      intro j
      set A : Set Ω := {ω | U j ω ∈ I}
      have hA_meas : MeasurableSet A := hU_meas j measurableSet_Icc
      have hYj_int : Integrable (dyadicCellVar U Z n l k f j) P :=
        Integrable.of_bound (hY_meas j).aestronglyMeasurable B (ae_of_all _ (hY_bound j))
      have hpt : ∀ ω, |dyadicCellVar U Z n l k f j ω| ≤ A.indicator (fun _ ↦ B) ω := fun ω ↦ by
        by_cases hω : ω ∈ A
        · simpa [A, hω] using hY_bound j ω
        · have hnotI :
              U j ω ∉ Set.Icc (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ l) ((k : ℝ) / (2 : ℝ) ^ l) := hω
          simp [A, hω, dyadicCellVar_def, hnotI]
      refine (integral_mono hYj_int.abs ((integrable_const B).indicator hA_meas) hpt).trans ?_
      rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hcell j) hB_nn
    have hprod_le :
        |∫ ω, dyadicCellVar U Z n l k f i ω * dyadicCellVar U Z n l k f s ω ∂P| ≤
          B * (B * ((2 : ℝ) ^ l)⁻¹) := by
      refine abs_integral_le_integral_abs.trans ?_
      have hpt : ∀ ω, |dyadicCellVar U Z n l k f i ω * dyadicCellVar U Z n l k f s ω| ≤
          B * |dyadicCellVar U Z n l k f s ω| := fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hY_bound i ω) (abs_nonneg _)
      exact (integral_mono hYis_int.abs (hYs_int.abs.const_mul B) hpt).trans
        (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (habs_int s) hB_nn)
    have hmean_i : |∫ ω, dyadicCellVar U Z n l k f i ω ∂P| ≤ B :=
      abs_integral_le_integral_abs.trans <|
        (integral_mono hYi_int.abs (integrable_const B) (hY_bound i)).trans
          (by rw [integral_const, probReal_univ, one_smul])
    have hmean_s : |∫ ω, dyadicCellVar U Z n l k f s ω ∂P| ≤ B * ((2 : ℝ) ^ l)⁻¹ :=
      abs_integral_le_integral_abs.trans (habs_int s)
    calc
      |cov[dyadicCellVar U Z n l k f i, dyadicCellVar U Z n l k f s; P]|
          ≤ |∫ ω, dyadicCellVar U Z n l k f i ω * dyadicCellVar U Z n l k f s ω ∂P| +
              |∫ ω, dyadicCellVar U Z n l k f i ω ∂P| *
                |∫ ω, dyadicCellVar U Z n l k f s ω ∂P| := by
            rw [hcov_eq, ← abs_mul]
            exact abs_sub _ _
      _ ≤ B * (B * ((2 : ℝ) ^ l)⁻¹) + B * (B * ((2 : ℝ) ^ l)⁻¹) :=
            add_le_add hprod_le
              (mul_le_mul hmean_i hmean_s (abs_nonneg _) hB_nn)
      _ = 2 * (B * B) * ((2 : ℝ) ^ l)⁻¹ := by ring
      _ ≤ 4 * (B * B) * ((2 : ℝ) ^ l)⁻¹ := by
            have : 0 ≤ (B * B) * ((2 : ℝ) ^ l)⁻¹ := by positivity
            linarith
      _ = (4 * M ^ 2 / (n : ℝ)) * ((2 : ℝ) ^ l)⁻¹ := by
            rw [hB_sq]; ring

end MixingCovariance

section LocalToUniformReduction

variable {Ω 𝒵 : Type*}

/-- Three-way indicator decomposition of $[x - h, x + h]$ (`document.tex`, eq. `eq_sum_terms`,
line 281): for $h > 0$,
$\mathbf{1}_{[x - h, x + h]}(y) = \mathbf{1}_{(x, x + h]}(y) + \mathbf{1}_{[x - h, x)}(y) +
\mathbf{1}_{\{x\}}(y)$. -/
theorem indicator_Icc_split {x h : ℝ} (hh : 0 < h) (y : ℝ) :
    (Set.Icc (x - h) (x + h)).indicator (fun _ ↦ (1 : ℝ)) y =
      (Set.Ioc x (x + h)).indicator (fun _ ↦ (1 : ℝ)) y +
        (Set.Ico (x - h) x).indicator (fun _ ↦ (1 : ℝ)) y +
        ({x} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases hyx : y = x
  · subst hyx
    have h1 : y ∈ Set.Icc (y - h) (y + h) := ⟨by linarith, by linarith⟩
    have h2 : y ∉ Set.Ioc y (y + h) := by simp
    have h3 : y ∉ Set.Ico (y - h) y := by simp
    simp [h1, h2, h3]
  · rcases lt_or_gt_of_ne hyx with hlt | hgt
    · have h2 : y ∉ Set.Ioc x (x + h) := fun h ↦ absurd h.1 (not_lt.mpr hlt.le)
      have h4 : y ∉ ({x} : Set ℝ) := hyx
      by_cases hlo : x - h ≤ y
      · have h1 : y ∈ Set.Icc (x - h) (x + h) := ⟨hlo, by linarith⟩
        have h3 : y ∈ Set.Ico (x - h) x := ⟨hlo, hlt⟩
        simp [h1, h2, h3, h4]
      · have h1 : y ∉ Set.Icc (x - h) (x + h) := fun h ↦ hlo h.1
        have h3 : y ∉ Set.Ico (x - h) x := fun h ↦ hlo h.1
        simp [h1, h2, h3, h4]
    · have h3 : y ∉ Set.Ico (x - h) x := fun h ↦ absurd h.2 (not_lt.mpr hgt.le)
      have h4 : y ∉ ({x} : Set ℝ) := hyx
      by_cases hhi : y ≤ x + h
      · have h1 : y ∈ Set.Icc (x - h) (x + h) := ⟨by linarith, hhi⟩
        have h2 : y ∈ Set.Ioc x (x + h) := ⟨hgt, hhi⟩
        simp [h1, h2, h3, h4]
      · have h1 : y ∉ Set.Icc (x - h) (x + h) := fun h ↦ hhi h.2
        have h2 : y ∉ Set.Ioc x (x + h) := fun h ↦ hhi h.2
        simp [h1, h2, h3, h4]

/-- CDF increment bound (`document.tex`, line 296): if $G(x + h) - G(x) = \int_x^{x + h} g(t)\,dt$
with $g(t) \le M_g$ for all $t \in [x, x + h]$ and $h \ge 0$, then $G(x + h) - G(x) \le M_g h$. -/
theorem cdf_increment_le_density_sup_mul {G g : ℝ → ℝ} {x h Mg : ℝ} (hh : 0 ≤ h)
    (hg_int : IntervalIntegrable g volume x (x + h))
    (hG : G (x + h) - G x = ∫ t in x..(x + h), g t)
    (hg_bound : ∀ t ∈ Set.Icc x (x + h), g t ≤ Mg) :
    G (x + h) - G x ≤ Mg * h := by
  rw [hG, intervalIntegral.integral_of_le (by linarith)]
  have hbound : ∫ t in Set.Ioc x (x + h), g t ≤ ∫ _ in Set.Ioc x (x + h), Mg := by
    refine setIntegral_mono_on hg_int.1 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun t ht ↦ hg_bound t (Set.Ioc_subset_Icc_self ht)
  refine hbound.trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul, add_sub_cancel_left,
    mul_comm]

/-- Additivity under constant envelope shifts (`document.tex`, line 326): shifting $f \mapsto f + c$
decomposes the centered local empirical process into the sum of the centered process at $f$ and
the centered process at the constant function $z \mapsto c$:
$S_n(x, f + c; h) - \mathbb{E}_P[S_n(x, f + c; h)] =
(S_n(x, f; h) - \mathbb{E}_P[S_n(x, f; h)]) + (S_n(x, c; h) - \mathbb{E}_P[S_n(x, c; h)])$. -/
theorem centeredLocalEmpiricalProcess_add_const [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵} (n : ℕ) (x : ℝ)
    {f : 𝒵 → ℝ} (c : ℝ) (h : ℝ)
    (hX_meas : ∀ i < n, Measurable (X i))
    (hfZ_int : ∀ i < n, Integrable (fun ω' ↦ f (Z i ω')) P) (ω : Ω) :
    centeredLocalEmpiricalProcess P X Z n x (fun z ↦ f z + c) h ω =
      centeredLocalEmpiricalProcess P X Z n x f h ω +
        centeredLocalEmpiricalProcess P X Z n x (fun _ ↦ c) h ω := by
  set a : ℝ := (Real.sqrt ((n : ℝ) * h))⁻¹
  set I : Set ℝ := Set.Icc (x - h) (x + h)
  have hind_int : ∀ i < n, Integrable (fun ω' ↦ I.indicator (fun _ ↦ (1 : ℝ)) (X i ω') * c) P :=
    fun i hi ↦ by
      have heq : (fun ω' ↦ I.indicator (fun _ ↦ (1 : ℝ)) (X i ω') * c) =
          (X i ⁻¹' I).indicator (fun _ ↦ c) := by
        ext ω'; by_cases hω : X i ω' ∈ I <;> simp [hω]
      rw [heq]
      exact (integrable_const c).indicator (hX_meas i hi measurableSet_Icc)
  have hmain_int : ∀ i < n,
      Integrable (fun ω' ↦ I.indicator (fun _ ↦ (1 : ℝ)) (X i ω') * f (Z i ω')) P :=
    fun i hi ↦ by
      have heq : (fun ω' ↦ I.indicator (fun _ ↦ (1 : ℝ)) (X i ω') * f (Z i ω')) =
          (X i ⁻¹' I).indicator (fun ω' ↦ f (Z i ω')) := by
        ext ω'; by_cases hω : X i ω' ∈ I <;> simp [hω]
      rw [heq]
      exact (hfZ_int i hi).indicator (hX_meas i hi measurableSet_Icc)
  have hsplit : ∀ ω',
      localEmpiricalProcess X Z n x (fun z ↦ f z + c) h ω' =
        localEmpiricalProcess X Z n x f h ω' +
          localEmpiricalProcess X Z n x (fun _ ↦ c) h ω' := fun ω' ↦ by
    rw [localEmpiricalProcess_def, localEmpiricalProcess_def, localEmpiricalProcess_def]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
  have hint_const : Integrable (localEmpiricalProcess X Z n x (fun _ ↦ c) h) P := by
    change Integrable (fun ω' ↦ a * ∑ i ∈ Finset.range n,
      I.indicator (fun _ ↦ (1 : ℝ)) (X i ω') * c) P
    exact (integrable_finsetSum _ fun i hi ↦ hind_int i (Finset.mem_range.mp hi)).const_mul a
  have hint_proc : Integrable (localEmpiricalProcess X Z n x f h) P := by
    change Integrable (fun ω' ↦ a * ∑ i ∈ Finset.range n,
      I.indicator (fun _ ↦ (1 : ℝ)) (X i ω') * f (Z i ω')) P
    exact (integrable_finsetSum _ fun i hi ↦ hmain_int i (Finset.mem_range.mp hi)).const_mul a
  rw [centeredLocalEmpiricalProcess_def, centeredLocalEmpiricalProcess_def,
    centeredLocalEmpiricalProcess_def, hsplit ω,
    integral_congr_ae (ae_of_all _ hsplit), integral_add hint_proc hint_const]
  ring

end LocalToUniformReduction

end Papers.arxiv_2307_01328
