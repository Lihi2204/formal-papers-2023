module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, "Connectivity threshold for
superpositions of Bernoulli random graphs. II", arXiv:2311.09317,
https://arxiv.org/abs/2311.09317. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_09317.IsolatedVertices
public import Papers.arxiv_2311_09317.TreePartition

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Intermediate-Size Component Vanishing and Critical Connectivity

Formalization of intermediate-size component vanishing (`Lemma \ref{Lemma_1*}`,
`Lemma \ref{Lemma_1}`) and the critical connectivity limits (`Theorem \ref{Theorem_2}` for
`λ^*_{n,m} → c` and `Theorem \ref{Theorem_1}` for `λ_{m,n} → c`) from Bloznelis, Marma, and
Vaicekauskas (`arXiv:2311.09317`), all proved under standard Lean axioms:

1. **Slow-growth cutoff**: `exists_slowCut_of_tendsto_atTop`.
2. **Intermediate-size component vanishing**: `lemma1_star`, `lemma1_trunc`, and `lemma1`.
3. **Critical connectivity limits**: `connected_tendsto_exp_neg_exp_of_lambdaStar` and
   `connected_tendsto_exp_neg_exp_of_lambda`.

## Source correspondence

Corresponds to `Lemma \ref{Lemma_1}` (equations `(\ref{component2})`, `(\ref{2023-10-16})`),
`Lemma \ref{Lemma_1*}` (equations `(\ref{component2*})`, `(\ref{2023-10-30+6})`,
`(\ref{2023-10-30+5})`), and the critical `λ → c` cases of `Theorem \ref{Theorem_1}` and
`Theorem \ref{Theorem_2}` in `main.tex` (`arXiv:2311.09317`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09317

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators BoundedContinuousFunction ENNReal Nat ProbabilityTheory unitInterval

/-! ### 1. Slow-growth cutoff sequence -/

section SlowCut

private def prefixCutFinset (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  Finset.filter (fun K : ℕ ↦ f K ≤ n) (Finset.range (n + 1))

private lemma mem_prefixCutFinset {f : ℕ → ℕ} {n K : ℕ} :
    K ∈ prefixCutFinset f n ↔ K < n + 1 ∧ f K ≤ n := by
  simp [prefixCutFinset]

/-- Given `psi n → +∞`, `τ n → +∞`, and nonnegative series terms `a k`, there exists an
integer-valued sequence `φ n → +∞` with `φ n ≤ τ n` eventually such that
`(psi n)⁻¹ * ∑ k ∈ Icc 2 (φ n), a k → 0`. -/
theorem exists_slowCut_of_tendsto_atTop
    {psi : ℕ → ℝ} (hpsi_top : Tendsto psi atTop atTop)
    {τ : ℕ → ℕ} (hτ_top : Tendsto τ atTop atTop)
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∃ phi : ℕ → ℕ, Tendsto phi atTop atTop ∧ (∀ᶠ n in atTop, phi n ≤ τ n) ∧
      Tendsto (fun n ↦ (psi n)⁻¹ * ∑ k ∈ Finset.Icc 2 (phi n), a k) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun K ↦ ∑ k ∈ Finset.Icc 2 K, a k
  have hS_nn : ∀ K, 0 ≤ S K := fun K ↦ Finset.sum_nonneg fun k _ ↦ ha k
  have hM_ex : ∀ K : ℕ, ∃ M : ℕ, ∀ n ≥ M,
      max 1 (((K : ℝ) + 1) * S K) ≤ psi n ∧ K ≤ τ n := fun K ↦
    Filter.eventually_atTop.mp
      ((hpsi_top.eventually_ge_atTop (max 1 (((K : ℝ) + 1) * S K))).and
        (hτ_top.eventually_ge_atTop K))
  choose M hM using hM_ex
  let N : ℕ → ℕ := Nat.rec (M 0) (fun K prev ↦ max (prev + 1) (M (K + 1)))
  have hN_strict : StrictMono N :=
    strictMono_nat_of_lt_succ fun K ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_le_N : ∀ K, M K ≤ N K := fun K ↦ by
    cases K with
    | zero => exact le_rfl
    | succ K => exact le_max_right _ _
  let s : ℕ → Finset ℕ := prefixCutFinset N
  let phi : ℕ → ℕ := fun n ↦ (s n).card - 1
  have hR_le : ∀ R n, N R ≤ n → R + 1 ≤ (s n).card := fun R n hn ↦ by
    have hsub : Finset.range (R + 1) ⊆ s n := fun K hK ↦ by
      rw [Finset.mem_range] at hK
      have hKR : K ≤ R := Nat.lt_succ_iff.mp hK
      have hNK : N K ≤ n := (hN_strict.monotone hKR).trans hn
      have hKn : K < n + 1 :=
        lt_of_le_of_lt ((hN_strict.id_le K).trans hNK) (Nat.lt_succ_self n)
      exact mem_prefixCutFinset.mpr ⟨hKn, hNK⟩
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hphi_top : Tendsto phi atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    refine ⟨N R, fun n hn ↦ ?_⟩
    have hc := hR_le R n hn
    change R ≤ (s n).card - 1
    omega
  have hphi_mem : ∀ n, N 0 ≤ n → phi n ∈ s n := fun n hn ↦ by
    have hcard1 : 1 ≤ (s n).card := hR_le 0 n hn
    by_contra hnot
    have hdown : ∀ K L, K ≤ L → L ∈ s n → K ∈ s n := fun K L hKL hL ↦ by
      dsimp only [s] at hL ⊢
      rw [mem_prefixCutFinset] at hL ⊢
      exact ⟨lt_of_le_of_lt hKL hL.1, (hN_strict.monotone hKL).trans hL.2⟩
    have hsub : s n ⊆ Finset.range (phi n) := fun L hL ↦ by
      rw [Finset.mem_range]
      by_contra hge
      exact hnot (hdown (phi n) L (Nat.le_of_not_lt hge) hL)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    change (s n).card ≤ (s n).card - 1 at hc
    omega
  have hphi_le_τ : ∀ᶠ n in atTop, phi n ≤ τ n := by
    refine Filter.eventually_atTop.mpr ⟨N 0, fun n hn ↦ ?_⟩
    have hNphi : N (phi n) ≤ n := (mem_prefixCutFinset.mp (hphi_mem n hn)).2
    exact (hM (phi n) n ((hM_le_N (phi n)).trans hNphi)).2
  have hbound : ∀ᶠ n in atTop,
      0 ≤ (psi n)⁻¹ * S (phi n) ∧ (psi n)⁻¹ * S (phi n) ≤ ((phi n : ℝ) + 1)⁻¹ := by
    refine Filter.eventually_atTop.mpr ⟨N 0, fun n hn ↦ ?_⟩
    have hNphi : N (phi n) ≤ n := (mem_prefixCutFinset.mp (hphi_mem n hn)).2
    have hMn := (hM (phi n) n ((hM_le_N (phi n)).trans hNphi)).1
    have hpsi1 : (1 : ℝ) ≤ psi n := (le_max_left _ _).trans hMn
    have hpsi_pos : 0 < psi n := lt_of_lt_of_le zero_lt_one hpsi1
    have hprod : ((phi n : ℝ) + 1) * S (phi n) ≤ psi n := (le_max_right _ _).trans hMn
    have hphi1_pos : (0 : ℝ) < (phi n : ℝ) + 1 := by positivity
    refine ⟨mul_nonneg (inv_nonneg.mpr hpsi_pos.le) (hS_nn (phi n)), ?_⟩
    rw [← div_eq_inv_mul, ← one_div, div_le_div_iff₀ hpsi_pos hphi1_pos]
    linarith
  have hinv_top : Tendsto (fun n ↦ ((phi n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hphi_top).atTop_add tendsto_const_nhds)
  exact ⟨phi, hphi_top, hphi_le_τ,
    squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) hinv_top⟩

end SlowCut

/-! ### 2. Private probability-sequence and tail-summation helpers -/

section Helpers

private noncomputable def avgSeqProb {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (n : ℕ) : ProbabilityMeasure (ℕ × unitInterval) :=
  if h : m n ≠ 0 then
    @Measure.toProbabilityMeasure _ _ (communityAvgMeasure (μ n))
      (isProbabilityMeasure_communityAvgMeasure h (μ n))
  else
    (Measure.dirac (0, (0 : unitInterval))).toProbabilityMeasure

private lemma avgSeqProb_coe_of_ne {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] {n : ℕ} (hm : m n ≠ 0) :
    (avgSeqProb μ n : Measure (ℕ × unitInterval)) = communityAvgMeasure (μ n) := by
  simp [avgSeqProb, hm]

private lemma avgSeqProb_supp {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (hsupp : ∀ n i, μ n i {p | n < p.1} = 0) (n : ℕ) :
    (avgSeqProb μ n : Measure (ℕ × unitInterval)) {p | n < p.1} = 0 := by
  by_cases hm : m n ≠ 0
  · rw [avgSeqProb_coe_of_ne μ hm]
    exact communityAvgMeasure_supp (μ n) (hsupp n)
  · simp [avgSeqProb, hm, Measure.dirac_apply]

private lemma avgSeqProb_tendsto {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hm_top : Tendsto m atTop atTop) :
    Tendsto (avgSeqProb μ) atTop (𝓝 P.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  refine (hweak f).congr' ?_
  filter_upwards [hm_top.eventually_ne_atTop 0] with n hm
  rw [avgSeqProb_coe_of_ne μ hm]

private lemma avgSeqProb_tendsto_logMoment {P : Measure (ℕ × unitInterval)}
    [IsProbabilityMeasure P] {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(avgSeqProb μ n : Measure (ℕ × unitInterval)))
      atTop
      (𝓝 (∫ p, sizeDegLogWeight p ∂(P.toProbabilityMeasure : Measure (ℕ × unitInterval)))) := by
  rw [Measure.coe_toProbabilityMeasure]
  refine hmom.congr' ?_
  filter_upwards [hm_top.eventually_ne_atTop 0] with n hm
  rw [avgSeqProb_coe_of_ne μ hm]

private lemma tendsto_m_div_n_log_of_lambdaStar
    {c : ℝ} {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P) {m : ℕ → ℕ}
    (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)] (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop
      (𝓝 (1 / communityKappa P)) := by
  have hintP_deg : Integrable
      (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) P :=
    (integrable_sizeDegWeight_of_integrable_logWeight hintP).congr
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only
        rw [sizeDegWeight_def, communityDegreeProb_def])
  have hκ_pos : 0 < communityKappa P := communityKappa_pos_of_communityAlpha_pos hintP_deg hα
  have hκ_lim := tendsto_communityKappa_avgMeasure hintP μ hsupp hweak hmom hm_top
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun n : ℕ ↦ 1 - communityLambdaStar n (m n) (μ n) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hlam.div_atTop hlog_top)
  refine (hnum.div hκ_lim hκ_pos.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    ((tendsto_order.1 hκ_lim).1 (communityKappa P / 2) (half_lt_self hκ_pos))] with n hn2 hκlo
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hκne : communityKappa (communityAvgMeasure (μ n)) ≠ 0 := by linarith
  rw [Pi.div_apply, communityLambdaStar_def]
  field_simp [hnpos.ne', hlogpos.ne', hκne]
  ring

private lemma finset_sum_le_tsum_shift {F : Finset ℕ} {K₀ : ℕ} {g : ℕ → ℝ}
    (hK₀ : ∀ k ∈ F, K₀ ≤ k) (hg_nn : ∀ k, 0 ≤ g k) (hg_sum : Summable g) :
    ∑ k ∈ F, g k ≤ ∑' j : ℕ, g (j + K₀) := by
  let F' : Finset ℕ := F.image (fun k ↦ k - K₀)
  have hinj : Set.InjOn (fun k : ℕ ↦ k - K₀) (F : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    dsimp only at heq
    have h1 := hK₀ k₁ hk₁
    have h2 := hK₀ k₂ hk₂
    omega
  have hsum_eq : ∑ k ∈ F, g k = ∑ j ∈ F', g (j + K₀) := by
    refine Finset.sum_nbij' (fun k ↦ k - K₀) (fun j ↦ j + K₀)
      (fun k hk ↦ Finset.mem_image_of_mem _ hk) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      rwa [Nat.sub_add_cancel (hK₀ k hk)]
    · intro k hk
      exact Nat.sub_add_cancel (hK₀ k hk)
    · intro j _
      exact Nat.add_sub_cancel j K₀
    · intro k hk
      rw [Nat.sub_add_cancel (hK₀ k hk)]
  rw [hsum_eq]
  exact ((summable_nat_add_iff K₀).mpr hg_sum).sum_le_tsum F' (fun j _ ↦ hg_nn _)

private lemma sum_filter_partition_three_le (A : Finset ℕ) (a b : ℕ) {f : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ A, f k ≤
      (∑ k ∈ A.filter (· ≤ a), f k) +
      (∑ k ∈ A.filter (fun k ↦ a < k ∧ k ≤ b), f k) +
      (∑ k ∈ A.filter (fun k ↦ b < k), f k) := by
  have h1 : ∑ k ∈ A, f k =
      (∑ k ∈ A.filter (· ≤ a), f k) + ∑ k ∈ A.filter (fun k ↦ ¬ k ≤ a), f k :=
    (Finset.sum_filter_add_sum_filter_not A (· ≤ a) f).symm
  have h2 : ∑ k ∈ A.filter (fun k ↦ ¬ k ≤ a), f k =
      (∑ k ∈ (A.filter (fun k ↦ ¬ k ≤ a)).filter (· ≤ b), f k) +
      (∑ k ∈ (A.filter (fun k ↦ ¬ k ≤ a)).filter (fun k ↦ ¬ k ≤ b), f k) :=
    (Finset.sum_filter_add_sum_filter_not _ (· ≤ b) f).symm
  have hmid : (A.filter (fun k ↦ ¬ k ≤ a)).filter (· ≤ b) =
      A.filter (fun k ↦ a < k ∧ k ≤ b) := by
    ext k
    simp only [Finset.mem_filter, Nat.not_le]
    tauto
  have hhi : (A.filter (fun k ↦ ¬ k ≤ a)).filter (fun k ↦ ¬ k ≤ b) ⊆
      A.filter (fun k ↦ b < k) := by
    intro k hk
    simp only [Finset.mem_filter, Nat.not_le] at hk ⊢
    exact ⟨hk.1.1, hk.2⟩
  have hhi_le := Finset.sum_le_sum_of_subset_of_nonneg hhi (fun k _ _ ↦ hf k)
  rw [h1, h2, hmid]
  linarith

private lemma sum_communityAlpha_eq_mul_avg {m : ℕ} (hm : 1 ≤ m)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)] :
    ∑ i : Fin m, communityAlpha (μ i) = (m : ℝ) * communityAlpha (communityAvgMeasure μ) := by
  have hint : ∀ i : Fin m,
      Integrable (fun p : ℕ × unitInterval ↦ if 2 ≤ p.1 then (p.2 : ℝ) else 0) (μ i) := by
    intro i
    have hcont : Continuous (fun p : ℕ × unitInterval ↦ if 2 ≤ p.1 then (p.2 : ℝ) else 0) :=
      continuous_prod_of_discrete_left.mpr fun x ↦ by
        by_cases hx : 2 ≤ x
        · simp only [hx, ↓reduceIte]; exact continuous_subtype_val
        · simp only [hx, ↓reduceIte]; exact continuous_const
    refine Integrable.of_bound hcont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hx : 2 ≤ p.1
    · simp only [hx, ↓reduceIte, Real.norm_of_nonneg p.2.2.1]; exact p.2.2.2
    · simp [hx]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp_rw [communityAlpha_def]
  rw [integral_communityAvgMeasure μ hint]
  field_simp [hm_ne]

private lemma card_univ_filter_ne_fin {r m : ℕ} {t : Fin r → Fin m} (ht : Function.Injective t) :
    (Finset.univ.filter fun i : Fin m ↦ ∀ j : Fin r, t j ≠ i).card = m - r := by
  have hsum := Finset.card_filter_add_card_filter_not
    (fun i : Fin m ↦ ∀ j : Fin r, t j ≠ i) (s := (Finset.univ : Finset (Fin m)))
  have him : Finset.univ.filter (fun i : Fin m ↦ ¬ ∀ j : Fin r, t j ≠ i) =
      Finset.univ.image t := by
    ext i
    simp
  rw [him, Finset.card_image_of_injective _ ht, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin] at hsum
  omega

private lemma iid_truncMeasure_weak_here {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) (f : (ℕ × unitInterval) →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (fun _ : Fin (m n) ↦ truncMeasure n P)))
      atTop (𝓝 (∫ p, f p ∂P)) := by
  have ht :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_truncMeasure P)) f
  refine ht.congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
  rw [communityAvgMeasure_const (by omega)]
  rfl

private lemma iid_truncMeasure_mom_here {P : Measure (ℕ × unitInterval)}
    (hintP : Integrable sizeDegLogWeight P) {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun n ↦
      ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (fun _ : Fin (m n) ↦ truncMeasure n P)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)) := by
  refine (tendsto_integral_sizeDegLogWeight_truncMeasure hintP).congr' ?_
  filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
  rw [communityAvgMeasure_const (by omega)]

private lemma tendsto_of_abs_sub_le_tendsto_zero {f g h : ℕ → ℝ} {L : ℝ}
    (hle : ∀ᶠ n in atTop, |f n - g n| ≤ h n)
    (hg : Tendsto g atTop (𝓝 L)) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 L) := by
  have hnorm : Tendsto (fun n ↦ |f n - g n|) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hle hh
  have hdiff : Tendsto (fun n ↦ f n - g n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hnorm)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hg

end Helpers

/-! ### 3. Intermediate-size component vanishing (`Lemma_1*` and `Lemma_1`) -/

section IntermediateComponents

/-- Non-i.i.d. vanishing of intermediate-size connected components (`2 ≤ k ≤ n / 2`) in the
critical regime `λ^*_{n,m} → c` (`Lemma \ref{Lemma_1*}`, `(\ref{component2*})`). -/
theorem lemma1_star
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop (𝓝 c)) :
    Tendsto (fun n ↦
      (superpositionGraphLaw n (m n) (μ n)).real {G | hasComponentOfCardRange 2 (n / 2) G})
      atTop (𝓝 0) := by
  have hintP_deg : Integrable
      (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) P :=
    (integrable_sizeDegWeight_of_integrable_logWeight hintP).congr
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only
        rw [sizeDegWeight_def, communityDegreeProb_def])
  have hκ_pos : 0 < communityKappa P := communityKappa_pos_of_communityAlpha_pos hintP_deg hα
  let β : ℝ := max (1 - communityAlpha P / (2 * communityKappa P)) (1 / 2)
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hdiv_pos : 0 < communityAlpha P / (2 * communityKappa P) := by positivity
  have hβ1 : β < 1 := max_lt (by linarith) (by norm_num)
  let Pn := avgSeqProb μ
  have hint_Pn : ∀ n, Integrable sizeDegLogWeight (Pn n : Measure (ℕ × unitInterval)) := fun n ↦
    integrable_sizeDegLogWeight_of_supp _ (avgSeqProb_supp μ hsupp n)
  obtain ⟨phiSlow, M, ⟨_, hphiSlow_1⟩, ⟨_, hphiSlow_ge⟩, hphiSlow_top, hquot, hint_phi,
    ⟨hM_nn, hbd_phi⟩, _⟩ :=
    exists_slowGrowth_uniform_integrable (avgSeqProb_tendsto μ hweak hm_top) hintP hint_Pn
      (avgSeqProb_tendsto_logMoment μ hmom hm_top)
  obtain ⟨τ, hτ_top, _, hτ_cut⟩ := exists_tau_hasNoCutEdgesOn_bound hintP hα μ hsupp hweak hmom
    hm_top hlam hβ0 hβ1
  let D : ℝ := c + 3 / communityKappa P
  let Z₀ : ℝ := (2 / communityKappa P) * (Real.log 2 + M)
  have hZ₀_nn : 0 ≤ Z₀ := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  let a : ℕ → ℝ := fun k ↦
    (Real.exp ((k : ℝ) * D) / (k ! : ℝ)) * (k : ℝ) ^ (k - 2) *
      ∑ r ∈ Finset.Icc 1 (k - 1), ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) * Z₀ ^ r
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by
    refine mul_nonneg (mul_nonneg (by positivity) (by positivity)) ?_
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (pow_nonneg hZ₀_nn r)
  let τ' : ℕ → ℕ := fun n ↦ min (τ n) (Nat.floor ((n : ℝ) ^ β))
  have hfloor_top : Tendsto (fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ β)) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop)
  have hτ'_top : Tendsto τ' atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hτ_top.eventually_ge_atTop R).and (hfloor_top.eventually_ge_atTop R))
    exact ⟨N, fun n hn ↦ le_min (hN n hn).1 (hN n hn).2⟩
  obtain ⟨phi, hphi_top, hphi_le_τ', hS0_rhs⟩ :=
    exists_slowCut_of_tendsto_atTop hphiSlow_top hτ'_top a ha_nn
  let term : ℕ → ℕ → ℝ := fun n k ↦
    (n.choose k : ℝ) *
      (superpositionGraphLaw n (m n) (μ n)).real {G | isConnectedComponentOf (initFinset n k) G}
  have hterm_nn : ∀ n k, 0 ≤ term n k := fun n k ↦
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  let S₀_ub : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 2 (phi n), term n k
  let S₁ : ℕ → ℝ := fun n ↦
    ∑ k ∈ (Finset.Icc 2 (n / 2)).filter (fun k ↦ phi n < k ∧ k ≤ Nat.floor ((n : ℝ) ^ β)),
      term n k
  let S₂ : ℕ → ℝ := fun n ↦
    ∑ k ∈ (Finset.Icc 2 (n / 2)).filter (fun k ↦ Nat.floor ((n : ℝ) ^ β) < k), term n k
  have hm_lim := tendsto_m_div_n_log_of_lambdaStar hintP hα μ hsupp hweak hmom hm_top hlam
  have hS0_lim : Tendsto S₀_ub atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      hterm_nn _ _) ?_ hS0_rhs
    have hm_ev : ∀ᶠ n in atTop,
        (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) ≤ 2 / communityKappa P :=
      ((tendsto_order.1 hm_lim).2 (2 / communityKappa P)
        (div_lt_div_of_pos_right (by norm_num) hκ_pos)).mono fun _ h ↦ h.le
    filter_upwards [hphi_le_τ', hτ_cut, hm_top.eventually_ge_atTop 1, eventually_ge_atTop 2,
      hm_ev] with n hphin hcut hm1 hn2 hmbd
    refine Finset.sum_le_sum (f := term n)
      (g := fun k ↦ (phiSlow n)⁻¹ * a k) (fun k hk ↦ ?_) |>.trans_eq (Finset.mul_sum _ _ _).symm
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkphi : k ≤ phi n := (Finset.mem_Icc.mp hk).2
    have hkτ : k ≤ τ n := hkphi.trans (hphin.trans (min_le_left _ _))
    have hkfloor : k ≤ Nat.floor ((n : ℝ) ^ β) := hkphi.trans (hphin.trans (min_le_right _ _))
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hkβ : (k : ℝ) ≤ (n : ℝ) ^ β :=
      (Nat.cast_le.mpr hkfloor).trans (Nat.floor_le (by positivity))
    have hkn_R : (k : ℝ) ≤ (n : ℝ) :=
      hkβ.trans ((Real.rpow_le_rpow_of_exponent_le hn1_R hβ1.le).trans_eq (Real.rpow_one _))
    have hkn : k ≤ n := by exact_mod_cast hkn_R
    have hmn : m n ≠ 0 := by omega
    have hint_avg : Integrable (fun p ↦ sizeDegLogWeight p * phiSlow p.1)
        (communityAvgMeasure (μ n)) := by
      simpa only [avgSeqProb_coe_of_ne μ hmn] using hint_phi n
    have hbd_avg : ∫ p, sizeDegLogWeight p * phiSlow p.1 ∂(communityAvgMeasure (μ n)) ≤ M := by
      simpa only [avgSeqProb_coe_of_ne μ hmn] using hbd_phi n
    let C_cut : ℝ := Real.exp (-(k : ℝ) * Real.log (n : ℝ) + (k : ℝ) * D)
    have hcomp := superpositionGraphLaw_real_isConnectedComponentOf_initFinset_le_of_bound hk2 hkn
      hm1 (μ n) (hsupp n) hphiSlow_1 hphiSlow_ge hquot hint_avg hbd_avg (Real.exp_pos _).le
      (fun r t hr1 hrk ht ↦ by
        have hcard : m n - τ n ≤ (Finset.univ.filter fun i : Fin (m n) ↦ ∀ j, t j ≠ i).card := by
          rw [card_univ_filter_ne_fin ht]
          omega
        exact hcut k (by omega) hkβ _ hcard)
    have hch : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := choose_le_pow_div_factorial n k
    have hnpow : (n : ℝ) ^ k * C_cut = Real.exp ((k : ℝ) * D) := by
      have h1 : (n : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hnpos]
      dsimp only [C_cut]
      rw [h1, ← Real.exp_add]
      congr 1
      ring
    have hZ_le : ∀ r ∈ Finset.Icc 1 (k - 1),
        (((m n : ℝ) * (Real.log 2 + M)) / ((n : ℝ) * phiSlow n * Real.log ((n : ℝ) + 1))) ^ r ≤
          (phiSlow n)⁻¹ * Z₀ ^ r := fun r hr ↦ by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hlogn1 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log hnpos (by linarith)
      have hlogn1_pos : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le hlogn hlogn1
      have hfrac_le : (m n : ℝ) / ((n : ℝ) * Real.log ((n : ℝ) + 1)) ≤ 2 / communityKappa P := by
        have h1 : (m n : ℝ) / ((n : ℝ) * Real.log ((n : ℝ) + 1)) ≤
            (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hnpos hlogn)
            (mul_le_mul_of_nonneg_left hlogn1 hnpos.le)
        exact h1.trans hmbd
      have hlog2M : 0 ≤ Real.log 2 + M := add_nonneg (Real.log_nonneg (by norm_num)) hM_nn
      have hphin_pos : 0 < phiSlow n := lt_of_lt_of_le zero_lt_one (hphiSlow_ge n)
      have hinv_le1 : (phiSlow n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hphiSlow_ge n)
      have hpow_inv : ((phiSlow n)⁻¹) ^ r ≤ (phiSlow n)⁻¹ := by
        have hr_eq : r = 1 + (r - 1) := by omega
        calc ((phiSlow n)⁻¹) ^ r
            = (phiSlow n)⁻¹ * ((phiSlow n)⁻¹) ^ (r - 1) := by
                conv_lhs => rw [hr_eq, pow_add, pow_one]
          _ ≤ (phiSlow n)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ (inv_nonneg.mpr hphin_pos.le) hinv_le1)
                  (inv_nonneg.mpr hphin_pos.le)
          _ = (phiSlow n)⁻¹ := mul_one _
      have hbase_le :
          ((m n : ℝ) * (Real.log 2 + M)) / ((n : ℝ) * phiSlow n * Real.log ((n : ℝ) + 1)) ≤
            (phiSlow n)⁻¹ * Z₀ := by
        have heq :
            ((m n : ℝ) * (Real.log 2 + M)) / ((n : ℝ) * phiSlow n * Real.log ((n : ℝ) + 1)) =
              (phiSlow n)⁻¹ * (((m n : ℝ) / ((n : ℝ) * Real.log ((n : ℝ) + 1))) *
                (Real.log 2 + M)) := by
          field_simp [hphin_pos.ne', hnpos.ne', hlogn1_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac_le hlog2M)
          (inv_nonneg.mpr hphin_pos.le)
      calc (((m n : ℝ) * (Real.log 2 + M)) / ((n : ℝ) * phiSlow n * Real.log ((n : ℝ) + 1))) ^ r
          ≤ ((phiSlow n)⁻¹ * Z₀) ^ r := pow_le_pow_left₀ (by positivity) hbase_le r
        _ = ((phiSlow n)⁻¹) ^ r * Z₀ ^ r := mul_pow _ _ r
        _ ≤ (phiSlow n)⁻¹ * Z₀ ^ r := mul_le_mul_of_nonneg_right hpow_inv (pow_nonneg hZ₀_nn r)
    have hsum_r :
        ∑ r ∈ Finset.Icc 1 (k - 1), ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) *
            (((m n : ℝ) * (Real.log 2 + M)) /
              ((n : ℝ) * phiSlow n * Real.log ((n : ℝ) + 1))) ^ r ≤
          (phiSlow n)⁻¹ *
            ∑ r ∈ Finset.Icc 1 (k - 1), ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) * Z₀ ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hZ_le r hr)
        (by positivity : 0 ≤ (r : ℝ) ^ (k - 1) / (r ! : ℝ))
      linarith
    calc term n k
        ≤ ((n : ℝ) ^ k / (k ! : ℝ)) *
            (C_cut * (k : ℝ) ^ (k - 2) *
              ∑ r ∈ Finset.Icc 1 (k - 1), ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) *
                (((m n : ℝ) * (Real.log 2 + M)) /
                  ((n : ℝ) * phiSlow n * Real.log ((n : ℝ) + 1))) ^ r) :=
          mul_le_mul hch hcomp measureReal_nonneg (by positivity)
      _ = ((n : ℝ) ^ k * C_cut / (k ! : ℝ)) * (k : ℝ) ^ (k - 2) *
            ∑ r ∈ Finset.Icc 1 (k - 1), ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) *
              (((m n : ℝ) * (Real.log 2 + M)) /
                ((n : ℝ) * phiSlow n * Real.log ((n : ℝ) + 1))) ^ r := by ring
      _ ≤ (Real.exp ((k : ℝ) * D) / (k ! : ℝ)) * (k : ℝ) ^ (k - 2) *
            ((phiSlow n)⁻¹ *
              ∑ r ∈ Finset.Icc 1 (k - 1), ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) * Z₀ ^ r) := by
          rw [hnpow]
          gcongr
      _ = (phiSlow n)⁻¹ * a k := by dsimp only [a]; ring
  have hS1_lim : Tendsto S₁ atTop (𝓝 0) := by
    let g : ℕ → ℝ := fun k ↦ (Real.exp D) ^ k / (k ! : ℝ)
    have hg_sum : Summable g := Real.summable_pow_div_factorial (Real.exp D)
    have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ by positivity
    have htail_zero : Tendsto (fun n ↦ ∑' j : ℕ, g (j + (phi n + 1))) atTop (𝓝 0) :=
      (tendsto_sum_nat_add g).comp ((tendsto_add_atTop_nat 1).comp hphi_top)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      hterm_nn _ _) ?_ htail_zero
    filter_upwards [hτ_cut, eventually_ge_atTop 2] with n hcut hn2
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsum_le : S₁ n ≤
        ∑ k ∈ (Finset.Icc 2 (n / 2)).filter
            (fun k ↦ phi n < k ∧ k ≤ Nat.floor ((n : ℝ) ^ β)),
          g k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mem := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk_mem.1).1; omega
      have hkβ : (k : ℝ) ≤ (n : ℝ) ^ β :=
        (Nat.cast_le.mpr hk_mem.2.2).trans (Nat.floor_le (by positivity))
      have hcut_univ :
          (superpositionGraphLaw n (m n) (μ n)).real {G | hasNoCutEdges (initFinset n k) G} ≤
            Real.exp (-(k : ℝ) * Real.log (n : ℝ) + (k : ℝ) * D) := by
        rw [superpositionGraphLaw_real_hasNoCutEdges, ← measure_pi_real_hasNoCutEdgesOn]
        refine hcut k hk1 hkβ Finset.univ ?_
        rw [Finset.card_univ, Fintype.card_fin]
        exact Nat.sub_le (m n) (τ n)
      have hsub_cut :
          {G : SimpleGraph (Fin n) | isConnectedComponentOf (initFinset n k) G} ⊆
            {G | hasNoCutEdges (initFinset n k) G} := fun G hG ↦
        ((isConnectedComponentOf_def _ _).mp hG).2.2
      have hcomp_le := (measureReal_mono hsub_cut (measure_ne_top _ _)).trans hcut_univ
      have hch : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := choose_le_pow_div_factorial n k
      have hnpow : (n : ℝ) ^ k * Real.exp (-(k : ℝ) * Real.log (n : ℝ) + (k : ℝ) * D) =
          (Real.exp D) ^ k := by
        have h1 : (n : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hnpos]
        rw [h1, ← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        ring
      calc term n k
          ≤ ((n : ℝ) ^ k / (k ! : ℝ)) *
              Real.exp (-(k : ℝ) * Real.log (n : ℝ) + (k : ℝ) * D) :=
            mul_le_mul hch hcomp_le measureReal_nonneg (by positivity)
        _ = ((n : ℝ) ^ k * Real.exp (-(k : ℝ) * Real.log (n : ℝ) + (k : ℝ) * D)) /
              (k ! : ℝ) := by ring
        _ = g k := by rw [hnpow]
    refine hsum_le.trans (finset_sum_le_tsum_shift (fun k hk ↦ ?_) hg_nn hg_sum)
    exact Nat.succ_le_of_lt (Finset.mem_filter.mp hk).2.1
  have hS2_lim : Tendsto S₂ atTop (𝓝 0) := by
    let η : ℝ := communityAlpha P / (4 * communityKappa P)
    have hη_pos : 0 < η := by positivity
    let r : ℕ → ℝ := fun n ↦ Real.exp (-(η * Real.log (n : ℝ)))
    have hr_nn : ∀ n, 0 ≤ r n := fun n ↦ (Real.exp_pos _).le
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hr_zero : Tendsto r atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hlog_top.const_mul_atTop hη_pos))
    have htail_zero : Tendsto (fun n ↦ r n * (1 - r n)⁻¹) atTop (𝓝 0) := by
      simpa using hr_zero.mul ((tendsto_const_nhds.sub hr_zero).inv₀ (by norm_num))
    have hα_avg : Tendsto (fun n ↦ communityAlpha (communityAvgMeasure (μ n)))
        atTop (𝓝 (communityAlpha P)) := by
      have ht := tendsto_alpha_of_tendsto_probabilityMeasure (avgSeqProb_tendsto μ hweak hm_top)
      rw [Measure.coe_toProbabilityMeasure, ← communityAlpha_def] at ht
      refine ht.congr' ?_
      filter_upwards [hm_top.eventually_ne_atTop 0] with n hmn
      rw [avgSeqProb_coe_of_ne μ hmn, communityAlpha_def]
    let f_exp : ℕ → ℝ := fun n ↦
      ((m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) * communityAlpha (communityAvgMeasure (μ n)) -
        (1 - β) - 2 / Real.log (n : ℝ)
    have hf_exp_lim : Tendsto f_exp atTop (𝓝 (communityAlpha P / communityKappa P + β - 1)) := by
      have h1 : Tendsto (fun n ↦
          ((m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) * communityAlpha (communityAvgMeasure (μ n)))
          atTop (𝓝 (communityAlpha P / communityKappa P)) := by
        simpa [one_div, inv_mul_eq_div] using hm_lim.mul hα_avg
      have h2 : Tendsto (fun n : ℕ ↦ 2 / Real.log (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog_top
      have h3 : Tendsto (fun n ↦
          ((m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) *
            communityAlpha (communityAvgMeasure (μ n)) -
            (1 - β) - 2 / Real.log (n : ℝ))
          atTop (𝓝 (communityAlpha P / communityKappa P - (1 - β) - 0)) :=
        (h1.sub (tendsto_const_nhds (x := 1 - β))).sub h2
      refine h3.congr' (Filter.Eventually.of_forall fun _ ↦ rfl) |>.trans_eq ?_
      ring_nf
    have hη_lt : η < communityAlpha P / communityKappa P + β - 1 := by
      have h1 : 1 - communityAlpha P / (2 * communityKappa P) ≤ β := le_max_left _ _
      have hhalf : communityAlpha P / communityKappa P -
          communityAlpha P / (2 * communityKappa P) =
          communityAlpha P / (2 * communityKappa P) := by
        field_simp [hκ_pos.ne']
        ring
      have hquarter : η = (1 / 2) * (communityAlpha P / (2 * communityKappa P)) := by
        dsimp only [η]
        field_simp [hκ_pos.ne']
        ring
      have hq_pos : 0 < communityAlpha P / (2 * communityKappa P) := by positivity
      linarith
    have hf_ev : ∀ᶠ n in atTop, η ≤ f_exp n :=
      ((tendsto_order.1 hf_exp_lim).1 η hη_lt).mono fun _ h ↦ h.le
    have hr_half : ∀ᶠ n in atTop, r n ≤ 1 / 2 :=
      ((tendsto_order.1 hr_zero).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      hterm_nn _ _) ?_ htail_zero
    filter_upwards [eventually_ge_atTop 2, hm_top.eventually_ge_atTop 1, hf_ev, hr_half]
      with n hn2 hm1 hf_n hr_n
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hsum_r : S₂ n ≤
        ∑ k ∈ (Finset.Icc 2 (n / 2)).filter (fun k ↦ Nat.floor ((n : ℝ) ^ β) < k),
          (r n) ^ k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mem := Finset.mem_filter.mp hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
      have hkn2 : k ≤ n / 2 := (Finset.mem_Icc.mp hk_mem.1).2
      have hk1 : 1 ≤ k := by omega
      have hk2n : 2 * k ≤ n := by omega
      have hβk : (n : ℝ) ^ β ≤ (k : ℝ) := (Nat.lt_of_floor_lt hk_mem.2).le
      have hch : (n.choose k : ℝ) ≤
          Real.exp (2 * (k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n : ℝ)) :=
        choose_le_exp_two_mul_add (by omega) hk1 hβk
      have hsub_cut :
          {G : SimpleGraph (Fin n) | isConnectedComponentOf (initFinset n k) G} ⊆
            {G | hasNoCutEdges (initFinset n k) G} := fun G hG ↦
        ((isConnectedComponentOf_def _ _).mp hG).2.2
      have hcut_prod :
          (superpositionGraphLaw n (m n) (μ n)).real {G | hasNoCutEdges (initFinset n k) G} ≤
            Real.exp (-((k : ℝ) / n) *
              ((m n : ℝ) * communityAlpha (communityAvgMeasure (μ n)))) := by
        rw [superpositionGraphLaw_real_hasNoCutEdges]
        have hfac : ∀ i : Fin (m n),
            (randomCommunityLaw n (μ n i)).real {G | hasNoCutEdges (initFinset n k) G} ≤
              Real.exp (-((k : ℝ) / n) * communityAlpha (μ n i)) := fun i ↦ by
          have h1 := randomCommunityLaw_real_hasNoCutEdges_le_one_sub_alpha hk1 hk2n (μ n i)
            (hsupp n i)
          exact h1.trans
            (by linarith [Real.add_one_le_exp (-((k : ℝ) / n) * communityAlpha (μ n i))])
        have hprod :
            ∏ i : Fin (m n),
              (randomCommunityLaw n (μ n i)).real {G | hasNoCutEdges (initFinset n k) G} ≤
            ∏ i : Fin (m n), Real.exp (-((k : ℝ) / n) * communityAlpha (μ n i)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) (fun i _ ↦ hfac i)
        refine hprod.trans_eq ?_
        rw [← Real.exp_sum, ← Finset.mul_sum, sum_communityAlpha_eq_mul_avg hm1 (μ n)]
      have hcomp_le := (measureReal_mono hsub_cut (measure_ne_top _ _)).trans hcut_prod
      have hexp_alg :
          Real.exp (2 * (k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n : ℝ)) *
            Real.exp (-((k : ℝ) / n) *
              ((m n : ℝ) * communityAlpha (communityAvgMeasure (μ n)))) =
            Real.exp (-((k : ℝ) * Real.log (n : ℝ) * f_exp n)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [f_exp]
        field_simp [hnpos.ne', hlogpos.ne']
        ring
      have hη_le :
          Real.exp (-((k : ℝ) * Real.log (n : ℝ) * f_exp n)) ≤ (r n) ^ k := by
        have h1 : (k : ℝ) * Real.log (n : ℝ) * η ≤ (k : ℝ) * Real.log (n : ℝ) * f_exp n :=
          mul_le_mul_of_nonneg_left hf_n (mul_nonneg (Nat.cast_nonneg k) hlogpos.le)
        calc Real.exp (-((k : ℝ) * Real.log (n : ℝ) * f_exp n))
            ≤ Real.exp (-((k : ℝ) * Real.log (n : ℝ) * η)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (r n) ^ k := by
              dsimp only [r]
              rw [← Real.exp_nat_mul]
              congr 1
              ring
      calc term n k
          ≤ Real.exp (2 * (k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n : ℝ)) *
              Real.exp (-((k : ℝ) / n) *
                ((m n : ℝ) * communityAlpha (communityAvgMeasure (μ n)))) :=
            mul_le_mul hch hcomp_le measureReal_nonneg (by positivity)
        _ = Real.exp (-((k : ℝ) * Real.log (n : ℝ) * f_exp n)) := hexp_alg
        _ ≤ (r n) ^ k := hη_le
    have hr_lt1 : r n < 1 := lt_of_le_of_lt hr_n (by norm_num)
    have hgeom_sum : Summable (fun k : ℕ ↦ (r n) ^ k) :=
      summable_geometric_of_lt_one (hr_nn n) hr_lt1
    have hshift : ∑' j : ℕ, (r n) ^ (j + 1) = r n * (1 - r n)⁻¹ := by
      have h1 : (fun j : ℕ ↦ (r n) ^ (j + 1)) = fun j : ℕ ↦ r n * (r n) ^ j := by
        funext j; rw [pow_succ']
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (hr_nn n) hr_lt1]
    refine hsum_r.trans ((finset_sum_le_tsum_shift (fun k hk ↦ ?_)
      (fun k ↦ pow_nonneg (hr_nn n) k) hgeom_sum).trans_eq hshift)
    have hk2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    omega
  have hsum_zero : Tendsto (fun n ↦ S₀_ub n + S₁ n + S₂ n) atTop (𝓝 0) := by
    simpa only [add_zero] using (hS0_lim.add hS1_lim).add hS2_lim
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.Eventually.of_forall fun n ↦ ?_) hsum_zero
  refine (superpositionGraphLaw_real_hasComponentOfCardRange_le n (m n) (μ n)).trans ?_
  have hpart := sum_filter_partition_three_le (Finset.Icc 2 (n / 2)) (phi n)
    (Nat.floor ((n : ℝ) ^ β)) (hterm_nn n)
  have hsub0 : (Finset.Icc 2 (n / 2)).filter (· ≤ phi n) ⊆ Finset.Icc 2 (phi n) := fun k hk ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    exact Finset.mem_Icc.mpr ⟨hk.1.1, hk.2⟩
  have hS0_le : ∑ k ∈ (Finset.Icc 2 (n / 2)).filter (· ≤ phi n), term n k ≤ S₀_ub n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub0 (fun k _ _ ↦ hterm_nn n k)
  linarith

/-- Truncated-parameter i.i.d. vanishing of intermediate-size connected components
(`2 ≤ k ≤ n / 2`) when `communityTruncLambda n (m n) P → c` (`Lemma \ref{Lemma_1}`). -/
theorem lemma1_trunc
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityTruncLambda n (m n) P) atTop (𝓝 c)) :
    Tendsto (fun n ↦
      (iidSuperpositionGraphLaw n (m n) P).real {G | hasComponentOfCardRange 2 (n / 2) G})
      atTop (𝓝 0) := by
  have hlam_star : Tendsto (fun n ↦ communityLambdaStar n (m n) (fun _ ↦ truncMeasure n P))
      atTop (𝓝 c) := by
    refine hlam.congr' ?_
    filter_upwards [hm_top.eventually_ge_atTop 1] with n hn
    exact (communityLambdaStar_truncMeasure (by omega) P).symm
  simp_rw [iidSuperpositionGraphLaw_eq_superpositionGraphLaw_truncMeasure]
  exact lemma1_star hintP hα (fun n _ ↦ truncMeasure n P) (fun n _ ↦ truncMeasure_ae_le n P)
    (iid_truncMeasure_weak_here hm_top) (iid_truncMeasure_mom_here hintP hm_top) hm_top hlam_star

/-- I.i.d. vanishing of intermediate-size connected components (`2 ≤ k ≤ n / 2`) in the critical
regime `λ_{m,n} → c` (`Lemma \ref{Lemma_1}`, `(\ref{component2})`). -/
theorem lemma1
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityLambda n (m n) P) atTop (𝓝 c)) :
    Tendsto (fun n ↦
      (iidSuperpositionGraphLaw n (m n) P).real {G | hasComponentOfCardRange 2 (n / 2) G})
      atTop (𝓝 0) :=
  lemma1_trunc hintP hα hm_top
    ((tendsto_communityTruncLambda_iff_tendsto_communityLambda P hintP hα m c).mpr hlam)

end IntermediateComponents

/-! ### 4. Critical connectivity limits (`λ^*_{n,m} → c` and `λ_{m,n} → c`) -/

section CriticalConnectivity

/-- Non-i.i.d. critical connectivity limit: when `λ^*_{n,m} → c`,
`P(G_{[n,m]} is connected) → exp (-exp c)` (`Theorem \ref{Theorem_2}`). -/
theorem connected_tendsto_exp_neg_exp_of_lambdaStar
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (μ : (n : ℕ) → Fin (m n) → Measure (ℕ × unitInterval))
    [∀ n i, IsProbabilityMeasure (μ n i)]
    (hsupp : ∀ n i, μ n i {p | n < p.1} = 0)
    (hweak : ∀ f : (ℕ × unitInterval) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ p, f p ∂(communityAvgMeasure (μ n))) atTop (𝓝 (∫ p, f p ∂P)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(communityAvgMeasure (μ n)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)))
    (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityLambdaStar n (m n) (μ n)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (superpositionGraphLaw n (m n) (μ n)).real {G | G.Connected})
      atTop (𝓝 (Real.exp (-Real.exp c))) :=
  tendsto_of_abs_sub_le_tendsto_zero
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦
      abs_connected_sub_isolatedVertexCount_eq_zero_le hn (μ n)⟩)
    (lemma2_star_eq_zero hintP hα μ hsupp hweak hmom hm_top hlam)
    (lemma1_star hintP hα μ hsupp hweak hmom hm_top hlam)

/-- I.i.d. critical connectivity limit: when `λ_{m,n} → c`,
`P(G_{[n,m]} is connected) → exp (-exp c)` (`Theorem \ref{Theorem_1}`). -/
theorem connected_tendsto_exp_neg_exp_of_lambda
    {P : Measure (ℕ × unitInterval)} [IsProbabilityMeasure P]
    (hintP : Integrable sizeDegLogWeight P) (hα : 0 < communityAlpha P)
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop)
    {c : ℝ} (hlam : Tendsto (fun n ↦ communityLambda n (m n) P) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (iidSuperpositionGraphLaw n (m n) P).real {G | G.Connected})
      atTop (𝓝 (Real.exp (-Real.exp c))) := by
  have hle : ∀ᶠ n in atTop,
      |(iidSuperpositionGraphLaw n (m n) P).real {G | G.Connected} -
        (iidSuperpositionGraphLaw n (m n) P).real {G | isolatedVertexCount G = 0}| ≤
      (iidSuperpositionGraphLaw n (m n) P).real {G | hasComponentOfCardRange 2 (n / 2) G} := by
    refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
    rw [iidSuperpositionGraphLaw_def]
    exact abs_connected_sub_isolatedVertexCount_eq_zero_le hn (fun _ ↦ P)
  exact tendsto_of_abs_sub_le_tendsto_zero hle
    (lemma2_eq_zero hintP hα hm_top hlam) (lemma1 hintP hα hm_top hlam)

end CriticalConnectivity

end Papers.arxiv_2311_09317

end
