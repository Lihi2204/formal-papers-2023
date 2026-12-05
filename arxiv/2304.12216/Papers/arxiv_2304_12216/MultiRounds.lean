module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Chor, Milad Sefidgaran, and
   Abdellatif Zaidi, "More Communication Does Not Result in Smaller Generalization Error in
   Federated Learning", arXiv:2304.12216 (v1), https://arxiv.org/abs/2304.12216. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_12216.Defs
public import Papers.arxiv_2304_12216.LeaveOneOut
public import Papers.arxiv_2304_12216.TwoRoundsAndOneShot
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Multi-Round Lipschitz Coupling Bounds and Generalization Error Upper Bound (Theorem 1)

This module proves the stepwise and round-by-round Lipschitz stability of FL-SGD under Bregman
divergence losses with $L$-smooth potentials, establishes the two-round
and general-`R` cross-round coupling upper bounds, and proves the repaired multi-round
generalization error upper bound (`\label{th:multi_rounds}`, Eq. `\label{eq:multi_rounds}`) and
its `EuclideanSpace ℝ (Fin d)` specialization.

## Main declarations

- **Repaired multi-round amplification coefficient**:
  `Papers.arxiv_2304_12216.repairedMultiRoundCoeff`,
  `Papers.arxiv_2304_12216.repairedMultiRoundCoeff_def`,
  `Papers.arxiv_2304_12216.repairedMultiRoundCoeff_apply`,
  `Papers.arxiv_2304_12216.repairedMultiRoundCoeff_nonneg`,
  `Papers.arxiv_2304_12216.repairedMultiRoundCoeff_last`,
  `Papers.arxiv_2304_12216.repairedMultiRoundCoeff_twoRounds`.
- **Stepwise and round-by-round Lipschitz propagation**:
  `Papers.arxiv_2304_12216.sgdStep_bregman_sub_norm_le`,
  `Papers.arxiv_2304_12216.localSgdIter_sub_norm_le`,
  `Papers.arxiv_2304_12216.localSgdRun_sub_norm_le`,
  `Papers.arxiv_2304_12216.flSgdRoundAgg_replaceSample_sub_norm_le`,
  `Papers.arxiv_2304_12216.flSgdClientIter_replaceSample_sub_norm_le`.
- **Cross-round coupling bounds**:
  `Papers.arxiv_2304_12216.multiRound_coupling_bound`,
  `Papers.arxiv_2304_12216.lemma_term_B1`.
- **Main multi-round generalization upper bound**:
  `Papers.arxiv_2304_12216.th_multi_rounds`,
  `Papers.arxiv_2304_12216.th_multi_rounds_euclidean`.

## Source correspondence

- `main.tex` (`arXiv:2304.12216v1`):
  - Section II-B:
    `repairedMultiRoundCoeff`, `th_multi_rounds`, `th_multi_rounds_euclidean`.
  - Section IV-A and Appendix A.4:
    `lemma_term_B1`.
  - Section IV-B (item `(iii)`): `sgdStep_bregman_sub_norm_le`, `localSgdIter_sub_norm_le`,
    `localSgdRun_sub_norm_le`, `flSgdRoundAgg_replaceSample_sub_norm_le`,
    `flSgdClientIter_replaceSample_sub_norm_le`, `multiRound_coupling_bound`.

## Formalization Notes

- In Theorem 1(i), the source sets the `r = 1` reference model to the
  untrained initialization `W_k^{(1,0)}`, making the `r = 1` generalization term vanish identically;
  `th_multi_rounds` uses `avgRoundSgd` uniformly for all `r : Fin R` (which at `r = 0` equals the
  trained local SGD output `localSgdRun loss (η 0) (w₀ k) d`, matching Lemma 3 and Corollary 1).
- In Theorem 1(iii) and Section IV-B(iii), the source omits the
  inter-round amplification product `∏_{r < u < q} ∏_{h < τ} (1 + L * η u h)` across intermediate
  communication rounds `r < u < q`; `repairedMultiRoundCoeff` includes this factor.
- See `README.md#formalization-notes` and `Papers/arxiv_2304_12216/Errata.lean`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2304_12216

/-- Three-level product measure over `K` clients, `R` rounds, and `τ` local steps. -/
noncomputable abbrev ThreeLevelPi (K R τ : ℕ) {E : Type*} [MeasurableSpace E] (μ : Measure E) :
    Measure (Fin K → Fin R → Fin τ → E) :=
  Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ

/-! ### Repaired multi-round amplification coefficient -/

section AmplificationCoeff

/-- Repaired multi-round amplification coefficient `b_{r+1}^{\mathrm{rep}}` at `0`-based round
`r : Fin R`, incorporating both the inter-round propagation product
`∏_{r < u < q} ∏_{h < τ} (1 + L * η u h)` across intermediate rounds and the intra-round
propagation `∑_{t < τ} η q t * ∏_{h < t} (1 + L * η q h)` within each later round `q > r`. -/
noncomputable def repairedMultiRoundCoeff {R τ : ℕ} (η : Fin R → Fin τ → ℝ) (L : ℝ)
    (r : Fin R) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q),
    (∏ u ∈ Finset.univ.filter (fun u : Fin R ↦ r < u ∧ u < q),
      ∏ h : Fin τ, (1 + L * η u h)) *
    (∑ t : Fin τ, η q t *
      ∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h))

/-- Definitional unfolding of `repairedMultiRoundCoeff`. -/
theorem repairedMultiRoundCoeff_def {R τ : ℕ} (η : Fin R → Fin τ → ℝ) (L : ℝ) (r : Fin R) :
    repairedMultiRoundCoeff η L r =
      ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q),
        (∏ u ∈ Finset.univ.filter (fun u : Fin R ↦ r < u ∧ u < q),
          ∏ h : Fin τ, (1 + L * η u h)) *
        (∑ t : Fin τ, η q t *
          ∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h)) := rfl

/-- Pointwise evaluation of `repairedMultiRoundCoeff`. -/
@[simp, grind =]
theorem repairedMultiRoundCoeff_apply {R τ : ℕ} (η : Fin R → Fin τ → ℝ) (L : ℝ) (r : Fin R) :
    repairedMultiRoundCoeff η L r =
      ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q),
        (∏ u ∈ Finset.univ.filter (fun u : Fin R ↦ r < u ∧ u < q),
          ∏ h : Fin τ, (1 + L * η u h)) *
        (∑ t : Fin τ, η q t *
          ∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h)) := rfl

/-- Nonnegativity of `repairedMultiRoundCoeff` when `0 ≤ L` and all step sizes are nonnegative. -/
theorem repairedMultiRoundCoeff_nonneg {R τ : ℕ} (η : Fin R → Fin τ → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hη : ∀ q t, 0 ≤ η q t) (r : Fin R) :
    0 ≤ repairedMultiRoundCoeff η L r := by
  rw [repairedMultiRoundCoeff_def]
  refine Finset.sum_nonneg fun q _ ↦ mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun u _ ↦ Finset.prod_nonneg fun h _ ↦
      by have := hη u h; positivity
  · exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hη q t)
      (Finset.prod_nonneg fun h _ ↦ by have := hη q h; positivity)

/-- At the final round (`r.1 + 1 = R`), `repairedMultiRoundCoeff` vanishes because no rounds
follow `r`. -/
theorem repairedMultiRoundCoeff_last {R τ : ℕ} (η : Fin R → Fin τ → ℝ) (L : ℝ) (r : Fin R)
    (hr : r.1 + 1 = R) : repairedMultiRoundCoeff η L r = 0 := by
  rw [repairedMultiRoundCoeff_def]
  have hempty : Finset.univ.filter (fun q : Fin R ↦ r < q) = ∅ := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hlt; have hq := q.isLt; have hlt' : r.1 < q.1 := hlt; omega
  rw [hempty, Finset.sum_empty]

/-- Specialization of `repairedMultiRoundCoeff` to two rounds (`R = 2`) at the initial round
`r = 0`, matching `b_2` in Lemma 5. -/
theorem repairedMultiRoundCoeff_twoRounds {τ : ℕ} (η : Fin 2 → Fin τ → ℝ) (L : ℝ) :
    repairedMultiRoundCoeff η L (0 : Fin 2) =
      ∑ t : Fin τ, η 1 t * ∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η 1 h) := by
  rw [repairedMultiRoundCoeff_def]
  have hfilt : Finset.univ.filter (fun q : Fin 2 ↦ (0 : Fin 2) < q) = {1} := by
    ext q; fin_cases q <;> simp
  have hinner : Finset.univ.filter (fun u : Fin 2 ↦ (0 : Fin 2) < u ∧ u < 1) = ∅ := by
    ext u; fin_cases u <;> simp
  rw [hfilt, Finset.sum_singleton, hinner, Finset.prod_empty, one_mul]

end AmplificationCoeff

/-! ### Stepwise and round-by-round Lipschitz stability -/

section LipschitzStability

/-- One-step Lipschitz stability of `sgdStep` for a Bregman loss generated by an $L$-smooth
potential `F` when `0 ≤ η₀`. -/
theorem sgdStep_bregman_sub_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {loss : E → E → ℝ} {F : E → ℝ} {L : ℝ}
    (hBreg : IsBregmanLoss loss F) (hSmooth : IsLSmoothGradient L F)
    {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (z w w' : E) :
    ‖sgdStep loss η₀ z w - sgdStep loss η₀ z w'‖ ≤ (1 + L * η₀) * ‖w - w'‖ := by
  rw [sgdStep_bregman hBreg, sgdStep_bregman hBreg]
  have hdiff : (w - η₀ • (gradient F w - gradient F z)) -
      (w' - η₀ • (gradient F w' - gradient F z)) =
      (w - w') - η₀ • (gradient F w - gradient F w') := by rw [smul_sub, smul_sub, smul_sub]; abel
  rw [hdiff]
  calc
    ‖(w - w') - η₀ • (gradient F w - gradient F w')‖
        ≤ ‖w - w'‖ + ‖η₀ • (gradient F w - gradient F w')‖ := norm_sub_le _ _
    _ = ‖w - w'‖ + η₀ * ‖gradient F w - gradient F w'‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη₀]
    _ ≤ ‖w - w'‖ + η₀ * (L * ‖w - w'‖) := by gcongr; exact hSmooth.2 w w'
    _ = (1 + L * η₀) * ‖w - w'‖ := by ring

private lemma localSgdIter_nat_sub_norm_le {τ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {loss : E → E → ℝ} {F : E → ℝ} {L : ℝ}
    (hBreg : IsBregmanLoss loss F) (hSmooth : IsLSmoothGradient L F)
    {η' : Fin τ → ℝ} (hη' : ∀ h : Fin τ, 0 ≤ η' h)
    (wInit wInit' : E) (d : Fin τ → E) (m : ℕ) (hm : m ≤ τ) :
    ‖localSgdIter loss η' wInit d ⟨m, Nat.lt_succ_of_le hm⟩ -
        localSgdIter loss η' wInit' d ⟨m, Nat.lt_succ_of_le hm⟩‖ ≤
      (∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h.1 < m), (1 + L * η' h)) * ‖wInit - wInit'‖ := by
  induction m with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (τ + 1)) = 0 := rfl
    have hempty : Finset.univ.filter (fun h : Fin τ ↦ h.1 < 0) = ∅ := by ext h; simp
    rw [h0, localSgdIter_zero, localSgdIter_zero, hempty, Finset.prod_empty, one_mul]
  | succ m ih =>
    have hm' : m < τ := hm
    let s : Fin τ := ⟨m, hm'⟩
    have hsucc : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (τ + 1)) = s.succ := Fin.ext rfl
    have hcast : s.castSucc = ⟨m, Nat.lt_succ_of_le hm'.le⟩ := Fin.ext rfl
    rw [hsucc, localSgdIter_succ, localSgdIter_succ, hcast]
    have hfac : 0 ≤ 1 + L * η' s := by have := hSmooth.1; have := hη' s; positivity
    have hfilt : Finset.univ.filter (fun h : Fin τ ↦ h.1 < m + 1) =
        insert s (Finset.univ.filter (fun h : Fin τ ↦ h.1 < m)) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, s]; omega
    calc
      ‖sgdStep loss (η' s) (d s) _ - sgdStep loss (η' s) (d s) _‖
          ≤ (1 + L * η' s) * ‖_ - _‖ := sgdStep_bregman_sub_norm_le hBreg hSmooth (hη' s) (d s) _ _
      _ ≤ (1 + L * η' s) * ((∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h.1 < m),
            (1 + L * η' h)) * ‖wInit - wInit'‖) := mul_le_mul_of_nonneg_left (ih hm'.le) hfac
      _ = _ := by rw [hfilt, Finset.prod_insert (by simp [s]), mul_assoc]

/-- Prefix Lipschitz stability of `localSgdIter` at iterate `t : Fin (τ + 1)`. -/
theorem localSgdIter_sub_norm_le {τ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {loss : E → E → ℝ} {F : E → ℝ} {L : ℝ}
    (hBreg : IsBregmanLoss loss F) (hSmooth : IsLSmoothGradient L F)
    {η' : Fin τ → ℝ} (hη' : ∀ h : Fin τ, 0 ≤ η' h)
    (wInit wInit' : E) (d : Fin τ → E) (t : Fin (τ + 1)) :
    ‖localSgdIter loss η' wInit d t - localSgdIter loss η' wInit' d t‖ ≤
      (∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h.1 < t.1), (1 + L * η' h)) * ‖wInit - wInit'‖ :=
  localSgdIter_nat_sub_norm_le hBreg hSmooth hη' wInit wInit' d t.1 (Nat.le_of_lt_succ t.isLt)

/-- Full-round Lipschitz stability of `localSgdRun` with respect to initial model perturbations. -/
theorem localSgdRun_sub_norm_le {τ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {loss : E → E → ℝ} {F : E → ℝ} {L : ℝ}
    (hBreg : IsBregmanLoss loss F) (hSmooth : IsLSmoothGradient L F)
    {η' : Fin τ → ℝ} (hη' : ∀ h : Fin τ, 0 ≤ η' h) (wInit wInit' : E) (d : Fin τ → E) :
    ‖localSgdRun loss η' wInit d - localSgdRun loss η' wInit' d‖ ≤
      (∏ h : Fin τ, (1 + L * η' h)) * ‖wInit - wInit'‖ := by
  rw [localSgdRun_eq_last, localSgdRun_eq_last]
  have huniv : Finset.univ.filter (fun h : Fin τ ↦ h.1 < (Fin.last τ).1) = Finset.univ := by
    ext h; simp
  simpa only [huniv] using localSgdIter_sub_norm_le hBreg hSmooth hη' wInit wInit' d (Fin.last τ)

private lemma flSgdRoundAgg_nat_replaceSample_sub_norm_le {K R τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {loss : E → E → ℝ} {F : E → ℝ} {L : ℝ}
    (hBreg : IsBregmanLoss loss F) (hSmooth : IsLSmoothGradient L F)
    {η : Fin R → Fin τ → ℝ} (hη : ∀ q t, 0 ≤ η q t)
    (w₀ : Fin K → E) (S S' : Fin K → Fin R → Fin τ → E)
    (k : Fin K) (r : Fin R) (i : Fin τ) (m : ℕ) (hm : m < R) (hrm : r.1 ≤ m) :
    ‖flSgdRoundAgg loss η w₀ (replaceSample S S' k r i) ⟨m, hm⟩ -
        flSgdRoundAgg loss η w₀ S ⟨m, hm⟩‖ ≤
      (∏ v ∈ Finset.univ.filter (fun v : Fin R ↦ r < v ∧ v ≤ ⟨m, hm⟩),
        ∏ h : Fin τ, (1 + L * η v h)) * (K : ℝ)⁻¹ *
        ‖flSgdClientModel loss η w₀ (replaceSample S S' k r i) r k -
          flSgdClientModel loss η w₀ S r k‖ := by
  induction m with
  | zero =>
    obtain rfl : r = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hrm)
    have hempty : Finset.univ.filter (fun v : Fin R ↦ (⟨0, hm⟩ : Fin R) < v ∧ v ≤ ⟨0, hm⟩) =
        ∅ := by ext v; simp
    rw [flSgdRoundAgg_replaceSample_sub_self, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)), hempty, Finset.prod_empty, one_mul]
  | succ m ih =>
    rcases eq_or_lt_of_le hrm with hreq | hrlt
    · obtain rfl : r = ⟨m + 1, hm⟩ := Fin.ext hreq
      have hempty : Finset.univ.filter
          (fun v : Fin R ↦ (⟨m + 1, hm⟩ : Fin R) < v ∧ v ≤ ⟨m + 1, hm⟩) = ∅ := by ext v; simp
      rw [flSgdRoundAgg_replaceSample_sub_self, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)),
        hempty, Finset.prod_empty, one_mul]
    · have hm' : m < R := Nat.lt_of_succ_lt hm
      have hrm' : r.1 ≤ m := Nat.le_of_lt_succ hrlt
      let v₀ : Fin R := ⟨m + 1, hm⟩; let u' : Fin R := ⟨m, hm'⟩
      have hv_ne : v₀ ≠ r := fun heq ↦ by have := congrArg Fin.val heq; dsimp [v₀] at this; omega
      have hagg_eq : flSgdRoundAgg loss η w₀ (replaceSample S S' k r i) v₀ -
          flSgdRoundAgg loss η w₀ S v₀ = (K : ℝ)⁻¹ • ∑ j : Fin K,
            (localSgdRun loss (η v₀) (flSgdRoundAgg loss η w₀ (replaceSample S S' k r i) u')
              (S j v₀) - localSgdRun loss (η v₀) (flSgdRoundAgg loss η w₀ S u') (S j v₀)) := by
        rw [flSgdRoundAgg_def, flSgdRoundAgg_def, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [flSgdClientModel_def, flSgdClientModel_def, flSgdRoundInit_of_pos _ _ _ _
          (Nat.succ_pos m), flSgdRoundInit_of_pos _ _ _ _ (Nat.succ_pos m),
          replaceSample_round_of_ne S S' k j hv_ne i]; rfl
      have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
      have hround_nonneg : 0 ≤ ∏ h : Fin τ, (1 + L * η v₀ h) :=
        Finset.prod_nonneg fun h _ ↦ by have := hSmooth.1; have := hη v₀ h; positivity
      have hstep : ‖flSgdRoundAgg loss η w₀ (replaceSample S S' k r i) v₀ -
          flSgdRoundAgg loss η w₀ S v₀‖ ≤ (∏ h : Fin τ, (1 + L * η v₀ h)) *
            ‖flSgdRoundAgg loss η w₀ (replaceSample S S' k r i) u' -
              flSgdRoundAgg loss η w₀ S u'‖ := by
        rw [hagg_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))]
        calc
          (K : ℝ)⁻¹ * ‖∑ j : Fin K, _‖ ≤ (K : ℝ)⁻¹ * ∑ j : Fin K, ‖_‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg K))
          _ ≤ (K : ℝ)⁻¹ * ∑ _j : Fin K, ((∏ h : Fin τ, (1 + L * η v₀ h)) *
                ‖flSgdRoundAgg loss η w₀ (replaceSample S S' k r i) u' -
                  flSgdRoundAgg loss η w₀ S u'‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              localSgdRun_sub_norm_le hBreg hSmooth (hη v₀) _ _ (S j v₀))
              (inv_nonneg.mpr (Nat.cast_nonneg K))
          _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
      have hfilt : Finset.univ.filter (fun v : Fin R ↦ r < v ∧ v ≤ v₀) =
          insert v₀ (Finset.univ.filter (fun v : Fin R ↦ r < v ∧ v ≤ u')) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.lt_def, Fin.le_def, v₀, u']; omega
      calc
        ‖flSgdRoundAgg loss η w₀ (replaceSample S S' k r i) v₀ -
            flSgdRoundAgg loss η w₀ S v₀‖ ≤ _ := hstep
        _ ≤ (∏ h : Fin τ, (1 + L * η v₀ h)) * ((∏ v ∈ Finset.univ.filter
              (fun v : Fin R ↦ r < v ∧ v ≤ u'), ∏ h : Fin τ, (1 + L * η v h)) * (K : ℝ)⁻¹ * _) :=
            mul_le_mul_of_nonneg_left (ih hm' hrm') hround_nonneg
        _ = _ := by rw [hfilt, Finset.prod_insert (by simp [Fin.le_def, v₀, u'])]; ring

/-- Inter-round Lipschitz propagation of a single-sample perturbation at `(k, r, i)` to any
subsequent server aggregate `u ≥ r`. -/
theorem flSgdRoundAgg_replaceSample_sub_norm_le {K R τ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {loss : E → E → ℝ} {F : E → ℝ} {L : ℝ}
    (hBreg : IsBregmanLoss loss F) (hSmooth : IsLSmoothGradient L F)
    {η : Fin R → Fin τ → ℝ} (hη : ∀ q t, 0 ≤ η q t) (w₀ : Fin K → E)
    (S S' : Fin K → Fin R → Fin τ → E) (k : Fin K) {r u : Fin R} (hru : r ≤ u) (i : Fin τ) :
    ‖flSgdRoundAgg loss η w₀ (replaceSample S S' k r i) u - flSgdRoundAgg loss η w₀ S u‖ ≤
      (∏ v ∈ Finset.univ.filter (fun v : Fin R ↦ r < v ∧ v ≤ u), ∏ h : Fin τ, (1 + L * η v h)) *
        (K : ℝ)⁻¹ * ‖flSgdClientModel loss η w₀ (replaceSample S S' k r i) r k -
          flSgdClientModel loss η w₀ S r k‖ :=
  flSgdRoundAgg_nat_replaceSample_sub_norm_le hBreg hSmooth hη w₀ S S' k r i u.1 u.isLt hru

/-- Combined inter-round and intra-round Lipschitz propagation of a single-sample perturbation at
`(k, r, i)` to client `j`'s iterate `t.castSucc` in any strictly later round `q > r`. -/
theorem flSgdClientIter_replaceSample_sub_norm_le {K R τ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {loss : E → E → ℝ} {F : E → ℝ} {L : ℝ}
    (hBreg : IsBregmanLoss loss F) (hSmooth : IsLSmoothGradient L F)
    {η : Fin R → Fin τ → ℝ} (hη : ∀ q t, 0 ≤ η q t) (w₀ : Fin K → E)
    (S S' : Fin K → Fin R → Fin τ → E) (k j : Fin K) {r q : Fin R} (hrq : r < q) (i t : Fin τ) :
    ‖flSgdClientIter loss η w₀ (replaceSample S S' k r i) q j t.castSucc -
        flSgdClientIter loss η w₀ S q j t.castSucc‖ ≤
      (∏ u ∈ Finset.univ.filter (fun u : Fin R ↦ r < u ∧ u < q),
        ∏ h : Fin τ, (1 + L * η u h)) *
        (∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h)) *
        (K : ℝ)⁻¹ *
        ‖flSgdClientModel loss η w₀ (replaceSample S S' k r i) r k -
          flSgdClientModel loss η w₀ S r k‖ := by
  have hq_pos : 0 < q.1 := Nat.lt_of_le_of_lt (Nat.zero_le r.1) hrq
  let u₀ : Fin R := ⟨q.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le q.1 1) q.isLt⟩
  have hru₀ : r ≤ u₀ := by change r.1 ≤ q.1 - 1; have hrq' : r.1 < q.1 := hrq; omega
  have hfilt_round : Finset.univ.filter (fun u : Fin R ↦ r < u ∧ u ≤ u₀) =
      Finset.univ.filter (fun u : Fin R ↦ r < u ∧ u < q) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, u₀]
    omega
  have hfilt_step : Finset.univ.filter (fun h : Fin τ ↦ h.1 < t.castSucc.1) =
      Finset.univ.filter (fun h : Fin τ ↦ h < t) := by ext h; rfl
  have hprefix_nonneg : 0 ≤ ∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h) :=
    Finset.prod_nonneg fun h _ ↦ by have := hSmooth.1; have := hη q h; positivity
  rw [flSgdClientIter_def, flSgdClientIter_def,
    flSgdRoundInit_of_pos _ _ _ _ hq_pos, flSgdRoundInit_of_pos _ _ _ _ hq_pos,
    replaceSample_round_of_ne S S' k j hrq.ne' i]
  calc
    ‖localSgdIter loss (η q) _ (S j q) t.castSucc - localSgdIter loss (η q) _ (S j q) t.castSucc‖
        ≤ (∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h)) *
            ‖flSgdRoundAgg loss η w₀ (replaceSample S S' k r i) u₀ -
              flSgdRoundAgg loss η w₀ S u₀‖ := by
          simpa only [hfilt_step] using
            localSgdIter_sub_norm_le hBreg hSmooth (hη q) _ _ (S j q) t.castSucc
    _ ≤ (∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h)) *
          ((∏ u ∈ Finset.univ.filter (fun u : Fin R ↦ r < u ∧ u < q),
            ∏ h : Fin τ, (1 + L * η u h)) * (K : ℝ)⁻¹ * _) := by
          refine mul_le_mul_of_nonneg_left ?_ hprefix_nonneg
          simpa only [hfilt_round] using
            flSgdRoundAgg_replaceSample_sub_norm_le hBreg hSmooth hη w₀ S S' k hru₀ i
    _ = _ := by ring

end LipschitzStability

/-! ### Cross-round coupling upper bounds -/

section CouplingBounds

private lemma inner_innovation_sub_replaceSample_le {K R τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {loss : E → E → ℝ} {F : E → ℝ} {L : ℝ}
    (hBreg : IsBregmanLoss loss F) (hSmooth : IsLSmoothGradient L F)
    {η : Fin R → Fin τ → ℝ} (hη : ∀ q t, 0 ≤ η q t)
    (w₀ : Fin K → E) (S S' : Fin K → Fin R → Fin τ → E)
    (k j : Fin K) {r q : Fin R} (hrq : r < q) (i : Fin τ) :
    ⟪gradient F (S' k r i),
        flSgdInnovation loss η w₀ S q j -
          flSgdInnovation loss η w₀ (replaceSample S S' k r i) q j⟫_ℝ ≤
      L * ((∏ u ∈ Finset.univ.filter (fun u : Fin R ↦ r < u ∧ u < q),
          ∏ h : Fin τ, (1 + L * η u h)) *
        (∑ t : Fin τ, η q t *
          ∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h))) *
        (K : ℝ)⁻¹ * (‖gradient F (S' k r i)‖ *
          ‖flSgdClientModel loss η w₀ (replaceSample S S' k r i) r k -
            flSgdClientModel loss η w₀ S r k‖) := by
  have hinner_eq :
      ⟪gradient F (S' k r i),
          flSgdInnovation loss η w₀ S q j -
            flSgdInnovation loss η w₀ (replaceSample S S' k r i) q j⟫_ℝ =
        ∑ t : Fin τ, η q t * ⟪gradient F (S' k r i),
          gradient F (flSgdClientIter loss η w₀ S q j t.castSucc) -
            gradient F
              (flSgdClientIter loss η w₀ (replaceSample S S' k r i) q j t.castSucc)⟫_ℝ := by
    rw [flSgdInnovation_def, flSgdInnovation_def, ← Finset.sum_sub_distrib, inner_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [replaceSample_apply_of_ne_round S S' k j hrq.ne' i t, ← smul_sub, inner_smul_right,
      hBreg.gradient_loss, hBreg.gradient_loss, sub_sub_sub_cancel_right]
  rw [hinner_eq]
  have hL : 0 ≤ L := hSmooth.1.le
  calc
    ∑ t : Fin τ, η q t * _
        ≤ ∑ t : Fin τ, L * ((∏ u ∈ Finset.univ.filter (fun u : Fin R ↦ r < u ∧ u < q),
            ∏ h : Fin τ, (1 + L * η u h)) *
          (η q t * ∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h))) *
            (K : ℝ)⁻¹ * (‖gradient F (S' k r i)‖ *
              ‖flSgdClientModel loss η w₀ (replaceSample S S' k r i) r k -
                flSgdClientModel loss η w₀ S r k‖) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hcs := real_inner_le_norm (gradient F (S' k r i))
            (gradient F (flSgdClientIter loss η w₀ S q j t.castSucc) -
              gradient F (flSgdClientIter loss η w₀ (replaceSample S S' k r i) q j t.castSucc))
          have hsm :
              ‖gradient F (flSgdClientIter loss η w₀ S q j t.castSucc) -
                gradient F (flSgdClientIter loss η w₀ (replaceSample S S' k r i) q j t.castSucc)‖ ≤
              L * ‖flSgdClientIter loss η w₀ (replaceSample S S' k r i) q j t.castSucc -
                flSgdClientIter loss η w₀ S q j t.castSucc‖ := by
            rw [norm_sub_rev]; exact hSmooth.2 _ _
          have hiter :=
            flSgdClientIter_replaceSample_sub_norm_le hBreg hSmooth hη w₀ S S' k j hrq i t
          calc
            η q t * _ ≤ η q t * (‖gradient F (S' k r i)‖ * (L * _)) :=
              mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left
                (hsm.trans (mul_le_mul_of_nonneg_left hiter hL)) (norm_nonneg _))) (hη q t)
            _ = _ := by ring
    _ = _ := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **General-`R` cross-round coupling bound** (Section IV-B(iii)): for any client `k`, round `r`,
and step `i`, the expected cross-round coupling across all clients `j : Fin K` and strictly later
rounds `q > r` is bounded by `L * repairedMultiRoundCoeff η L r` times the expected product of
`‖gradient F (p.2 k r i)‖` and `‖W_{k \setminus i}^{(r,\tau)} - W_k^{(r,\tau)}‖`. -/
theorem multiRound_coupling_bound {K R τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hK : 0 < K) (μ : Measure E)
    {loss : E → E → ℝ} {F : E → ℝ} {L : ℝ}
    (hBreg : IsBregmanLoss loss F) (hSmooth : IsLSmoothGradient L F)
    {η : Fin R → Fin τ → ℝ} (hη : ∀ q t, 0 ≤ η q t)
    (w₀ : Fin K → E) (k : Fin K) (r : Fin R) (i : Fin τ)
    (h_innov : ∀ (j : Fin K) (q : Fin R), r < q → Integrable
      (fun p ↦ ⟪gradient F (p.2 k r i), flSgdInnovation loss η w₀ p.1 q j -
        flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ)
      ((ThreeLevelPi K R τ μ).prod (ThreeLevelPi K R τ μ)))
    (h_norm : Integrable
      (fun p ↦ ‖gradient F (p.2 k r i)‖ *
        ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k r i) r k -
          flSgdClientModel loss η w₀ p.1 r k‖)
      ((ThreeLevelPi K R τ μ).prod (ThreeLevelPi K R τ μ))) :
    ∑ j : Fin K, ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q),
      ∫ p, ⟪gradient F (p.2 k r i), flSgdInnovation loss η w₀ p.1 q j -
        flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ
      ∂((ThreeLevelPi K R τ μ).prod (ThreeLevelPi K R τ μ)) ≤
    L * repairedMultiRoundCoeff η L r *
      ∫ p, ‖gradient F (p.2 k r i)‖ *
        ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k r i) r k -
          flSgdClientModel loss η w₀ p.1 r k‖
      ∂((ThreeLevelPi K R τ μ).prod (ThreeLevelPi K R τ μ)) := by
  let μ3 := ThreeLevelPi K R τ μ
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hj_bound : ∀ j : Fin K,
      ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q),
        ∫ p, ⟪gradient F (p.2 k r i), flSgdInnovation loss η w₀ p.1 q j -
          flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ ∂(μ3.prod μ3) ≤
      L * repairedMultiRoundCoeff η L r * (K : ℝ)⁻¹ *
        ∫ p, ‖gradient F (p.2 k r i)‖ *
          ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k r i) r k -
            flSgdClientModel loss η w₀ p.1 r k‖ ∂(μ3.prod μ3) := by
    intro j
    rw [← integral_finsetSum _ (fun q hq ↦ h_innov j q (Finset.mem_filter.mp hq).2),
      ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _
      (fun q hq ↦ h_innov j q (Finset.mem_filter.mp hq).2)) (h_norm.const_mul _) fun p ↦ ?_
    calc
      ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q), _
          ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q),
              L * ((∏ u ∈ Finset.univ.filter (fun u : Fin R ↦ r < u ∧ u < q),
                ∏ h : Fin τ, (1 + L * η u h)) * (∑ t : Fin τ, η q t *
                  ∏ h ∈ Finset.univ.filter (fun h : Fin τ ↦ h < t), (1 + L * η q h))) *
                (K : ℝ)⁻¹ * (‖gradient F (p.2 k r i)‖ *
                  ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k r i) r k -
                    flSgdClientModel loss η w₀ p.1 r k‖) :=
            Finset.sum_le_sum fun q hq ↦ inner_innovation_sub_replaceSample_le hBreg hSmooth hη
              w₀ p.1 p.2 k j (Finset.mem_filter.mp hq).2 i
      _ = _ := by simp_rw [repairedMultiRoundCoeff_def, ← Finset.sum_mul, ← Finset.mul_sum]
  calc
    ∑ j : Fin K, _ ≤ ∑ _j : Fin K, L * repairedMultiRoundCoeff η L r * (K : ℝ)⁻¹ * _ :=
      Finset.sum_le_sum fun j _ ↦ hj_bound j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_comm (K : ℝ) L, mul_assoc L (K : ℝ),
        mul_comm (K : ℝ), mul_assoc L, mul_assoc (repairedMultiRoundCoeff η L r) (K : ℝ) (K : ℝ)⁻¹,
        mul_inv_cancel₀ hK0, mul_one]

/-- **Lemma 5**: two-round (`R = 2`) cross-round coupling upper bound
for round-`0` sample replacement `(k, 0, i)`. -/
theorem lemma_term_B1 {K τ : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (hK : 0 < K) (μ : Measure E)
    {loss : E → E → ℝ} {F : E → ℝ} {L : ℝ} (hBreg : IsBregmanLoss loss F)
    (hSmooth : IsLSmoothGradient L F) {η : Fin 2 → Fin τ → ℝ} (hη : ∀ q t, 0 ≤ η q t)
    (w₀ : Fin K → E) (k : Fin K) (i : Fin τ)
    (h_innov : ∀ j : Fin K, Integrable
      (fun p ↦ ⟪gradient F (p.2 k 0 i), flSgdInnovation loss η w₀ p.1 1 j -
        flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k 0 i) 1 j⟫_ℝ)
      ((ThreeLevelPi K 2 τ μ).prod (ThreeLevelPi K 2 τ μ)))
    (h_norm : Integrable
      (fun p ↦ ‖gradient F (p.2 k 0 i)‖ *
        ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k 0 i) 0 k -
          flSgdClientModel loss η w₀ p.1 0 k‖)
      ((ThreeLevelPi K 2 τ μ).prod (ThreeLevelPi K 2 τ μ))) :
    ∑ j : Fin K,
      ∫ p, ⟪gradient F (p.2 k 0 i), flSgdInnovation loss η w₀ p.1 1 j -
        flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k 0 i) 1 j⟫_ℝ
      ∂((ThreeLevelPi K 2 τ μ).prod (ThreeLevelPi K 2 τ μ)) ≤
    L * repairedMultiRoundCoeff η L (0 : Fin 2) *
      ∫ p, ‖gradient F (p.2 k 0 i)‖ *
        ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k 0 i) 0 k -
          flSgdClientModel loss η w₀ p.1 0 k‖
      ∂((ThreeLevelPi K 2 τ μ).prod (ThreeLevelPi K 2 τ μ)) := by
  have hfilt : Finset.univ.filter (fun q : Fin 2 ↦ (0 : Fin 2) < q) = {1} := by
    ext q; fin_cases q <;> simp
  have h_innov' : ∀ (j : Fin K) (q : Fin 2), (0 : Fin 2) < q →
      Integrable (fun p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E) ↦
        ⟪gradient F (p.2 k 0 i), flSgdInnovation loss η w₀ p.1 q j -
          flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k 0 i) q j⟫_ℝ)
        ((ThreeLevelPi K 2 τ μ).prod (ThreeLevelPi K 2 τ μ)) := by
    intro j q hq; fin_cases q
    · exact False.elim (lt_irrefl _ hq)
    · exact h_innov j
  simpa only [hfilt, Finset.sum_singleton] using
    multiRound_coupling_bound hK μ hBreg hSmooth hη w₀ k (0 : Fin 2) i h_innov' h_norm

end CouplingBounds

/-! ### Main multi-round generalization upper bound (Theorem 1) -/

section MainTheorem

private lemma sum_kjri_comm {K R τ : ℕ} (f : Fin K → Fin K → Fin R → Fin τ → ℝ) :
    (∑ k : Fin K, ∑ j : Fin K, ∑ r : Fin R, ∑ i : Fin τ, f k j r i) =
      ∑ r : Fin R, ∑ k : Fin K, ∑ i : Fin τ, ∑ j : Fin K, f k j r i := by
  calc
    ∑ k : Fin K, ∑ j : Fin K, ∑ r : Fin R, ∑ i : Fin τ, f k j r i
        = ∑ k : Fin K, ∑ r : Fin R, ∑ j : Fin K, ∑ i : Fin τ, f k j r i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r : Fin R, ∑ k : Fin K, ∑ j : Fin K, ∑ i : Fin τ, f k j r i := Finset.sum_comm
    _ = ∑ r : Fin R, ∑ k : Fin K, ∑ i : Fin τ, ∑ j : Fin K, f k j r i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- **Theorem 1 (`\label{th:multi_rounds}`, Eq. `\label{eq:multi_rounds}`)**: repaired upper
bound on the expected generalization error of multi-round FL-SGD for a Bregman divergence loss
generated by an $L$-smooth potential `F`.

The first sum averages the expected single-round generalization error of `avgRoundSgd` across all
rounds `r : Fin R` and clients `k : Fin K`. The second sum bounds the cross-round statistical
coupling using `repairedMultiRoundCoeff η L r` (which vanishes at the final round `r.1 + 1 = R`). -/
theorem th_multi_rounds {K R τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hK : 0 < K) (hR : 0 < R) (hτ : 0 < τ)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {loss : E → E → ℝ} {F : E → ℝ} {L : ℝ}
    (hBreg : IsBregmanLoss loss F) (hSmooth : IsLSmoothGradient L F)
    {η : Fin R → Fin τ → ℝ} (hη : ∀ r t, 0 ≤ η r t) (w₀ : Fin K → E)
    (h_pop : Integrable (fun p ↦ loss p.2 (flSgdOutput loss η w₀ p.1))
      ((ThreeLevelPi K R τ μ).prod μ))
    (h_emp : ∀ (k : Fin K) (r : Fin R) (t : Fin τ),
      Integrable (fun s ↦ loss (s k r t) (flSgdOutput loss η w₀ s)) (ThreeLevelPi K R τ μ))
    (hF_int : Integrable (fun s ↦ F (flSgdOutput loss η w₀ s)) (ThreeLevelPi K R τ μ))
    (h_innov : ∀ (k j : Fin K) (r q : Fin R) (i : Fin τ), Integrable
      (fun p ↦ ⟪gradient F (p.2 k r i), flSgdInnovation loss η w₀ p.1 q j -
        flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ)
      ((ThreeLevelPi K R τ μ).prod (ThreeLevelPi K R τ μ)))
    (h_avg_int : ∀ (r : Fin R) (k : Fin K) (d : Fin τ → E), Integrable
      (fun S ↦ localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k) d) (ThreeLevelPi K R τ μ))
    (h_pop_round : ∀ (r : Fin R) (k : Fin K), Integrable
      (fun p ↦ loss p.2 (avgRoundSgd loss η w₀ μ r k p.1)) ((Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp_round : ∀ (r : Fin R) (k : Fin K) (i : Fin τ), Integrable
      (fun d ↦ loss (d i) (avgRoundSgd loss η w₀ μ r k d)) (Measure.pi fun _ : Fin τ ↦ μ))
    (hF_round : ∀ (r : Fin R) (k : Fin K), Integrable
      (fun d ↦ F (avgRoundSgd loss η w₀ μ r k d)) (Measure.pi fun _ : Fin τ ↦ μ))
    (h_norm_int : ∀ (k : Fin K) (r : Fin R) (i : Fin τ), Integrable
      (fun p ↦ ‖gradient F (p.2 k r i)‖ *
        ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k r i) r k -
          flSgdClientModel loss η w₀ p.1 r k‖)
      ((ThreeLevelPi K R τ μ).prod (ThreeLevelPi K R τ μ))) :
    ∫ S : Fin K → Fin R → Fin τ → E,
        (samplePopulationRisk μ loss (flSgdOutput loss η w₀ S) -
          flEmpiricalRisk loss S (flSgdOutput loss η w₀ S))
      ∂(Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ) ≤
      ((R * K ^ 2 : ℕ) : ℝ)⁻¹ * ∑ r : Fin R, ∑ k : Fin K,
        ∫ d : Fin τ → E, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ r k d)
          ∂(Measure.pi fun _ : Fin τ ↦ μ) +
      ∑ r : Fin R,
        (L * repairedMultiRoundCoeff η L r / ((K * (R * τ) * K : ℕ) : ℝ)) *
          ∑ i : Fin τ, ∑ k : Fin K,
            ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
              ‖gradient F (p.2 k r i)‖ *
                ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k r i) r k -
                  flSgdClientModel loss η w₀ p.1 r k‖
              ∂((Measure.pi fun _ : Fin K ↦
                  Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
                (Measure.pi fun _ : Fin K ↦
                  Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)) := by
  let μ_τ := Measure.pi fun _ : Fin τ ↦ μ
  let μ3 := ThreeLevelPi K R τ μ
  let I (k j : Fin K) (r q : Fin R) (i : Fin τ) : ℝ :=
    ∫ p, ⟪gradient F (p.2 k r i), flSgdInnovation loss η w₀ p.1 q j -
      flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ ∂(μ3.prod μ3)
  let N (k : Fin K) (r : Fin R) (i : Fin τ) : ℝ :=
    ∫ p, ‖gradient F (p.2 k r i)‖ *
      ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k r i) r k -
        flSgdClientModel loss η w₀ p.1 r k‖ ∂(μ3.prod μ3)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  have hscale : ((K * (R * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ * (τ : ℝ) = ((R * K ^ 2 : ℕ) : ℝ)⁻¹ := by
    push_cast; field_simp [hK0, hR0, hτ0]
  rw [flGenError_eq_decomp hK hR hτ μ hBreg η w₀ h_pop h_emp hF_int h_innov]
  have hround0 :
      ((K * (R * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin τ,
        ∫ p, ⟪gradient F (p.2 k ⟨0, hR⟩ i),
          flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ k -
            flSgdClientModel loss η w₀ p.1 ⟨0, hR⟩ k⟫_ℝ ∂(μ3.prod μ3) =
      ((R * K ^ 2 : ℕ) : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ d, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ ⟨0, hR⟩ k d) ∂μ_τ := by
    have hk_eq : ∀ k : Fin K,
        (∑ i : Fin τ, ∫ p, ⟪gradient F (p.2 k ⟨0, hR⟩ i),
          flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ k -
            flSgdClientModel loss η w₀ p.1 ⟨0, hR⟩ k⟫_ℝ ∂(μ3.prod μ3)) =
        (τ : ℝ) * ∫ d, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ ⟨0, hR⟩ k d) ∂μ_τ := by
      intro k
      have hloo := round_zero_client_loo_eq hR hτ μ hBreg η w₀ k
        (by simpa only [avgRoundSgd_zero] using h_pop_round ⟨0, hR⟩ k)
        (fun i ↦ by simpa only [avgRoundSgd_zero] using h_emp_round ⟨0, hR⟩ k i)
        (by simpa only [avgRoundSgd_zero] using hF_round ⟨0, hR⟩ k)
      have hagg :
          (∑ i : Fin τ, ∫ p, ⟪gradient F (p.2 k ⟨0, hR⟩ i),
            flSgdRoundAgg loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ -
              flSgdRoundAgg loss η w₀ p.1 ⟨0, hR⟩⟫_ℝ ∂(μ3.prod μ3)) =
          (K : ℝ)⁻¹ * ∑ i : Fin τ, ∫ p, ⟪gradient F (p.2 k ⟨0, hR⟩ i),
            flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ k -
              flSgdClientModel loss η w₀ p.1 ⟨0, hR⟩ k⟫_ℝ ∂(μ3.prod μ3) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only; rw [flSgdRoundAgg_replaceSample_sub_self, inner_smul_right]
      rw [hagg, mul_left_comm (τ : ℝ)⁻¹ (K : ℝ)⁻¹] at hloo
      have h1 : (τ : ℝ) * ((τ : ℝ)⁻¹ * ∑ i : Fin τ, ∫ p, ⟪gradient F (p.2 k ⟨0, hR⟩ i),
          flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ k -
            flSgdClientModel loss η w₀ p.1 ⟨0, hR⟩ k⟫_ℝ ∂(μ3.prod μ3)) =
        ∑ i : Fin τ, ∫ p, ⟪gradient F (p.2 k ⟨0, hR⟩ i),
          flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ k -
            flSgdClientModel loss η w₀ p.1 ⟨0, hR⟩ k⟫_ℝ ∂(μ3.prod μ3) := by
        rw [← mul_assoc, mul_inv_cancel₀ hτ0, one_mul]
      rw [← h1, mul_left_cancel₀ (inv_ne_zero hK0) hloo]
    simp_rw [hk_eq, ← Finset.mul_sum]; rw [← mul_assoc, hscale]
  have hsplit_q : ∀ (k j : Fin K) (r : Fin R) (i : Fin τ),
      ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ 0 < q.1), I k j r q i =
        (if 0 < r.1 then I k j r r i else 0) +
          ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q), I k j r q i := by
    intro k j r i
    have hpart : Finset.univ.filter (fun q : Fin R ↦ 0 < q.1) =
        Finset.univ.filter (fun q : Fin R ↦ 0 < q.1 ∧ q ≤ r) ∪
          Finset.univ.filter (fun q : Fin R ↦ r < q) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Fin.le_def, Fin.lt_def]; omega
    rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1.2 h2)]
    congr 1; split_ifs with hr
    · have hle_split : Finset.univ.filter (fun q : Fin R ↦ 0 < q.1 ∧ q ≤ r) =
          insert r (Finset.univ.filter (fun q : Fin R ↦ 0 < q.1 ∧ q < r)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.le_def, Fin.lt_def]; omega
      rw [hle_split, Finset.sum_insert (by simp), Finset.sum_eq_zero fun q hq ↦
        round_q_lt_r_eq_zero μ loss F η w₀ k j (Finset.mem_filter.mp hq).2.2 i, add_zero]
    · have hr0 : r.1 = 0 := Nat.eq_zero_of_not_pos hr
      have hempty : Finset.univ.filter (fun q : Fin R ↦ 0 < q.1 ∧ q ≤ r) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.le_def]; omega
      rw [hempty, Finset.sum_empty]
  change _ + ((K * (R * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ *
    ∑ k : Fin K, ∑ j : Fin K, ∑ r : Fin R, ∑ i : Fin τ,
      ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ 0 < q.1), I k j r q i ≤
    _ + ∑ r : Fin R, (L * repairedMultiRoundCoeff η L r / ((K * (R * τ) * K : ℕ) : ℝ)) *
      ∑ i : Fin τ, ∑ k : Fin K, N k r i
  simp_rw [hsplit_q, Finset.sum_add_distrib, mul_add]
  have hdiag_pos :
      ((K * (R * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ j : Fin K, ∑ r : Fin R, ∑ i : Fin τ,
          (if 0 < r.1 then I k j r r i else 0) =
      ((R * K ^ 2 : ℕ) : ℝ)⁻¹ *
        ∑ r ∈ Finset.univ.erase (⟨0, hR⟩ : Fin R), ∑ k : Fin K,
          ∫ d, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ r k d) ∂μ_τ := by
    rw [sum_kjri_comm]
    have hpull : (∑ r : Fin R, ∑ k : Fin K, ∑ i : Fin τ, ∑ j : Fin K,
        if 0 < r.1 then I k j r r i else 0) =
      ∑ r : Fin R, if 0 < r.1 then ∑ k : Fin K, ∑ i : Fin τ, ∑ j : Fin K, I k j r r i else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
    have hfilt_pos :
        Finset.univ.filter (fun r : Fin R ↦ 0 < r.1) = Finset.univ.erase (⟨0, hR⟩ : Fin R) := by
      ext r; simp [Fin.ext_iff, Nat.pos_iff_ne_zero]
    rw [hpull, ← Finset.sum_filter, hfilt_pos]
    have hr_term : ∀ r ∈ Finset.univ.erase (⟨0, hR⟩ : Fin R),
        ∑ k : Fin K, ∑ i : Fin τ, ∑ j : Fin K, I k j r r i =
          (τ : ℝ) * ∑ k : Fin K,
            ∫ d, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ r k d) ∂μ_τ := by
      intro r _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hi_eq : ∀ i : Fin τ, ∑ j : Fin K, I k j r r i = I k k r r i := fun i ↦
        Finset.sum_eq_single k (fun j _ hjk ↦ round_eq_ne_client_eq_zero μ loss F η w₀ hjk r i)
          (fun hk ↦ False.elim (hk (Finset.mem_univ k)))
      simp_rw [hi_eq]
      have hdiag := round_r_diag_eq_avgRoundSgd hτ μ hBreg η w₀ r k
        (fun i ↦ h_innov k k r r i) (h_avg_int r k) (h_pop_round r k)
        (h_emp_round r k) (hF_round r k)
      calc
        ∑ i : Fin τ, I k k r r i = (τ : ℝ) * ((τ : ℝ)⁻¹ * ∑ i : Fin τ, I k k r r i) := by
          rw [← mul_assoc, mul_inv_cancel₀ hτ0, one_mul]
        _ = _ := by rw [hdiag]
    rw [Finset.sum_congr rfl hr_term, ← Finset.mul_sum, ← mul_assoc, hscale]
  have hcoupling_total :
      ((K * (R * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ j : Fin K, ∑ r : Fin R, ∑ i : Fin τ,
          ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q), I k j r q i ≤
      ∑ r : Fin R, (L * repairedMultiRoundCoeff η L r / ((K * (R * τ) * K : ℕ) : ℝ)) *
        ∑ i : Fin τ, ∑ k : Fin K, N k r i := by
    have hrearr :
        (∑ k : Fin K, ∑ j : Fin K, ∑ r : Fin R, ∑ i : Fin τ,
          ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q), I k j r q i) =
        ∑ r : Fin R, ∑ i : Fin τ, ∑ k : Fin K, ∑ j : Fin K,
          ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q), I k j r q i := by
      rw [sum_kjri_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hpref_nonneg : 0 ≤ ((K * (R * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ := by positivity
    rw [hrearr, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
    have hcoef : ((K * (R * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ * (L * repairedMultiRoundCoeff η L r) =
        L * repairedMultiRoundCoeff η L r / ((K * (R * τ) * K : ℕ) : ℝ) := by push_cast; ring
    calc
      ((K * (R * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ *
          ∑ i : Fin τ, ∑ k : Fin K, ∑ j : Fin K,
            ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ r < q), I k j r q i
          ≤ ((K * (R * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ *
              ∑ i : Fin τ, ∑ k : Fin K, (L * repairedMultiRoundCoeff η L r * N k r i) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
              multiRound_coupling_bound hK μ hBreg hSmooth hη w₀ k r i
                (fun j q _ ↦ h_innov k j r q i) (h_norm_int k r i)) hpref_nonneg
      _ = _ := by
            simp_rw [← Finset.mul_sum]; rw [← mul_assoc, ← mul_assoc, mul_assoc (_ * _) L, hcoef]
  rw [← add_assoc, hround0, hdiag_pos, ← mul_add, Finset.add_sum_erase Finset.univ
    (fun r : Fin R ↦ ∑ k : Fin K,
      ∫ d, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ r k d) ∂μ_τ)
    (Finset.mem_univ (⟨0, hR⟩ : Fin R))]
  exact add_le_add_right hcoupling_total _

/-- Specialization of `th_multi_rounds` to finite-dimensional real
Euclidean parameter spaces `EuclideanSpace ℝ (Fin d)`. -/
theorem th_multi_rounds_euclidean {d K R τ : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (hK : 0 < K) (hR : 0 < R) (hτ : 0 < τ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {loss : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hBreg : IsBregmanLoss loss F) (hSmooth : IsLSmoothGradient L F)
    {η : Fin R → Fin τ → ℝ} (hη : ∀ r t, 0 ≤ η r t) (w₀ : Fin K → EuclideanSpace ℝ (Fin d))
    (h_pop : Integrable (fun p ↦ loss p.2 (flSgdOutput loss η w₀ p.1))
      ((ThreeLevelPi K R τ μ).prod μ))
    (h_emp : ∀ (k : Fin K) (r : Fin R) (t : Fin τ),
      Integrable (fun s ↦ loss (s k r t) (flSgdOutput loss η w₀ s)) (ThreeLevelPi K R τ μ))
    (hF_int : Integrable (fun s ↦ F (flSgdOutput loss η w₀ s)) (ThreeLevelPi K R τ μ))
    (h_innov : ∀ (k j : Fin K) (r q : Fin R) (i : Fin τ), Integrable
      (fun p ↦ ⟪gradient F (p.2 k r i), flSgdInnovation loss η w₀ p.1 q j -
        flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ)
      ((ThreeLevelPi K R τ μ).prod (ThreeLevelPi K R τ μ)))
    (h_avg_int : ∀ (r : Fin R) (k : Fin K) (d' : Fin τ → EuclideanSpace ℝ (Fin d)), Integrable
      (fun S ↦ localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k) d')
      (ThreeLevelPi K R τ μ))
    (h_pop_round : ∀ (r : Fin R) (k : Fin K), Integrable
      (fun p ↦ loss p.2 (avgRoundSgd loss η w₀ μ r k p.1)) ((Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp_round : ∀ (r : Fin R) (k : Fin K) (i : Fin τ), Integrable
      (fun d' ↦ loss (d' i) (avgRoundSgd loss η w₀ μ r k d')) (Measure.pi fun _ : Fin τ ↦ μ))
    (hF_round : ∀ (r : Fin R) (k : Fin K), Integrable
      (fun d' ↦ F (avgRoundSgd loss η w₀ μ r k d')) (Measure.pi fun _ : Fin τ ↦ μ))
    (h_norm_int : ∀ (k : Fin K) (r : Fin R) (i : Fin τ), Integrable
      (fun p ↦ ‖gradient F (p.2 k r i)‖ *
        ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k r i) r k -
          flSgdClientModel loss η w₀ p.1 r k‖)
      ((ThreeLevelPi K R τ μ).prod (ThreeLevelPi K R τ μ))) :
    ∫ S, (samplePopulationRisk μ loss (flSgdOutput loss η w₀ S) -
        flEmpiricalRisk loss S (flSgdOutput loss η w₀ S)) ∂(ThreeLevelPi K R τ μ) ≤
      ((R * K ^ 2 : ℕ) : ℝ)⁻¹ * ∑ r : Fin R, ∑ k : Fin K,
        ∫ d', sampleGenError μ loss d' (avgRoundSgd loss η w₀ μ r k d')
          ∂(Measure.pi fun _ : Fin τ ↦ μ) +
      ∑ r : Fin R, (L * repairedMultiRoundCoeff η L r / ((K * (R * τ) * K : ℕ) : ℝ)) *
        ∑ i : Fin τ, ∑ k : Fin K,
          ∫ p, ‖gradient F (p.2 k r i)‖ *
            ‖flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k r i) r k -
              flSgdClientModel loss η w₀ p.1 r k‖
            ∂((ThreeLevelPi K R τ μ).prod (ThreeLevelPi K R τ μ)) :=
  th_multi_rounds hK hR hτ μ hBreg hSmooth hη w₀ h_pop h_emp hF_int h_innov h_avg_int
    h_pop_round h_emp_round hF_round h_norm_int

end MainTheorem

end Papers.arxiv_2304_12216
