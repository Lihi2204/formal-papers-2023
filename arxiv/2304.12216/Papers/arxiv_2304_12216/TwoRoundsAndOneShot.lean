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

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# General-R Decomposition, One-Shot Specialization, and Fubini Reductions for FL-SGD

This module proves the general-`R` and two-round (`R = 2`) Leave-One-Out Bregman decompositions of
the expected generalization error of FL-SGD, the repaired round-0 client Leave-One-Out identity
with the missing `1 / K` aggregation factor restored, the one-shot (`R = 1`) corollary, and the
causality and round-averaged SGD Fubini reductions for rounds `q ≤ r`.

## Main declarations

- `Papers.arxiv_2304_12216.flGenError_eq_decomp`: general-`R` decomposition of expected FL-SGD
  Bregman generalization error into round-0 client model differences and `q > 0` innovation
  differences.
- `Papers.arxiv_2304_12216.flGenError_twoRounds_eq_decomp`: `R = 2` specialization matching
  Lemma 2.
- `Papers.arxiv_2304_12216.round_zero_client_loo_eq` and
  `Papers.arxiv_2304_12216.termA_eq_div_K`: repaired round-0 Leave-One-Out identities restoring
  the factor `(K : ℝ)⁻¹` (and `((2 * K ^ 2 : ℕ) : ℝ)⁻¹` for `R = 2`).
- `Papers.arxiv_2304_12216.oneShot_flGenError_eq`: one-shot (`R = 1`) FL-SGD generalization
  error formula.
- `Papers.arxiv_2304_12216.round_q_lt_r_sub_eq_zero`,
  `Papers.arxiv_2304_12216.round_q_lt_r_eq_zero`: vanishing of `q < r` innovation differences.
- `Papers.arxiv_2304_12216.round_r_diag_eq_avgRoundSgd` and
  `Papers.arxiv_2304_12216.lemma_term_B2`: Fubini reduction of diagonal round-`r` innovation
  differences to `sampleGenError` of `avgRoundSgd`.

## Source correspondence

- `main.tex` (`arXiv:2304.12216v1`):
  - Section II-B: `oneShot_flGenError_eq`.
  - Section IV-A: `flGenError_twoRounds_eq_decomp`,
    `round_zero_client_loo_eq`, `termA_eq_div_K`, `lemma_term_B2`.
  - Section IV-B: `flGenError_eq_decomp`, `round_q_lt_r_eq_zero`,
    `round_r_diag_eq_avgRoundSgd`.

## Formalization Notes

- In Lemma 3, the aggregated difference
  `flSgdRoundAgg ... 0 - flSgdRoundAgg ... 0` carries a factor `(K : ℝ)⁻¹` omitted in the source;
  `round_zero_client_loo_eq` proves the exact identity with `(K : ℝ)⁻¹`, and `termA_eq_div_K`
  proves the resulting `((2 * K ^ 2 : ℕ) : ℝ)⁻¹` expression for `\label{expression-term-A}`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2304_12216

/-! ### Auxiliary algebra, integrability, and measure-preserving helpers -/

section Helpers

private lemma loss_eq_bregman {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {loss : E → E → ℝ} {F : E → ℝ} (hBreg : IsBregmanLoss loss F) :
    loss = fun z w ↦ bregmanDivergence F w z :=
  funext fun z ↦ funext fun w ↦ (isBregmanLoss_iff.mp hBreg).2.2 z w

private lemma integral_comp_measurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {φ : Ω₁ → Ω₂}
    (hφ : MeasurePreserving φ μ₁ μ₂) {g : Ω₂ → ℝ} (hg : AEStronglyMeasurable g μ₂) :
    ∫ x, g (φ x) ∂μ₁ = ∫ y, g y ∂μ₂ := by
  rw [← hφ.map_eq, integral_map hφ.aemeasurable (hφ.map_eq.symm ▸ hg)]

private lemma bregmanDivergence_sub_bregmanDivergence {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → ℝ} (hF : Differentiable ℝ F) (w w' z : E) :
    bregmanDivergence F w z - bregmanDivergence F w' z =
      (F w - F w') + ⟪gradient F z, w' - w⟫_ℝ := by
  have hgrad : HasFDerivAt F (innerSL ℝ (gradient F z)) z :=
    (hF z).hasGradientAt.hasFDerivAt
  rw [hgrad.bregmanDivergence_eq w, hgrad.bregmanDivergence_eq w']
  simp only [innerSL_apply_apply, inner_sub_right]
  ring

private lemma integrable_bregman_inner_prod_pi {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    {F : E → ℝ} (hF : Differentiable ℝ F) (alg : (Fin m → E) → E)
    (h_pop : Integrable
      (fun p : (Fin m → E) × E ↦ bregmanDivergence F (alg p.1) p.2)
      ((Measure.pi fun _ : Fin m ↦ μ).prod μ))
    (h_emp : ∀ i : Fin m,
      Integrable (fun d : Fin m → E ↦ bregmanDivergence F (alg d) (d i))
        (Measure.pi fun _ : Fin m ↦ μ))
    (hF_int : Integrable (fun d : Fin m → E ↦ F (alg d))
      (Measure.pi fun _ : Fin m ↦ μ))
    (i : Fin m) :
    Integrable
      (fun p : (Fin m → E) × (Fin m → E) ↦
        ⟪gradient F (p.2 i), alg (Function.update p.1 i (p.2 i)) - alg p.1⟫_ℝ)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) := by
  let ν := Measure.pi fun _ : Fin m ↦ μ
  have hφ : MeasurePreserving (fun p : (Fin m → E) × (Fin m → E) ↦ (p.1, p.2 i))
      (ν.prod ν) (ν.prod μ) :=
    (MeasurePreserving.id ν).prod (measurePreserving_eval (fun _ : Fin m ↦ μ) i)
  have h1 : Integrable
      (fun p : (Fin m → E) × (Fin m → E) ↦ bregmanDivergence F (alg p.1) (p.2 i))
      (ν.prod ν) :=
    hφ.integrable_comp_of_integrable h_pop
  have h2 : Integrable
      (fun p : (Fin m → E) × (Fin m → E) ↦
        bregmanDivergence F (alg (Function.update p.1 i (p.2 i))) (p.2 i))
      (ν.prod ν) := by
    have hupd := (measurePreserving_update_pi_prod μ i).integrable_comp_of_integrable (h_emp i)
    simpa only [Function.comp_def, Function.update_self] using hupd
  have hF1 := (measurePreserving_fst (μ := ν) (ν := ν)).integrable_comp_of_integrable hF_int
  have hF2 := (measurePreserving_update_pi_prod μ i).integrable_comp_of_integrable hF_int
  have h_eq :
      (fun p : (Fin m → E) × (Fin m → E) ↦
        ⟪gradient F (p.2 i), alg (Function.update p.1 i (p.2 i)) - alg p.1⟫_ℝ) =
      fun p : (Fin m → E) × (Fin m → E) ↦
        (bregmanDivergence F (alg p.1) (p.2 i) -
          bregmanDivergence F (alg (Function.update p.1 i (p.2 i))) (p.2 i)) -
        (F (alg p.1) - F (alg (Function.update p.1 i (p.2 i)))) := by
    ext p
    have hb := bregmanDivergence_sub_bregmanDivergence hF (alg p.1)
      (alg (Function.update p.1 i (p.2 i))) (p.2 i)
    linarith
  rw [h_eq]
  exact (h1.sub h2).sub (hF1.sub hF2)

private lemma flSgdOutput_replaceSample_sub_self {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    (S S' : Fin K → Fin R → Fin τ → Z) (k : Fin K) (r : Fin R) (i : Fin τ) :
    flSgdOutput loss η w₀ (replaceSample S S' k r i) - flSgdOutput loss η w₀ S =
      (K : ℝ)⁻¹ • ∑ q : Fin R, ∑ j : Fin K,
        (flSgdInnovation loss η w₀ S q j -
          flSgdInnovation loss η w₀ (replaceSample S S' k r i) q j) := by
  rw [flSgdOutput_eq_sub_sum_innovations, flSgdOutput_eq_sub_sum_innovations]
  rw [sub_sub_sub_cancel_left, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_sub_distrib]

private lemma flSgdInnovation_zero_sub_replaceSample {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    (hR : 0 < R) (S S' : Fin K → Fin R → Fin τ → Z) (k j : Fin K) (r : Fin R) (i : Fin τ) :
    flSgdInnovation loss η w₀ S ⟨0, hR⟩ j -
        flSgdInnovation loss η w₀ (replaceSample S S' k r i) ⟨0, hR⟩ j =
      if r = ⟨0, hR⟩ ∧ j = k then
        flSgdClientModel loss η w₀ (replaceSample S S' k ⟨0, hR⟩ i) ⟨0, hR⟩ k -
          flSgdClientModel loss η w₀ S ⟨0, hR⟩ k
      else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [flSgdClientModel_eq_sub_innovation, flSgdClientModel_eq_sub_innovation,
      flSgdRoundInit_zero, flSgdRoundInit_zero, sub_sub_sub_cancel_left]
  · by_cases hr : r = ⟨0, hR⟩
    · subst hr
      have hjk : j ≠ k := fun h' ↦ h ⟨rfl, h'⟩
      rw [flSgdInnovation_replaceSample_of_eq_ne_client rfl hjk, sub_self]
    · have hlt : (⟨0, hR⟩ : Fin R) < r :=
        lt_of_le_of_ne (Nat.zero_le r.1) (Ne.symm hr)
      rw [flSgdInnovation_replaceSample_of_lt hlt j, sub_self]

private lemma measurePreserving_project_round_block {K R τ : ℕ} {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (k : Fin K) (r : Fin R) :
    MeasurePreserving (fun S : Fin K → Fin R → Fin τ → Z ↦ S k r)
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)
      (Measure.pi fun _ : Fin τ ↦ μ) := by
  have h1 : MeasurePreserving (fun S : Fin K → Fin R → Fin τ → Z ↦ S k)
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)
      (Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ) :=
    measurePreserving_eval
      (fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ) k
  have h2 : MeasurePreserving (fun T : Fin R → Fin τ → Z ↦ T r)
      (Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)
      (Measure.pi fun _ : Fin τ ↦ μ) :=
    measurePreserving_eval (fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ) r
  exact h2.comp h1

private lemma flSgdInnovation_sub_replaceSample_eq_localSgdRun {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    (S S' : Fin K → Fin R → Fin τ → Z) (k : Fin K) (r : Fin R) (i : Fin τ) :
    flSgdInnovation loss η w₀ S r k -
        flSgdInnovation loss η w₀ (replaceSample S S' k r i) r k =
      localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k)
          (Function.update (S k r) i (S' k r i)) -
        localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k) (S k r) := by
  have h1 : flSgdInnovation loss η w₀ S r k =
      flSgdRoundInit loss η w₀ S r k -
        localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k) (S k r) := by
    have hm := flSgdClientModel_eq_sub_innovation loss η w₀ S r k
    rw [flSgdClientModel_def] at hm
    exact eq_sub_of_add_eq (add_eq_of_eq_sub' hm)
  have h2 : flSgdInnovation loss η w₀ (replaceSample S S' k r i) r k =
      flSgdRoundInit loss η w₀ S r k -
        localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k)
          (Function.update (S k r) i (S' k r i)) := by
    have hm := flSgdClientModel_eq_sub_innovation loss η w₀ (replaceSample S S' k r i) r k
    rw [flSgdClientModel_def, flSgdRoundInit_replaceSample_of_le le_rfl k,
      replaceSample_self_round] at hm
    exact eq_sub_of_add_eq (add_eq_of_eq_sub' hm)
  rw [h1, h2]
  abel

private def replaceSlice {K R τ : ℕ} {Z : Type*} (S : Fin K → Fin R → Fin τ → Z)
    (k : Fin K) (r : Fin R) (d : Fin τ → Z) : Fin K → Fin R → Fin τ → Z :=
  Function.update S k (Function.update (S k) r d)

private lemma replaceSlice_self {K R τ : ℕ} {Z : Type*} (S : Fin K → Fin R → Fin τ → Z)
    (k : Fin K) (r : Fin R) (d : Fin τ → Z) :
    replaceSlice S k r d k r = d := by
  simp [replaceSlice]

private lemma replaceSlice_round_of_ne {K R τ : ℕ} {Z : Type*} (S : Fin K → Fin R → Fin τ → Z)
    (k j : Fin K) {q r : Fin R} (hq : q ≠ r) (d : Fin τ → Z) :
    replaceSlice S k r d j q = S j q := by
  by_cases hj : j = k
  · subst hj
    simp [replaceSlice, Function.update_of_ne hq]
  · simp [replaceSlice, hj]

private lemma flSgdRoundInit_nat_replaceSlice_eq {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    (S : Fin K → Fin R → Fin τ → Z) (k : Fin K) (r : Fin R) (d : Fin τ → Z)
    (n : ℕ) (hn : n < R) (hnr : n ≤ r.1) (j : Fin K) :
    flSgdRoundInit loss η w₀ (replaceSlice S k r d) ⟨n, hn⟩ j =
      flSgdRoundInit loss η w₀ S ⟨n, hn⟩ j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have hn' : n < R := Nat.lt_of_succ_lt hn
    have hnr' : n ≤ r.1 := Nat.le_of_succ_le hnr
    have hstep_ne : (⟨n, hn'⟩ : Fin R) ≠ r := by
      intro heq
      have hval : n = r.1 := congrArg Fin.val heq
      omega
    have hpos : 0 < (⟨n + 1, hn⟩ : Fin R).1 := Nat.succ_pos n
    rw [flSgdRoundInit_of_pos loss η w₀ (replaceSlice S k r d) hpos j,
      flSgdRoundInit_of_pos loss η w₀ S hpos j]
    simp only [Nat.succ_sub_one, flSgdRoundAgg_def, flSgdClientModel_def]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ih hn' hnr' u, replaceSlice_round_of_ne S k u hstep_ne d]

private lemma flSgdRoundInit_replaceSlice_eq {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    (S : Fin K → Fin R → Fin τ → Z) (k : Fin K) (r : Fin R) (d : Fin τ → Z) :
    flSgdRoundInit loss η w₀ (replaceSlice S k r d) r k =
      flSgdRoundInit loss η w₀ S r k :=
  flSgdRoundInit_nat_replaceSlice_eq loss η w₀ S k r d r.1 r.isLt le_rfl k

private lemma measurePreserving_update_pi_single {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (a : ι) :
    MeasurePreserving (fun p : (ι → α) × α ↦ Function.update p.1 a p.2)
      ((Measure.pi fun _ : ι ↦ ν).prod ν) (Measure.pi fun _ : ι ↦ ν) := by
  refine ⟨measurable_update', (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre :
      (fun p : (ι → α) × α ↦ Function.update p.1 a p.2) ⁻¹' Set.univ.pi s =
        (Set.univ.pi (Function.update s a Set.univ)) ×ˢ s a := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Function.update_apply]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, by simpa using h a⟩
      split_ifs with hja
      · exact Set.mem_univ _
      · have hj := h j
        simpa [hja] using hj
    · rintro ⟨h1, h2⟩ j
      split_ifs with hja
      · subst hja
        exact h2
      · have hj := h1 j
        simpa [hja] using hj
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hmul :
      (∏ j : ι, ν (Function.update s a Set.univ j)) =
        ν (Function.update s a Set.univ a) *
          ∏ j ∈ Finset.univ.erase a, ν (Function.update s a Set.univ j) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ ν (Function.update s a Set.univ j))
      (Finset.mem_univ a)).symm
  rw [hmul, Function.update_self, measure_univ, one_mul]
  have herase :
      (∏ j ∈ Finset.univ.erase a, ν (Function.update s a Set.univ j)) =
        ∏ j ∈ Finset.univ.erase a, ν (s j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase, mul_comm, Finset.mul_prod_erase Finset.univ (fun j ↦ ν (s j)) (Finset.mem_univ a)]

private lemma measurePreserving_curry_symm_aux (ι κ Z : Type*) [Fintype ι] [Fintype κ]
    [MeasurableSpace Z] (μ : Measure Z) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ Z).symm
      (Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ μ)
      (Measure.pi fun _ : ι × κ ↦ μ) where
  measurable := (MeasurableEquiv.curry ι κ Z).symm.measurable
  map_eq := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [(MeasurableEquiv.curry ι κ Z).symm.map_apply]
    have hpre : (MeasurableEquiv.curry ι κ Z).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : ι ↦ Set.univ.pi (fun j : κ ↦ s (i, j))) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun h i j ↦ h (i, j), fun h ⟨i, j⟩ ↦ h i j⟩
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : ι × κ ↦ μ (s p))).symm

private lemma measurePreserving_replaceSlice {K R τ : ℕ} {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (k : Fin K) (r : Fin R) :
    MeasurePreserving
      (fun p : (Fin K → Fin R → Fin τ → Z) × (Fin τ → Z) ↦ replaceSlice p.1 k r p.2)
      ((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
        (Measure.pi fun _ : Fin τ ↦ μ))
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ) := by
  let μ_τ := Measure.pi fun _ : Fin τ ↦ μ
  let μ3 := Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ μ_τ
  let e := (MeasurableEquiv.curry (Fin K) (Fin R) (Fin τ → Z)).symm
  have he : MeasurePreserving e μ3 (Measure.pi fun _ : Fin K × Fin R ↦ μ_τ) :=
    measurePreserving_curry_symm_aux (Fin K) (Fin R) (Fin τ → Z) μ_τ
  have hupd := measurePreserving_update_pi_single μ_τ (k, r)
  have hcomp :
      MeasurePreserving
        (fun p : (Fin K → Fin R → Fin τ → Z) × (Fin τ → Z) ↦
          e.symm (Function.update (e p.1) (k, r) p.2))
        (μ3.prod μ_τ) μ3 :=
    he.symm.comp (hupd.comp (he.prod (MeasurePreserving.id μ_τ)))
  have hmeas : Measurable
      (fun p : (Fin K → Fin R → Fin τ → Z) × (Fin τ → Z) ↦ replaceSlice p.1 k r p.2) := by
    have h1 : Measurable
        (fun p : (Fin K → Fin R → Fin τ → Z) × (Fin τ → Z) ↦ (p.1 k, p.2)) :=
      ((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd
    have h2 : Measurable
        (fun p : (Fin K → Fin R → Fin τ → Z) × (Fin τ → Z) ↦
          (p.1, Function.update (p.1 k) r p.2)) :=
      measurable_fst.prodMk (measurable_update'.comp h1)
    exact measurable_update'.comp h2
  refine hcomp.congr hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
  ext j q t
  rcases eq_or_ne j k with rfl | hjk
  · rcases eq_or_ne q r with rfl | hqr
    · simp [e, replaceSlice]
    · simp [e, replaceSlice, hqr]
  · simp [e, replaceSlice, hjk]

private lemma measurePreserving_replaceSlicePair {K R τ : ℕ} {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (k : Fin K) (r : Fin R) :
    MeasurePreserving
      (fun q : ((Fin K → Fin R → Fin τ → Z) × (Fin K → Fin R → Fin τ → Z)) ×
          ((Fin τ → Z) × (Fin τ → Z)) ↦
        (replaceSlice q.1.1 k r q.2.1, replaceSlice q.1.2 k r q.2.2))
      (((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)).prod
        ((Measure.pi fun _ : Fin τ ↦ μ).prod (Measure.pi fun _ : Fin τ ↦ μ)))
      ((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)) := by
  let μ_τ := Measure.pi fun _ : Fin τ ↦ μ
  let μ3 := Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ μ_τ
  have h1 := measurePreserving_prodAssoc μ3 μ3 (μ_τ.prod μ_τ)
  have h2 := (MeasurePreserving.id μ3).prod
    (measurePreserving_prodAssoc μ3 μ_τ μ_τ).symm
  have h3 := (MeasurePreserving.id μ3).prod
    ((Measure.measurePreserving_swap (μ := μ3) (ν := μ_τ)).prod (MeasurePreserving.id μ_τ))
  have h4 := (MeasurePreserving.id μ3).prod
    (measurePreserving_prodAssoc μ_τ μ3 μ_τ)
  have h5 := (measurePreserving_prodAssoc μ3 μ_τ (μ3.prod μ_τ)).symm
  have hswap :
      MeasurePreserving
        (fun q : ((Fin K → Fin R → Fin τ → Z) × (Fin K → Fin R → Fin τ → Z)) ×
            ((Fin τ → Z) × (Fin τ → Z)) ↦
          ((q.1.1, q.2.1), (q.1.2, q.2.2)))
        ((μ3.prod μ3).prod (μ_τ.prod μ_τ))
        ((μ3.prod μ_τ).prod (μ3.prod μ_τ)) :=
    h5.comp (h4.comp (h3.comp (h2.comp h1)))
  have hslice := measurePreserving_replaceSlice (τ := τ) μ k r
  exact (hslice.prod hslice).comp hswap

end Helpers

/-! ### General-R and Two-Round FL-SGD Decompositions -/

section Decompositions

/-- **General-`R` Bregman Leave-One-Out decomposition**: for `0 < K`,
`0 < R`, `0 < τ`, and a Bregman divergence loss `loss` generated by `F`, the expected FL-SGD
generalization error splits into a round-0 client model difference sum and a `q > 0` innovation
difference sum. -/
theorem flGenError_eq_decomp {K R τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hK : 0 < K) (hR : 0 < R) (hτ : 0 < τ)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {loss : E → E → ℝ} {F : E → ℝ} (hBreg : IsBregmanLoss loss F)
    (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    (h_pop : Integrable
      (fun p : (Fin K → Fin R → Fin τ → E) × E ↦ loss p.2 (flSgdOutput loss η w₀ p.1))
      ((Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp : ∀ (k : Fin K) (r : Fin R) (t : Fin τ),
      Integrable
        (fun s : Fin K → Fin R → Fin τ → E ↦ loss (s k r t) (flSgdOutput loss η w₀ s))
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ))
    (hF_int : Integrable
      (fun s : Fin K → Fin R → Fin τ → E ↦ F (flSgdOutput loss η w₀ s))
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ))
    (h_innov : ∀ (k j : Fin K) (r q : Fin R) (i : Fin τ),
      Integrable
        (fun p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E) ↦
          ⟪gradient F (p.2 k r i),
            flSgdInnovation loss η w₀ p.1 q j -
              flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ)
        ((Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
          (Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ))) :
    ∫ S : Fin K → Fin R → Fin τ → E,
        (samplePopulationRisk μ loss (flSgdOutput loss η w₀ S) -
          flEmpiricalRisk loss S (flSgdOutput loss η w₀ S))
      ∂(Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ) =
      ((K * (R * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin τ,
        ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
          ⟪gradient F (p.2 k ⟨0, hR⟩ i),
            flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ k -
              flSgdClientModel loss η w₀ p.1 ⟨0, hR⟩ k⟫_ℝ
        ∂((Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
          (Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)) +
      ((K * (R * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ j : Fin K, ∑ r : Fin R, ∑ i : Fin τ,
        ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ 0 < q.1),
          ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
            ⟪gradient F (p.2 k r i),
              flSgdInnovation loss η w₀ p.1 q j -
                flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ
          ∂((Measure.pi fun _ : Fin K ↦
              Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
            (Measure.pi fun _ : Fin K ↦
              Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)) := by
  let μ3 := Measure.pi fun _ : Fin K ↦
    Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ
  have hloss := loss_eq_bregman hBreg
  have hF_cd : ContDiff ℝ 1 F := (isBregmanLoss_iff.mp hBreg).1
  have h_pop' : Integrable
      (fun p : (Fin K → Fin R → Fin τ → E) × E ↦
        bregmanDivergence F (flSgdOutput loss η w₀ p.1) p.2)
      (μ3.prod μ) := by
    have heq :
        (fun p : (Fin K → Fin R → Fin τ → E) × E ↦
          bregmanDivergence F (flSgdOutput loss η w₀ p.1) p.2) =
        fun p ↦ loss p.2 (flSgdOutput loss η w₀ p.1) := by
      ext p
      rw [hloss]
    rw [heq]
    exact h_pop
  have h_emp' : ∀ (k : Fin K) (r : Fin R) (t : Fin τ),
      Integrable
        (fun s : Fin K → Fin R → Fin τ → E ↦
          bregmanDivergence F (flSgdOutput loss η w₀ s) (s k r t))
        μ3 := by
    intro k r t
    have heq :
        (fun s : Fin K → Fin R → Fin τ → E ↦
          bregmanDivergence F (flSgdOutput loss η w₀ s) (s k r t)) =
        fun s ↦ loss (s k r t) (flSgdOutput loss η w₀ s) := by
      ext s
      rw [hloss]
    rw [heq]
    exact h_emp k r t
  have hloo := expected_threeLevel_bregman_gen_eq hK hR hτ μ F hF_cd
    (flSgdOutput loss η w₀) h_pop' h_emp' hF_int
  have hlhs :
      ∫ S : Fin K → Fin R → Fin τ → E,
          (samplePopulationRisk μ loss (flSgdOutput loss η w₀ S) -
            flEmpiricalRisk loss S (flSgdOutput loss η w₀ S)) ∂μ3 =
        ∫ s : Fin K → Fin R → Fin τ → E,
          (samplePopulationRisk μ (fun z w ↦ bregmanDivergence F w z) (flSgdOutput loss η w₀ s) -
            ((K * (R * τ) : ℕ) : ℝ)⁻¹ *
              ∑ k : Fin K, ∑ r : Fin R, ∑ t : Fin τ,
                bregmanDivergence F (flSgdOutput loss η w₀ s) (s k r t)) ∂μ3 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
    dsimp only
    rw [flEmpiricalRisk_apply, hloss]
  rw [hlhs, hloo]
  have hsplit : ∀ (k : Fin K) (r : Fin R) (i : Fin τ),
      ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
        ⟪gradient F (p.2 k r i),
          flSgdOutput loss η w₀ (Function.update p.1 k
            (Function.update (p.1 k) r (Function.update (p.1 k r) i (p.2 k r i)))) -
            flSgdOutput loss η w₀ p.1⟫_ℝ ∂(μ3.prod μ3) =
      (K : ℝ)⁻¹ *
        ((∑ j : Fin K,
            ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
              ⟪gradient F (p.2 k r i),
                flSgdInnovation loss η w₀ p.1 ⟨0, hR⟩ j -
                  flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) ⟨0, hR⟩ j⟫_ℝ
              ∂(μ3.prod μ3)) +
          ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ 0 < q.1), ∑ j : Fin K,
            ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
              ⟪gradient F (p.2 k r i),
                flSgdInnovation loss η w₀ p.1 q j -
                  flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ
              ∂(μ3.prod μ3)) := by
    intro k r i
    have hpt :
        (fun p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E) ↦
          ⟪gradient F (p.2 k r i),
            flSgdOutput loss η w₀ (Function.update p.1 k
              (Function.update (p.1 k) r (Function.update (p.1 k r) i (p.2 k r i)))) -
              flSgdOutput loss η w₀ p.1⟫_ℝ) =
        fun p ↦
          (K : ℝ)⁻¹ * ∑ q : Fin R, ∑ j : Fin K,
            ⟪gradient F (p.2 k r i),
              flSgdInnovation loss η w₀ p.1 q j -
                flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ := by
      ext p
      rw [← replaceSample_def, flSgdOutput_replaceSample_sub_self, inner_smul_right,
        inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_sum]
    rw [hpt, integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun q _ ↦
      integrable_finsetSum _ fun j _ ↦ h_innov k j r q i]
    rw [Finset.sum_congr rfl fun q _ ↦
      integral_finsetSum _ fun j _ ↦ h_innov k j r q i]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hR⟩ : Fin R))]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q
    simp [Fin.ext_iff, Nat.pos_iff_ne_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun i _ ↦ hsplit k r i]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [mul_add, mul_add, ← mul_assoc]
  have hterm1 :
      ∑ k : Fin K, ∑ r : Fin R, ∑ i : Fin τ, ∑ j : Fin K,
        ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
          ⟪gradient F (p.2 k r i),
            flSgdInnovation loss η w₀ p.1 ⟨0, hR⟩ j -
              flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) ⟨0, hR⟩ j⟫_ℝ
        ∂(μ3.prod μ3) =
      ∑ k : Fin K, ∑ i : Fin τ,
        ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
          ⟪gradient F (p.2 k ⟨0, hR⟩ i),
            flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ k -
              flSgdClientModel loss η w₀ p.1 ⟨0, hR⟩ k⟫_ℝ
        ∂(μ3.prod μ3) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem (⟨0, hR⟩ : Fin R) (Finset.mem_univ _)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only
        rw [flSgdInnovation_zero_sub_replaceSample, ite_eq_left ⟨rfl, rfl⟩]
      · intro j _ hjk
        have h0 : ∀ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
            ⟪gradient F (p.2 k ⟨0, hR⟩ i),
              flSgdInnovation loss η w₀ p.1 ⟨0, hR⟩ j -
                flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ j⟫_ℝ = 0 := by
          intro p
          rw [flSgdInnovation_zero_sub_replaceSample,
            ite_eq_right (fun h ↦ hjk h.2), inner_zero_right]
        simp_rw [h0, MeasureTheory.integral_zero]
    · intro r _ hr
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : ∀ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
          ⟪gradient F (p.2 k r i),
            flSgdInnovation loss η w₀ p.1 ⟨0, hR⟩ j -
              flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) ⟨0, hR⟩ j⟫_ℝ = 0 := by
        intro p
        rw [flSgdInnovation_zero_sub_replaceSample,
          ite_eq_right (fun h ↦ hr h.1), inner_zero_right]
      simp_rw [h0, MeasureTheory.integral_zero]
  have hterm2 :
      ∑ k : Fin K, ∑ r : Fin R, ∑ i : Fin τ,
        ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ 0 < q.1), ∑ j : Fin K,
          ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
            ⟪gradient F (p.2 k r i),
              flSgdInnovation loss η w₀ p.1 q j -
                flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ
          ∂(μ3.prod μ3) =
      ∑ k : Fin K, ∑ j : Fin K, ∑ r : Fin R, ∑ i : Fin τ,
        ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ 0 < q.1),
          ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
            ⟪gradient F (p.2 k r i),
              flSgdInnovation loss η w₀ p.1 q j -
                flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ
          ∂(μ3.prod μ3) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      ∑ r : Fin R, ∑ i : Fin τ,
          ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ 0 < q.1), ∑ j : Fin K,
            ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
              ⟪gradient F (p.2 k r i),
                flSgdInnovation loss η w₀ p.1 q j -
                  flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ
            ∂(μ3.prod μ3)
          = ∑ r : Fin R, ∑ i : Fin τ, ∑ j : Fin K,
              ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ 0 < q.1),
                ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
                  ⟪gradient F (p.2 k r i),
                    flSgdInnovation loss η w₀ p.1 q j -
                      flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ
                ∂(μ3.prod μ3) := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              exact Finset.sum_comm
      _ = ∑ r : Fin R, ∑ j : Fin K, ∑ i : Fin τ,
              ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ 0 < q.1),
                ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
                  ⟪gradient F (p.2 k r i),
                    flSgdInnovation loss η w₀ p.1 q j -
                      flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ
                ∂(μ3.prod μ3) := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ j : Fin K, ∑ r : Fin R, ∑ i : Fin τ,
              ∑ q ∈ Finset.univ.filter (fun q : Fin R ↦ 0 < q.1),
                ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
                  ⟪gradient F (p.2 k r i),
                    flSgdInnovation loss η w₀ p.1 q j -
                      flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ
                ∂(μ3.prod μ3) := Finset.sum_comm
  rw [hterm1, hterm2]
  ring

/-- **Two-round (`R = 2`) Bregman Leave-One-Out decomposition**: expresses the expected FL-SGD
Bregman generalization error in terms of round-0 aggregated model differences and step-expanded
round-1 gradient differences. -/
theorem flGenError_twoRounds_eq_decomp {K τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hK : 0 < K) (hτ : 0 < τ)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {loss : E → E → ℝ} {F : E → ℝ} (hBreg : IsBregmanLoss loss F)
    (η : Fin 2 → Fin τ → ℝ) (w₀ : Fin K → E)
    (h_pop : Integrable
      (fun p : (Fin K → Fin 2 → Fin τ → E) × E ↦ loss p.2 (flSgdOutput loss η w₀ p.1))
      ((Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp : ∀ (k : Fin K) (r : Fin 2) (t : Fin τ),
      Integrable
        (fun s : Fin K → Fin 2 → Fin τ → E ↦ loss (s k r t) (flSgdOutput loss η w₀ s))
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ))
    (hF_int : Integrable
      (fun s : Fin K → Fin 2 → Fin τ → E ↦ F (flSgdOutput loss η w₀ s))
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ))
    (h_round0 : ∀ (k : Fin K) (i : Fin τ),
      Integrable
        (fun p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E) ↦
          ⟪gradient F (p.2 k 0 i),
            flSgdRoundAgg loss η w₀ (replaceSample p.1 p.2 k 0 i) 0 -
              flSgdRoundAgg loss η w₀ p.1 0⟫_ℝ)
        ((Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
          (Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ)))
    (h_step : ∀ (k j : Fin K) (r : Fin 2) (i t : Fin τ),
      Integrable
        (fun p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E) ↦
          ⟪gradient F (p.2 k r i),
            η 1 t • (gradient (loss (p.1 j 1 t)) (flSgdClientIter loss η w₀ p.1 1 j t.castSucc) -
              gradient (loss ((replaceSample p.1 p.2 k r i) j 1 t))
                (flSgdClientIter loss η w₀ (replaceSample p.1 p.2 k r i) 1 j t.castSucc))⟫_ℝ)
        ((Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
          (Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ))) :
    ∫ S : Fin K → Fin 2 → Fin τ → E,
        (samplePopulationRisk μ loss (flSgdOutput loss η w₀ S) -
          flEmpiricalRisk loss S (flSgdOutput loss η w₀ S))
      ∂(Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ) =
      ((K * (2 * τ) : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin τ,
        ∫ p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E),
          ⟪gradient F (p.2 k 0 i),
            flSgdRoundAgg loss η w₀ (replaceSample p.1 p.2 k 0 i) 0 -
              flSgdRoundAgg loss η w₀ p.1 0⟫_ℝ
        ∂((Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
          (Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ)) +
      ((K * (2 * τ) : ℕ) : ℝ)⁻¹ * (K : ℝ)⁻¹ * ∑ k : Fin K, ∑ j : Fin K, ∑ r : Fin 2, ∑ i : Fin τ,
        ∑ t : Fin τ,
          ∫ p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E),
            ⟪gradient F (p.2 k r i),
              η 1 t •
                (gradient (loss (p.1 j 1 t)) (flSgdClientIter loss η w₀ p.1 1 j t.castSucc) -
                  gradient (loss ((replaceSample p.1 p.2 k r i) j 1 t))
                    (flSgdClientIter loss η w₀ (replaceSample p.1 p.2 k r i) 1 j t.castSucc))⟫_ℝ
          ∂((Measure.pi fun _ : Fin K ↦
              Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
            (Measure.pi fun _ : Fin K ↦
              Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ)) := by
  let μ3 := Measure.pi fun _ : Fin K ↦
    Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ
  have h_innov : ∀ (k j : Fin K) (r q : Fin 2) (i : Fin τ),
      Integrable
        (fun p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E) ↦
          ⟪gradient F (p.2 k r i),
            flSgdInnovation loss η w₀ p.1 q j -
              flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ)
        (μ3.prod μ3) := by
    intro k j r q i
    fin_cases q
    · dsimp only
      by_cases hcond : r = 0 ∧ j = k
      · rcases hcond with ⟨hr0, hjk⟩
        subst r
        subst j
        have h_eq :
            (fun p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E) ↦
              ⟪gradient F (p.2 k 0 i),
                flSgdInnovation loss η w₀ p.1 ⟨0, two_pos⟩ k -
                  flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k 0 i)
                    ⟨0, two_pos⟩ k⟫_ℝ) =
            fun p ↦
              (K : ℝ) * ⟪gradient F (p.2 k 0 i),
                flSgdRoundAgg loss η w₀ (replaceSample p.1 p.2 k 0 i) 0 -
                  flSgdRoundAgg loss η w₀ p.1 0⟫_ℝ := by
          ext p
          rw [flSgdInnovation_zero_sub_replaceSample (hR := two_pos), ite_eq_left ⟨rfl, rfl⟩,
            flSgdRoundAgg_replaceSample_sub_self, inner_smul_right,
            mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hK.ne')]
          rfl
        rw [h_eq]
        exact (h_round0 k i).const_mul (K : ℝ)
      · have h0 :
            (fun p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E) ↦
              ⟪gradient F (p.2 k r i),
                flSgdInnovation loss η w₀ p.1 ⟨0, two_pos⟩ j -
                  flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i)
                    ⟨0, two_pos⟩ j⟫_ℝ) = 0 := by
          ext p
          dsimp only [Pi.zero_apply]
          have hcond' : ¬(r = ⟨0, two_pos⟩ ∧ j = k) := hcond
          rw [flSgdInnovation_zero_sub_replaceSample (hR := two_pos),
            ite_eq_right hcond', inner_zero_right]
        rw [h0]
        exact integrable_zero _ _ _
    · dsimp only
      have h_eq :
          (fun p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E) ↦
            ⟪gradient F (p.2 k r i),
              flSgdInnovation loss η w₀ p.1 ⟨1, Nat.one_lt_two⟩ j -
                flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i)
                  ⟨1, Nat.one_lt_two⟩ j⟫_ℝ) =
          fun p ↦ ∑ t : Fin τ,
            ⟪gradient F (p.2 k r i),
              η 1 t •
                (gradient (loss (p.1 j 1 t)) (flSgdClientIter loss η w₀ p.1 1 j t.castSucc) -
                  gradient (loss ((replaceSample p.1 p.2 k r i) j 1 t))
                    (flSgdClientIter loss η w₀
                      (replaceSample p.1 p.2 k r i) 1 j t.castSucc))⟫_ℝ := by
        ext p
        have h1eq : (⟨1, Nat.one_lt_two⟩ : Fin 2) = 1 := rfl
        rw [h1eq, flSgdInnovation_def, flSgdInnovation_def, ← Finset.sum_sub_distrib, inner_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← smul_sub]
      rw [h_eq]
      exact integrable_finsetSum _ fun t _ ↦ h_step k j r i t
  rw [flGenError_eq_decomp hK two_pos hτ μ hBreg η w₀ h_pop h_emp hF_int h_innov]
  congr 1
  · have hagg : ∀ (k : Fin K) (i : Fin τ),
        (K : ℝ)⁻¹ *
          ∫ p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E),
            ⟪gradient F (p.2 k 0 i),
              flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k 0 i) 0 k -
                flSgdClientModel loss η w₀ p.1 0 k⟫_ℝ ∂(μ3.prod μ3) =
          ∫ p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E),
            ⟪gradient F (p.2 k 0 i),
              flSgdRoundAgg loss η w₀ (replaceSample p.1 p.2 k 0 i) 0 -
                flSgdRoundAgg loss η w₀ p.1 0⟫_ℝ ∂(μ3.prod μ3) := by
      intro k i
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [flSgdRoundAgg_replaceSample_sub_self, inner_smul_right]
    rw [mul_assoc]
    congr 1
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ hagg k i
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hfilt : Finset.univ.filter (fun q : Fin 2 ↦ 0 < q.1) = {1} := by
      decide
    rw [hfilt, Finset.sum_singleton]
    have h_eq :
        (fun p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E) ↦
          ⟪gradient F (p.2 k r i),
            flSgdInnovation loss η w₀ p.1 1 j -
              flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) 1 j⟫_ℝ) =
        fun p ↦ ∑ t : Fin τ,
          ⟪gradient F (p.2 k r i),
            η 1 t •
              (gradient (loss (p.1 j 1 t)) (flSgdClientIter loss η w₀ p.1 1 j t.castSucc) -
                gradient (loss ((replaceSample p.1 p.2 k r i) j 1 t))
                  (flSgdClientIter loss η w₀ (replaceSample p.1 p.2 k r i) 1 j t.castSucc))⟫_ℝ := by
      ext p
      rw [flSgdInnovation_def, flSgdInnovation_def, ← Finset.sum_sub_distrib, inner_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← smul_sub]
    rw [h_eq]
    exact integral_finsetSum _ fun t _ ↦ h_step k j r i t

end Decompositions

/-! ### Round-0 Leave-One-Out Identities and One-Shot Specialization -/

section RoundZeroAndOneShot

private lemma round_zero_clientModel_loo_eq {K R τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hR : 0 < R) (hτ : 0 < τ)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {loss : E → E → ℝ} {F : E → ℝ} (hBreg : IsBregmanLoss loss F)
    (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E) (k : Fin K)
    (h_pop : Integrable
      (fun p : (Fin τ → E) × E ↦ loss p.2 (localSgdRun loss (η ⟨0, hR⟩) (w₀ k) p.1))
      ((Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp : ∀ i : Fin τ,
      Integrable (fun d : Fin τ → E ↦ loss (d i) (localSgdRun loss (η ⟨0, hR⟩) (w₀ k) d))
        (Measure.pi fun _ : Fin τ ↦ μ))
    (hF_int : Integrable (fun d : Fin τ → E ↦ F (localSgdRun loss (η ⟨0, hR⟩) (w₀ k) d))
      (Measure.pi fun _ : Fin τ ↦ μ)) :
    (τ : ℝ)⁻¹ * ∑ i : Fin τ,
      ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
        ⟪gradient F (p.2 k ⟨0, hR⟩ i),
          flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ k -
            flSgdClientModel loss η w₀ p.1 ⟨0, hR⟩ k⟫_ℝ
      ∂((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)) =
      ∫ d : Fin τ → E, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ ⟨0, hR⟩ k d)
        ∂(Measure.pi fun _ : Fin τ ↦ μ) := by
  let μ_τ := Measure.pi fun _ : Fin τ ↦ μ
  let μ3 := Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ μ_τ
  let alg₀ : (Fin τ → E) → E := localSgdRun loss (η ⟨0, hR⟩) (w₀ k)
  let proj : (Fin K → Fin R → Fin τ → E) → (Fin τ → E) := fun S ↦ S k ⟨0, hR⟩
  have hproj : MeasurePreserving proj μ3 μ_τ :=
    measurePreserving_project_round_block μ k ⟨0, hR⟩
  have hloss := loss_eq_bregman hBreg
  have hF_cd : ContDiff ℝ 1 F := (isBregmanLoss_iff.mp hBreg).1
  have hF_diff : Differentiable ℝ F := hF_cd.differentiable one_ne_zero
  have h_pop' : Integrable (fun p : (Fin τ → E) × E ↦ bregmanDivergence F (alg₀ p.1) p.2)
      (μ_τ.prod μ) := by
    have heq : (fun p : (Fin τ → E) × E ↦ bregmanDivergence F (alg₀ p.1) p.2) =
        fun p ↦ loss p.2 (localSgdRun loss (η ⟨0, hR⟩) (w₀ k) p.1) := by
      ext p
      dsimp only [alg₀]
      rw [hloss]
    rw [heq]
    exact h_pop
  have h_emp' : ∀ i : Fin τ,
      Integrable (fun d : Fin τ → E ↦ bregmanDivergence F (alg₀ d) (d i)) μ_τ := by
    intro i
    have heq : (fun d : Fin τ → E ↦ bregmanDivergence F (alg₀ d) (d i)) =
        fun d ↦ loss (d i) (localSgdRun loss (η ⟨0, hR⟩) (w₀ k) d) := by
      ext d
      dsimp only [alg₀]
      rw [hloss]
    rw [heq]
    exact h_emp i
  have hterm : ∀ i : Fin τ,
      ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
        ⟪gradient F (p.2 k ⟨0, hR⟩ i),
          flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ k -
            flSgdClientModel loss η w₀ p.1 ⟨0, hR⟩ k⟫_ℝ ∂(μ3.prod μ3) =
      ∫ q : (Fin τ → E) × (Fin τ → E),
        ⟪gradient F (q.2 i), alg₀ (Function.update q.1 i (q.2 i)) - alg₀ q.1⟫_ℝ
        ∂(μ_τ.prod μ_τ) := by
    intro i
    have hint := integrable_bregman_inner_prod_pi μ hF_diff alg₀ h_pop' h_emp' hF_int i
    have hcomp := integral_comp_measurePreserving (hproj.prod hproj) hint.aestronglyMeasurable
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def, Prod.map, proj, alg₀]
    rw [flSgdClientModel_def, flSgdClientModel_def, flSgdRoundInit_zero, flSgdRoundInit_zero,
      replaceSample_self_round]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  have hloo := expected_sampleGenError_eq_leaveOneOut_bregman hτ μ F hF_cd alg₀
    h_pop' h_emp' hF_int
  rw [← hloo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun d ↦ ?_)
  dsimp only [alg₀]
  rw [avgRoundSgd_zero, hloss]

/-- **Repaired round-0 Leave-One-Out identity**: for every client `k`,
averaging over round-0 sample replacements yields `(K : ℝ)⁻¹` times the expected generalization
error of `avgRoundSgd` (equivalently `localSgdRun`) on client `k`'s round-0 dataset. -/
theorem round_zero_client_loo_eq {K R τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hR : 0 < R) (hτ : 0 < τ)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {loss : E → E → ℝ} {F : E → ℝ} (hBreg : IsBregmanLoss loss F)
    (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E) (k : Fin K)
    (h_pop : Integrable
      (fun p : (Fin τ → E) × E ↦ loss p.2 (localSgdRun loss (η ⟨0, hR⟩) (w₀ k) p.1))
      ((Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp : ∀ i : Fin τ,
      Integrable (fun d : Fin τ → E ↦ loss (d i) (localSgdRun loss (η ⟨0, hR⟩) (w₀ k) d))
        (Measure.pi fun _ : Fin τ ↦ μ))
    (hF_int : Integrable (fun d : Fin τ → E ↦ F (localSgdRun loss (η ⟨0, hR⟩) (w₀ k) d))
      (Measure.pi fun _ : Fin τ ↦ μ)) :
    (τ : ℝ)⁻¹ * ∑ i : Fin τ,
      ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
        ⟪gradient F (p.2 k ⟨0, hR⟩ i),
          flSgdRoundAgg loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ -
            flSgdRoundAgg loss η w₀ p.1 ⟨0, hR⟩⟫_ℝ
      ∂((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)) =
      (K : ℝ)⁻¹ *
        ∫ d : Fin τ → E, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ ⟨0, hR⟩ k d)
          ∂(Measure.pi fun _ : Fin τ ↦ μ) := by
  let μ3 := Measure.pi fun _ : Fin K ↦
    Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ
  have hagg : ∀ i : Fin τ,
      ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
        ⟪gradient F (p.2 k ⟨0, hR⟩ i),
          flSgdRoundAgg loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ -
            flSgdRoundAgg loss η w₀ p.1 ⟨0, hR⟩⟫_ℝ ∂(μ3.prod μ3) =
      (K : ℝ)⁻¹ *
        ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
          ⟪gradient F (p.2 k ⟨0, hR⟩ i),
            flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k ⟨0, hR⟩ i) ⟨0, hR⟩ k -
              flSgdClientModel loss η w₀ p.1 ⟨0, hR⟩ k⟫_ℝ ∂(μ3.prod μ3) := by
    intro i
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [flSgdRoundAgg_replaceSample_sub_self, inner_smul_right]
  rw [Finset.sum_congr rfl fun i _ ↦ hagg i, ← Finset.mul_sum]
  rw [mul_left_comm, round_zero_clientModel_loo_eq hR hτ μ hBreg η w₀ k h_pop h_emp hF_int]

/-- **Repaired first decomposition term for `R = 2`**: substituting
`round_zero_client_loo_eq` into the first term of `flGenError_twoRounds_eq_decomp` gives
`((2 * K ^ 2 : ℕ) : ℝ)⁻¹` times the sum of expected local generalization errors. -/
theorem termA_eq_div_K {K τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hK : 0 < K) (hτ : 0 < τ)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {loss : E → E → ℝ} {F : E → ℝ} (hBreg : IsBregmanLoss loss F)
    (η : Fin 2 → Fin τ → ℝ) (w₀ : Fin K → E)
    (h_pop : ∀ k : Fin K, Integrable
      (fun p : (Fin τ → E) × E ↦ loss p.2 (localSgdRun loss (η 0) (w₀ k) p.1))
      ((Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp : ∀ (k : Fin K) (i : Fin τ),
      Integrable (fun d : Fin τ → E ↦ loss (d i) (localSgdRun loss (η 0) (w₀ k) d))
        (Measure.pi fun _ : Fin τ ↦ μ))
    (hF_int : ∀ k : Fin K,
      Integrable (fun d : Fin τ → E ↦ F (localSgdRun loss (η 0) (w₀ k) d))
        (Measure.pi fun _ : Fin τ ↦ μ)) :
    ((K * (2 * τ) : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin τ,
      ∫ p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E),
        ⟪gradient F (p.2 k 0 i),
          flSgdRoundAgg loss η w₀ (replaceSample p.1 p.2 k 0 i) 0 -
            flSgdRoundAgg loss η w₀ p.1 0⟫_ℝ
      ∂((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ)) =
      ((2 * K ^ 2 : ℕ) : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ d : Fin τ → E, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ 0 k d)
          ∂(Measure.pi fun _ : Fin τ ↦ μ) := by
  let μ3 := Measure.pi fun _ : Fin K ↦
    Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hterm : ∀ k : Fin K,
      ∑ i : Fin τ,
        ∫ p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E),
          ⟪gradient F (p.2 k 0 i),
            flSgdRoundAgg loss η w₀ (replaceSample p.1 p.2 k 0 i) 0 -
              flSgdRoundAgg loss η w₀ p.1 0⟫_ℝ ∂(μ3.prod μ3) =
        (τ : ℝ) * (K : ℝ)⁻¹ *
          ∫ d : Fin τ → E, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ 0 k d)
            ∂(Measure.pi fun _ : Fin τ ↦ μ) := by
    intro k
    have hloo := round_zero_client_loo_eq two_pos hτ μ hBreg η w₀ k
      (h_pop k) (h_emp k) (hF_int k)
    calc
      ∑ i : Fin τ, _ =
          (τ : ℝ) * ((τ : ℝ)⁻¹ * ∑ i : Fin τ, _) := by
            rw [← mul_assoc, mul_inv_cancel₀ hτ0, one_mul]
      _ = (τ : ℝ) * ((K : ℝ)⁻¹ *
            ∫ d : Fin τ → E, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ 0 k d)
              ∂(Measure.pi fun _ : Fin τ ↦ μ)) := by
            congr 1
      _ = _ := by ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  push_cast
  field_simp [hK0, hτ0]

/-- **One-shot FL-SGD corollary (`R = 1`)** (`\label{cor:one_shot}`, Corollary 1): for a single
communication round, the expected FL-SGD generalization error equals `((K ^ 2 : ℕ) : ℝ)⁻¹` times
the sum over clients of their individual local SGD expected generalization errors. -/
theorem oneShot_flGenError_eq {K τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hK : 0 < K) (hτ : 0 < τ)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {loss : E → E → ℝ} {F : E → ℝ} (hBreg : IsBregmanLoss loss F)
    (η : Fin 1 → Fin τ → ℝ) (w₀ : Fin K → E)
    (h_pop : Integrable
      (fun p : (Fin K → Fin 1 → Fin τ → E) × E ↦ loss p.2 (flSgdOutput loss η w₀ p.1))
      ((Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp : ∀ (k : Fin K) (r : Fin 1) (t : Fin τ),
      Integrable
        (fun s : Fin K → Fin 1 → Fin τ → E ↦ loss (s k r t) (flSgdOutput loss η w₀ s))
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin τ ↦ μ))
    (hF_int : Integrable
      (fun s : Fin K → Fin 1 → Fin τ → E ↦ F (flSgdOutput loss η w₀ s))
      (Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin τ ↦ μ))
    (h_pop_local : ∀ k : Fin K, Integrable
      (fun p : (Fin τ → E) × E ↦ loss p.2 (localSgdRun loss (η 0) (w₀ k) p.1))
      ((Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp_local : ∀ (k : Fin K) (i : Fin τ),
      Integrable (fun d : Fin τ → E ↦ loss (d i) (localSgdRun loss (η 0) (w₀ k) d))
        (Measure.pi fun _ : Fin τ ↦ μ))
    (hF_local : ∀ k : Fin K,
      Integrable (fun d : Fin τ → E ↦ F (localSgdRun loss (η 0) (w₀ k) d))
        (Measure.pi fun _ : Fin τ ↦ μ)) :
    ∫ S : Fin K → Fin 1 → Fin τ → E,
        (samplePopulationRisk μ loss (flSgdOutput loss η w₀ S) -
          flEmpiricalRisk loss S (flSgdOutput loss η w₀ S))
      ∂(Measure.pi fun _ : Fin K ↦
        Measure.pi fun _ : Fin 1 ↦ Measure.pi fun _ : Fin τ ↦ μ) =
      ((K ^ 2 : ℕ) : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ d : Fin τ → E, sampleGenError μ loss d (localSgdRun loss (η 0) (w₀ k) d)
          ∂(Measure.pi fun _ : Fin τ ↦ μ) := by
  let μ_τ := Measure.pi fun _ : Fin τ ↦ μ
  let μ3 := Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin 1 ↦ μ_τ
  have hloss := loss_eq_bregman hBreg
  have hF_diff : Differentiable ℝ F := (isBregmanLoss_iff.mp hBreg).1.differentiable one_ne_zero
  have h_innov : ∀ (k j : Fin K) (r q : Fin 1) (i : Fin τ),
      Integrable
        (fun p : (Fin K → Fin 1 → Fin τ → E) × (Fin K → Fin 1 → Fin τ → E) ↦
          ⟪gradient F (p.2 k r i),
            flSgdInnovation loss η w₀ p.1 q j -
              flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ)
        (μ3.prod μ3) := by
    intro k j r q i
    rcases q with ⟨_ | _, hq⟩
    swap; · omega
    rcases r with ⟨_ | _, hr⟩
    swap; · omega
    by_cases hjk : j = k
    · subst hjk
      let alg₀ := localSgdRun loss (η 0) (w₀ j)
      have h_pop' : Integrable (fun p : (Fin τ → E) × E ↦ bregmanDivergence F (alg₀ p.1) p.2)
          (μ_τ.prod μ) := by
        have heq : (fun p : (Fin τ → E) × E ↦ bregmanDivergence F (alg₀ p.1) p.2) =
            fun p ↦ loss p.2 (localSgdRun loss (η 0) (w₀ j) p.1) := by
          ext p
          dsimp only [alg₀]
          rw [hloss]
        rw [heq]
        exact h_pop_local j
      have h_emp' : ∀ t : Fin τ,
          Integrable (fun d : Fin τ → E ↦ bregmanDivergence F (alg₀ d) (d t)) μ_τ := by
        intro t
        have heq : (fun d : Fin τ → E ↦ bregmanDivergence F (alg₀ d) (d t)) =
            fun d ↦ loss (d t) (localSgdRun loss (η 0) (w₀ j) d) := by
          ext d
          dsimp only [alg₀]
          rw [hloss]
        rw [heq]
        exact h_emp_local j t
      have hint_pi := integrable_bregman_inner_prod_pi μ hF_diff alg₀ h_pop' h_emp' (hF_local j) i
      let proj : (Fin K → Fin 1 → Fin τ → E) → (Fin τ → E) := fun S ↦ S j 0
      have hproj := measurePreserving_project_round_block (τ := τ) μ j (0 : Fin 1)
      have hcomp := (hproj.prod hproj).integrable_comp_of_integrable hint_pi
      have h_eq :
          (fun p : (Fin K → Fin 1 → Fin τ → E) × (Fin K → Fin 1 → Fin τ → E) ↦
            ⟪gradient F (p.2 j ⟨0, hr⟩ i),
              flSgdInnovation loss η w₀ p.1 ⟨0, hq⟩ j -
                flSgdInnovation loss η w₀ (replaceSample p.1 p.2 j ⟨0, hr⟩ i) ⟨0, hq⟩ j⟫_ℝ) =
          (fun q : (Fin τ → E) × (Fin τ → E) ↦
            ⟪gradient F (q.2 i), alg₀ (Function.update q.1 i (q.2 i)) - alg₀ q.1⟫_ℝ) ∘
            Prod.map proj proj := by
        ext p
        dsimp only [Function.comp_def, Prod.map, proj, alg₀]
        have h0eq : (⟨0, hq⟩ : Fin 1) = ⟨0, one_pos⟩ := rfl
        rw [h0eq, flSgdInnovation_zero_sub_replaceSample (hR := one_pos), ite_eq_left ⟨rfl, rfl⟩,
          flSgdClientModel_def, flSgdClientModel_def, flSgdRoundInit_zero, flSgdRoundInit_zero,
          replaceSample_self_round]
        rfl
      rw [h_eq]
      exact hcomp
    · have h0 :
          (fun p : (Fin K → Fin 1 → Fin τ → E) × (Fin K → Fin 1 → Fin τ → E) ↦
            ⟪gradient F (p.2 k ⟨0, hr⟩ i),
              flSgdInnovation loss η w₀ p.1 ⟨0, hq⟩ j -
                flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k ⟨0, hr⟩ i)
                  ⟨0, hq⟩ j⟫_ℝ) = 0 := by
        ext p
        dsimp only [Pi.zero_apply]
        have h0eq : (⟨0, hq⟩ : Fin 1) = ⟨0, one_pos⟩ := rfl
        rw [h0eq, flSgdInnovation_zero_sub_replaceSample (hR := one_pos),
          ite_eq_right (fun h ↦ hjk h.2), inner_zero_right]
      rw [h0]
      exact integrable_zero _ _ _
  rw [flGenError_eq_decomp hK one_pos hτ μ hBreg η w₀ h_pop h_emp hF_int h_innov]
  have hfilt : Finset.univ.filter (fun q : Fin 1 ↦ 0 < q.1) = ∅ := by
    decide
  rw [hfilt]
  simp only [Finset.sum_empty, Finset.sum_const_zero, mul_zero, add_zero]
  have hterm : ∀ k : Fin K,
      ∑ i : Fin τ,
        ∫ p : (Fin K → Fin 1 → Fin τ → E) × (Fin K → Fin 1 → Fin τ → E),
          ⟪gradient F (p.2 k ⟨0, one_pos⟩ i),
            flSgdClientModel loss η w₀ (replaceSample p.1 p.2 k ⟨0, one_pos⟩ i)
              ⟨0, one_pos⟩ k -
              flSgdClientModel loss η w₀ p.1 ⟨0, one_pos⟩ k⟫_ℝ ∂(μ3.prod μ3) =
        (τ : ℝ) *
          ∫ d : Fin τ → E, sampleGenError μ loss d (localSgdRun loss (η 0) (w₀ k) d) ∂μ_τ := by
    intro k
    have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
    have hloo := round_zero_clientModel_loo_eq one_pos hτ μ hBreg η w₀ k
      (h_pop_local k) (h_emp_local k) (hF_local k)
    have havg :
        ∫ d : Fin τ → E,
          sampleGenError μ loss d (avgRoundSgd loss η w₀ μ ⟨0, one_pos⟩ k d) ∂μ_τ =
          ∫ d : Fin τ → E, sampleGenError μ loss d (localSgdRun loss (η 0) (w₀ k) d) ∂μ_τ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun d ↦ ?_)
      dsimp only
      rw [avgRoundSgd_zero]
      rfl
    rw [← havg, ← hloo, ← mul_assoc, mul_inv_cancel₀ hτ0, one_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  push_cast
  field_simp [hK0, hτ0]

end RoundZeroAndOneShot

/-! ### Causality and Round-Averaged Fubini Reductions -/

section FubiniReductions

/-- **Causality of earlier innovations** (Section IV-B(i)): for `q < r`, replacing sample
`(k, r, i)` leaves client `j`'s round-`q` innovation unchanged, so the difference is `0`. -/
theorem round_q_lt_r_sub_eq_zero {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    (S S' : Fin K → Fin R → Fin τ → Z) (k j : Fin K) {q r : Fin R} (hqr : q < r) (i : Fin τ) :
    flSgdInnovation loss η w₀ S q j -
        flSgdInnovation loss η w₀ (replaceSample S S' k r i) q j = 0 := by
  rw [flSgdInnovation_replaceSample_of_lt hqr j, sub_self]

/-- **Vanishing of `q < r` inner-product expectations** (Section IV-B(i)): for `q < r`, the
expected inner product between `gradient F (p.2 k r i)` and the innovation difference at round `q`
and client `j` is `0`. -/
theorem round_q_lt_r_eq_zero {K R τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (loss : E → E → ℝ) (F : E → ℝ)
    (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    (k j : Fin K) {q r : Fin R} (hqr : q < r) (i : Fin τ) :
    ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
      ⟪gradient F (p.2 k r i),
        flSgdInnovation loss η w₀ p.1 q j -
          flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ
      ∂((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)) = 0 := by
  have h0 :
      (fun p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E) ↦
        ⟪gradient F (p.2 k r i),
          flSgdInnovation loss η w₀ p.1 q j -
            flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) q j⟫_ℝ) = fun _ ↦ 0 := by
    ext p
    simp [round_q_lt_r_sub_eq_zero loss η w₀ p.1 p.2 k j hqr i]
  rw [h0, MeasureTheory.integral_zero]

/-- **Off-diagonal client vanishing at round `q = r`**: for `j ≠ k`, replacing `(k, r, i)` leaves
client `j`'s round-`r` innovation unchanged, so its expected inner-product contribution is `0`. -/
theorem round_eq_ne_client_eq_zero {K R τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (loss : E → E → ℝ) (F : E → ℝ)
    (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    {j k : Fin K} (hjk : j ≠ k) (r : Fin R) (i : Fin τ) :
    ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
      ⟪gradient F (p.2 k r i),
        flSgdInnovation loss η w₀ p.1 r j -
          flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) r j⟫_ℝ
      ∂((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)) = 0 := by
  have h0 :
      (fun p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E) ↦
        ⟪gradient F (p.2 k r i),
          flSgdInnovation loss η w₀ p.1 r j -
            flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) r j⟫_ℝ) = fun _ ↦ 0 := by
    ext p
    simp [flSgdInnovation_replaceSample_of_eq_ne_client rfl hjk]
  rw [h0, MeasureTheory.integral_zero]

/-- **Diagonal round-`r` Fubini reduction** (Section IV-B(ii)): for any round `r : Fin R` and
client `k : Fin K`, averaging the expected inner product of `gradient F (p.2 k r i)` with the
diagonal innovation difference `flSgdInnovation ... p.1 r k - flSgdInnovation ... S' r k` over
`i : Fin τ` equals the expected generalization error of the round-averaged SGD map
`avgRoundSgd loss η w₀ μ r k`. -/
theorem round_r_diag_eq_avgRoundSgd {K R τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hτ : 0 < τ)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {loss : E → E → ℝ} {F : E → ℝ} (hBreg : IsBregmanLoss loss F)
    (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    (r : Fin R) (k : Fin K)
    (h_innov_int : ∀ i : Fin τ,
      Integrable
        (fun p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E) ↦
          ⟪gradient F (p.2 k r i),
            flSgdInnovation loss η w₀ p.1 r k -
              flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) r k⟫_ℝ)
        ((Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
          (Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)))
    (h_avg_int : ∀ d : Fin τ → E,
      Integrable
        (fun S : Fin K → Fin R → Fin τ → E ↦
          localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k) d)
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ))
    (h_pop : Integrable
      (fun p : (Fin τ → E) × E ↦ loss p.2 (avgRoundSgd loss η w₀ μ r k p.1))
      ((Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp : ∀ i : Fin τ,
      Integrable (fun d : Fin τ → E ↦ loss (d i) (avgRoundSgd loss η w₀ μ r k d))
        (Measure.pi fun _ : Fin τ ↦ μ))
    (hF_int : Integrable (fun d : Fin τ → E ↦ F (avgRoundSgd loss η w₀ μ r k d))
      (Measure.pi fun _ : Fin τ ↦ μ)) :
    (τ : ℝ)⁻¹ * ∑ i : Fin τ,
      ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
        ⟪gradient F (p.2 k r i),
          flSgdInnovation loss η w₀ p.1 r k -
            flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) r k⟫_ℝ
      ∂((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)) =
      ∫ d : Fin τ → E, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ r k d)
        ∂(Measure.pi fun _ : Fin τ ↦ μ) := by
  let μ_τ := Measure.pi fun _ : Fin τ ↦ μ
  let μ3 := Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ μ_τ
  have hloss := loss_eq_bregman hBreg
  have hF_cd : ContDiff ℝ 1 F := (isBregmanLoss_iff.mp hBreg).1
  have hmp := measurePreserving_replaceSlicePair (τ := τ) μ k r
  have hterm : ∀ i : Fin τ,
      ∫ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
        ⟪gradient F (p.2 k r i),
          flSgdInnovation loss η w₀ p.1 r k -
            flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) r k⟫_ℝ ∂(μ3.prod μ3) =
      ∫ d : (Fin τ → E) × (Fin τ → E),
        ⟪gradient F (d.2 i),
          avgRoundSgd loss η w₀ μ r k (Function.update d.1 i (d.2 i)) -
            avgRoundSgd loss η w₀ μ r k d.1⟫_ℝ ∂(μ_τ.prod μ_τ) := by
    intro i
    let f : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E) → ℝ := fun p ↦
      ⟪gradient F (p.2 k r i),
        flSgdInnovation loss η w₀ p.1 r k -
          flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k r i) r k⟫_ℝ
    have hf_int : Integrable f (μ3.prod μ3) := h_innov_int i
    have hcomp_int : Integrable
        (fun q : ((Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E)) ×
            ((Fin τ → E) × (Fin τ → E)) ↦
          f (replaceSlice q.1.1 k r q.2.1, replaceSlice q.1.2 k r q.2.2))
        ((μ3.prod μ3).prod (μ_τ.prod μ_τ)) :=
      hmp.integrable_comp_of_integrable hf_int
    rw [← integral_comp_measurePreserving hmp hf_int.aestronglyMeasurable]
    rw [integral_prod_symm _ hcomp_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun d ↦ ?_)
    have h_inner_eq : ∀ p : (Fin K → Fin R → Fin τ → E) × (Fin K → Fin R → Fin τ → E),
        f (replaceSlice p.1 k r d.1, replaceSlice p.2 k r d.2) =
          ⟪gradient F (d.2 i),
            localSgdRun loss (η r) (flSgdRoundInit loss η w₀ p.1 r k)
                (Function.update d.1 i (d.2 i)) -
              localSgdRun loss (η r) (flSgdRoundInit loss η w₀ p.1 r k) d.1⟫_ℝ := by
      intro p
      dsimp only [f]
      rw [flSgdInnovation_sub_replaceSample_eq_localSgdRun, replaceSlice_self, replaceSlice_self,
        flSgdRoundInit_replaceSlice_eq]
    simp_rw [h_inner_eq]
    have hdiff_int : Integrable
        (fun S : Fin K → Fin R → Fin τ → E ↦
          localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k)
              (Function.update d.1 i (d.2 i)) -
            localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k) d.1)
        μ3 :=
      (h_avg_int (Function.update d.1 i (d.2 i))).sub (h_avg_int d.1)
    have hclm_meas : AEStronglyMeasurable
        (fun S : Fin K → Fin R → Fin τ → E ↦
          innerSL ℝ (gradient F (d.2 i))
            (localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k)
                (Function.update d.1 i (d.2 i)) -
              localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k) d.1))
        μ3 :=
      (innerSL ℝ (gradient F (d.2 i))).continuous.comp_aestronglyMeasurable
        hdiff_int.aestronglyMeasurable
    have hfst := integral_comp_measurePreserving (measurePreserving_fst (μ := μ3) (ν := μ3))
      hclm_meas
    change ∫ p : _ × _,
        innerSL ℝ (gradient F (d.2 i))
          (localSgdRun loss (η r) (flSgdRoundInit loss η w₀ p.1 r k)
              (Function.update d.1 i (d.2 i)) -
            localSgdRun loss (η r) (flSgdRoundInit loss η w₀ p.1 r k) d.1) ∂(μ3.prod μ3) = _
    rw [hfst, (innerSL ℝ (gradient F (d.2 i))).integral_comp_comm hdiff_int,
      integral_sub (h_avg_int (Function.update d.1 i (d.2 i))) (h_avg_int d.1)]
    rfl
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  have h_pop' : Integrable
      (fun p : (Fin τ → E) × E ↦ bregmanDivergence F (avgRoundSgd loss η w₀ μ r k p.1) p.2)
      (μ_τ.prod μ) := by
    have heq :
        (fun p : (Fin τ → E) × E ↦ bregmanDivergence F (avgRoundSgd loss η w₀ μ r k p.1) p.2) =
        fun p ↦ loss p.2 (avgRoundSgd loss η w₀ μ r k p.1) := by
      ext p
      rw [hloss]
    rw [heq]
    exact h_pop
  have h_emp' : ∀ i : Fin τ,
      Integrable
        (fun d : Fin τ → E ↦ bregmanDivergence F (avgRoundSgd loss η w₀ μ r k d) (d i))
        μ_τ := by
    intro i
    have heq :
        (fun d : Fin τ → E ↦ bregmanDivergence F (avgRoundSgd loss η w₀ μ r k d) (d i)) =
        fun d ↦ loss (d i) (avgRoundSgd loss η w₀ μ r k d) := by
      ext d
      rw [hloss]
    rw [heq]
    exact h_emp i
  have hloo := expected_sampleGenError_eq_leaveOneOut_bregman hτ μ F hF_cd
    (avgRoundSgd loss η w₀ μ r k) h_pop' h_emp' hF_int
  rw [← hloo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun d ↦ ?_)
  rw [hloss]

/-- **Lemma 4**: for `R = 2` and `r = 1`, the diagonal round-1
innovation difference average equals the expected generalization error of `avgRoundSgd` on client
`k`'s round-1 block `S_{k,2}`. -/
theorem lemma_term_B2 {K τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (hτ : 0 < τ)
    (μ : Measure E) [IsProbabilityMeasure μ]
    {loss : E → E → ℝ} {F : E → ℝ} (hBreg : IsBregmanLoss loss F)
    (η : Fin 2 → Fin τ → ℝ) (w₀ : Fin K → E) (k : Fin K)
    (h_innov_int : ∀ i : Fin τ,
      Integrable
        (fun p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E) ↦
          ⟪gradient F (p.2 k 1 i),
            flSgdInnovation loss η w₀ p.1 1 k -
              flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k 1 i) 1 k⟫_ℝ)
        ((Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
          (Measure.pi fun _ : Fin K ↦
            Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ)))
    (h_avg_int : ∀ d : Fin τ → E,
      Integrable
        (fun S : Fin K → Fin 2 → Fin τ → E ↦
          localSgdRun loss (η 1) (flSgdRoundInit loss η w₀ S 1 k) d)
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ))
    (h_pop : Integrable
      (fun p : (Fin τ → E) × E ↦ loss p.2 (avgRoundSgd loss η w₀ μ 1 k p.1))
      ((Measure.pi fun _ : Fin τ ↦ μ).prod μ))
    (h_emp : ∀ i : Fin τ,
      Integrable (fun d : Fin τ → E ↦ loss (d i) (avgRoundSgd loss η w₀ μ 1 k d))
        (Measure.pi fun _ : Fin τ ↦ μ))
    (hF_int : Integrable (fun d : Fin τ → E ↦ F (avgRoundSgd loss η w₀ μ 1 k d))
      (Measure.pi fun _ : Fin τ ↦ μ)) :
    (τ : ℝ)⁻¹ * ∑ i : Fin τ,
      ∫ p : (Fin K → Fin 2 → Fin τ → E) × (Fin K → Fin 2 → Fin τ → E),
        ⟪gradient F (p.2 k 1 i),
          flSgdInnovation loss η w₀ p.1 1 k -
            flSgdInnovation loss η w₀ (replaceSample p.1 p.2 k 1 i) 1 k⟫_ℝ
      ∂((Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ).prod
        (Measure.pi fun _ : Fin K ↦
          Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin τ ↦ μ)) =
      ∫ d : Fin τ → E, sampleGenError μ loss d (avgRoundSgd loss η w₀ μ 1 k d)
        ∂(Measure.pi fun _ : Fin τ ↦ μ) :=
  round_r_diag_eq_avgRoundSgd hτ μ hBreg η w₀ 1 k h_innov_int h_avg_int h_pop h_emp hF_int

end FubiniReductions

end Papers.arxiv_2304_12216
