module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio D Palomo, Jamol Pender, "Overlap
   Times in the $GI^B/GI/\infty$ Queue", arXiv:2302.07410, https://arxiv.org/abs/2302.07410v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07410/README.md.
-/

public import Papers.arxiv_2302_07410.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Multi-Customer $k$-Tuple Overlap Times in $GI/GI/\infty$, $GI/M/\infty$, and $M/M/\infty$

This module formalizes the multi-customer overlap-time analysis for $k = m + 1$ ordered arrivals
in the single-arrival infinite-server queue $GI/GI/\infty$ and its exponential specializations
$GI/M/\infty$ and $M/M/\infty$.

## Main declarations

- `Papers.arxiv_2302_07410.tupleOverlap_prob_gt`: general tail distribution formula for the
  $k$-tuple overlap time $O_{n_1, \dots, n_k}$ in $GI/GI/\infty$.
- `Papers.arxiv_2302_07410.tupleOverlap_prob_gt_exp`: closed-form exponential tail formula in
  $GI/M/\infty$ in terms of consecutive inter-sample arrival gaps.
- `Papers.arxiv_2302_07410.tupleOverlap_prob_gt_mmInf`: explicit rational-power tail formula in
  $M/M/\infty$.

## Source correspondence

Corresponds to Section , Subsection `Individual Customer Perspective`
(`main.tex:391-438`, equations (18)–(20)).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace Papers.arxiv_2302_07410

section Helpers

private lemma indepFun_measureReal_setOf_pair {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    {E : Set (α × β)} (hE : MeasurableSet E) :
    P.real {ω | (X ω, Y ω) ∈ E} =
      ∫ ω, (P.map Y).real {y | (X ω, y) ∈ E} ∂P := by
  have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
  have h1 : P.real {ω | (X ω, Y ω) ∈ E} = ((P.map X).prod (P.map Y)).real E := by
    change (P ((fun ω ↦ (X ω, Y ω)) ⁻¹' E)).toReal = _
    rw [← Measure.map_apply_of_aemeasurable hXY_meas.aemeasurable hE, hmap]
    rfl
  have hsec_eq : ∀ x : α,
      (P.map Y).real {y | (x, y) ∈ E} = ∫ y, E.indicator (1 : α × β → ℝ) (x, y) ∂(P.map Y) := by
    intro x
    have hsec : MeasurableSet {y | (x, y) ∈ E} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    rw [← integral_indicator_one hsec]
    congr 1 with y
  have h2 : ((P.map X).prod (P.map Y)).real E =
      ∫ x, (P.map Y).real {y | (x, y) ∈ E} ∂(P.map X) := by
    rw [← integral_indicator_one hE]
    have hint : Integrable (E.indicator (1 : α × β → ℝ)) ((P.map X).prod (P.map Y)) :=
      (integrable_const (1 : ℝ)).indicator hE
    rw [integral_prod _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hsec_eq x]
  have hsm : StronglyMeasurable (fun x ↦ (P.map Y).real {y | (x, y) ∈ E}) := by
    simp_rw [hsec_eq]
    have hunc : StronglyMeasurable
        (Function.uncurry fun x y ↦ E.indicator (1 : α × β → ℝ) (x, y)) :=
      (measurable_const.indicator hE).stronglyMeasurable
    exact hunc.integral_prod_right (ν := P.map Y)
  rw [h1, h2, integral_map hX.aemeasurable hsm.aestronglyMeasurable]

private lemma sum_sub_last_eq_sum_succ_sub {m : ℕ} (a : Fin (m + 1) → ℝ) :
    ∑ j : Fin m, (a (Fin.last m) - a j.castSucc) =
      ∑ j : Fin m, ((j.1 : ℝ) + 1) * (a j.succ - a j.castSucc) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : ∑ j : Fin m, (a (Fin.last (m + 1)) - a j.castSucc.castSucc) =
        (∑ j : Fin m, (a (Fin.last m).castSucc - a j.castSucc.castSucc)) +
          (m : ℝ) * (a (Fin.last (m + 1)) - a (Fin.last m).castSucc) := by
      have hterm : ∀ j : Fin m, a (Fin.last (m + 1)) - a j.castSucc.castSucc =
          (a (Fin.last m).castSucc - a j.castSucc.castSucc) +
            (a (Fin.last (m + 1)) - a (Fin.last m).castSucc) := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsplit, ih (fun j ↦ a j.castSucc)]
    simp only [Fin.val_castSucc, Fin.succ_castSucc, Fin.val_last, Fin.succ_last]
    ring

private lemma pairwise_disjoint_Ico_idx {m : ℕ} {idx : Fin (m + 1) → ℕ} (hidx : StrictMono idx) :
    Pairwise fun j₁ j₂ : Fin m ↦
      Disjoint (Finset.Ico (idx j₁.castSucc) (idx j₁.succ))
        (Finset.Ico (idx j₂.castSucc) (idx j₂.succ)) := by
  intro j₁ j₂ hne
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  rw [Finset.mem_Ico] at hr₁ hr₂
  have hle : idx j₁.succ ≤ idx j₂.castSucc :=
    hidx.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
  omega

private lemma integral_fin_prod_of_disjoint_finsets {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_meas : ∀ n, Measurable (ξ n))
    {m : ℕ} {s : Fin m → Finset ℕ} (hs_disj : Pairwise fun i j ↦ Disjoint (s i) (s j))
    {g : Fin m → (ℕ → ℝ) → ℝ} (hg_meas : ∀ j, Measurable (g j))
    (hg_supp : ∀ j f₁ f₂, (∀ r ∈ s j, f₁ r = f₂ r) → g j f₁ = g j f₂)
    (hg_bound : ∀ j ω, ‖g j (fun r ↦ ξ r ω)‖ ≤ 1) :
    ∫ ω, (∏ j : Fin m, g j (fun r ↦ ξ r ω)) ∂P =
      ∏ j : Fin m, ∫ ω, g j (fun r ↦ ξ r ω) ∂P := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Fin.prod_univ_castSucc]
    let S : Finset ℕ := s (Fin.last m)
    let T : Finset ℕ := Finset.univ.biUnion fun j : Fin m ↦ s j.castSucc
    have hST : Disjoint S T := by
      rw [Finset.disjoint_biUnion_right]
      intro j _
      exact hs_disj (Fin.castSucc_lt_last j).ne'
    have hind : IndepFun (fun ω (r : S) ↦ ξ r.1 ω) (fun ω (r : T) ↦ ξ r.1 ω) P :=
      hξ_indep.indepFun_finset S T hST hξ_meas
    let φ₁ : (S → ℝ) → ℝ := fun f ↦ g (Fin.last m) (fun r ↦ if hr : r ∈ S then f ⟨r, hr⟩ else 0)
    let φ₂ : (T → ℝ) → ℝ := fun f ↦ ∏ j : Fin m,
      g j.castSucc (fun r ↦ if hr : r ∈ T then f ⟨r, hr⟩ else 0)
    have hφ₁ : Measurable φ₁ := by
      refine (hg_meas (Fin.last m)).comp (Measurable.of_eval fun r ↦ ?_)
      by_cases hr : r ∈ S <;> simp [hr, measurable_pi_apply]
    have hφ₂ : Measurable φ₂ := by
      refine Finset.measurable_prod _ fun j _ ↦ (hg_meas j.castSucc).comp ?_
      refine Measurable.of_eval fun r ↦ ?_
      by_cases hr : r ∈ T <;> simp [hr, measurable_pi_apply]
    have hcomp : IndepFun (fun ω ↦ ∏ j : Fin m, g j.castSucc (fun r ↦ ξ r ω))
        (fun ω ↦ g (Fin.last m) (fun r ↦ ξ r ω)) P := by
      refine (hind.comp hφ₁ hφ₂).symm.congr ?_ ?_
      · refine Filter.Eventually.of_forall fun ω ↦ ?_
        dsimp only [φ₂, Function.comp_apply]
        refine Finset.prod_congr rfl fun j _ ↦ hg_supp j.castSucc _ _ fun r hr ↦ ?_
        have hrT : r ∈ T := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hr⟩
        exact dite_eq_left hrT
      · refine Filter.Eventually.of_forall fun ω ↦ ?_
        dsimp only [φ₁, Function.comp_apply]
        exact hg_supp (Fin.last m) _ _ fun r hr ↦ dite_eq_left hr
    have hm1 : AEStronglyMeasurable (fun ω ↦ ∏ j : Fin m, g j.castSucc (fun r ↦ ξ r ω)) P :=
      (Finset.measurable_prod _ fun j _ ↦
        (hg_meas j.castSucc).comp (Measurable.of_eval hξ_meas)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω ↦ g (Fin.last m) (fun r ↦ ξ r ω)) P :=
      ((hg_meas (Fin.last m)).comp (Measurable.of_eval hξ_meas)).aestronglyMeasurable
    rw [hcomp.integral_fun_mul_eq_mul_integral hm1 hm2,
      ih (fun i j hij ↦ hs_disj (Fin.castSucc_inj.ne.mpr hij)) (fun j ↦ hg_meas j.castSucc)
        (fun j f₁ f₂ hf ↦ hg_supp j.castSucc f₁ f₂ hf) (fun j ω ↦ hg_bound j.castSucc ω)]

private lemma hasLaw_mgf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P) (c : ℝ) :
    mgf X P c = mgf id μ c := by
  simp only [mgf, id_eq]
  rw [← hX.map_eq, integral_map hX.aemeasurable]
  exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable

end Helpers

/-! ### 1. General $GI/GI/\infty$ Multi-Customer Tuple Tail Distribution -/

/-- **Theorem (`\ref{tuple_result}`, equation (18))**: For $k = m + 1$ ordered customers
$n_1 < n_2 < \dots < n_k$ in the $GI/GI/\infty$ queue, the upper-tail probability of the
$k$-tuple overlap time is
$$\mathbb{P}(O_{n_1, \dots, n_k} > t) =
  \mathbb{E}\left[\prod_{j=1}^k \overline{G}(t + A_{n_k} - A_{n_j})\right].$$ -/
theorem tupleOverlap_prob_gt {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {ξ S : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : IsGIInfQueue μA μS ξ S P) {m : ℕ} {idx : Fin (m + 1) → ℕ}
    (hidx : StrictMono idx) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < tupleOverlap (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) ω} =
      ∫ ω, (∏ j : Fin (m + 1),
        survivalFun μS (t +
          (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx j) ω))) ∂P := by
  have hμS_prob : IsProbabilityMeasure μS := ⟨by
    rw [← (hQ.hasLaw_service 0).map_eq,
      Measure.map_apply (hQ.measurable_service 0) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let X : Ω → (Fin (m + 1) → ℝ) := fun ω j ↦ arrivalTime ξ (idx j) ω
  let Y : Ω → (Fin (m + 1) → ℝ) := fun ω j ↦ S (idx j) ω
  have hX_meas : Measurable X :=
    Measurable.of_eval fun j ↦ measurable_arrivalTime hQ.measurable_interarrival (idx j)
  have hY_meas : Measurable Y :=
    Measurable.of_eval fun j ↦ hQ.measurable_service (idx j)
  have hXY_indep : IndepFun X Y P := by
    let Φ : (ℕ → ℝ) → (Fin (m + 1) → ℝ) := fun f j ↦ ∑ r ∈ range (idx j), f r
    let Ψ : (ℕ → ℝ) → (Fin (m + 1) → ℝ) := fun g j ↦ g (idx j)
    have hΦ : Measurable Φ := Measurable.of_eval fun j ↦
      Finset.measurable_sum (range (idx j)) fun r _ ↦ measurable_pi_apply r
    have hΨ : Measurable Ψ := Measurable.of_eval fun j ↦ measurable_pi_apply (idx j)
    have hXeq : X = Φ ∘ (fun ω n ↦ ξ n ω) := by
      ext ω j
      simp [X, Φ, arrivalTime_def]
    rw [hXeq]
    exact hQ.indepFun_processes.comp hΦ hΨ
  have hY_law : P.map Y = Measure.pi (fun _ : Fin (m + 1) ↦ μS) := by
    have hY_iindep : iIndepFun (fun j : Fin (m + 1) ↦ S (idx j)) P :=
      hQ.iIndepFun_service.precomp hidx.injective
    rw [hY_iindep.map_fun_eq_pi_map fun j ↦ (hQ.measurable_service (idx j)).aemeasurable]
    congr 1
    funext j
    exact (hQ.hasLaw_service (idx j)).map_eq
  let E : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
    {p | ∀ j : Fin (m + 1), t + (p.1 (Fin.last m) - p.1 j) < p.2 j}
  have hE : MeasurableSet E := by
    have hEq : E = ⋂ j : Fin (m + 1),
        {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) |
          t + (p.1 (Fin.last m) - p.1 j) < p.2 j} := by
      ext p; simp [E]
    rw [hEq]
    refine MeasurableSet.iInter fun j ↦ measurableSet_lt ?_ ?_
    · exact measurable_const.add
        ((measurable_pi_apply (Fin.last m)).comp measurable_fst |>.sub
          ((measurable_pi_apply j).comp measurable_fst))
    · exact (measurable_pi_apply j).comp measurable_snd
  have hev : {ω | t < tupleOverlap (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) ω} =
      {ω | (X ω, Y ω) ∈ E} := by
    ext ω
    simp only [Set.mem_ofPred_eq, E, X, Y]
    exact tupleOverlap_gt_iff ht ω
  rw [hev, indepFun_measureReal_setOf_pair hX_meas hY_meas hXY_indep hE]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hsec : {y : Fin (m + 1) → ℝ | (X ω, y) ∈ E} =
      Set.pi univ (fun j : Fin (m + 1) ↦ Ioi (t + (X ω (Fin.last m) - X ω j))) := by
    ext y
    simp [E]
  rw [hsec, hY_law, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Measure.real, ← survivalFun_eq_measureReal_Ioi]

/-! ### 2. Exponential Specializations: $GI/M/\infty$ and $M/M/\infty$ -/

/-- **Corollary (equation (19))**: In the $GI/M/\infty$ queue with exponential service rate
$\mu > 0$, the $k$-tuple overlap tail distribution factors as
$$\mathbb{P}(O_{n_1, \dots, n_k} > t) = e^{-\mu k t}
  \mathbb{E}\left[\prod_{j=1}^{k-1} e^{-\mu j (A_{n_{j+1}} - A_{n_j})}\right].$$ -/
theorem tupleOverlap_prob_gt_exp {Ω : Type*} [MeasurableSpace Ω]
    {μA : Measure ℝ} {ξ S : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {mu : ℝ} (hmu : 0 < mu) (hQ : IsGIInfQueue μA (expMeasure mu) ξ S P)
    {m : ℕ} {idx : Fin (m + 1) → ℕ} (hidx : StrictMono idx) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < tupleOverlap (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) ω} =
      Real.exp (-(mu * (m + 1) * t)) *
        ∫ ω, (∏ j : Fin m, Real.exp (-(mu * (j.1 + 1) *
          (arrivalTime ξ (idx j.succ) ω - arrivalTime ξ (idx j.castSucc) ω)))) ∂P := by
  rw [tupleOverlap_prob_gt hQ hidx ht, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hsurv : ∀ j : Fin (m + 1),
      survivalFun (expMeasure mu)
        (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx j) ω)) =
      Real.exp (-mu * (t + (arrivalTime ξ (idx (Fin.last m)) ω -
        arrivalTime ξ (idx j) ω))) := by
    intro j
    have hgap : 0 ≤ arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx j) ω :=
      arrivalTime_sub_nonneg_of_le hQ.interarrival_nonneg (hidx.monotone (Fin.le_last j)) ω
    exact survivalFun_expMeasure_of_nonneg hmu (add_nonneg ht hgap)
  simp_rw [hsurv, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hsum :
      ∑ j : Fin (m + 1),
        -mu * (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx j) ω)) =
      -(mu * (m + 1) * t) +
        -(mu * ∑ j : Fin (m + 1),
          (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx j) ω)) := by
    have h1 : ∀ j : Fin (m + 1),
        -mu * (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx j) ω)) =
          -(mu * t) - mu * (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx j) ω) :=
      fun _ ↦ by ring
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  rw [hsum, Fin.sum_univ_castSucc]
  have hzero : arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx (Fin.last m)) ω = 0 :=
    sub_self _
  rw [hzero, add_zero,
    sum_sub_last_eq_sum_succ_sub (fun j : Fin (m + 1) ↦ arrivalTime ξ (idx j) ω),
    Finset.mul_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Corollary (equation (20))**: In the $M/M/\infty$ queue with arrival rate $\lambda > 0$ and
service rate $\mu > 0$, the $k$-tuple overlap tail distribution has the explicit product form
$$\mathbb{P}(O_{n_1, \dots, n_k} > t) = e^{-\mu k t}
  \prod_{j=1}^{k-1} \left(\frac{\lambda}{\lambda + \mu j}\right)^{n_{j+1} - n_j}.$$ -/
theorem tupleOverlap_prob_gt_mmInf {Ω : Type*} [MeasurableSpace Ω]
    {ξ S : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hQ : IsGIInfQueue (expMeasure lam) (expMeasure mu) ξ S P)
    {m : ℕ} {idx : Fin (m + 1) → ℕ} (hidx : StrictMono idx) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < tupleOverlap (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) ω} =
      Real.exp (-(mu * (m + 1) * t)) *
        ∏ j : Fin m, (lam / (lam + mu * (j.1 + 1))) ^ (idx j.succ - idx j.castSucc) := by
  rw [tupleOverlap_prob_gt_exp hmu hQ hidx ht]
  congr 1
  let s : Fin m → Finset ℕ := fun j ↦ Finset.Ico (idx j.castSucc) (idx j.succ)
  let g : Fin m → (ℕ → ℝ) → ℝ := fun j f ↦ Real.exp (-(mu * (j.1 + 1) * ∑ r ∈ s j, f r))
  have hrew :
      (fun ω ↦ ∏ j : Fin m, Real.exp (-(mu * (j.1 + 1) *
        (arrivalTime ξ (idx j.succ) ω - arrivalTime ξ (idx j.castSucc) ω)))) =
      fun ω ↦ ∏ j : Fin m, g j (fun r ↦ ξ r ω) := by
    ext ω
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hle : idx j.castSucc ≤ idx j.succ := hidx.monotone (Fin.castSucc_le_succ j)
    simp only [g, s, arrivalTime_sub_eq_sum ξ hle ω]
  rw [hrew, integral_fin_prod_of_disjoint_finsets (g := g) hQ.iIndepFun_interarrival
    hQ.measurable_interarrival (pairwise_disjoint_Ico_idx hidx)]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hc : -(mu * ((j.1 : ℝ) + 1)) < 0 := by
      linarith [show 0 < mu * ((j.1 : ℝ) + 1) by positivity]
    have hmgf : ∫ ω, g j (fun r ↦ ξ r ω) ∂P =
        mgf (∑ r ∈ s j, ξ r) P (-(mu * ((j.1 : ℝ) + 1))) := by
      simp only [g, mgf, Finset.sum_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      congr 1; ring
    rw [hmgf, hQ.iIndepFun_interarrival.mgf_sum hQ.measurable_interarrival (s j)]
    have hfactor : ∀ r ∈ s j,
        mgf (ξ r) P (-(mu * ((j.1 : ℝ) + 1))) = lam / (lam + mu * ((j.1 : ℝ) + 1)) := by
      intro r _
      rw [hasLaw_mgf_eq (hQ.hasLaw_interarrival r),
        TauCeti.Probability.mgf_id_expMeasure hlam (lt_trans hc hlam)]
      ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_const, Nat.card_Ico]
  · intro j
    exact Real.measurable_exp.comp
      ((measurable_const.mul (Finset.measurable_sum (s j) fun r _ ↦ measurable_pi_apply r)).neg)
  · intro j f₁ f₂ hf
    dsimp only [g]
    congr 2
    rw [Finset.sum_congr rfl hf]
  · intro j ω
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have hsum_nn : 0 ≤ ∑ r ∈ s j, ξ r ω :=
      Finset.sum_nonneg fun r _ ↦ hQ.interarrival_nonneg r ω
    have hpos : 0 ≤ mu * ((j.1 : ℝ) + 1) * ∑ r ∈ s j, ξ r ω := by positivity
    linarith

end Papers.arxiv_2302_07410
