module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Analysis of the Relative Entropy Asymmetry in the Regularization
   of Empirical Risk Minimization", arXiv:2306.07123 (v1), https://arxiv.org/abs/2306.07123v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2306_07123.TypeIINormalization

/-!
# Type-II Admissible Set, Solution Measure, and Risk Bounds (Lemmas 5–6, Corollary 1)

This module formalizes the characterization of the admissible regularization set
$\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ (Lemma 5 and its counterexample), the Type-II solution
measure $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$, its closed-form
expected empirical risk (Lemma 6), and its upper bound (Corollary 1) from Section IV of Francisco
Daunas, Iñaki Esnaola, Samir M. Perlaza, and H. Vincent Poor, *Analysis of the Relative Entropy
Asymmetry in the Regularization of Empirical Risk Minimization* (`arXiv:2306.07123v1`).

## Main declarations

* `Papers.arxiv_2306_07123.neg_deltaStar_le_of_ae_add_empiricalRisk_pos`,
  `Papers.arxiv_2306_07123.neg_deltaStar_lt_of_ae_add_empiricalRisk_pos_of_measure_pos`,
  `Papers.arxiv_2306_07123.neg_deltaStar_lt_of_ae_add_empiricalRisk_pos_of_not_integrable`:
  non-tautological derivation of the range lower bound $\beta \ge -\delta^\star_{Q,\boldsymbol{z}}$
  (and strict $\beta > -\delta^\star_{Q,\boldsymbol{z}}$ whenever
  $Q(\mathcal{L}^\star_{Q,\boldsymbol{z}}) > 0$ or $(\mathsf{L}_{\boldsymbol{z}} -
  \delta^\star_{Q,\boldsymbol{z}})^{-1} \notin L^1(Q)$) solely from $Q$-a.e. positivity of the
  density denominator $\beta + \mathsf{L}_{\boldsymbol{z}}(\theta) > 0$.
* `Papers.arxiv_2306_07123.typeIIKSet_nonempty`,
  `Papers.arxiv_2306_07123.mem_typeIIKSet_of_le`,
  `Papers.arxiv_2306_07123.exists_typeIIKSet_eq_Ioi`,
  `Papers.arxiv_2306_07123.typeIIKSet_eq_Ioi_iff_unbounded`,
  `Papers.arxiv_2306_07123.typeIIKSet_eq_Ioi_of_measure_riskMinLevelSet_pos`,
  `Papers.arxiv_2306_07123.counterexample_lemm_Type2_kset`: Lemma 5 (open-ray structure
  $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (a, \infty)$ for some $a \ge 0$, exact characterization
  of when $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (0, \infty)$, sufficient condition
  $Q(\mathcal{L}^\star_{Q,\boldsymbol{z}}) > 0$, and counterexample to the unconditioned dichotomy
  when $\int (\mathsf{L}_{\boldsymbol{z}}(\theta) - \delta^\star_{Q,\boldsymbol{z}})^{-1}
  \,\mathrm{d}Q(\theta) < \infty$).
* `Papers.arxiv_2306_07123.typeIIGibbsDensity`, `Papers.arxiv_2306_07123.typeIIGibbsMeasure`,
  `Papers.arxiv_2306_07123.rnDeriv_typeIIGibbsMeasure_ae_eq`: the Type-II probability measure
  $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ and its Radon–Nikodym
  derivative with respect to $Q$.
* `Papers.arxiv_2306_07123.expectedEmpiricalRisk_typeIIGibbsMeasure`,
  `Papers.arxiv_2306_07123.expectedEmpiricalRisk_typeIIGibbsMeasure_lt`: Lemma 6
  ($\mathsf{R}_{\boldsymbol{z}}(\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}) =
  \lambda - \bar{K}_{Q,\boldsymbol{z}}(\lambda)$) and Corollary 1
  ($\mathsf{R}_{\boldsymbol{z}}(\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}) <
  \lambda + \delta^\star_{Q,\boldsymbol{z}}$).

## Source correspondence

* `\label{lemm_Type2_kset}`,
  `\label{Eq_Type2KConstrain}`: `neg_deltaStar_le_of_ae_add_empiricalRisk_pos`,
  `neg_deltaStar_lt_of_ae_add_empiricalRisk_pos_of_measure_pos`,
  `neg_deltaStar_lt_of_ae_add_empiricalRisk_pos_of_not_integrable`, `typeIIKSet_nonempty`,
  `exists_typeIIKSet_eq_Ioi`, `typeIIKSet_eq_Ioi_iff_unbounded`,
  `typeIIKSet_eq_Ioi_of_measure_riskMinLevelSet_pos`, `counterexample_lemm_Type2_kset`.
* `\label{EqGenpdfType2}`: `typeIIGibbsDensity`, `typeIIGibbsMeasure`,
  `rnDeriv_typeIIGibbsMeasure_ae_eq`, `toReal_rnDeriv_typeIIGibbsMeasure_ae_eq`.
* `\label{lemm_T2PropertiesEmpRiskSolution}`, `\label{EqCharExEmpRiskT2}`:
  `expectedEmpiricalRisk_typeIIGibbsMeasure`.
* `\label{coro_boundtype2lambda}`: `expectedEmpiricalRisk_typeIIGibbsMeasure_lt`.

## Formalization Notes

* In Lemma 5 (`\label{lemm_Type2_kset}`, eq. `\label{Eq_Type2Ksetsub}`), `arXiv:2306.07123v1`
  states that $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ is either $\emptyset$ or $(0, \infty)$. For
  any probability measure $Q$ and real-valued empirical risk $\mathsf{L}_{\boldsymbol{z}} \ge 0$,
  $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ is a nonempty open upper ray $(a, \infty)$ with
  $a = (\sup_{\beta > -\delta^\star_{Q,\boldsymbol{z}}} \Phi(\beta))^{-1} \ge 0$
  (`exists_typeIIKSet_eq_Ioi`), which equals $(0, \infty)$ if and only if $\Phi(\beta) = \int
  (\beta + \mathsf{L}_{\boldsymbol{z}}(\theta))^{-1}\,\mathrm{d}Q(\theta)$ is unbounded as
  $\beta \downarrow -\delta^\star_{Q,\boldsymbol{z}}$ (in particular whenever
  $Q(\mathcal{L}^\star_{Q,\boldsymbol{z}}) > 0$). When $Q$ is the uniform probability measure on
  $[0, 1] \subseteq \mathbb{R}$ and $\mathsf{L}_{\boldsymbol{z}}(\theta) = \sqrt{|\theta|}$, we have
  $\delta^\star_{Q,\boldsymbol{z}} = 0$ and $\Phi(\beta) \le 2$ for all $\beta \ge 0$, so
  $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ is neither $\emptyset$ nor $(0, \infty)$ — and
  $t = 1/3$ admits no positive-density solution $\beta \in \mathbb{R}$ even without assuming
  $\beta > -\delta^\star_{Q,\boldsymbol{z}}$ (`counterexample_lemm_Type2_kset`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Real InformationTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_07123

/-! ### Characterization of $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ and Range of
$\bar{K}_{Q,\boldsymbol{z}}$ (Lemma 5) -/

section TypeIIKSetCharacterization

variable {M X Y : Type*} [MeasurableSpace M]

/-- **Non-tautological lower bound on normalizing shifts** (Lemma 5, equation (34b)): for any
nonzero measure $Q$, if $\beta \in \mathbb{R}$ makes the Type-II density denominator
$\beta + \mathsf{L}_{\boldsymbol{z}}(\theta)$ strictly positive $Q$-almost everywhere, then
necessarily $-\delta^\star_{Q,\boldsymbol{z}} \le \beta$. -/
theorem neg_deltaStar_le_of_ae_add_empiricalRisk_pos {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [NeZero Q] {β : ℝ}
    (hpos : ∀ᵐ θ ∂Q, 0 < β + empiricalRisk f ℓ z θ) :
    -deltaStar f ℓ z Q ≤ β := by
  by_contra hlt
  push Not at hlt
  have hsub_pos : 0 < Q (riskSublevelSet f ℓ z (-β)) :=
    measure_riskSublevelSet_pos_of_deltaStar_lt (by linarith)
  have hsub : riskSublevelSet f ℓ z (-β) ⊆ {θ : M | ¬ 0 < β + empiricalRisk f ℓ z θ} := by
    intro θ hθ
    rw [mem_riskSublevelSet_iff] at hθ
    simp only [mem_ofPred_eq, not_lt]
    linarith
  have hzero : Q (riskSublevelSet f ℓ z (-β)) = 0 :=
    measure_mono_null hsub (ae_iff.1 hpos)
  exact hsub_pos.ne' hzero

/-- **Strict lower bound under positive minimum-level measure** (Lemma 5, equation (34b)): when
$Q(\mathcal{L}^\star_{Q,\boldsymbol{z}}) > 0$, any $\beta \in \mathbb{R}$ making
$\beta + \mathsf{L}_{\boldsymbol{z}}(\theta) > 0$ $Q$-almost everywhere must strictly satisfy
$-\delta^\star_{Q,\boldsymbol{z}} < \beta$. -/
theorem neg_deltaStar_lt_of_ae_add_empiricalRisk_pos_of_measure_pos
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} [NeZero Q]
    {β : ℝ} (hpos : ∀ᵐ θ ∂Q, 0 < β + empiricalRisk f ℓ z θ)
    (hLstar : 0 < Q (riskMinLevelSet f ℓ z Q)) :
    -deltaStar f ℓ z Q < β := by
  refine lt_of_le_of_ne (neg_deltaStar_le_of_ae_add_empiricalRisk_pos hpos) ?_
  intro heq
  have hsub : riskMinLevelSet f ℓ z Q ⊆ {θ : M | ¬ 0 < β + empiricalRisk f ℓ z θ} := by
    intro θ hθ
    rw [mem_riskMinLevelSet_iff] at hθ
    simp only [mem_ofPred_eq, not_lt, ← heq, hθ, neg_add_cancel, le_refl]
  exact hLstar.ne' (measure_mono_null hsub (ae_iff.1 hpos))

/-- **Strict lower bound when the boundary integrand is non-integrable** (Lemma 5, equation (34b)):
if $\theta \mapsto (-\delta^\star_{Q,\boldsymbol{z}} + \mathsf{L}_{\boldsymbol{z}}(\theta))^{-1}$
is not $Q$-integrable, then any $\beta \in \mathbb{R}$ satisfying
$\beta + \mathsf{L}_{\boldsymbol{z}} > 0$ $Q$-a.e. and
$\int \frac{t}{\beta + \mathsf{L}_{\boldsymbol{z}}(\theta)}\,\mathrm{d}Q(\theta) = 1$ with
$t > 0$ must strictly satisfy $-\delta^\star_{Q,\boldsymbol{z}} < \beta$. -/
theorem neg_deltaStar_lt_of_ae_add_empiricalRisk_pos_of_not_integrable
    {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} [NeZero Q]
    {t β : ℝ} (ht : 0 < t) (hpos : ∀ᵐ θ ∂Q, 0 < β + empiricalRisk f ℓ z θ)
    (hint : ∫ θ, t / (β + empiricalRisk f ℓ z θ) ∂Q = 1)
    (hnot : ¬ Integrable (fun θ ↦ (-deltaStar f ℓ z Q + empiricalRisk f ℓ z θ)⁻¹) Q) :
    -deltaStar f ℓ z Q < β := by
  refine lt_of_le_of_ne (neg_deltaStar_le_of_ae_add_empiricalRisk_pos hpos) ?_
  intro heq
  have hnot_div : ¬ Integrable (fun θ ↦ t / (β + empiricalRisk f ℓ z θ)) Q := by
    intro hint_div
    apply hnot
    have hmul : Integrable (fun θ ↦ t⁻¹ * (t / (β + empiricalRisk f ℓ z θ))) Q :=
      hint_div.const_mul t⁻¹
    refine hmul.congr (ae_of_all Q fun θ ↦ ?_)
    dsimp only
    rw [← heq, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  rw [integral_undef hnot_div] at hint
  norm_num at hint

/-- The set $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ is always nonempty for any finite nonzero measure
$Q$ and measurable nonnegative empirical risk. -/
theorem typeIIKSet_nonempty {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    (typeIIKSet f ℓ z Q).Nonempty := by
  refine ⟨(typeIINormIntegral f ℓ z Q (-deltaStar f ℓ z Q + 1))⁻¹, ?_⟩
  exact inv_typeIINormIntegral_mem_typeIIKSet hmeas hℓ (by linarith)

/-- Upward closure of $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$: if $t_1 \in
\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ and $t_1 \le t_2$, then
$t_2 \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$. -/
theorem mem_typeIIKSet_of_le {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ typeIIKSet f ℓ z Q) (hle : t₁ ≤ t₂) :
    t₂ ∈ typeIIKSet f ℓ z Q := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact ht₁
  have ht₂_pos : 0 < t₂ := ht₁.1.trans hlt
  set β₁ := typeIIKFunction f ℓ z Q t₁
  have hβ₁ : -deltaStar f ℓ z Q < β₁ := typeIIKFunction_mem_Ioi ht₁
  set β₂ := max β₁ (-deltaStar f ℓ z Q + t₂)
  have hβ₁_le_β₂ : β₁ ≤ β₂ := le_max_left _ _
  have hβ₂ : -deltaStar f ℓ z Q < β₂ := hβ₁.trans_le hβ₁_le_β₂
  have hPhi_β₂ : typeIINormIntegral f ℓ z Q β₂ ≤ t₂⁻¹ := by
    calc typeIINormIntegral f ℓ z Q β₂
      _ ≤ (β₂ + deltaStar f ℓ z Q)⁻¹ := typeIINormIntegral_le_inv hmeas hℓ hβ₂
      _ ≤ t₂⁻¹ := by
        refine inv_anti₀ ht₂_pos ?_
        have : -deltaStar f ℓ z Q + t₂ ≤ β₂ := le_max_right _ _
        linarith
  have hPhi_β₁ : t₂⁻¹ ≤ typeIINormIntegral f ℓ z Q β₁ := by
    rw [typeIINormIntegral_typeIIKFunction ht₁]
    exact inv_anti₀ ht₁.1 hlt.le
  have hcont : ContinuousOn (typeIINormIntegral f ℓ z Q) (Icc β₁ β₂) :=
    (continuousOn_typeIINormIntegral hmeas hℓ).mono fun x hx ↦
      mem_Ioi.2 (hβ₁.trans_le hx.1)
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc' hβ₁_le_β₂ hcont ⟨hPhi_β₂, hPhi_β₁⟩
  rw [mem_typeIIKSet_iff_exists_typeIINormIntegral]
  exact ⟨ht₂_pos, β, hβ₁.trans_le hβ_mem.1, hβ_eq⟩

/-- **Exact characterization of $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (0, \infty)$** (repaired
Lemma 5, equation (34a)): for a probability measure $Q$,
$\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (0, \infty)$ if and only if the normalizing integral
$\Phi(\beta)$ is unbounded above on $(-\delta^\star_{Q,\boldsymbol{z}}, \infty)$. -/
theorem typeIIKSet_eq_Ioi_iff_unbounded {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    typeIIKSet f ℓ z Q = Ioi 0 ↔
      ∀ C : ℝ, ∃ β > -deltaStar f ℓ z Q, C ≤ typeIINormIntegral f ℓ z Q β := by
  constructor
  · intro h_eq C
    set t := (max C 1)⁻¹
    have ht_pos : 0 < t := inv_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
    have ht_mem : t ∈ typeIIKSet f ℓ z Q := by rw [h_eq]; exact ht_pos
    rw [mem_typeIIKSet_iff_exists_typeIINormIntegral] at ht_mem
    obtain ⟨_, β, hβ, hPhi⟩ := ht_mem
    refine ⟨β, hβ, ?_⟩
    rw [hPhi, inv_inv]
    exact le_max_left C 1
  · intro hunb
    ext t
    simp only [mem_Ioi]
    refine ⟨fun ht ↦ ht.1, fun ht ↦ ?_⟩
    obtain ⟨β, hβ, hC⟩ := hunb t⁻¹
    have hle : (typeIINormIntegral f ℓ z Q β)⁻¹ ≤ t := by
      simpa using inv_anti₀ (inv_pos.2 ht) hC
    exact mem_typeIIKSet_of_le hmeas hℓ
      (inv_typeIINormIntegral_mem_typeIIKSet hmeas hℓ hβ) hle

/-- **Open upper-ray characterization of $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$** (repaired
Lemma 5): for any probability measure $Q$ and measurable nonnegative empirical risk,
$\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (a, \infty)$ for a threshold $a \ge 0$ (equal to $0$ when
$\Phi$ is unbounded above and equal to $(\sup_{\beta > -\delta^\star_{Q,\boldsymbol{z}}}
\Phi(\beta))^{-1} > 0$ when $\Phi$ is bounded above). -/
theorem exists_typeIIKSet_eq_Ioi {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) :
    ∃ a : ℝ, 0 ≤ a ∧ typeIIKSet f ℓ z Q = Ioi a := by
  let S : Set ℝ := (typeIINormIntegral f ℓ z Q) '' Ioi (-deltaStar f ℓ z Q)
  by_cases hbdd : BddAbove S
  · have hS_ne : S.Nonempty := ⟨typeIINormIntegral f ℓ z Q (-deltaStar f ℓ z Q + 1),
      -deltaStar f ℓ z Q + 1, by simp, rfl⟩
    have hS_pos : 0 < sSup S :=
      (typeIINormIntegral_pos hmeas hℓ (by linarith : -deltaStar f ℓ z Q < -deltaStar f ℓ z Q + 1))
        |>.trans_le (le_csSup hbdd ⟨-deltaStar f ℓ z Q + 1, by simp, rfl⟩)
    refine ⟨(sSup S)⁻¹, (inv_pos.2 hS_pos).le, ?_⟩
    ext t
    rw [mem_typeIIKSet_iff_exists_typeIINormIntegral, mem_Ioi]
    constructor
    · rintro ⟨ht, β, hβ, hPhi⟩
      set β' := (β - deltaStar f ℓ z Q) / 2
      have hβ' : -deltaStar f ℓ z Q < β' := by dsimp [β']; linarith
      have hβ'_lt : β' < β := by dsimp [β']; linarith
      have hPhi_lt : typeIINormIntegral f ℓ z Q β < typeIINormIntegral f ℓ z Q β' :=
        strictAntiOn_typeIINormIntegral hmeas hℓ hβ' hβ hβ'_lt
      have hlt_sSup : t⁻¹ < sSup S := by
        rw [← hPhi]
        exact hPhi_lt.trans_le (le_csSup hbdd ⟨β', hβ', rfl⟩)
      simpa using inv_strictAnti₀ (inv_pos.2 ht) hlt_sSup
    · intro ht
      have ht_pos : 0 < t := (inv_pos.2 hS_pos).trans ht
      have ht_inv_lt : t⁻¹ < sSup S := by
        simpa using inv_strictAnti₀ (inv_pos.2 hS_pos) ht
      obtain ⟨y, ⟨β, hβ, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne ht_inv_lt
      have hle : (typeIINormIntegral f ℓ z Q β)⁻¹ ≤ t := by
        simpa using inv_anti₀ (inv_pos.2 ht_pos) hy.le
      exact mem_typeIIKSet_iff_exists_typeIINormIntegral.1
        (mem_typeIIKSet_of_le hmeas hℓ (inv_typeIINormIntegral_mem_typeIIKSet hmeas hℓ hβ) hle)
  · refine ⟨0, le_rfl, (typeIIKSet_eq_Ioi_iff_unbounded hmeas hℓ).2 fun C ↦ ?_⟩
    rw [bddAbove_def] at hbdd
    push Not at hbdd
    obtain ⟨_, ⟨β, hβ, rfl⟩, hC⟩ := hbdd C
    exact ⟨β, hβ, hC.le⟩

/-- **Sufficient condition for $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (0, \infty)$** (Lemma 5,
equation (34a)): whenever $Q(\mathcal{L}^\star_{Q,\boldsymbol{z}}) > 0$ (in particular for any
discrete/finite model space or whenever the essential infimum of the empirical risk is attained with
positive $Q$-probability), $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (0, \infty)$. -/
theorem typeIIKSet_eq_Ioi_of_measure_riskMinLevelSet_pos {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : Measurable (empiricalRisk f ℓ z))
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂)
    (hLstar : 0 < Q (riskMinLevelSet f ℓ z Q)) :
    typeIIKSet f ℓ z Q = Ioi 0 := by
  rw [typeIIKSet_eq_Ioi_iff_unbounded hmeas.aemeasurable hℓ]
  intro C
  have hS_meas : MeasurableSet (riskMinLevelSet f ℓ z Q) :=
    hmeas (measurableSet_singleton (deltaStar f ℓ z Q))
  have hS_pos : 0 < Q.real (riskMinLevelSet f ℓ z Q) :=
    ENNReal.toReal_pos hLstar.ne' (measure_ne_top Q _)
  set M_bound := max C 1
  have hM_pos : 0 < M_bound := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  set β := -deltaStar f ℓ z Q + Q.real (riskMinLevelSet f ℓ z Q) / M_bound
  have hβ : -deltaStar f ℓ z Q < β := by
    dsimp [β]
    linarith [div_pos hS_pos hM_pos]
  have hβ_add : β + deltaStar f ℓ z Q = Q.real (riskMinLevelSet f ℓ z Q) / M_bound := by
    dsimp [β]
    ring
  refine ⟨β, hβ, (le_max_left C 1).trans ?_⟩
  have h_ind_le : ∀ᵐ θ ∂Q,
      (riskMinLevelSet f ℓ z Q).indicator (fun _ ↦ (β + deltaStar f ℓ z Q)⁻¹) θ ≤
        (β + empiricalRisk f ℓ z θ)⁻¹ := by
    filter_upwards [ae_add_empiricalRisk_pos (z := z) (Q := Q) hℓ hβ] with θ hθ
    by_cases hmem : θ ∈ riskMinLevelSet f ℓ z Q
    · rw [indicator_of_mem hmem, mem_riskMinLevelSet_iff.1 hmem]
    · rw [indicator_of_notMem hmem]
      exact inv_nonneg.2 hθ.le
  have h_int_le := integral_mono_ae
    ((integrable_const _).indicator hS_meas)
    (integrable_inv_add_empiricalRisk hmeas.aemeasurable hℓ hβ)
    h_ind_le
  rw [integral_indicator_const _ hS_meas, smul_eq_mul, ← typeIINormIntegral_def] at h_int_le
  refine (le_of_eq ?_).trans h_int_le
  rw [hβ_add, inv_div]
  change M_bound = _
  field_simp [hS_pos.ne']

end TypeIIKSetCharacterization

/-! ### Counterexample to the Unconditioned Dichotomy in Lemma 5 -/

section Lemma5Counterexample

/-- **Counterexample to the unconditioned dichotomy in Lemma 5**: on
$\mathcal{M} = \mathbb{R}$ with the uniform probability measure $Q$ on $[0, 1]$, loss function
$\ell(y_1, y_2) = |y_1 - y_2|$ satisfying `IsLossFunction ℓ`, prediction map
$f(\theta, x) = \sqrt{|\theta|}$, and dataset $\boldsymbol{z} = ((0, 0))$, the empirical risk is
$\mathsf{L}_{\boldsymbol{z}}(\theta) = \sqrt{|\theta|}$ with essential infimum
$\delta^\star_{Q,\boldsymbol{z}} = 0$. The admissible set
$\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ is neither $\emptyset$ nor $(0, \infty)$; in fact,
$t = 1/3$ admits no normalizing shift $\beta \in \mathbb{R}$ with $Q$-a.e. positive denominator
$\beta + \mathsf{L}_{\boldsymbol{z}}(\theta) > 0$ (even without requiring
$\beta > -\delta^\star_{Q,\boldsymbol{z}}$). -/
theorem counterexample_lemm_Type2_kset :
    ∃ (f : ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ) (z : Fin 1 → ℝ × ℝ) (Q : Measure ℝ),
      IsLossFunction ℓ ∧ IsProbabilityMeasure Q ∧
      Measurable (empiricalRisk f ℓ z) ∧
      typeIIKSet f ℓ z Q ≠ ∅ ∧ typeIIKSet f ℓ z Q ≠ Ioi 0 ∧
      ¬ ∃ β : ℝ, (∀ᵐ θ ∂Q, 0 < β + empiricalRisk f ℓ z θ) ∧
        ∫ θ, (1 / 3 : ℝ) / (β + empiricalRisk f ℓ z θ) ∂Q = 1 := by
  let f : ℝ → ℝ → ℝ := fun θ _ ↦ Real.sqrt |θ|
  let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ |y₁ - y₂|
  let z : Fin 1 → ℝ × ℝ := fun _ ↦ (0, 0)
  let Q : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    simp [Q, Real.volume_Icc]
  have hℓ : IsLossFunction ℓ := ⟨fun y₁ y₂ ↦ abs_nonneg _, fun y ↦ by simp [ℓ]⟩
  have hL_eq : empiricalRisk f ℓ z = fun θ : ℝ ↦ Real.sqrt |θ| := by
    ext θ
    simp [empiricalRisk, f, ℓ, z, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hmeas : Measurable (empiricalRisk f ℓ z) := by
    rw [hL_eq]
    fun_prop
  have hne : typeIIKSet f ℓ z Q ≠ ∅ :=
    (typeIIKSet_nonempty hmeas.aemeasurable hℓ.1).ne_empty
  have hdelta : deltaStar f ℓ z Q = 0 := by
    refine le_antisymm ?_ (deltaStar_nonneg f ℓ z Q)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set δ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε zero_lt_one
    have hδ_le_one : δ ≤ 1 := min_le_right ε 1
    have hδ_le_ε : δ ≤ ε := min_le_left ε 1
    refine (deltaStar_le_of_measure_pos hδ_pos.le ?_).trans hδ_le_ε
    have hsub : Icc (0 : ℝ) (δ ^ 2) ⊆ riskSublevelSet f ℓ z δ ∩ Icc (0 : ℝ) 1 := by
      intro θ hθ
      refine ⟨?_, ⟨hθ.1, hθ.2.trans (by nlinarith)⟩⟩
      rw [mem_riskSublevelSet_iff, hL_eq]
      dsimp only
      rw [abs_of_nonneg hθ.1, ← Real.sqrt_sq hδ_pos.le]
      exact Real.sqrt_le_sqrt hθ.2
    have hQ_sub : Q (riskSublevelSet f ℓ z δ) =
        volume (riskSublevelSet f ℓ z δ ∩ Icc (0 : ℝ) 1) :=
      Measure.restrict_apply' measurableSet_Icc
    rw [hQ_sub]
    have hvol_pos : (0 : ℝ≥0∞) < volume (Icc (0 : ℝ) (δ ^ 2)) := by
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_pos]
      exact sq_pos_of_pos hδ_pos
    exact hvol_pos.trans_le (measure_mono hsub)
  have hno_third : ¬ ∃ β : ℝ, (∀ᵐ θ ∂Q, 0 < β + empiricalRisk f ℓ z θ) ∧
      ∫ θ, (1 / 3 : ℝ) / (β + empiricalRisk f ℓ z θ) ∂Q = 1 := by
    rintro ⟨β, hpos, hint⟩
    have hβ_nonneg : 0 ≤ β := by
      have := neg_deltaStar_le_of_ae_add_empiricalRisk_pos hpos
      rwa [hdelta, neg_zero] at this
    have h_int_rpow : Integrable (fun θ : ℝ ↦ θ ^ (-(1 / 2 : ℝ))) Q := by
      have h_iv : IntervalIntegrable (fun θ : ℝ ↦ θ ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h_Ioc : IntegrableOn (fun θ : ℝ ↦ θ ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h_iv
      exact h_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm
    have h_val_rpow : ∫ θ, θ ^ (-(1 / 2 : ℝ)) ∂Q = 2 := by
      dsimp [Q]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by norm_num))]
      norm_num
    have h_le_rpow : ∀ᵐ θ ∂Q, (β + empiricalRisk f ℓ z θ)⁻¹ ≤ θ ^ (-(1 / 2 : ℝ)) := by
      have h_Ioc : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1),
          (β + empiricalRisk f ℓ z θ)⁻¹ ≤ θ ^ (-(1 / 2 : ℝ)) := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine ae_of_all volume fun θ hθ ↦ ?_
        rw [hL_eq]
        dsimp only
        rw [abs_of_pos hθ.1, Real.rpow_neg hθ.1.le, ← Real.sqrt_eq_rpow]
        exact inv_anti₀ (Real.sqrt_pos.2 hθ.1) (le_add_of_nonneg_left hβ_nonneg)
      have hQ_eq : Q = volume.restrict (Ioc (0 : ℝ) 1) :=
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
      rwa [hQ_eq]
    have h_int_inv : Integrable (fun θ ↦ (β + empiricalRisk f ℓ z θ)⁻¹) Q := by
      refine h_int_rpow.mono' (hmeas.aemeasurable.const_add β).inv.aestronglyMeasurable ?_
      filter_upwards [hpos, h_le_rpow] with θ hθ_pos hθ_le
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hθ_pos)]
      exact hθ_le
    have h_phi_le : ∫ θ, (β + empiricalRisk f ℓ z θ)⁻¹ ∂Q ≤ 2 := by
      calc ∫ θ, (β + empiricalRisk f ℓ z θ)⁻¹ ∂Q
        _ ≤ ∫ θ, θ ^ (-(1 / 2 : ℝ)) ∂Q := integral_mono_ae h_int_inv h_int_rpow h_le_rpow
        _ = 2 := h_val_rpow
    simp_rw [div_eq_mul_inv] at hint
    rw [integral_const_mul] at hint
    linarith
  refine ⟨f, ℓ, z, Q, hℓ, hQ_prob, hmeas, hne, ?_, hno_third⟩
  intro h_eq_Ioi
  have h_third : (1 / 3 : ℝ) ∈ typeIIKSet f ℓ z Q := by
    rw [h_eq_Ioi]
    norm_num
  obtain ⟨_, β, hβ, hint⟩ := h_third
  exact hno_third ⟨β, ae_add_empiricalRisk_pos hℓ.1 hβ, hint⟩

end Lemma5Counterexample

/-! ### The Type-II Solution Measure
$\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$, Expected Empirical Risk
(Lemma 6), and Upper Bound (Corollary 1) -/

section TypeIISolution

variable {M X Y : Type*} [MeasurableSpace M]

/-- The Type-II Radon–Nikodym density
$\frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\theta)}$
of equation (17). -/
noncomputable def typeIIGibbsDensity (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (θ : M) : ℝ :=
  lam / (typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ)

lemma typeIIGibbsDensity_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) (θ : M) :
    typeIIGibbsDensity f ℓ z Q lam θ =
      lam / (typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ) :=
  rfl

/-- For $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, the Type-II density is strictly
positive and bounded above by $\frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda) +
\delta^\star_{Q,\boldsymbol{z}}}$ $Q$-almost everywhere. -/
lemma ae_typeIIGibbsDensity_pos_and_le {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂)
    {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    ∀ᵐ θ ∂Q, 0 < typeIIGibbsDensity f ℓ z Q lam θ ∧
      typeIIGibbsDensity f ℓ z Q lam θ ≤
        lam / (typeIIKFunction f ℓ z Q lam + deltaStar f ℓ z Q) := by
  have hK : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q lam := typeIIKFunction_mem_Ioi hlam
  have hK_pos : 0 < typeIIKFunction f ℓ z Q lam + deltaStar f ℓ z Q := by linarith
  filter_upwards [ae_add_empiricalRisk_ge (z := z) (Q := Q) hℓ (typeIIKFunction f ℓ z Q lam)]
    with θ hθ
  have hden_pos : 0 < typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ :=
    hK_pos.trans_le hθ
  rw [typeIIGibbsDensity_def]
  refine ⟨div_pos hlam.1 hden_pos, ?_⟩
  exact div_le_div_of_nonneg_left hlam.1.le hK_pos hθ

lemma ae_typeIIGibbsDensity_pos {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂)
    {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    ∀ᵐ θ ∂Q, 0 < typeIIGibbsDensity f ℓ z Q lam θ := by
  filter_upwards [ae_typeIIGibbsDensity_pos_and_le hℓ hlam] with θ hθ using hθ.1

lemma integrable_typeIIGibbsDensity {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    Integrable (typeIIGibbsDensity f ℓ z Q lam) Q := by
  have hK : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q lam := typeIIKFunction_mem_Ioi hlam
  have h := (integrable_inv_add_empiricalRisk hmeas hℓ hK).const_mul lam
  exact h.congr (ae_of_all Q fun θ ↦ (div_eq_mul_inv lam _).symm)

lemma integral_typeIIGibbsDensity {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} {lam : ℝ}
    (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    ∫ θ, typeIIGibbsDensity f ℓ z Q lam θ ∂Q = 1 :=
  integral_div_typeIIKFunction_add_empiricalRisk hlam

/-- The Type-II solution measure $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$
whose Radon–Nikodym derivative with respect to $Q$ is given by equation (17). -/
noncomputable def typeIIGibbsMeasure (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) : Measure M :=
  Q.withDensity (fun θ ↦ ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ))

lemma typeIIGibbsMeasure_def (f : M → X → Y) (ℓ : Y → Y → ℝ) {n : ℕ}
    (z : Fin n → X × Y) (Q : Measure M) (lam : ℝ) :
    typeIIGibbsMeasure f ℓ z Q lam =
      Q.withDensity (fun θ ↦ ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ)) :=
  rfl

/-- **Radon–Nikodym derivative of the Type-II solution measure** (Theorem 1, equation (17)):
$\frac{\mathrm{d}\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}}{\mathrm{d}Q}
(\theta) = \frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda) +
\mathsf{L}_{\boldsymbol{z}}(\theta)}$ $Q$-almost everywhere. -/
theorem rnDeriv_typeIIGibbsMeasure_ae_eq {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [SigmaFinite Q] {lam : ℝ}
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) :
    (typeIIGibbsMeasure f ℓ z Q lam).rnDeriv Q =ᵐ[Q]
      fun θ ↦ ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ) := by
  rw [typeIIGibbsMeasure_def]
  refine Measure.rnDeriv_withDensity₀ Q ?_
  unfold typeIIGibbsDensity
  exact (aemeasurable_const.div (hmeas.const_add _)).ennreal_ofReal

/-- Real-valued Radon–Nikodym derivative form of Theorem 1, equation (17). -/
theorem toReal_rnDeriv_typeIIGibbsMeasure_ae_eq {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [SigmaFinite Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    (fun θ ↦ ((typeIIGibbsMeasure f ℓ z Q lam).rnDeriv Q θ).toReal) =ᵐ[Q]
      typeIIGibbsDensity f ℓ z Q lam := by
  filter_upwards [rnDeriv_typeIIGibbsMeasure_ae_eq (lam := lam) hmeas,
    ae_typeIIGibbsDensity_pos hℓ hlam] with θ hθ hpos
  rw [hθ, ENNReal.toReal_ofReal hpos.le]

/-- For $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, the Type-II solution
$\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ is a probability measure. -/
theorem isProbabilityMeasure_typeIIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    IsProbabilityMeasure (typeIIGibbsMeasure f ℓ z Q lam) := by
  constructor
  rw [typeIIGibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_typeIIGibbsDensity hmeas hℓ hlam)
      ((ae_typeIIGibbsDensity_pos hℓ hlam).mono fun _ h ↦ h.le),
    integral_typeIIGibbsDensity hlam, ENNReal.ofReal_one]

/-- The reference measure $Q$ is absolutely continuous with respect to
$\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$. -/
theorem absolutelyContinuous_typeIIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M}
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    Q ≪ typeIIGibbsMeasure f ℓ z Q lam := by
  have hdens_meas : AEMeasurable
      (fun θ ↦ ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ)) Q := by
    unfold typeIIGibbsDensity
    exact (aemeasurable_const.div (hmeas.const_add _)).ennreal_ofReal
  refine withDensity_absolutelyContinuous' hdens_meas ?_
  filter_upwards [ae_typeIIGibbsDensity_pos hℓ hlam] with θ hθ
  exact (ENNReal.ofReal_pos.2 hθ).ne'

/-- $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ belongs to the mutual
absolute continuity domain $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$. -/
theorem typeIIGibbsMeasure_mem_mutualACDomain {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    typeIIGibbsMeasure f ℓ z Q lam ∈ mutualACDomain Q :=
  mem_mutualACDomain_iff.2 ⟨isProbabilityMeasure_typeIIGibbsMeasure hmeas hℓ hlam,
    absolutelyContinuous_typeIIGibbsMeasure hmeas hℓ hlam,
    withDensity_absolutelyContinuous Q _⟩

/-- $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ belongs to the Type-II
domain $\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$. -/
theorem typeIIGibbsMeasure_mem_typeIIDomain {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    typeIIGibbsMeasure f ℓ z Q lam ∈ typeIIDomain Q :=
  mutualACDomain_subset_typeIIDomain Q (typeIIGibbsMeasure_mem_mutualACDomain hmeas hℓ hlam)

/-- $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ belongs to the Type-I
domain $\triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$. -/
theorem typeIIGibbsMeasure_mem_typeIDomain {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    typeIIGibbsMeasure f ℓ z Q lam ∈ typeIDomain Q :=
  mutualACDomain_subset_typeIDomain Q (typeIIGibbsMeasure_mem_mutualACDomain hmeas hℓ hlam)

/-- $Q$-almost everywhere algebraic decomposition
$\frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\theta)}
\mathsf{L}_{\boldsymbol{z}}(\theta) = \lambda - \bar{K}_{Q,\boldsymbol{z}}(\lambda)
\frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\theta)}$. -/
lemma ae_typeIIGibbsDensity_mul_empiricalRisk {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂)
    {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    (fun θ ↦ typeIIGibbsDensity f ℓ z Q lam θ * empiricalRisk f ℓ z θ) =ᵐ[Q]
      fun θ ↦ lam - typeIIKFunction f ℓ z Q lam * typeIIGibbsDensity f ℓ z Q lam θ := by
  have hK : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q lam := typeIIKFunction_mem_Ioi hlam
  filter_upwards [ae_add_empiricalRisk_pos (z := z) (Q := Q) hℓ hK] with θ hθ
  rw [typeIIGibbsDensity_def]
  have hne : typeIIKFunction f ℓ z Q lam + empiricalRisk f ℓ z θ ≠ 0 := hθ.ne'
  field_simp [hne]
  ring

/-- For $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, the empirical risk is always integrable
with respect to $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$. -/
theorem integrable_empiricalRisk_typeIIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsFiniteMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    Integrable (empiricalRisk f ℓ z) (typeIIGibbsMeasure f ℓ z Q lam) := by
  have hdens_meas : AEMeasurable
      (fun θ ↦ ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ)) Q := by
    unfold typeIIGibbsDensity
    exact (aemeasurable_const.div (hmeas.const_add _)).ennreal_ofReal
  rw [typeIIGibbsMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hdens_meas
      (ae_of_all Q fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_ae : (fun θ : M ↦ (ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ)).toReal •
      empiricalRisk f ℓ z θ) =ᵐ[Q]
      fun θ : M ↦ lam - typeIIKFunction f ℓ z Q lam * typeIIGibbsDensity f ℓ z Q lam θ := by
    filter_upwards [ae_typeIIGibbsDensity_pos hℓ hlam,
      ae_typeIIGibbsDensity_mul_empiricalRisk hℓ hlam] with θ hpos hmul
    rw [smul_eq_mul, ENNReal.toReal_ofReal hpos.le, hmul]
  rw [integrable_congr h_ae]
  exact (integrable_const lam).sub
    ((integrable_typeIIGibbsDensity hmeas hℓ hlam).const_mul _)

/-- **Closed-form Expected Empirical Risk of the Type-II Solution** (Lemma 6, equation (35)): for
all $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
$$\mathsf{R}_{\boldsymbol{z}}\left(\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}
\right) = \lambda - \bar{K}_{Q,\boldsymbol{z}}(\lambda).$$ -/
theorem expectedEmpiricalRisk_typeIIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    expectedEmpiricalRisk f ℓ z (typeIIGibbsMeasure f ℓ z Q lam) =
      lam - typeIIKFunction f ℓ z Q lam := by
  have hdens_meas : AEMeasurable
      (fun θ ↦ ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ)) Q := by
    unfold typeIIGibbsDensity
    exact (aemeasurable_const.div (hmeas.const_add _)).ennreal_ofReal
  rw [expectedEmpiricalRisk_def, typeIIGibbsMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hdens_meas
      (ae_of_all Q fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_ae : (fun θ : M ↦ (ENNReal.ofReal (typeIIGibbsDensity f ℓ z Q lam θ)).toReal •
      empiricalRisk f ℓ z θ) =ᵐ[Q]
      fun θ : M ↦ lam - typeIIKFunction f ℓ z Q lam * typeIIGibbsDensity f ℓ z Q lam θ := by
    filter_upwards [ae_typeIIGibbsDensity_pos hℓ hlam,
      ae_typeIIGibbsDensity_mul_empiricalRisk hℓ hlam] with θ hpos hmul
    rw [smul_eq_mul, ENNReal.toReal_ofReal hpos.le, hmul]
  rw [integral_congr_ae h_ae,
    integral_sub (integrable_const lam)
      ((integrable_typeIIGibbsDensity hmeas hℓ hlam).const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_typeIIGibbsDensity hlam, mul_one]

/-- **Upper Bound on the Expected Empirical Risk of the Type-II Solution** (Corollary 1,
equation (36)): for all $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
$$\mathsf{R}_{\boldsymbol{z}}\left(\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}
\right) < \lambda + \delta^\star_{Q,\boldsymbol{z}}.$$ -/
theorem expectedEmpiricalRisk_typeIIGibbsMeasure_lt {f : M → X → Y} {ℓ : Y → Y → ℝ} {n : ℕ}
    {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    expectedEmpiricalRisk f ℓ z (typeIIGibbsMeasure f ℓ z Q lam) <
      lam + deltaStar f ℓ z Q := by
  rw [expectedEmpiricalRisk_typeIIGibbsMeasure hmeas hℓ hlam]
  have hK : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q lam := typeIIKFunction_mem_Ioi hlam
  linarith

/-- Lower bound $\delta^\star_{Q,\boldsymbol{z}} \le
\mathsf{R}_{\boldsymbol{z}}(\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}})$ on
the expected empirical risk of the Type-II solution. -/
theorem deltaStar_le_expectedEmpiricalRisk_typeIIGibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ}
    {n : ℕ} {z : Fin n → X × Y} {Q : Measure M} [IsProbabilityMeasure Q]
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q)
    (hℓ : ∀ y₁ y₂ : Y, 0 ≤ ℓ y₁ y₂) {lam : ℝ} (hlam : lam ∈ typeIIKSet f ℓ z Q) :
    deltaStar f ℓ z Q ≤
      expectedEmpiricalRisk f ℓ z (typeIIGibbsMeasure f ℓ z Q lam) := by
  have hK : -deltaStar f ℓ z Q < typeIIKFunction f ℓ z Q lam := typeIIKFunction_mem_Ioi hlam
  have hPhi := typeIINormIntegral_le_inv hmeas hℓ hK
  rw [typeIINormIntegral_typeIIKFunction hlam] at hPhi
  have hK_pos : 0 < typeIIKFunction f ℓ z Q lam + deltaStar f ℓ z Q := by linarith
  have hle : typeIIKFunction f ℓ z Q lam + deltaStar f ℓ z Q ≤ lam := by
    have := inv_anti₀ (inv_pos.2 hlam.1) hPhi
    simpa [inv_inv] using this
  rw [expectedEmpiricalRisk_typeIIGibbsMeasure hmeas hℓ hlam]
  linarith

end TypeIISolution

end Papers.arxiv_2306_07123
