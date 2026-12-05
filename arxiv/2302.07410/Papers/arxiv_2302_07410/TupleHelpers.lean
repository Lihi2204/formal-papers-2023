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

import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Shared Tuple Overlap Helpers for the $GI^B/GI/\infty$ Queue

Shared probability, independence, finite-tuple order-statistic, and exponential-tail integration
helpers extracted from `Papers/arxiv_2302_07410/BatchTuple.lean` and
`Papers/arxiv_2302_07410/SharedBatchTuple.lean`.

## Main declarations

- Independence and integration: `indepFun_measureReal_setOf_pair`, `indepFun_integral_uncurry`,
  `isProb_of_hasLaw`, `integrable_pow_of_mem_Icc`, `one_sub_integral_eq_integral_one_sub`,
  `prod_exp_neg_le_one`, `integral_pi_prod`, `iIndepFun_sigma_eval`, `service_prod_mem_prob`.
- Finite-tuple extrema: `finInf`, `finSup`, `measurable_finInf`, `measurable_finSup`,
  `batchMin_eq_finInf`, `batchMax_eq_finSup`, `prob_lt_finInf_service`, `prob_lt_finSup_service`.
- Exponential helpers: `lintegral_exp_neg_mul_Ioi`, `cdf_expMeasure_gap`,
  `integrable_expMeasure_service`, `integral_eq_integral_inv_mul_of_exp_tail`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07410

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal

/-! ### 1. Independence, Product-Measure, and Integrability Helpers -/

section IndependenceAndIntegration

/-- Disintegrate `P.real {ω | (X ω, Y ω) ∈ E}` for independent `X` and `Y`. -/
lemma indepFun_measureReal_setOf_pair {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    {E : Set (α × β)} (hE : MeasurableSet E) :
    P.real {ω | (X ω, Y ω) ∈ E} = ∫ ω, (P.map Y).real {y | (X ω, y) ∈ E} ∂P := by
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
  have h1 : P.real {ω | (X ω, Y ω) ∈ E} = ((P.map X).prod (P.map Y)).real E := by
    change (P ((fun ω ↦ (X ω, Y ω)) ⁻¹' E)).toReal = _
    rw [← Measure.map_apply (hX.prodMk hY) hE, hmap]; rfl
  have hsec_eq : ∀ x : α, (P.map Y).real {y | (x, y) ∈ E} =
      ∫ y, E.indicator (1 : α × β → ℝ) (x, y) ∂(P.map Y) := fun x ↦ by
    have hsec : MeasurableSet {y | (x, y) ∈ E} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    rw [← integral_indicator_one hsec]; congr 1 with y
  have h2 : ((P.map X).prod (P.map Y)).real E =
      ∫ x, (P.map Y).real {y | (x, y) ∈ E} ∂(P.map X) := by
    rw [← integral_indicator_one hE]
    have hint : Integrable (E.indicator (1 : α × β → ℝ)) ((P.map X).prod (P.map Y)) :=
      (integrable_const (1 : ℝ)).indicator hE
    rw [integral_prod _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only; rw [hsec_eq x]
  have hsm : StronglyMeasurable (fun x ↦ (P.map Y).real {y | (x, y) ∈ E}) := by
    simp_rw [hsec_eq]
    have hunc : StronglyMeasurable
        (Function.uncurry fun x y ↦ E.indicator (1 : α × β → ℝ) (x, y)) :=
      (measurable_const.indicator hE).stronglyMeasurable
    exact hunc.integral_prod_right (ν := P.map Y)
  rw [h1, h2, integral_map hX.aemeasurable hsm.aestronglyMeasurable]

/-- Fubini disintegration for `∫ ω, g (X ω) (Y ω) ∂P` when `X` and `Y` are independent. -/
lemma indepFun_integral_uncurry {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    {g : α → β → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_bound : ∀ p : α × β, ‖g p.1 p.2‖ ≤ 1) :
    ∫ ω, g (X ω) (Y ω) ∂P = ∫ ω, ∫ y, g (X ω) y ∂(P.map Y) ∂P := by
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
  have hint_prod : Integrable (Function.uncurry g) ((P.map X).prod (P.map Y)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bound)
  have h1 : ∫ ω, g (X ω) (Y ω) ∂P = ∫ p, Function.uncurry g p ∂((P.map X).prod (P.map Y)) := by
    rw [← hmap, integral_map (hX.prodMk hY).aemeasurable hg_meas.aestronglyMeasurable]; rfl
  have hsm : StronglyMeasurable (fun x ↦ ∫ y, g x y ∂(P.map Y)) :=
    hg_meas.stronglyMeasurable.integral_prod_right (ν := P.map Y)
  rw [h1, integral_prod _ hint_prod]; simp only [Function.uncurry_apply_pair]
  exact integral_map hX.aemeasurable hsm.aestronglyMeasurable

/-- If `X` has law `μ` under a probability measure `P`, then `μ` is a probability measure. -/
lemma isProb_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α} {X : Ω → α} (hX : HasLaw X μ P) :
    IsProbabilityMeasure μ := ⟨by
  rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- For `x ∈ [0, 1]`, `b ↦ x ^ b` is integrable against any probability measure on `ℕ`. -/
lemma integrable_pow_of_mem_Icc {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Integrable (fun b : ℕ ↦ x ^ b) μ :=
  Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1 (Filter.Eventually.of_forall
    fun b ↦ by rw [Real.norm_of_nonneg (pow_nonneg hx0 b)]; exact pow_le_one₀ hx0 hx1)

/-- Rewrite `1 - ∫ x, f x ∂μ` as `∫ x, (1 - f x) ∂μ` on a probability space. -/
lemma one_sub_integral_eq_integral_one_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) :
    1 - ∫ x, f x ∂μ = ∫ x, (1 - f x) ∂μ := by
  rw [integral_sub (integrable_const 1) hf, integral_const, probReal_univ, one_smul]

/-- A finite product of exponentials `exp (-f i)` with `0 ≤ f i` is at most `1`. -/
lemma prod_exp_neg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, Real.exp (-f i)) ≤ 1 := by
  rw [← Real.exp_sum, Real.exp_le_one_iff, Finset.sum_neg_distrib]; linarith [Finset.sum_nonneg hf]

/-- Factorize the integral of `∏ i, f i (b i)` under `Measure.pi μ` on `Fin k → ℕ`. -/
lemma integral_pi_prod {k : ℕ} (μ : Fin k → Measure ℕ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : Fin k → ℕ → ℝ) :
    ∫ b : Fin k → ℕ, (∏ i : Fin k, f i (b i)) ∂(Measure.pi μ) =
      ∏ i : Fin k, ∫ n : ℕ, f i n ∂(μ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmp := measurePreserving_piFinSuccAbove μ 0
    have he : (fun b : Fin (k + 1) → ℕ ↦ ∏ i : Fin (k + 1), f i (b i)) =
        fun b ↦ (fun p : ℕ × (Fin k → ℕ) ↦ f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℕ) 0 b) := by
      ext b; simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ, Fin.tail]
    rw [he, hmp.integral_comp'
      (fun p : ℕ × (Fin k → ℕ) ↦ f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))]
    simp_rw [Fin.succAbove_zero]
    rw [integral_prod_mul (f := f 0) (g := fun y : Fin k → ℕ ↦ ∏ i : Fin k, f i.succ (y i)),
      ih (fun i ↦ μ i.succ) (fun i ↦ f i.succ), Fin.prod_univ_succ]

/-- Block-wise measurable functions of a sigma-indexed `iIndepFun` family are `iIndepFun`. -/
lemma iIndepFun_sigma_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} {b : ι → ℕ} {X : (Σ i : ι, Fin (b i)) → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ p, Measurable (X p))
    {G : ∀ i : ι, (Fin (b i) → ℝ) → ℝ} (hG : ∀ i, Measurable (G i)) :
    iIndepFun (fun i : ι ↦ fun ω ↦ G i (fun j : Fin (b i) ↦ X ⟨i, j⟩ ω)) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s E hE
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ← ih (fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))]
    let S : Finset (Σ i : ι, Fin (b i)) := Finset.univ.image fun j : Fin (b a) ↦ ⟨a, j⟩
    let T : Finset (Σ i : ι, Fin (b i)) :=
      s.biUnion fun i ↦ Finset.univ.image fun j : Fin (b i) ↦ ⟨i, j⟩
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]; intro p hpS hpT
      rcases Finset.mem_image.mp hpS with ⟨j₁, _, rfl⟩
      rcases Finset.mem_biUnion.mp hpT with ⟨i, hi, hpT'⟩
      rcases Finset.mem_image.mp hpT' with ⟨j₂, _, heq⟩
      exact ha ((Sigma.mk.inj_iff.mp heq).1 ▸ hi)
    have hind := hX_indep.indepFun_finset S T hST hX_meas
    let φ₁ : (S → ℝ) → ℝ := fun f ↦
      G a (fun j : Fin (b a) ↦ f ⟨⟨a, j⟩, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
    let φ₂ : (T → ℝ) → (s → ℝ) := fun f i ↦
      G i.1 (fun j : Fin (b i.1) ↦ f ⟨⟨i.1, j⟩,
        Finset.mem_biUnion.mpr ⟨i.1, i.2, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩⟩)
    have hφ₁ : Measurable φ₁ := (hG a).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    have hφ₂ : Measurable φ₂ := Measurable.of_eval fun i ↦
      (hG i.1).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    have hmul := (hind.comp hφ₁ hφ₂).measure_inter_preimage_eq_mul _ _
      (hE a (Finset.mem_insert_self a s))
      (.univ_pi fun i : s ↦ hE i.1 (Finset.mem_insert_of_mem i.2))
    dsimp only [Function.comp_def, φ₁, φ₂] at hmul
    have hpreB : ((fun ω (i : s) ↦ G i.1 (fun j : Fin (b i.1) ↦ X ⟨i.1, j⟩ ω)) ⁻¹'
        (Set.univ.pi fun i : s ↦ E i.1)) =
        ⋂ i ∈ s, (fun ω ↦ G i (fun j : Fin (b i) ↦ X ⟨i, j⟩ ω)) ⁻¹' E i := by ext ω; simp
    rwa [hpreB] at hmul

/-- Joint probability that the first `b i` service times of batch `idx i` fall in `A i`. -/
lemma service_prod_mem_prob {Ω : Type*} [MeasurableSpace Ω] {μS : Measure ℝ}
    {S : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS_meas : ∀ n j, Measurable (S n j)) (hS_law : ∀ n j, HasLaw (S n j) μS P)
    (hS_indep : iIndepFun (fun p : ℕ × ℕ ↦ S p.1 p.2) P)
    {m : ℕ} {idx : Fin (m + 1) → ℕ} (hidx : StrictMono idx)
    (b : Fin (m + 1) → ℕ) (A : Fin (m + 1) → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    P.real {ω | ∀ i : Fin (m + 1), ∀ j ∈ range (b i), S (idx i) j ω ∈ A i} =
      ∏ i : Fin (m + 1), (μS.real (A i)) ^ (b i) := by
  let κ := Σ i : Fin (m + 1), Fin (b i)
  have hinj : Function.Injective (fun p : κ ↦ (idx p.1, p.2.1)) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; simp only [Prod.mk.injEq] at h
    have hi : i₁ = i₂ := hidx.injective h.1; subst hi
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h.2))
  have hind : iIndepFun (fun p : κ ↦ S (idx p.1) p.2.1) P := hS_indep.precomp hinj
  have hpre : {ω | ∀ i : Fin (m + 1), ∀ j ∈ range (b i), S (idx i) j ω ∈ A i} =
      (fun ω (p : κ) ↦ S (idx p.1) p.2.1 ω) ⁻¹' (Set.univ.pi fun p : κ ↦ A p.1) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      Finset.mem_range]
    exact ⟨fun h p _ ↦ h p.1 p.2.1 p.2.2, fun h i j hj ↦ h ⟨i, ⟨j, hj⟩⟩ trivial⟩
  rw [hpre, Measure.real, ← Measure.map_apply
      (Measurable.of_eval fun p : κ ↦ hS_meas (idx p.1) p.2.1) (.univ_pi fun p : κ ↦ hA p.1),
    hind.map_fun_eq_pi_map fun p : κ ↦ (hS_meas (idx p.1) p.2.1).aemeasurable,
    Measure.pi_pi, ENNReal.toReal_prod, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfac : ∀ j : Fin (b i), (P.map (S (idx i) j.1) (A i)).toReal = μS.real (A i) :=
    fun j ↦ by rw [(hS_law (idx i) j.1).map_eq]; rfl
  rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end IndependenceAndIntegration

/-! ### 2. Finite-Tuple Order Statistics and Batch Tail Probabilities -/

section FiniteTupleExtrema

/-- Minimum of a `Fin b`-indexed tuple of real numbers (defaulting to `0` when `b = 0`). -/
def finInf (b : ℕ) (v : Fin b → ℝ) : ℝ :=
  if h : 0 < b then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) v else 0

/-- Definitional formula for `finInf`. -/
lemma finInf_def (b : ℕ) : finInf b = fun v : Fin b → ℝ ↦
    if h : 0 < b then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) v else 0 := by
  rfl

/-- On a nonempty tuple (`0 < b`), `finInf b v` equals the infimum over `Finset.univ`. -/
@[simp] lemma finInf_of_pos {b : ℕ} (hb : 0 < b) (v : Fin b → ℝ) : finInf b v =
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hb)) v := by
  simp [finInf_def, hb]

/-- Maximum of a `Fin b`-indexed tuple of real numbers (defaulting to `0` when `b = 0`). -/
def finSup (b : ℕ) (v : Fin b → ℝ) : ℝ :=
  if h : 0 < b then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) v else 0

/-- Definitional formula for `finSup`. -/
lemma finSup_def (b : ℕ) : finSup b = fun v : Fin b → ℝ ↦
    if h : 0 < b then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) v else 0 := by
  rfl

/-- On a nonempty tuple (`0 < b`), `finSup b v` equals the supremum over `Finset.univ`. -/
@[simp] lemma finSup_of_pos {b : ℕ} (hb : 0 < b) (v : Fin b → ℝ) : finSup b v =
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hb)) v := by
  simp [finSup_def, hb]

/-- Measurability of `finInf b` on `Fin b → ℝ`. -/
lemma measurable_finInf (b : ℕ) : Measurable (finInf b) := by
  rw [finInf_def]; split_ifs
  · exact measurable_finset_inf' _ fun j _ ↦ measurable_pi_apply j
  · exact measurable_const

/-- Measurability of `finSup b` on `Fin b → ℝ`. -/
lemma measurable_finSup (b : ℕ) : Measurable (finSup b) := by
  rw [finSup_def]; split_ifs
  · exact measurable_finset_sup' _ fun j _ ↦ measurable_pi_apply j
  · exact measurable_const

/-- Express `batchMin X B' ω` via `finInf` applied to the prefix of length `B' ω`. -/
lemma batchMin_eq_finInf {Ω : Type*} (X : ℕ → Ω → ℝ) (B' : Ω → ℕ) (ω : Ω) :
    batchMin X B' ω = finInf (B' ω) (fun j : Fin (B' ω) ↦ X j.1 ω) := by
  rw [finInf_def]; split_ifs with hb
  · rw [batchMin_of_pos _ hb]; refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff]; intro j _
      exact Finset.inf'_le (fun r ↦ X r ω) (Finset.mem_range.mpr j.2)
    · rw [Finset.le_inf'_iff]; intro r hr
      exact Finset.inf'_le (fun j : Fin (B' ω) ↦ X j.1 ω)
        (Finset.mem_univ ⟨r, Finset.mem_range.mp hr⟩)
  · simp [batchMin_def, hb]

/-- Express `batchMax X B' ω` via `finSup` applied to the prefix of length `B' ω`. -/
lemma batchMax_eq_finSup {Ω : Type*} (X : ℕ → Ω → ℝ) (B' : Ω → ℕ) (ω : Ω) :
    batchMax X B' ω = finSup (B' ω) (fun j : Fin (B' ω) ↦ X j.1 ω) := by
  rw [finSup_def]; split_ifs with hb
  · rw [batchMax_of_pos _ hb]; refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro r hr
      exact Finset.le_sup' (fun j : Fin (B' ω) ↦ X j.1 ω)
        (Finset.mem_univ ⟨r, Finset.mem_range.mp hr⟩)
    · rw [Finset.sup'_le_iff]; intro j _
      exact Finset.le_sup' (fun r ↦ X r ω) (Finset.mem_range.mpr j.2)
  · simp [batchMax_def, hb]

/-- Upper-tail probability of the minimum of `b ≥ 1` i.i.d. batch service times. -/
lemma prob_lt_finInf_service {Ω : Type*} [MeasurableSpace Ω] {μS : Measure ℝ}
    {S : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS_meas : ∀ n j, Measurable (S n j)) (hS_law : ∀ n j, HasLaw (S n j) μS P)
    (hS_indep : iIndepFun (fun p : ℕ × ℕ ↦ S p.1 p.2) P) (n b : ℕ) (hb : 1 ≤ b) (x : ℝ) :
    P.real {ω | x < finInf b (fun j : Fin b ↦ S n j.1 ω)} = (survivalFun μS x) ^ b := by
  have hμS_prob : IsProbabilityMeasure μS := isProb_of_hasLaw (hS_law n 0)
  have hev : {ω | x < finInf b (fun j : Fin b ↦ S n j.1 ω)} =
      {ω | ∀ i : Fin 1, ∀ j ∈ range b, S ((fun _ : Fin 1 ↦ n) i) j ω ∈ Ioi x} := by
    ext ω; simp only [finInf_of_pos hb, Finset.lt_inf'_iff, Finset.mem_univ, forall_true_left,
      Set.mem_ofPred_eq, Finset.mem_range, Set.mem_Ioi]
    exact ⟨fun h _ j hj ↦ h ⟨j, hj⟩, fun h j ↦ h 0 j.1 j.2⟩
  rw [hev, service_prod_mem_prob hS_meas hS_law hS_indep
    (fun a b hab ↦ absurd (Fin.ext (by omega)) hab.ne) (fun _ ↦ b) (fun _ ↦ Ioi x)
    (fun _ ↦ measurableSet_Ioi), Fin.prod_univ_one, ← survivalFun_eq_measureReal_Ioi]

/-- Upper-tail probability of the maximum of `b ≥ 1` i.i.d. batch service times. -/
lemma prob_lt_finSup_service {Ω : Type*} [MeasurableSpace Ω] {μS : Measure ℝ}
    {S : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS_meas : ∀ n j, Measurable (S n j)) (hS_law : ∀ n j, HasLaw (S n j) μS P)
    (hS_indep : iIndepFun (fun p : ℕ × ℕ ↦ S p.1 p.2) P) (n b : ℕ) (hb : 1 ≤ b) (x : ℝ) :
    P.real {ω | x < finSup b (fun j : Fin b ↦ S n j.1 ω)} = 1 - (cdf μS x) ^ b := by
  have hμS_prob : IsProbabilityMeasure μS := isProb_of_hasLaw (hS_law n 0)
  have hm_le : MeasurableSet {ω | finSup b (fun j : Fin b ↦ S n j.1 ω) ≤ x} := measurableSet_le
    ((measurable_finSup b).comp (Measurable.of_eval fun j ↦ hS_meas n j.1)) measurable_const
  have hcompl : {ω | finSup b (fun j : Fin b ↦ S n j.1 ω) ≤ x}ᶜ =
      {ω | x < finSup b (fun j : Fin b ↦ S n j.1 ω)} := by ext ω; simp
  have hev : {ω | finSup b (fun j : Fin b ↦ S n j.1 ω) ≤ x} =
      {ω | ∀ i : Fin 1, ∀ j ∈ range b, S ((fun _ : Fin 1 ↦ n) i) j ω ∈ Iic x} := by
    ext ω; simp only [finSup_of_pos hb, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
      Set.mem_ofPred_eq, Finset.mem_range, Set.mem_Iic]
    exact ⟨fun h _ j hj ↦ h ⟨j, hj⟩, fun h j ↦ h 0 j.1 j.2⟩
  have htot := measureReal_add_measureReal_compl (μ := P) hm_le
  rw [probReal_univ, hcompl, hev, service_prod_mem_prob hS_meas hS_law hS_indep
    (fun a b hab ↦ absurd (Fin.ext (by omega)) hab.ne) (fun _ ↦ b) (fun _ ↦ Iic x)
    (fun _ ↦ measurableSet_Iic), Fin.prod_univ_one, ← cdf_eq_real] at htot
  linarith

end FiniteTupleExtrema

/-! ### 3. Exponential Tail and Layer-Cake Expectation Helpers -/

section ExponentialHelpers

/-- Lebesgue integral of `t ↦ ENNReal.ofReal (Real.exp (-(c * t)))` over `(0, ∞)` for `0 < c`. -/
lemma lintegral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * t))) = ENNReal.ofReal c⁻¹ := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * t))) (Ioi 0) := by
    have h := integrableOn_exp_neg_mul_of_isBigO_exp (a := 0) (b := c) (c := 0)
      (f := fun _ : ℝ ↦ (1 : ℝ)) (continuousOn_const.locallyIntegrableOn measurableSet_Ici)
      (by simp [Asymptotics.isBigO_refl]) hc
    exact (by simpa using h : IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * t))) (Ici 0)).mono_set
      Ioi_subset_Ici_self
  have heq : ∫ t in Ioi (0 : ℝ), Real.exp (-(c * t)) = c⁻¹ := by
    have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-(c * t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-c * t ^ (1 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [Real.rpow_one, neg_mul]
    have hG2 : Real.Gamma (1 + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hcongr, integral_exp_neg_mul_rpow (p := 1) zero_lt_one hc, neg_div,
      div_self one_ne_zero, Real.rpow_neg_one, hG2, mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _), heq]

/-- CDF of `expMeasure mu` evaluated at `t + (A_{n_k} - A_{n_i})` for `0 ≤ t` and `i ≤ m`. -/
lemma cdf_expMeasure_gap {Ω : Type*} {ξ : ℕ → Ω → ℝ} (hξ : ∀ n ω, 0 ≤ ξ n ω) {mu : ℝ}
    (hmu : 0 < mu) {m : ℕ} {idx : Fin (m + 1) → ℕ} (hidx : StrictMono idx) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin (m + 1)) (ω : Ω) :
    cdf (expMeasure mu) (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i) ω)) =
      1 - Real.exp (-(mu *
        (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i) ω)))) := by
  have hsurv := survivalFun_expMeasure_of_nonneg hmu (add_nonneg ht
    (arrivalTime_sub_nonneg_of_le hξ (hidx.monotone (Fin.le_last i)) ω))
  rw [survivalFun_def, neg_mul] at hsurv; linarith

/-- A nonnegative measurable random variable with law `expMeasure mu` (`0 < mu`) is integrable. -/
lemma integrable_expMeasure_service {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {mu : ℝ} (hmu : 0 < mu) {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_law : HasLaw X (expMeasure mu) P) (hX_nn : ∀ ω, 0 ≤ X ω) : Integrable X P := by
  have hμ_prob : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  refine ⟨hX_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun ω ↦ ‖X ω‖ₑ) = fun ω ↦ ENNReal.ofReal (X ω) by
    ext ω; rw [← ofReal_norm, Real.norm_of_nonneg (hX_nn ω)],
    lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall hX_nn) hX_meas.aemeasurable]
  have hmeas_lt : ∀ t ∈ Ioi (0 : ℝ),
      P {ω | t < X ω} = ENNReal.ofReal (Real.exp (-(mu * t))) := fun t ht ↦ by
    rw [show {ω | t < X ω} = X ⁻¹' Ioi t from rfl,
      ← Measure.map_apply hX_meas measurableSet_Ioi, hX_law.map_eq,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change ENNReal.ofReal ((expMeasure mu).real (Ioi t)) = _
    rw [← survivalFun_eq_measureReal_Ioi, survivalFun_expMeasure_of_nonneg hmu (le_of_lt ht),
      neg_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi hmeas_lt, lintegral_exp_neg_mul_Ioi hmu]
  exact ENNReal.ofReal_lt_top

/-- Layer-cake expectation identity for `Z ≥ 0` with exponential conditional tail `C ω`, `Φ ω`. -/
lemma integral_eq_integral_inv_mul_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z C Φ : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_int : Integrable Z P)
    (hC_meas : Measurable C) (hC_pos : ∀ ω, 0 < C ω) (hΦ_meas : Measurable Φ)
    (hΦ_nn : ∀ ω, 0 ≤ Φ ω) (hInv_int : Integrable (fun ω ↦ (C ω)⁻¹ * Φ ω) P)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P {ω | t < Z ω} = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(C ω * t)) * Φ ω) ∂P) :
    ∫ ω, Z ω ∂P = ∫ ω, (C ω)⁻¹ * Φ ω ∂P := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hZ_int]
  have hneg : ∫⁻ ω, ENNReal.ofReal (-Z ω) ∂P = 0 := by
    rw [show (fun ω ↦ ENNReal.ofReal (-Z ω)) = fun _ ↦ 0 from
      funext fun ω ↦ ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hZ_nn ω)), lintegral_zero]
  rw [hneg, ENNReal.toReal_zero, sub_zero,
    lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall hZ_nn) hZ_meas.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ htail t (le_of_lt ht)]
  have hmeas_pair : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) ↦
      ENNReal.ofReal (Real.exp (-(C ω * t)) * Φ ω)) :=
    ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      ((hC_meas.comp measurable_snd).mul measurable_fst).neg).mul (hΦ_meas.comp measurable_snd))
  rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
  have hinner : ∀ ω : Ω, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(C ω * t)) * Φ ω)) =
      ENNReal.ofReal ((C ω)⁻¹ * Φ ω) := fun ω ↦ by
    have hfac : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-(C ω * t)) * Φ ω) =
        ENNReal.ofReal (Real.exp (-(C ω * t))) * ENNReal.ofReal (Φ ω) :=
      fun t ↦ ENNReal.ofReal_mul (Real.exp_nonneg _)
    simp_rw [hfac]; rw [lintegral_mul_const (ENNReal.ofReal (Φ ω)) (f := fun t : ℝ ↦
        ENNReal.ofReal (Real.exp (-(C ω * t)))) (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)),
      lintegral_exp_neg_mul_Ioi (hC_pos ω), ← ENNReal.ofReal_mul (inv_nonneg.mpr (hC_pos ω).le)]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal hInv_int (Filter.Eventually.of_forall fun ω ↦
      mul_nonneg (inv_nonneg.mpr (hC_pos ω).le) (hΦ_nn ω)), ENNReal.toReal_ofReal
    (integral_nonneg fun ω ↦ mul_nonneg (inv_nonneg.mpr (hC_pos ω).le) (hΦ_nn ω))]

end ExponentialHelpers

end Papers.arxiv_2302_07410
