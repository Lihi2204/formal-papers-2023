module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ivkovic, Serap Oztop, Seyyed
   Mohammad Tabatabaie, "Dynamical properties and some classes of non-porous subsets",
   arXiv:2301.02908, https://arxiv.org/abs/2301.02908, DOI: https://doi.org/10.11650/tjm/231204.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2301_02908.GroupTranslations
public import Papers.arxiv_2301_02908.Porosity

import Papers.arxiv_2301_02908.HypergroupTranslations
import Papers.arxiv_2301_02908.LebesgueSpaces

/-!
# Group Specializations and Corollaries 3.11–3.12

This module formalizes the discrete-group specialization of Definition 3.8 (lines 485–491),
including the exact identification $\Lambda_n = T_{a,w,p}^n$ when $a_n := a^{-n}$ and its
hypercyclicity equivalence (line 490), together with Corollary 3.11 (lines 535–539) and
Corollary 3.12 (lines 543–549) from Section 3 of Ivković, Öztop, and Tabatabaie,
*Dynamical Properties and Some Classes of Non-porous Subsets of Lebesgue Spaces*
(`arXiv:2301.02908v1`).

## Main declarations

* `Papers.arxiv_2301_02908.groupSeqWeightedTranslationLp`: discrete-group specialization
  $(\Lambda_n)_n$ of Definition 3.8 (lines 488–489).
* `Papers.arxiv_2301_02908.groupSeqWeightedTranslationLp_inv_pow_eq_weightedTranslationLp_pow`,
  `Papers.arxiv_2301_02908.isHypercyclicSeq_groupSeqWeightedTranslationLp_inv_pow_iff`:
  line 490 ($\Lambda_n = T_{a,w,p}^n$ for $a_n = a^{-n}$ and hypercyclicity equivalence).
* `Papers.arxiv_2301_02908.not_isSigmaPorous_nonHypercyclic_weightedTranslationLp_invPow`:
  single-operator consequence of Theorem 3.10 + line 490 for $(T_{a,w,p}^n)_n$.
* `Papers.arxiv_2301_02908.groupSeqWeightedTranslationLp_pow_ne_weightedTranslationLp_pow`:
  explicit witness showing that the Theorem 3.10 group specialization $(\Lambda_n)_n$ for
  $a_n = a^{\gamma_n}$ differs from $(T_{a,w,p}^{\gamma_n})_n$ (see
  `README.md#formalization-notes`).
* `Papers.arxiv_2301_02908.not_isSigmaPorous_nonHypercyclicVectors_groupSeqWeightedTranslationLp`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_nonHypercyclic_weightedTranslationLp_memLp`:
  Corollary 3.11 (lines 535–539), both for the Theorem 3.10 group operator sequence $(\Lambda_n)_n$
  with $a_n = a^{\gamma_n}$ and for the genuine power sequence $(T_{a,w,p}^{\gamma_n})_n$ under
  the $\ell^p$ inverse-product hypothesis on $\prod_{k=1}^{\gamma_n} w(a^k)$.
* `Papers.arxiv_2301_02908.intSeqShiftLp`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_nonHypercyclicVectors_intSeqShiftLp`:
  Corollary 3.12 (lines 543–549).

## Source correspondence

* `main.tex`:
  * Group specialization of Definition 3.8 and $\Lambda_n = T_{a,w,p}^n$ (lines 485–491)
  * Corollary 3.11 (lines 535–539)
  * Corollary 3.12 (lines 543–549)

## Formalization Notes

See `README.md#formalization-notes` for the operator-identification note on Corollary 3.11
(`main.tex:538`): specializing Theorem 3.10 to a discrete group with $a_n = a^{\gamma_n}$ yields
$(\Lambda_n)_n$ (`groupSeqWeightedTranslationLp`), which does not coincide with
$(T_{a,w,p}^{\gamma_n})_n$ (`groupSeqWeightedTranslationLp_pow_ne_weightedTranslationLp_pow`),
whereas setting $a_n = a^{-n}$ gives $\Lambda_n = T_{a,w,p}^n$ (`main.tex:490`).
-/

public section

namespace Papers.arxiv_2301_02908

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Group Specialization of Definition 3.8 and Line 490 (lines 485–491) -/

section GroupCorollaries

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

local instance instIsMulLeftInvariantCountHC : (Measure.count : Measure G).IsMulLeftInvariant :=
  isMulLeftInvariant_count

/-- Pointwise formula for the group sequence operator $\Lambda_{n+1}$ (line 489):
$(\Lambda_{n+1} f)(x) := w(a_0 x) w(a_1 x) \cdots w(a_n x) f(a_{n+1} x)$. -/
def groupSeqWeightedStepFn (a : ℕ → G) (w : G → ℝ) (n : ℕ) (f : G → ℂ) (x : G) : ℂ :=
  ((∏ k ∈ Finset.range (n + 1), w (a k * x) : ℝ) : ℂ) * f (a (n + 1) * x)

private lemma eLpNorm_comp_mulLeft {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (b : G) (f : G → ℂ) :
    eLpNorm (fun x ↦ f (b * x)) p (Measure.count : Measure G) =
      eLpNorm f p (Measure.count : Measure G) := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      continuous_of_discreteTopology.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      continuous_of_discreteTopology.aestronglyMeasurable,
    lintegral_count, lintegral_count]
  congr 1
  exact (Equiv.mulLeft b).tsum_eq (fun y ↦ ‖f y‖ₑ ^ p.toReal)

/-- If $f \in L^p(G, \text{count})$ ($1 \le p < \infty$), then `groupSeqWeightedStepFn a w n f`
belongs to $L^p(G, \text{count})$. -/
theorem memLp_groupSeqWeightedStepFn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → G) (w : G → ℝ) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (n : ℕ)
    {f : G → ℂ} (hf : MemLp f p (Measure.count : Measure G)) :
    MemLp (groupSeqWeightedStepFn a w n f) p (Measure.count : Measure G) := by
  rcases hw_bdd with ⟨M, hM⟩
  have hM_pos : 0 ≤ M := (hw_pos 1).le.trans (hM 1)
  have htr : MemLp (fun x ↦ f (a (n + 1) * x)) p (Measure.count : Measure G) := by
    rw [MemLp, eLpNorm_comp_mulLeft hp (a (n + 1)) f]
    exact hf
  have hle : eLpNorm (groupSeqWeightedStepFn a w n f) p (Measure.count : Measure G) ≤
      eLpNorm (fun x ↦ ((M ^ (n + 1) : ℝ) : ℂ) • f (a (n + 1) * x)) p
        (Measure.count : Measure G) := by
    refine eLpNorm_mono continuous_of_discreteTopology.aestronglyMeasurable fun x ↦ ?_
    simp only [groupSeqWeightedStepFn, norm_mul, Complex.norm_real, smul_eq_mul]
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range (n + 1), w (a k * x) :=
      Finset.prod_nonneg fun k _ ↦ (hw_pos _).le
    have hprod_le : ∏ k ∈ Finset.range (n + 1), w (a k * x) ≤ M ^ (n + 1) := by
      calc
        ∏ k ∈ Finset.range (n + 1), w (a k * x)
          ≤ ∏ _k ∈ Finset.range (n + 1), M :=
            Finset.prod_le_prod₀ (fun k _ ↦ (hw_pos _).le) (fun k _ ↦ hM _)
        _ = M ^ (n + 1) := by simp
    rw [Real.norm_of_nonneg hprod_nonneg, Real.norm_of_nonneg (pow_nonneg hM_pos _)]
    exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
  exact lt_of_le_of_lt hle (htr.const_smul ((M ^ (n + 1) : ℝ) : ℂ)).eLpNorm_lt_top

/-- Bounded linear operator $\Lambda_{n+1} : L^p(G, \text{count}) \toL[\mathbb{C}]
L^p(G, \text{count})$ on a discrete group $G$ (line 489). -/
noncomputable def groupSeqWeightedStepCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → G) (w : G → ℝ) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (n : ℕ) :
    Lp ℂ p (Measure.count : Measure G) →L[ℂ] Lp ℂ p (Measure.count : Measure G) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_groupSeqWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).toLp
          (groupSeqWeightedStepFn a w n (⇑f))
      map_add' := fun f g ↦ by
        ext1
        refine ae_count_iff_forall.mpr fun x ↦ ?_
        have hfg := ae_count_iff_forall.mp (Lp.coeFn_add f g)
        have h1 := ae_count_iff_forall.mp
          (memLp_groupSeqWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp (f + g))).coeFn_toLp x
        have h2 := ae_count_iff_forall.mp
          (Lp.coeFn_add
            ((memLp_groupSeqWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).toLp _)
            ((memLp_groupSeqWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp g)).toLp _)) x
        have h3 := ae_count_iff_forall.mp
          (memLp_groupSeqWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).coeFn_toLp x
        have h4 := ae_count_iff_forall.mp
          (memLp_groupSeqWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp g)).coeFn_toLp x
        rw [h1, h2, Pi.add_apply, h3, h4]
        dsimp only [groupSeqWeightedStepFn]
        rw [hfg (a (n + 1) * x), Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext1
        refine ae_count_iff_forall.mpr fun x ↦ ?_
        have hcf := ae_count_iff_forall.mp (Lp.coeFn_smul c f)
        have h1 := ae_count_iff_forall.mp
          (memLp_groupSeqWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp (c • f))).coeFn_toLp x
        have h2 := ae_count_iff_forall.mp
          (Lp.coeFn_smul c
            ((memLp_groupSeqWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).toLp _)) x
        have h3 := ae_count_iff_forall.mp
          (memLp_groupSeqWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).coeFn_toLp x
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        dsimp only [groupSeqWeightedStepFn]
        rw [hcf (a (n + 1) * x), Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    (Classical.choose hw_bdd ^ (n + 1))
    fun f ↦ by
      let M : ℝ := Classical.choose hw_bdd
      have hM : ∀ x : G, w x ≤ M := Classical.choose_spec hw_bdd
      have hM_pos : 0 ≤ M := (hw_pos 1).le.trans (hM 1)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle1 : eLpNorm (groupSeqWeightedStepFn a w n (⇑f)) p (Measure.count : Measure G) ≤
          eLpNorm (fun x ↦ ((M ^ (n + 1) : ℝ) : ℂ) * f (a (n + 1) * x)) p
            (Measure.count : Measure G) := by
        refine eLpNorm_mono continuous_of_discreteTopology.aestronglyMeasurable fun x ↦ ?_
        simp only [groupSeqWeightedStepFn, norm_mul, Complex.norm_real]
        have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range (n + 1), w (a k * x) :=
          Finset.prod_nonneg fun k _ ↦ (hw_pos _).le
        have hprod_le : ∏ k ∈ Finset.range (n + 1), w (a k * x) ≤ M ^ (n + 1) := by
          calc
            ∏ k ∈ Finset.range (n + 1), w (a k * x)
              ≤ ∏ _k ∈ Finset.range (n + 1), M :=
                Finset.prod_le_prod₀ (fun k _ ↦ (hw_pos _).le) (fun k _ ↦ hM _)
            _ = M ^ (n + 1) := by simp
        rw [Real.norm_of_nonneg hprod_nonneg, Real.norm_of_nonneg (pow_nonneg hM_pos _)]
        exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      have hsmul : eLpNorm (fun x ↦ ((M ^ (n + 1) : ℝ) : ℂ) * f (a (n + 1) * x)) p
          (Measure.count : Measure G) =
          ENNReal.ofReal (M ^ (n + 1)) *
            eLpNorm (⇑f) p (Measure.count : Measure G) := by
        have h := eLpNorm_const_smul (((M ^ (n + 1) : ℝ) : ℂ))
          (fun x ↦ f (a (n + 1) * x)) (p := p) (μ := (Measure.count : Measure G))
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hM_pos _),
          eLpNorm_comp_mulLeft hp (a (n + 1)) (⇑f)] at h
        exact h
      rw [hsmul] at hle1
      have htop : (ENNReal.ofReal (M ^ (n + 1)) *
          eLpNorm (⇑f) p (Measure.count : Measure G)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
      have htoReal := ENNReal.toReal_mono htop hle1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hM_pos _)] at htoReal

/-- Group specialization of **Definition 3.8** (lines 488–490): the operator sequence
$\Lambda_n : L^p(G, \text{count}) \toL[\mathbb{C}] L^p(G, \text{count})$ on a discrete group $G$
given by $\Lambda_0 = \mathrm{id}$ and
$(\Lambda_{n+1} f)(x) = (\prod_{k=0}^n w(a_k x)) f(a_{n+1} x)$. -/
@[expose] noncomputable def groupSeqWeightedTranslationLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → G) (w : G → ℝ) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) :
    ℕ → Lp ℂ p (Measure.count : Measure G) →L[ℂ] Lp ℂ p (Measure.count : Measure G)
  | 0 => ContinuousLinearMap.id ℂ (Lp ℂ p (Measure.count : Measure G))
  | n + 1 => groupSeqWeightedStepCLM p hp a w hw_pos hw_bdd n

@[simp]
theorem groupSeqWeightedTranslationLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → G) (w : G → ℝ) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) :
    groupSeqWeightedTranslationLp p hp a w hw_pos hw_bdd 0 =
      ContinuousLinearMap.id ℂ (Lp ℂ p (Measure.count : Measure G)) :=
  rfl

@[simp]
theorem groupSeqWeightedTranslationLp_succ_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℕ → G) (w : G → ℝ) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (n : ℕ)
    (f : Lp ℂ p (Measure.count : Measure G)) (x : G) :
    (groupSeqWeightedTranslationLp p hp a w hw_pos hw_bdd (n + 1) f) x =
      ((∏ k ∈ Finset.range (n + 1), w (a k * x) : ℝ) : ℂ) * f (a (n + 1) * x) :=
  ae_count_iff_forall.mp
    (memLp_groupSeqWeightedStepFn hp a w hw_pos hw_bdd n (Lp.memLp f)).coeFn_toLp x

/-- Line 490: Setting $a_k := a^{-k}$ on a discrete group $G$ yields
$\Lambda_n = T_{a, w, p}^n$ for all $n \in \mathbb{N}_0$. -/
theorem groupSeqWeightedTranslationLp_inv_pow_eq_weightedTranslationLp_pow
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : G) (w : G → ℝ) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) (n : ℕ) :
    groupSeqWeightedTranslationLp p hp (fun k ↦ (a ^ k)⁻¹) w hw_pos hw_bdd n =
      weightedTranslationLp p (Measure.count : Measure G) a w
        continuous_of_discreteTopology.measurable hw_pos hw_bdd ^ n := by
  cases n with
  | zero =>
    ext f
    simp
  | succ n =>
    ext1 f
    ext1
    refine ae_count_iff_forall.mpr fun x ↦ ?_
    rw [groupSeqWeightedTranslationLp_succ_apply,
      weightedTranslationLp_pow_apply p (Measure.count : Measure G) (by simp) a w
        continuous_of_discreteTopology.measurable hw_pos hw_bdd (n + 1) f x,
      iterWeightProduct_def]

private lemma groupSeqWeightedTranslationLp_inv_pow_eq_fun
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : G) (w : G → ℝ) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) :
    groupSeqWeightedTranslationLp p hp (fun k ↦ (a ^ k)⁻¹) w hw_pos hw_bdd =
      fun n : ℕ ↦
        weightedTranslationLp p (Measure.count : Measure G) a w
          continuous_of_discreteTopology.measurable hw_pos hw_bdd ^ n :=
  funext fun n ↦
    groupSeqWeightedTranslationLp_inv_pow_eq_weightedTranslationLp_pow
      p hp a w hw_pos hw_bdd n

/-- Line 490: For $a_k := a^{-k}$, the operator $T_{a, w, p}$ is hypercyclic if and only if the
sequence $(\Lambda_n)_n$ is hypercyclic. -/
theorem isHypercyclicSeq_groupSeqWeightedTranslationLp_inv_pow_iff
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : G) (w : G → ℝ) (hw_pos : ∀ x : G, 0 < w x)
    (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M) :
    IsHypercyclicSeq
        (groupSeqWeightedTranslationLp p hp (fun k ↦ (a ^ k)⁻¹) w hw_pos hw_bdd) ↔
      Dynamics.IsHypercyclic
        (weightedTranslationLp p (Measure.count : Measure G) a w
          continuous_of_discreteTopology.measurable hw_pos hw_bdd) := by
  rw [groupSeqWeightedTranslationLp_inv_pow_eq_fun, isHypercyclicSeq_pow_iff]

/-- Operator-identification witness for **Corollary 3.11** (`main.tex:538`): on any discrete group
$G$ with an infinite-order element $a \in G$, taking $\gamma_n = n + 1$ and $w \equiv 1$, the
Theorem 3.10 group sequence operator $\Lambda_1$ for $a_n = a^{\gamma_n}$ does not coincide with
$T_{a, w, p}^{\gamma_1}$. -/
theorem groupSeqWeightedTranslationLp_pow_ne_weightedTranslationLp_pow
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a : G} (ha : ¬ IsOfFinOrder a) :
    groupSeqWeightedTranslationLp p hp (fun n ↦ a ^ (n + 1)) (fun _ ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) ⟨1, fun _ ↦ le_rfl⟩ 1 ≠
      weightedTranslationLp p (Measure.count : Measure G) a (fun _ ↦ (1 : ℝ))
        continuous_of_discreteTopology.measurable (fun _ ↦ zero_lt_one)
        ⟨1, fun _ ↦ le_rfl⟩ ^ 2 := by
  intro hEq
  let f : Lp ℂ p (Measure.count : Measure G) :=
    finsetIndicatorLp p (Measure.count : Measure G) (by simp) {a ^ 2}
  have hf_eq :
      (groupSeqWeightedTranslationLp p hp (fun n ↦ a ^ (n + 1)) (fun _ ↦ (1 : ℝ))
          (fun _ ↦ zero_lt_one) ⟨1, fun _ ↦ le_rfl⟩ 1 f) (1 : G) =
        ((weightedTranslationLp p (Measure.count : Measure G) a (fun _ ↦ (1 : ℝ))
          continuous_of_discreteTopology.measurable (fun _ ↦ zero_lt_one)
          ⟨1, fun _ ↦ le_rfl⟩ ^ 2) f) (1 : G) := by
    rw [hEq]
  rw [groupSeqWeightedTranslationLp_succ_apply,
    weightedTranslationLp_pow_apply p (Measure.count : Measure G) (by simp) a (fun _ ↦ (1 : ℝ))
      continuous_of_discreteTopology.measurable (fun _ ↦ zero_lt_one) ⟨1, fun _ ↦ le_rfl⟩ 2 f 1,
    iterWeightProduct_def] at hf_eq
  simp only [Finset.prod_const_one, Complex.ofReal_one, one_mul, mul_one] at hf_eq
  have hlhs : f (a ^ 2) = 1 := by
    rw [finsetIndicatorLp_apply p (Measure.count : Measure G) (by simp) (by simp) {a ^ 2} (a ^ 2),
      Set.indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_singleton_self _))]
  have hne : (a ^ 2)⁻¹ ≠ a ^ 2 := by
    intro hinv
    have h4 : a ^ 4 = 1 := by
      have hmul : a ^ 2 * a ^ 2 = 1 := by
        calc
          a ^ 2 * a ^ 2 = a ^ 2 * (a ^ 2)⁻¹ := by rw [hinv]
          _ = 1 := mul_inv_cancel (a ^ 2)
      simpa [← pow_add] using hmul
    exact ha (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, h4⟩)
  have hrhs : f ((a ^ 2)⁻¹) = 0 := by
    rw [finsetIndicatorLp_apply p (Measure.count : Measure G) (by simp) (by simp) {a ^ 2}
        ((a ^ 2)⁻¹),
      Set.indicator_of_notMem (by simpa using hne)]
  rw [hlhs, hrhs] at hf_eq
  exact one_ne_zero hf_eq

/-- Non-vacuity witness for `groupSeqWeightedTranslationLp_pow_ne_weightedTranslationLp_pow`:
`Multiplicative.ofAdd (1 : ℤ)` has infinite order in `Multiplicative ℤ`. -/
theorem not_isOfFinOrder_multiplicative_ofAdd_one :
    ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn_pos, hpow⟩
  have h1 : (n : ℤ) = 0 := by
    have := congrArg Multiplicative.toAdd hpow
    simpa [toAdd_pow] using this
  omega

/-- Embed an $\ell^p(\mathbb{N})$ coefficient sequence `c : ℕ → ℂ` along an injective map
`ι : ℕ → X` into $L^p(X, \text{count})$. -/
private noncomputable def extendAlongInjective {X : Type*} (ι : ℕ → X) (c : ℕ → ℂ)
    (x : X) : ℂ := by
  classical
  exact if h : ∃ n : ℕ, ι n = x then c (Classical.choose h) else 0

private lemma extendAlongInjective_apply {X : Type*} {ι : ℕ → X} (hι : Function.Injective ι)
    (c : ℕ → ℂ) (n : ℕ) :
    extendAlongInjective ι c (ι n) = c n := by
  classical
  have hex : ∃ m : ℕ, ι m = ι n := ⟨n, rfl⟩
  simp only [extendAlongInjective, hex, ↓reduceDIte]
  rw [hι (Classical.choose_spec hex)]

private lemma memLp_extendAlongInjective {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {ι : ℕ → X} (hι : Function.Injective ι) {c : ℕ → ℂ}
    (hc : MemLp c p (Measure.count : Measure ℕ)) :
    MemLp (extendAlongInjective ι c) p (Measure.count : Measure X) := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
    continuous_of_discreteTopology.aestronglyMeasurable, lintegral_count]
  have hle : (∑' x : X, ‖extendAlongInjective ι c x‖ₑ ^ p.toReal) ≤
      ∑' n : ℕ, ‖c n‖ₑ ^ p.toReal := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun B ↦ ?_
    classical
    let N_set : Finset ℕ := B.preimage ι hι.injOn
    have hsub : N_set.image ι ⊆ B :=
      (Finset.image_preimage ι B hι.injOn).subset.trans (Finset.filter_subset _ B)
    have hsum_eq : ∑ x ∈ B, ‖extendAlongInjective ι c x‖ₑ ^ p.toReal =
        ∑ n ∈ N_set, ‖c n‖ₑ ^ p.toReal := by
      have h1 : ∑ x ∈ B, ‖extendAlongInjective ι c x‖ₑ ^ p.toReal =
          ∑ x ∈ N_set.image ι, ‖extendAlongInjective ι c x‖ₑ ^ p.toReal := by
        refine (Finset.sum_subset hsub ?_).symm
        intro x hxB hx_not
        have hnot : ¬ ∃ n : ℕ, ι n = x := by
          rintro ⟨n, rfl⟩
          exact hx_not (Finset.mem_image_of_mem ι (Finset.mem_preimage.mpr hxB))
        simp [extendAlongInjective, hnot, ENNReal.zero_rpow_of_pos hp_pos]
      rw [h1, Finset.sum_image hι.injOn]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [extendAlongInjective_apply hι]
    rw [hsum_eq]
    exact sum_le_tsum N_set
  have hlt := hc.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hc.aestronglyMeasurable,
    lintegral_count] at hlt
  exact lt_of_le_of_lt (ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hp_pos.le)) hlt

/-- Shared discrete-group specialization of Theorem 3.10 for any injective sequence `a : ℕ → G`. -/
private theorem not_isSigmaPorous_and_lambda_nonHypercyclicVectors_groupSeq
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a : ℕ → G} (ha : Function.Injective a)
    {w : G → ℝ} (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M)
    (hw_lp : MemLp
      (fun n : ℕ ↦ (((∏ k ∈ Finset.range (n + 1), w (a k) : ℝ) : ℂ))⁻¹)
      p (Measure.count : Measure ℕ)) :
    (∀ lam : ℝ, 0 < lam →
      ¬ IsSigmaLambdaPorous lam
        (nonHypercyclicVectors (groupSeqWeightedTranslationLp p hp a w hw_pos hw_bdd))) ∧
      ¬ IsSigmaPorous
        (nonHypercyclicVectors (groupSeqWeightedTranslationLp p hp a w hw_pos hw_bdd)) := by
  have hseq_inj : Function.Injective (fun n : ℕ ↦ a (n + 1)) :=
    ha.comp Nat.succ_injective
  let c : ℕ → ℂ :=
    fun n ↦ (((∏ k ∈ Finset.range (n + 1), w (a k) : ℝ) : ℂ))⁻¹
  have hg_mem : MemLp (extendAlongInjective (fun n ↦ a (n + 1)) c) p
      (Measure.count : Measure G) :=
    memLp_extendAlongInjective hp hseq_inj hw_lp
  let g_lp : Lp ℂ p (Measure.count : Measure G) :=
    hg_mem.toLp (extendAlongInjective (fun n ↦ a (n + 1)) c)
  have hg_apply : ∀ x : G, g_lp x = extendAlongInjective (fun n ↦ a (n + 1)) c x :=
    ae_count_iff_forall.mp hg_mem.coeFn_toLp
  have hcount : weightedPointMeasure (fun _ : G ↦ (1 : ℝ)) = (Measure.count : Measure G) := by
    simp [weightedPointMeasure_def]
  have hpoint : ∀ (F : Lp ℂ p (Measure.count : Measure G)) (x : G), ‖F x‖ ≤ ‖F‖ := by
    intro F x
    have hbound := hasPointwiseLpBound_weightedPointMeasure (Ω := G) hp (fun _ ↦ le_rfl)
    rw [hcount] at hbound
    have hx := ae_count_iff_forall.mp (hbound F) x
    rw [Set.indicator_univ] at hx
    exact hx
  have hsub : gammaSetLpUniv p (Measure.count : Measure G) g_lp ⊆
      nonHypercyclicVectors (groupSeqWeightedTranslationLp p hp a w hw_pos hw_bdd) := by
    intro f hf
    have hf_ge : ∀ n : ℕ, ‖c n‖ ≤ ‖f (a (n + 1))‖ := by
      intro n
      have hx := ae_count_iff_forall.mp hf (a (n + 1))
      rwa [hg_apply, extendAlongInjective_apply hseq_inj] at hx
    let c₀ : ℝ := min ((w (a 0))⁻¹) 1
    have hc₀_pos : 0 < c₀ := lt_min (inv_pos.mpr (hw_pos _)) zero_lt_one
    refine mem_nonHypercyclicVectors_of_norm_ge hc₀_pos fun n ↦ ?_
    cases n with
    | zero =>
      rw [groupSeqWeightedTranslationLp_zero, ContinuousLinearMap.id_apply]
      have h1 : (w (a 0))⁻¹ ≤ ‖f (a 1)‖ := by
        have hge := hf_ge 0
        dsimp only [c] at hge
        rw [Finset.prod_range_one, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (hw_pos _).le] at hge
        exact hge
      exact (min_le_left _ _).trans (h1.trans (hpoint f (a 1)))
    | succ n =>
      have hprod_pos : 0 < ∏ k ∈ Finset.range (n + 1), w (a k) :=
        Finset.prod_pos fun k _ ↦ hw_pos _
      have h1 : 1 ≤ ‖(groupSeqWeightedTranslationLp p hp a w hw_pos hw_bdd (n + 1) f) 1‖ := by
        rw [groupSeqWeightedTranslationLp_succ_apply, norm_mul, Complex.norm_real]
        simp only [mul_one]
        rw [Real.norm_of_nonneg hprod_pos.le]
        have hge := hf_ge n
        dsimp only [c] at hge
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hprod_pos.le] at hge
        have hmul := mul_le_mul_of_nonneg_left hge hprod_pos.le
        rwa [mul_inv_cancel₀ hprod_pos.ne'] at hmul
      exact (min_le_right _ _).trans (h1.trans (hpoint _ 1))
  exact ⟨fun lam hlam ↦ not_isSigmaLambdaPorous_of_subset hsub
      (not_isSigmaLambdaPorous_gammaSetLpUniv_count hp g_lp hlam),
    not_isSigmaPorous_of_subset hsub (not_isSigmaPorous_gammaSetLpUniv_count hp g_lp)⟩

/-! ### Single-Operator Consequence of Theorem 3.10 + Line 490 -/

/-- Consequence of **Theorem 3.10** and line 490 ($\sigma$-$\lambda$-porosity form): Let
$1 \le p < \infty$, $G$ be a discrete group, $a \in G$ be of infinite order, and
$w : G \to (0, \infty)$ be a bounded weight such that
$((w(1) w(a^{-1}) \cdots w(a^{-n}))^{-1})_{n \in \mathbb{N}_0} \in \ell^p(\mathbb{N})$. Then the
set of all non-hypercyclic vectors of the single operator $T_{a, w, p}$ on $L^p(G, \text{count})$
is not $\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_nonHypercyclic_weightedTranslationLp_invPow
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a : G} (ha : ¬ IsOfFinOrder a)
    {w : G → ℝ} (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M)
    (hw_lp : MemLp
      (fun n : ℕ ↦ (((∏ k ∈ Finset.range (n + 1), w ((a ^ k)⁻¹) : ℝ) : ℂ))⁻¹)
      p (Measure.count : Measure ℕ))
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam
      (nonHypercyclicVectors fun n : ℕ ↦
        weightedTranslationLp p (Measure.count : Measure G) a w
          continuous_of_discreteTopology.measurable hw_pos hw_bdd ^ n) := by
  have hinj : Function.Injective (fun k : ℕ ↦ (a ^ k)⁻¹) :=
    inv_injective.comp (injective_pow_iff_not_isOfFinOrder.mpr ha)
  rw [← groupSeqWeightedTranslationLp_inv_pow_eq_fun p hp a w hw_pos hw_bdd]
  exact (not_isSigmaPorous_and_lambda_nonHypercyclicVectors_groupSeq
    p hp hinj hw_pos hw_bdd hw_lp).1 lam hlam

/-- Consequence of **Theorem 3.10** and line 490 (non-$\sigma$-porosity form): Under the
hypotheses above, the set of all non-hypercyclic vectors of $T_{a, w, p}$ is not $\sigma$-porous
in $L^p(G, \text{count})$. -/
theorem not_isSigmaPorous_nonHypercyclic_weightedTranslationLp_invPow
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a : G} (ha : ¬ IsOfFinOrder a)
    {w : G → ℝ} (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M)
    (hw_lp : MemLp
      (fun n : ℕ ↦ (((∏ k ∈ Finset.range (n + 1), w ((a ^ k)⁻¹) : ℝ) : ℂ))⁻¹)
      p (Measure.count : Measure ℕ)) :
    ¬ IsSigmaPorous
      (nonHypercyclicVectors fun n : ℕ ↦
        weightedTranslationLp p (Measure.count : Measure G) a w
          continuous_of_discreteTopology.measurable hw_pos hw_bdd ^ n) := by
  have hinj : Function.Injective (fun k : ℕ ↦ (a ^ k)⁻¹) :=
    inv_injective.comp (injective_pow_iff_not_isOfFinOrder.mpr ha)
  rw [← groupSeqWeightedTranslationLp_inv_pow_eq_fun p hp a w hw_pos hw_bdd]
  exact (not_isSigmaPorous_and_lambda_nonHypercyclicVectors_groupSeq
    p hp hinj hw_pos hw_bdd hw_lp).2

/-! ### Corollary 3.11 (lines 535–539) -/

/-- **Corollary 3.11** (group specialization $(\Lambda_n)_n$ of Theorem 3.10,
$\sigma$-$\lambda$-porosity form, lines 535–539): Let $1 \le p < \infty$ and let $G$ be a discrete
group. Let $a \in G$ be of infinite order, $(\gamma_n)_{n \in \mathbb{N}_0} \subseteq \mathbb{N}$
be injective, and $w : G \to (0, \infty)$ be a bounded weight such that
$((w(a^{\gamma_0}) w(a^{\gamma_1}) \cdots w(a^{\gamma_n}))^{-1})_{n \in \mathbb{N}_0} \in
\ell^p(\mathbb{N})$. Then the set of all non-hypercyclic vectors of the Theorem 3.10 group
operator sequence `groupSeqWeightedTranslationLp p hp (fun n ↦ a ^ (γ n)) w hw_pos hw_bdd` is not
$\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_nonHypercyclicVectors_groupSeqWeightedTranslationLp
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a : G} (ha : ¬ IsOfFinOrder a) {γ : ℕ → ℕ} (hγ : Function.Injective γ)
    {w : G → ℝ} (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M)
    (hw_lp : MemLp
      (fun n : ℕ ↦ (((∏ k ∈ Finset.range (n + 1), w (a ^ (γ k)) : ℝ) : ℂ))⁻¹)
      p (Measure.count : Measure ℕ))
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam
      (nonHypercyclicVectors
        (groupSeqWeightedTranslationLp p hp (fun n ↦ a ^ (γ n)) w hw_pos hw_bdd)) :=
  (not_isSigmaPorous_and_lambda_nonHypercyclicVectors_groupSeq p hp
    ((injective_pow_iff_not_isOfFinOrder.mpr ha).comp hγ) hw_pos hw_bdd hw_lp).1 lam hlam

/-- **Corollary 3.11** (group specialization $(\Lambda_n)_n$ of Theorem 3.10, non-$\sigma$-porosity
form, lines 535–539): Under the hypotheses of Corollary 3.11, the set of all non-hypercyclic
vectors of `groupSeqWeightedTranslationLp p hp (fun n ↦ a ^ (γ n)) w hw_pos hw_bdd` is not
$\sigma$-porous in $L^p(G, \text{count})$. -/
theorem not_isSigmaPorous_nonHypercyclicVectors_groupSeqWeightedTranslationLp
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a : G} (ha : ¬ IsOfFinOrder a) {γ : ℕ → ℕ} (hγ : Function.Injective γ)
    {w : G → ℝ} (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M)
    (hw_lp : MemLp
      (fun n : ℕ ↦ (((∏ k ∈ Finset.range (n + 1), w (a ^ (γ k)) : ℝ) : ℂ))⁻¹)
      p (Measure.count : Measure ℕ)) :
    ¬ IsSigmaPorous
      (nonHypercyclicVectors
        (groupSeqWeightedTranslationLp p hp (fun n ↦ a ^ (γ n)) w hw_pos hw_bdd)) :=
  (not_isSigmaPorous_and_lambda_nonHypercyclicVectors_groupSeq p hp
    ((injective_pow_iff_not_isOfFinOrder.mpr ha).comp hγ) hw_pos hw_bdd hw_lp).2

omit [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_pos_le_prod_Icc_of_memLp_inv {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : G) (γ : ℕ → ℕ) {w : G → ℝ} (hw_pos : ∀ x : G, 0 < w x)
    (hw_lp : MemLp
      (fun n : ℕ ↦ (((∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k) : ℝ) : ℂ))⁻¹)
      p (Measure.count : Measure ℕ)) :
    ∃ β : ℝ, 0 < β ∧ ∀ n : ℕ, β ≤ ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k) := by
  let g : Lp ℂ p (Measure.count : Measure ℕ) := hw_lp.toLp _
  have hg_apply : ∀ n : ℕ,
      g n = (((∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k) : ℝ) : ℂ))⁻¹ :=
    ae_count_iff_forall.mp hw_lp.coeFn_toLp
  have hcount : weightedPointMeasure (fun _ : ℕ ↦ (1 : ℝ)) = (Measure.count : Measure ℕ) := by
    simp [weightedPointMeasure_def]
  have hbound := hasPointwiseLpBound_weightedPointMeasure (Ω := ℕ) hp (fun _ ↦ le_rfl)
  rw [hcount] at hbound
  let C : ℝ := ‖g‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun n ↦ ?_⟩
  have hpt : ‖g n‖ ≤ ‖g‖ := by
    have hn := ae_count_iff_forall.mp (hbound g) n
    rwa [Set.indicator_univ] at hn
  have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k) :=
    Finset.prod_pos fun k _ ↦ hw_pos _
  rw [hg_apply n, norm_inv, Complex.norm_real, Real.norm_of_nonneg hprod_pos.le] at hpt
  have hinv_le : (∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k))⁻¹ ≤ C := hpt.trans (by linarith)
  exact (inv_le_comm₀ hC_pos hprod_pos).mpr hinv_le

/-- **Corollary 3.11** (single-operator power sequence $(T_{a,w,p}^{\gamma_n})_n$,
$\sigma$-$\lambda$-porosity form, via Theorem 3.6): If $1 \le p < \infty$, $G$ is a discrete group,
$a \in G$, $\gamma : \mathbb{N} \to \mathbb{N}$, and $w : G \to (0, \infty)$ is a bounded weight
such that $((\prod_{k=1}^{\gamma_n} w(a^k))^{-1})_n \in \ell^p(\mathbb{N})$, then the set of all
non-hypercyclic vectors of $(T_{a, w, p}^{\gamma_n})_n$ is not $\sigma$-$\lambda$-porous in
$L^p(G, \text{count})$ for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_nonHypercyclic_weightedTranslationLp_memLp
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : G) (γ : ℕ → ℕ)
    {w : G → ℝ} (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M)
    (hw_lp : MemLp
      (fun n : ℕ ↦ (((∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k) : ℝ) : ℂ))⁻¹)
      p (Measure.count : Measure ℕ))
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam
      (nonHypercyclicVectors fun n : ℕ ↦
        weightedTranslationLp p (Measure.count : Measure G) a w
          continuous_of_discreteTopology.measurable hw_pos hw_bdd ^ (γ n)) := by
  rcases exists_pos_le_prod_Icc_of_memLp_inv hp a γ hw_pos hw_lp with ⟨β, hβ, hprod⟩
  exact not_isSigmaLambdaPorous_nonHypercyclicVectors_weightedTranslationLp
    (Measure.count : Measure G) (by simp) (by simp) p hp a γ w
    continuous_of_discreteTopology.measurable hw_pos hw_bdd hβ hprod hlam

/-- **Corollary 3.11** (single-operator power sequence $(T_{a,w,p}^{\gamma_n})_n$,
non-$\sigma$-porosity form, via Theorem 3.6): Under the hypotheses above, the set of all
non-hypercyclic vectors of $(T_{a, w, p}^{\gamma_n})_n$ is not $\sigma$-porous in
$L^p(G, \text{count})$. -/
theorem not_isSigmaPorous_nonHypercyclic_weightedTranslationLp_memLp
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : G) (γ : ℕ → ℕ)
    {w : G → ℝ} (hw_pos : ∀ x : G, 0 < w x) (hw_bdd : ∃ M : ℝ, ∀ x : G, w x ≤ M)
    (hw_lp : MemLp
      (fun n : ℕ ↦ (((∏ k ∈ Finset.Icc 1 (γ n), w (a ^ k) : ℝ) : ℂ))⁻¹)
      p (Measure.count : Measure ℕ)) :
    ¬ IsSigmaPorous
      (nonHypercyclicVectors fun n : ℕ ↦
        weightedTranslationLp p (Measure.count : Measure G) a w
          continuous_of_discreteTopology.measurable hw_pos hw_bdd ^ (γ n)) := by
  rcases exists_pos_le_prod_Icc_of_memLp_inv hp a γ hw_pos hw_lp with ⟨β, hβ, hprod⟩
  exact not_isSigmaPorous_nonHypercyclicVectors_weightedTranslationLp
    (Measure.count : Measure G) (by simp) (by simp) p hp a γ w
    continuous_of_discreteTopology.measurable hw_pos hw_bdd hβ hprod

/-! ### Corollary 3.12 (lines 543–549) -/

/-- Pointwise formula for the integer shift sequence operator $T_{n+1}$ from **Corollary 3.12**
(line 547):
$(T_{n+1} a)_k := w_{\gamma_0} w_{\gamma_1} \cdots w_{\gamma_n} a_{k + \gamma_{n+1}}$. -/
def intSeqShiftStepFn (γ : ℕ → ℕ) (w : ℤ → ℝ) (n : ℕ) (f : ℤ → ℂ) (k : ℤ) : ℂ :=
  ((∏ j ∈ Finset.range (n + 1), w (γ j : ℤ) : ℝ) : ℂ) * f (k + (γ (n + 1) : ℤ))

private lemma eLpNorm_comp_addRight_int {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (m : ℤ) (f : ℤ → ℂ) :
    eLpNorm (fun k : ℤ ↦ f (k + m)) p (Measure.count : Measure ℤ) =
      eLpNorm f p (Measure.count : Measure ℤ) := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      continuous_of_discreteTopology.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      continuous_of_discreteTopology.aestronglyMeasurable,
    lintegral_count, lintegral_count]
  congr 1
  exact (Equiv.addRight m).tsum_eq (fun y ↦ ‖f y‖ₑ ^ p.toReal)

/-- If $f \in L^p(\mathbb{Z}, \text{count})$ ($1 \le p < \infty$), then
`intSeqShiftStepFn γ w n f` belongs to $L^p(\mathbb{Z}, \text{count})$. -/
theorem memLp_intSeqShiftStepFn {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (γ : ℕ → ℕ) (w : ℤ → ℝ) (n : ℕ)
    {f : ℤ → ℂ} (hf : MemLp f p (Measure.count : Measure ℤ)) :
    MemLp (intSeqShiftStepFn γ w n f) p (Measure.count : Measure ℤ) := by
  have htr : MemLp (fun k : ℤ ↦ f (k + (γ (n + 1) : ℤ))) p (Measure.count : Measure ℤ) := by
    rw [MemLp, eLpNorm_comp_addRight_int hp (γ (n + 1) : ℤ) f]
    exact hf
  exact htr.const_smul ((∏ j ∈ Finset.range (n + 1), w (γ j : ℤ) : ℝ) : ℂ)

/-- Bounded linear operator $T_{n+1} : L^p(\mathbb{Z}, \text{count}) \toL[\mathbb{C}]
L^p(\mathbb{Z}, \text{count})$ from **Corollary 3.12** (line 547). -/
noncomputable def intSeqShiftStepCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (γ : ℕ → ℕ) (w : ℤ → ℝ) (hw_pos : ∀ k : ℤ, 0 < w k) (n : ℕ) :
    Lp ℂ p (Measure.count : Measure ℤ) →L[ℂ] Lp ℂ p (Measure.count : Measure ℤ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_intSeqShiftStepFn hp γ w n (Lp.memLp f)).toLp
          (intSeqShiftStepFn γ w n (⇑f))
      map_add' := fun f g ↦ by
        ext1
        refine ae_count_iff_forall.mpr fun k ↦ ?_
        have hfg := ae_count_iff_forall.mp (Lp.coeFn_add f g)
        have h1 := ae_count_iff_forall.mp
          (memLp_intSeqShiftStepFn hp γ w n (Lp.memLp (f + g))).coeFn_toLp k
        have h2 := ae_count_iff_forall.mp
          (Lp.coeFn_add
            ((memLp_intSeqShiftStepFn hp γ w n (Lp.memLp f)).toLp _)
            ((memLp_intSeqShiftStepFn hp γ w n (Lp.memLp g)).toLp _)) k
        have h3 := ae_count_iff_forall.mp
          (memLp_intSeqShiftStepFn hp γ w n (Lp.memLp f)).coeFn_toLp k
        have h4 := ae_count_iff_forall.mp
          (memLp_intSeqShiftStepFn hp γ w n (Lp.memLp g)).coeFn_toLp k
        rw [h1, h2, Pi.add_apply, h3, h4]
        dsimp only [intSeqShiftStepFn]
        rw [hfg (k + (γ (n + 1) : ℤ)), Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext1
        refine ae_count_iff_forall.mpr fun k ↦ ?_
        have hcf := ae_count_iff_forall.mp (Lp.coeFn_smul c f)
        have h1 := ae_count_iff_forall.mp
          (memLp_intSeqShiftStepFn hp γ w n (Lp.memLp (c • f))).coeFn_toLp k
        have h2 := ae_count_iff_forall.mp
          (Lp.coeFn_smul c
            ((memLp_intSeqShiftStepFn hp γ w n (Lp.memLp f)).toLp _)) k
        have h3 := ae_count_iff_forall.mp
          (memLp_intSeqShiftStepFn hp γ w n (Lp.memLp f)).coeFn_toLp k
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        dsimp only [intSeqShiftStepFn]
        rw [hcf (k + (γ (n + 1) : ℤ)), Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    (∏ j ∈ Finset.range (n + 1), w (γ j : ℤ))
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hprod_pos : 0 < ∏ j ∈ Finset.range (n + 1), w (γ j : ℤ) :=
        Finset.prod_pos fun j _ ↦ hw_pos _
      have hsmul := eLpNorm_const_smul
        (((∏ j ∈ Finset.range (n + 1), w (γ j : ℤ) : ℝ) : ℂ))
        (fun k : ℤ ↦ f (k + (γ (n + 1) : ℤ)))
        (p := p) (μ := (Measure.count : Measure ℤ))
      rw [← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hprod_pos.le,
        eLpNorm_comp_addRight_int hp (γ (n + 1) : ℤ) (⇑f)] at hsmul
      change (eLpNorm ((((∏ j ∈ Finset.range (n + 1), w (γ j : ℤ) : ℝ) : ℂ)) •
        fun k : ℤ ↦ f (k + (γ (n + 1) : ℤ))) p (Measure.count : Measure ℤ)).toReal ≤ _
      rw [hsmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hprod_pos.le]

/-- **Corollary 3.12** (lines 543–549): The sequence of operators
$T_n : L^p(\mathbb{Z}, \text{count}) \toL[\mathbb{C}] L^p(\mathbb{Z}, \text{count})$ given by
$T_0 = \mathrm{id}$ and
$(T_{n+1} a)_k = w_{\gamma_0} w_{\gamma_1} \cdots w_{\gamma_n} a_{k + \gamma_{n+1}}$. -/
@[expose] noncomputable def intSeqShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (γ : ℕ → ℕ) (w : ℤ → ℝ) (hw_pos : ∀ k : ℤ, 0 < w k) :
    ℕ → Lp ℂ p (Measure.count : Measure ℤ) →L[ℂ] Lp ℂ p (Measure.count : Measure ℤ)
  | 0 => ContinuousLinearMap.id ℂ (Lp ℂ p (Measure.count : Measure ℤ))
  | n + 1 => intSeqShiftStepCLM p hp γ w hw_pos n

@[simp]
theorem intSeqShiftLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (γ : ℕ → ℕ) (w : ℤ → ℝ) (hw_pos : ∀ k : ℤ, 0 < w k) :
    intSeqShiftLp p hp γ w hw_pos 0 =
      ContinuousLinearMap.id ℂ (Lp ℂ p (Measure.count : Measure ℤ)) :=
  rfl

@[simp]
theorem intSeqShiftLp_succ_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (γ : ℕ → ℕ) (w : ℤ → ℝ) (hw_pos : ∀ k : ℤ, 0 < w k) (n : ℕ)
    (f : Lp ℂ p (Measure.count : Measure ℤ)) (k : ℤ) :
    (intSeqShiftLp p hp γ w hw_pos (n + 1) f) k =
      ((∏ j ∈ Finset.range (n + 1), w (γ j : ℤ) : ℝ) : ℂ) * f (k + (γ (n + 1) : ℤ)) :=
  ae_count_iff_forall.mp
    (memLp_intSeqShiftStepFn hp γ w n (Lp.memLp f)).coeFn_toLp k

/-- Internal combined non-$\sigma$-$\lambda$-porosity and non-$\sigma$-porosity form of
**Corollary 3.12** (lines 543–549). -/
private theorem not_isSigmaPorous_and_lambda_nonHypercyclicVectors_intSeqShiftLp
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {γ : ℕ → ℕ} (hγ : StrictMono γ)
    {w : ℤ → ℝ} (hw_pos : ∀ k : ℤ, 0 < w k)
    (hw_lp : MemLp
      (fun n : ℕ ↦ (((∏ j ∈ Finset.range (n + 1), w (γ j : ℤ) : ℝ) : ℂ))⁻¹)
      p (Measure.count : Measure ℕ)) :
    (∀ lam : ℝ, 0 < lam →
      ¬ IsSigmaLambdaPorous lam
        (nonHypercyclicVectors (intSeqShiftLp p hp γ w hw_pos))) ∧
      ¬ IsSigmaPorous (nonHypercyclicVectors (intSeqShiftLp p hp γ w hw_pos)) := by
  have hseq_inj : Function.Injective (fun n : ℕ ↦ (γ (n + 1) : ℤ)) :=
    Nat.cast_injective.comp (hγ.injective.comp Nat.succ_injective)
  let c : ℕ → ℂ :=
    fun n ↦ (((∏ j ∈ Finset.range (n + 1), w (γ j : ℤ) : ℝ) : ℂ))⁻¹
  have hg_mem : MemLp (extendAlongInjective (fun n : ℕ ↦ (γ (n + 1) : ℤ)) c) p
      (Measure.count : Measure ℤ) :=
    memLp_extendAlongInjective hp hseq_inj hw_lp
  let g_lp : Lp ℂ p (Measure.count : Measure ℤ) :=
    hg_mem.toLp (extendAlongInjective (fun n : ℕ ↦ (γ (n + 1) : ℤ)) c)
  have hg_apply : ∀ k : ℤ,
      g_lp k = extendAlongInjective (fun n : ℕ ↦ (γ (n + 1) : ℤ)) c k :=
    ae_count_iff_forall.mp hg_mem.coeFn_toLp
  have hcount : weightedPointMeasure (fun _ : ℤ ↦ (1 : ℝ)) = (Measure.count : Measure ℤ) := by
    simp [weightedPointMeasure_def]
  have hpoint : ∀ (F : Lp ℂ p (Measure.count : Measure ℤ)) (k : ℤ), ‖F k‖ ≤ ‖F‖ := by
    intro F k
    have hbound := hasPointwiseLpBound_weightedPointMeasure (Ω := ℤ) hp (fun _ ↦ le_rfl)
    rw [hcount] at hbound
    have hk := ae_count_iff_forall.mp (hbound F) k
    rw [Set.indicator_univ] at hk
    exact hk
  have hsub : gammaSetLpUniv p (Measure.count : Measure ℤ) g_lp ⊆
      nonHypercyclicVectors (intSeqShiftLp p hp γ w hw_pos) := by
    intro f hf
    have hf_ge : ∀ n : ℕ, ‖c n‖ ≤ ‖f (γ (n + 1) : ℤ)‖ := by
      intro n
      have hk := ae_count_iff_forall.mp hf (γ (n + 1) : ℤ)
      rwa [hg_apply, extendAlongInjective_apply hseq_inj] at hk
    let c₀ : ℝ := min ((w (γ 0 : ℤ))⁻¹) 1
    have hc₀_pos : 0 < c₀ := lt_min (inv_pos.mpr (hw_pos _)) zero_lt_one
    refine mem_nonHypercyclicVectors_of_norm_ge hc₀_pos fun n ↦ ?_
    cases n with
    | zero =>
      rw [intSeqShiftLp_zero, ContinuousLinearMap.id_apply]
      have h1 : (w (γ 0 : ℤ))⁻¹ ≤ ‖f (γ 1 : ℤ)‖ := by
        have hge := hf_ge 0
        dsimp only [c] at hge
        rw [Finset.prod_range_one, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (hw_pos _).le] at hge
        exact hge
      exact (min_le_left _ _).trans (h1.trans (hpoint f (γ 1 : ℤ)))
    | succ n =>
      have hprod_pos : 0 < ∏ j ∈ Finset.range (n + 1), w (γ j : ℤ) :=
        Finset.prod_pos fun j _ ↦ hw_pos _
      have h1 : 1 ≤ ‖(intSeqShiftLp p hp γ w hw_pos (n + 1) f) 0‖ := by
        rw [intSeqShiftLp_succ_apply, norm_mul, Complex.norm_real, zero_add]
        rw [Real.norm_of_nonneg hprod_pos.le]
        have hge := hf_ge n
        dsimp only [c] at hge
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hprod_pos.le] at hge
        have hmul := mul_le_mul_of_nonneg_left hge hprod_pos.le
        rwa [mul_inv_cancel₀ hprod_pos.ne'] at hmul
      exact (min_le_right _ _).trans (h1.trans (hpoint _ 0))
  exact ⟨fun lam hlam ↦ not_isSigmaLambdaPorous_of_subset hsub
      (not_isSigmaLambdaPorous_gammaSetLpUniv_count hp g_lp hlam),
    not_isSigmaPorous_of_subset hsub (not_isSigmaPorous_gammaSetLpUniv_count hp g_lp)⟩

/-- **Corollary 3.12** (lines 543–549): Let $1 \le p < \infty$, $(\gamma_n)_n \subseteq \mathbb{N}$
be strictly increasing, and $(w_n)_{n \in \mathbb{Z}}$ be a positive sequence such that
$((w_{\gamma_0} w_{\gamma_1} \cdots w_{\gamma_n})^{-1})_{n \in \mathbb{N}_0} \in
\ell^p(\mathbb{N})$. Then the set of all non-hypercyclic vectors of the sequence
`intSeqShiftLp p hp γ w hw_pos` is not $\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_nonHypercyclicVectors_intSeqShiftLp
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {γ : ℕ → ℕ} (hγ : StrictMono γ)
    {w : ℤ → ℝ} (hw_pos : ∀ k : ℤ, 0 < w k)
    (hw_lp : MemLp
      (fun n : ℕ ↦ (((∏ j ∈ Finset.range (n + 1), w (γ j : ℤ) : ℝ) : ℂ))⁻¹)
      p (Measure.count : Measure ℕ))
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam
      (nonHypercyclicVectors (intSeqShiftLp p hp γ w hw_pos)) :=
  (not_isSigmaPorous_and_lambda_nonHypercyclicVectors_intSeqShiftLp p hp hγ hw_pos hw_lp).1 lam
    hlam

/-- **Corollary 3.12** (lines 543–549): Under the hypotheses of Corollary 3.12, the set of all
non-hypercyclic vectors of `intSeqShiftLp p hp γ w hw_pos` is not $\sigma$-porous in
$L^p(\mathbb{Z}, \text{count})$. -/
theorem not_isSigmaPorous_nonHypercyclicVectors_intSeqShiftLp
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {γ : ℕ → ℕ} (hγ : StrictMono γ)
    {w : ℤ → ℝ} (hw_pos : ∀ k : ℤ, 0 < w k)
    (hw_lp : MemLp
      (fun n : ℕ ↦ (((∏ j ∈ Finset.range (n + 1), w (γ j : ℤ) : ℝ) : ℂ))⁻¹)
      p (Measure.count : Measure ℕ)) :
    ¬ IsSigmaPorous (nonHypercyclicVectors (intSeqShiftLp p hp γ w hw_pos)) :=
  (not_isSigmaPorous_and_lambda_nonHypercyclicVectors_intSeqShiftLp p hp hγ hw_pos hw_lp).2

end GroupCorollaries

end Papers.arxiv_2301_02908
