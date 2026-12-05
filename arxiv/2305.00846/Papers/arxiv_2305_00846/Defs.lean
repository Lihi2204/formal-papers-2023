module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayad Al-Saidi, Alexey Kuznetsov, Mikhail
   Nediak, "On ordered beta distribution and the generalized incomplete beta function",
   arXiv:2305.00846 (v1), https://arxiv.org/abs/2305.00846. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Ordered Simplex, Generalized Incomplete Beta Function, and Ordered Beta Distribution

This module formalizes Section 1 and the basic definitions of Section 2–3 of Al-Saidi, Kuznetsov,
and Nediak (`arXiv:2305.00846v1`):

* The ordered simplex $\Delta_*^n = \{0 \le x_1 \le \dots \le x_n \le 1\}$ and its truncated
  version $\Delta_*^n(z) = \{0 \le x_1 \le \dots \le x_n \le z\}$.
* The generalized incomplete beta function $B(a; b \mid z)$, the generalized beta function
  $B(a; b) = B(a; b \mid 1)$, and the normalized function $\beta(a; b \mid z) = z^{-\sum a_i}
  B(a; b \mid z)$, including the $n = 0$ empty convention and $n = 1$ classical case.
* The ordered beta distribution (`orderedBetaMeasure`), its equivalence with the conditioned
  product of independent beta laws (`orderedBetaMeasure_eq_cond_pi_betaMeasure`), and its
  Bayesian conjugacy under conditionally independent binomial observations
  (`orderedBeta_binomial_conjugate`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00846

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### Ordered Simplex -/

/-- The truncated ordered simplex $\Delta_*^n(z) = \{x \in \mathbb{R}^n : 0 \le x_1 \le \dots \le
x_n \le z\}$. -/
def orderedSimplexUpTo (n : ℕ) (z : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ Monotone x ∧ (∀ i, x i ≤ z)}

/-- The ordered simplex $\Delta_*^n = \{x \in \mathbb{R}^n : 0 \le x_1 \le \dots \le x_n \le 1\}$
(Equation `def_simplex`). -/
def orderedSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  orderedSimplexUpTo n 1

/-- The open truncated ordered simplex $\{x \in \mathbb{R}^n : 0 < x_1 < \dots < x_n < z\}$. -/
def openOrderedSimplexUpTo (n : ℕ) (z : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ StrictMono x ∧ (∀ i, x i < z)}

/-- The open ordered simplex $\{x \in \mathbb{R}^n : 0 < x_1 < \dots < x_n < 1\}$. -/
def openOrderedSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  openOrderedSimplexUpTo n 1

theorem mem_orderedSimplexUpTo_iff {n : ℕ} {z : ℝ} {x : Fin n → ℝ} :
    x ∈ orderedSimplexUpTo n z ↔ (∀ i, 0 ≤ x i) ∧ Monotone x ∧ (∀ i, x i ≤ z) :=
  Iff.rfl

theorem mem_orderedSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ orderedSimplex n ↔ (∀ i, 0 ≤ x i) ∧ Monotone x ∧ (∀ i, x i ≤ 1) :=
  Iff.rfl

theorem orderedSimplexUpTo_subset_pi_Icc {n : ℕ} {z : ℝ} :
    orderedSimplexUpTo n z ⊆ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 z) := by
  intro x hx i _
  exact ⟨hx.1 i, hx.2.2 i⟩

theorem orderedSimplex_subset_pi_Icc {n : ℕ} :
    orderedSimplex n ⊆ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 1) :=
  orderedSimplexUpTo_subset_pi_Icc

theorem openOrderedSimplexUpTo_subset_orderedSimplexUpTo {n : ℕ} {z : ℝ} :
    openOrderedSimplexUpTo n z ⊆ orderedSimplexUpTo n z := by
  intro x hx
  exact ⟨fun i ↦ (hx.1 i).le, hx.2.1.monotone, fun i ↦ (hx.2.2 i).le⟩

theorem openOrderedSimplexUpTo_subset_pi_Ioo {n : ℕ} {z : ℝ} :
    openOrderedSimplexUpTo n z ⊆ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo 0 z) := by
  intro x hx i _
  exact ⟨hx.1 i, hx.2.2 i⟩

theorem measurableSet_orderedSimplexUpTo (n : ℕ) (z : ℝ) :
    MeasurableSet (orderedSimplexUpTo n z) := by
  have heq : orderedSimplexUpTo n z =
      (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, {x : Fin n → ℝ | i ≤ j → x i ≤ x j}) ∩
      (⋂ i : Fin n, {x : Fin n → ℝ | x i ≤ z}) := by
    ext x
    simp only [orderedSimplexUpTo, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    tauto
  rw [heq]
  refine ((MeasurableSet.iInter fun i ↦
    measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const)
  by_cases hij : i ≤ j
  · simp only [hij, true_implies]
    exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  · simp [hij]

theorem measurableSet_orderedSimplex (n : ℕ) : MeasurableSet (orderedSimplex n) :=
  measurableSet_orderedSimplexUpTo n 1

theorem isOpen_openOrderedSimplexUpTo (n : ℕ) (z : ℝ) : IsOpen (openOrderedSimplexUpTo n z) := by
  have heq : openOrderedSimplexUpTo n z =
      (⋂ i : Fin n, {x : Fin n → ℝ | 0 < x i}) ∩
      (⋂ p : {p : Fin n × Fin n // p.1 < p.2}, {x : Fin n → ℝ | x p.1.1 < x p.1.2}) ∩
      (⋂ i : Fin n, {x : Fin n → ℝ | x i < z}) := by
    ext x
    simp only [openOrderedSimplexUpTo, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall,
      Prod.forall]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun i j hij ↦ h2 hij⟩, h3⟩, ?_⟩
    rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun i j hij ↦ h2 i j hij, h3⟩
  rw [heq]
  refine ((isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun (p : {p : Fin n × Fin n // p.1 < p.2}) ↦
      isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2))).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const)

/-- Explicit small coordinate box inside `openOrderedSimplexUpTo n z` for `0 < z`. -/
private noncomputable def innerSimplexBox (n : ℕ) (z : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i : Fin n ↦
    Set.Ioo (z * (2 * (i : ℝ) + 1) / (2 * (n : ℝ) + 2))
      (z * (2 * (i : ℝ) + 2) / (2 * (n : ℝ) + 2))

private lemma innerSimplexBox_subset_openOrderedSimplexUpTo {n : ℕ} {z : ℝ} (hz : 0 < z) :
    innerSimplexBox n z ⊆ openOrderedSimplexUpTo n z := by
  intro x hx
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have h1 := (hx i (mem_univ i)).1
    exact lt_trans (by positivity) h1
  · have hi := (hx i (mem_univ i)).2
    have hj := (hx j (mem_univ j)).1
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hmid : z * (2 * (i : ℝ) + 2) / (2 * (n : ℝ) + 2) <
        z * (2 * (j : ℝ) + 1) / (2 * (n : ℝ) + 2) := by
      refine div_lt_div_of_pos_right ?_ hden
      nlinarith
    exact hi.trans (hmid.trans hj)
  · have hi := (hx i (mem_univ i)).2
    have hin : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have htop : z * (2 * (i : ℝ) + 2) / (2 * (n : ℝ) + 2) < z := by
      rw [div_lt_iff₀ hden]
      nlinarith
    exact hi.trans htop

private lemma volume_innerSimplexBox_eq {n : ℕ} {z : ℝ} :
    volume (innerSimplexBox n z) =
      ∏ i : Fin n, volume (Set.Ioo (z * (2 * (i : ℝ) + 1) / (2 * (n : ℝ) + 2))
        (z * (2 * (i : ℝ) + 2) / (2 * (n : ℝ) + 2))) := by
  change (Measure.pi fun _ : Fin n ↦ volume)
    (Set.pi Set.univ fun i : Fin n ↦
      Set.Ioo (z * (2 * (i : ℝ) + 1) / (2 * (n : ℝ) + 2))
        (z * (2 * (i : ℝ) + 2) / (2 * (n : ℝ) + 2))) = _
  rw [Measure.pi_pi]

private lemma volume_innerSimplexBox_pos {n : ℕ} {z : ℝ} (hz : 0 < z) :
    0 < volume (innerSimplexBox n z) := by
  rw [volume_innerSimplexBox_eq, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [Real.volume_Ioo]
  refine (ENNReal.ofReal_pos.mpr (sub_pos.mpr ?_)).ne'
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  refine div_lt_div_of_pos_right ?_ hden
  nlinarith

private lemma volume_innerSimplexBox_lt_top {n : ℕ} {z : ℝ} :
    volume (innerSimplexBox n z) < ⊤ := by
  rw [volume_innerSimplexBox_eq]
  exact ENNReal.prod_lt_top fun i _ ↦ by simp [Real.volume_Ioo]

/-! ### Generalized Incomplete Beta and Generalized Beta Functions -/

/-- The unnormalized product kernel $\prod_{i=1}^n x_i^{a_i - 1} (1 - x_i)^{b_i - 1}$ of the
ordered beta distribution. -/
noncomputable def genBetaIntegrand {n : ℕ} (a b : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, x i ^ (a i - 1) * (1 - x i) ^ (b i - 1)

theorem genBetaIntegrand_def {n : ℕ} (a b : Fin n → ℝ) (x : Fin n → ℝ) :
    genBetaIntegrand a b x = ∏ i : Fin n, x i ^ (a i - 1) * (1 - x i) ^ (b i - 1) :=
  rfl

@[simp]
theorem genBetaIntegrand_zero (a b : Fin 0 → ℝ) (x : Fin 0 → ℝ) :
    genBetaIntegrand a b x = 1 := by
  simp [genBetaIntegrand]

theorem genBetaIntegrand_nonneg {n : ℕ} (a b : Fin n → ℝ) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    0 ≤ genBetaIntegrand a b x := by
  refine Finset.prod_nonneg fun i _ ↦ mul_nonneg ?_ ?_
  · exact Real.rpow_nonneg (hx0 i) _
  · exact Real.rpow_nonneg (sub_nonneg.mpr (hx1 i)) _

theorem genBetaIntegrand_pos {n : ℕ} (a b : Fin n → ℝ) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) :
    0 < genBetaIntegrand a b x := by
  refine Finset.prod_pos fun i _ ↦ mul_pos ?_ ?_
  · exact Real.rpow_pos_of_pos (hx0 i) _
  · exact Real.rpow_pos_of_pos (sub_pos.mpr (hx1 i)) _

theorem measurable_genBetaIntegrand {n : ℕ} (a b : Fin n → ℝ) :
    Measurable (genBetaIntegrand a b) := by
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact ((measurable_pi_apply i).pow_const _).mul
    ((measurable_const.sub (measurable_pi_apply i)).pow_const _)

/-- The **generalized incomplete beta function** $B(a; b \mid z)$ for $z \in [0, 1]$
(Equation `def_B_function`), with empty-tuple convention $B(-; - \mid z) = 1$. -/
noncomputable def genIncompleteBeta {n : ℕ} (a b : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∫ x in orderedSimplexUpTo n z, genBetaIntegrand a b x

theorem genIncompleteBeta_def {n : ℕ} (a b : Fin n → ℝ) (z : ℝ) :
    genIncompleteBeta a b z = ∫ x in orderedSimplexUpTo n z, genBetaIntegrand a b x :=
  rfl

/-- The **generalized beta function** $B(a; b) := B(a; b \mid 1)$ (Definition `def1`). -/
noncomputable def genBeta {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  genIncompleteBeta a b 1

theorem genBeta_def {n : ℕ} (a b : Fin n → ℝ) :
    genBeta a b = genIncompleteBeta a b 1 :=
  rfl

/-- The normalized generalized incomplete beta function
$\beta(a; b \mid z) := z^{-(a_1 + \dots + a_n)} B(a; b \mid z)$ (Equation `def_ beta`). -/
noncomputable def genBetaReg {n : ℕ} (a b : Fin n → ℝ) (z : ℝ) : ℝ :=
  (z ^ (∑ i, a i))⁻¹ * genIncompleteBeta a b z

theorem genBetaReg_def {n : ℕ} (a b : Fin n → ℝ) (z : ℝ) :
    genBetaReg a b z = (z ^ (∑ i, a i))⁻¹ * genIncompleteBeta a b z :=
  rfl

/-- Empty-parameter convention $B(-; - \mid z) = 1$ (Section 2, line 248). -/
@[simp]
theorem genIncompleteBeta_zero (a b : Fin 0 → ℝ) (z : ℝ) :
    genIncompleteBeta a b z = 1 := by
  have huniv : orderedSimplexUpTo 0 z = Set.univ := by
    ext x
    simp only [orderedSimplexUpTo, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  rw [genIncompleteBeta_def, huniv, setIntegral_univ]
  simp only [genBetaIntegrand_zero, integral_const, smul_eq_mul, mul_one]
  change ((Measure.pi fun _ : Fin 0 ↦ volume) Set.univ).toReal = 1
  simp [Measure.pi_empty_univ]

@[simp]
theorem genBeta_zero (a b : Fin 0 → ℝ) :
    genBeta a b = 1 :=
  genIncompleteBeta_zero a b 1

@[simp]
theorem genBetaReg_zero (a b : Fin 0 → ℝ) (z : ℝ) :
    genBetaReg a b z = 1 := by
  simp [genBetaReg]

/-- For $n = 1$, $B(a_1; b_1 \mid z) = \int_0^z x^{a_1 - 1}(1 - x)^{b_1 - 1}\,dx$ for
$z \in [0, 1]$. -/
theorem genIncompleteBeta_one (a b : Fin 1 → ℝ) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    genIncompleteBeta a b z = ∫ t in (0 : ℝ)..z, t ^ (a 0 - 1) * (1 - t) ^ (b 0 - 1) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Set.Icc 0 z = orderedSimplexUpTo 1 z := by
    ext x
    simp only [mem_preimage, e, MeasurableEquiv.funUnique_apply, mem_Icc, orderedSimplexUpTo,
      mem_ofPred_eq, Fin.forall_fin_one]
    exact ⟨fun ⟨h0, hz1⟩ ↦ ⟨h0, fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl, hz1⟩,
      fun ⟨h0, _, hz1⟩ ↦ ⟨h0, hz1⟩⟩
  rw [genIncompleteBeta_def, intervalIntegral.integral_of_le hz.1, integral_Ioc_eq_integral_Ioo,
    ← integral_Icc_eq_integral_Ioo, ← he.map_eq,
    setIntegral_map_equiv e (fun t : ℝ ↦ t ^ (a 0 - 1) * (1 - t) ^ (b 0 - 1)) (Set.Icc 0 z),
    hpre]
  refine setIntegral_congr_fun (measurableSet_orderedSimplexUpTo 1 z) fun x _ ↦ ?_
  simp [genBetaIntegrand, e]

/-- For $n = 1$ and $a_1, b_1 > 0$, $B(a_1; b_1) = \mathrm{Beta}(a_1, b_1)$. -/
theorem genBeta_one_eq_beta {a b : Fin 1 → ℝ} (ha : 0 < a 0) (hb : 0 < b 0) :
    genBeta a b = ProbabilityTheory.beta (a 0) (b 0) := by
  rw [genBeta_def, genIncompleteBeta_one a b ⟨zero_le_one, le_rfl⟩,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb]

/-- For $n = 1$ and $a_1, b_1 > 0$, $B(a_1; b_1) = \Gamma(a_1)\Gamma(b_1)/\Gamma(a_1 + b_1)$. -/
theorem genBeta_one_eq_gamma {a b : Fin 1 → ℝ} (ha : 0 < a 0) (hb : 0 < b 0) :
    genBeta a b = Real.Gamma (a 0) * Real.Gamma (b 0) / Real.Gamma (a 0 + b 0) := by
  rw [genBeta_one_eq_beta ha hb, ProbabilityTheory.beta]

/-! ### Integrability, Null Boundaries, and Positivity -/

/-- The product kernel $\prod_{i=1}^n x_i^{a_i - 1}(1 - x_i)^{b_i - 1}$ is integrable on the open
unit cube $(0, 1)^n$ whenever $a_i > 0$ and $b_i > 0$ for all $i$. -/
theorem integrableOn_genBetaIntegrand_pi_Ioo {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IntegrableOn (genBetaIntegrand a b) (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo 0 1) := by
  induction n with
  | zero =>
    have huniv : (Set.pi Set.univ fun _ : Fin 0 ↦ Set.Ioo (0 : ℝ) 1) = Set.univ := by
      ext x; simp
    rw [huniv, IntegrableOn, Measure.restrict_univ]
    have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
      constructor
      change (Measure.pi fun _ : Fin 0 ↦ volume) Set.univ < ⊤
      simp [Measure.pi_empty_univ]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hpre : e ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo 0 1) =
        Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Ioo 0 1 := by
      ext t
      simp only [mem_preimage, mem_prod, mem_univ_pi, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, Fin.succAbove_last,
        Fin.forall_fin_succ']
      exact ⟨fun ⟨hl, hi⟩ ↦ ⟨hi, hl⟩, fun ⟨hi, hl⟩ ↦ ⟨hl, hi⟩⟩
    have h1d : IntegrableOn (fun y : ℝ ↦ y ^ (a (Fin.last n) - 1) * (1 - y) ^ (b (Fin.last n) - 1))
        (Set.Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha (Fin.last n), hb (Fin.last n)⟩
    have hrest := ih (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc)
    have hprod : Integrable
        (fun p : ℝ × (Fin n → ℝ) ↦
          (p.1 ^ (a (Fin.last n) - 1) * (1 - p.1) ^ (b (Fin.last n) - 1)) *
            genBetaIntegrand (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc) p.2)
        (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo 0 1)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact h1d.mul_prod hrest
    have hcomp := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hprod
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun x _ ↦ ?_) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    simp only [Function.comp_apply, genBetaIntegrand, Fin.prod_univ_castSucc,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply,
      Fin.succAbove_last]
    ring

/-- The open unit cube $(0, 1)^n$ and closed unit cube $[0, 1]^n$ agree up to Lebesgue measure
zero. -/
theorem pi_Ioo_ae_eq_pi_Icc (n : ℕ) :
    (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) =ᵐ[volume]
      Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
  change (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)
    =ᵐ[Measure.pi fun _ : Fin n ↦ volume]
    Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
  exact Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Icc

/-- The kernel `genBetaIntegrand a b` is integrable on the closed unit cube $[0, 1]^n$ whenever
$a_i > 0$ and $b_i > 0$. -/
theorem integrableOn_genBetaIntegrand_pi_Icc {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IntegrableOn (genBetaIntegrand a b) (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 1) :=
  (integrableOn_genBetaIntegrand_pi_Ioo ha hb).congr_set_ae (pi_Ioo_ae_eq_pi_Icc n).symm

/-- For $z \in [0, 1]$, `genBetaIntegrand a b` is integrable on the truncated ordered simplex
$\Delta_*^n(z)$. -/
theorem integrableOn_genBetaIntegrand_orderedSimplexUpTo {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    IntegrableOn (genBetaIntegrand a b) (orderedSimplexUpTo n z) := by
  refine (integrableOn_genBetaIntegrand_pi_Icc ha hb).mono_set ?_
  intro x hx i _
  exact ⟨hx.1 i, (hx.2.2 i).trans hz.2⟩

/-- `genBetaIntegrand a b` is integrable on the ordered simplex $\Delta_*^n$. -/
theorem integrableOn_genBetaIntegrand_orderedSimplex {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IntegrableOn (genBetaIntegrand a b) (orderedSimplex n) :=
  integrableOn_genBetaIntegrand_orderedSimplexUpTo ha hb ⟨zero_le_one, le_rfl⟩

theorem genIncompleteBeta_nonneg {n : ℕ} (a b : Fin n → ℝ) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    0 ≤ genIncompleteBeta a b z := by
  refine setIntegral_nonneg (measurableSet_orderedSimplexUpTo n z) fun x hx ↦ ?_
  exact genBetaIntegrand_nonneg a b hx.1 fun i ↦ (hx.2.2 i).trans hz.2

theorem genBeta_nonneg {n : ℕ} (a b : Fin n → ℝ) :
    0 ≤ genBeta a b :=
  genIncompleteBeta_nonneg a b ⟨zero_le_one, le_rfl⟩

private lemma continuousOn_finset_prod_univ {ι α : Type*} [TopologicalSpace α]
    {s : Finset ι} {f : ι → α → ℝ} {K : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hmul : ContinuousOn (fun x ↦ f i x * ∏ j ∈ s, f j x) K := h1.mul h2
    refine hmul.congr fun x _ ↦ ?_
    simp [Finset.prod_insert hi]

/-- For $z \in (0, 1]$ and $a_i, b_i > 0$, the generalized incomplete beta function
$B(a; b \mid z)$ is strictly positive. -/
theorem genIncompleteBeta_pos {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 < genIncompleteBeta a b z := by
  cases n with
  | zero =>
    rw [genIncompleteBeta_zero]
    exact zero_lt_one
  | succ n =>
    let K : Set (Fin (n + 1) → ℝ) :=
      Set.pi Set.univ fun i : Fin (n + 1) ↦
        Set.Icc (z * (2 * (i : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ) + 2))
          (z * (2 * (i : ℝ) + 2) / (2 * ((n + 1 : ℕ) : ℝ) + 2))
    have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hden : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) + 2 := by positivity
    have hK_nonempty : K.Nonempty := by
      refine ⟨fun i ↦ z * (2 * (i : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ) + 2), fun i _ ↦ ?_⟩
      refine ⟨le_rfl, div_le_div_of_nonneg_right ?_ hden.le⟩
      nlinarith
    have hcont : ContinuousOn (genBetaIntegrand a b) K := by
      refine continuousOn_finset_prod_univ fun i _ ↦ ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.rpow_const (continuous_apply i).continuousOn fun x hx ↦ Or.inl ?_
        have h1 := (hx i (mem_univ i)).1
        exact ne_of_gt (lt_of_lt_of_le (by positivity) h1)
      · refine ContinuousOn.rpow_const (continuous_const.sub (continuous_apply i)).continuousOn
          fun x hx ↦ Or.inl ?_
        have h2 := (hx i (mem_univ i)).2
        have hin : (i : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
        have hltz : z * (2 * (i : ℝ) + 2) / (2 * ((n + 1 : ℕ) : ℝ) + 2) < z := by
          rw [div_lt_iff₀ hden]; nlinarith
        exact ne_of_gt (sub_pos.mpr (h2.trans_lt (hltz.trans_le hz1)))
    obtain ⟨x₀, hx₀, hmin⟩ := hK_compact.exists_isMinOn hK_nonempty hcont
    have hx₀_pos : 0 < genBetaIntegrand a b x₀ := by
      refine genBetaIntegrand_pos a b (fun i ↦ ?_) (fun i ↦ ?_)
      · have h1 := (hx₀ i (mem_univ i)).1
        exact lt_of_lt_of_le (by positivity) h1
      · have h2 := (hx₀ i (mem_univ i)).2
        have hin : (i : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
        have hltz : z * (2 * (i : ℝ) + 2) / (2 * ((n + 1 : ℕ) : ℝ) + 2) < z := by
          rw [div_lt_iff₀ hden]; nlinarith
        exact h2.trans_lt (hltz.trans_le hz1)
    let B := innerSimplexBox (n + 1) z
    have hB_meas : MeasurableSet B :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hB_sub_K : B ⊆ K := Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self
    have hB_sub_S : B ⊆ orderedSimplexUpTo (n + 1) z :=
      (innerSimplexBox_subset_openOrderedSimplexUpTo hz0).trans
        openOrderedSimplexUpTo_subset_orderedSimplexUpTo
    have hint_S := integrableOn_genBetaIntegrand_orderedSimplexUpTo ha hb ⟨hz0.le, hz1⟩
    have hint_B : IntegrableOn (genBetaIntegrand a b) B := hint_S.mono_set hB_sub_S
    have hconst_int : IntegrableOn (fun _ : Fin (n + 1) → ℝ ↦ genBetaIntegrand a b x₀) B :=
      integrableOn_const (hs := volume_innerSimplexBox_lt_top.ne)
    have hle1 : ∫ x in B, genBetaIntegrand a b x₀ ≤ ∫ x in B, genBetaIntegrand a b x :=
      setIntegral_mono_on hconst_int hint_B hB_meas fun x hx ↦ hmin (hB_sub_K hx)
    have hle2 : ∫ x in B, genBetaIntegrand a b x ≤
        ∫ x in orderedSimplexUpTo (n + 1) z, genBetaIntegrand a b x :=
      setIntegral_mono_set hint_S
        (ae_restrict_of_forall_mem (measurableSet_orderedSimplexUpTo _ _) fun x hx ↦
          genBetaIntegrand_nonneg a b hx.1 fun i ↦ (hx.2.2 i).trans hz1)
        (Filter.Eventually.of_forall hB_sub_S)
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hle1
    have hvol_pos : 0 < (volume B).toReal :=
      ENNReal.toReal_pos (volume_innerSimplexBox_pos hz0).ne' volume_innerSimplexBox_lt_top.ne
    exact lt_of_lt_of_le (mul_pos hvol_pos hx₀_pos) (hle1.trans hle2)

/-- For $a_i, b_i > 0$, the generalized beta function $B(a; b)$ is strictly positive. -/
theorem genBeta_pos {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    0 < genBeta a b :=
  genIncompleteBeta_pos ha hb zero_lt_one le_rfl

/-- At $z = 0$ and $n \ge 1$, the generalized incomplete beta function vanishes. -/
@[simp]
theorem genIncompleteBeta_at_zero {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℝ) :
    genIncompleteBeta a b 0 = 0 := by
  have hsub : orderedSimplexUpTo n 0 ⊆ Set.pi Set.univ (fun _ : Fin n ↦ ({0} : Set ℝ)) := by
    intro x hx i _
    exact mem_singleton_iff.mpr (le_antisymm (hx.2.2 i) (hx.1 i))
  have hnull : volume (orderedSimplexUpTo n 0) = 0 := by
    refine measure_mono_null hsub ?_
    have hpi : volume (Set.pi Set.univ (fun _ : Fin n ↦ ({0} : Set ℝ))) =
        ∏ _ : Fin n, volume ({0} : Set ℝ) := by
      change (Measure.pi fun _ : Fin n ↦ volume) (Set.pi Set.univ fun _ : Fin n ↦ {0}) = _
      rw [Measure.pi_pi]
    rw [hpi]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp)
  rw [genIncompleteBeta_def, setIntegral_measure_zero _ hnull]

/-! ### Ordered Beta Distribution and Bayesian Conjugacy -/

/-- Unnormalized density $\mathbf{1}_{\Delta_*^n}(x) \prod_{i=1}^n x_i^{a_i - 1}(1 - x_i)^{b_i - 1}$
of the ordered beta distribution. -/
noncomputable def orderedBetaUnnormDensity {n : ℕ} (a b : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (orderedSimplex n).indicator (genBetaIntegrand a b) x

/-- Normalized probability density function of the ordered beta distribution
(Equation `def_beta_distr_simplex`). -/
noncomputable def orderedBetaPDFReal {n : ℕ} (a b : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (genBeta a b)⁻¹ * orderedBetaUnnormDensity a b x

theorem orderedBetaPDFReal_nonneg {n : ℕ} (a b : Fin n → ℝ) (x : Fin n → ℝ) :
    0 ≤ orderedBetaPDFReal a b x := by
  unfold orderedBetaPDFReal orderedBetaUnnormDensity
  refine mul_nonneg (inv_nonneg.mpr (genBeta_nonneg a b)) ?_
  by_cases hx : x ∈ orderedSimplex n
  · rw [indicator_of_mem hx]
    exact genBetaIntegrand_nonneg a b hx.1 hx.2.2
  · rw [indicator_of_notMem hx]

theorem measurable_orderedBetaPDFReal {n : ℕ} (a b : Fin n → ℝ) :
    Measurable (orderedBetaPDFReal a b) := by
  unfold orderedBetaPDFReal orderedBetaUnnormDensity
  exact ((measurable_genBetaIntegrand a b).indicator (measurableSet_orderedSimplex n)).const_mul _

/-- The **ordered beta distribution** on $\mathbb{R}^n$ with parameters $a, b : \mathrm{Fin}\,n
\to \mathbb{R}$ (Definition `def1`, Equation `def_beta_distr_simplex`). -/
noncomputable def orderedBetaMeasure {n : ℕ} (a b : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (orderedBetaPDFReal a b x)

theorem integrable_orderedBetaPDFReal {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Integrable (orderedBetaPDFReal a b) := by
  unfold orderedBetaPDFReal orderedBetaUnnormDensity
  exact ((integrableOn_genBetaIntegrand_orderedSimplex ha hb).integrable_indicator
    (measurableSet_orderedSimplex n)).const_mul _

theorem integral_orderedBetaPDFReal {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∫ x, orderedBetaPDFReal a b x = 1 := by
  unfold orderedBetaPDFReal orderedBetaUnnormDensity
  rw [integral_const_mul, integral_indicator (measurableSet_orderedSimplex n)]
  change (genBeta a b)⁻¹ * genBeta a b = 1
  exact inv_mul_cancel₀ (genBeta_pos ha hb).ne'

/-- For $a_i > 0$ and $b_i > 0$, `orderedBetaMeasure a b` is a probability measure on
$\mathbb{R}^n$. -/
theorem isProbabilityMeasure_orderedBetaMeasure {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IsProbabilityMeasure (orderedBetaMeasure a b) where
  measure_univ := by
    rw [orderedBetaMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h := ofReal_integral_eq_lintegral_ofReal (integrable_orderedBetaPDFReal ha hb)
      (Filter.Eventually.of_forall (orderedBetaPDFReal_nonneg a b))
    rw [← h, integral_orderedBetaPDFReal ha hb, ENNReal.ofReal_one]

/-- Integration against `orderedBetaMeasure a b` reduces to Lebesgue integration over the
ordered simplex $\Delta_*^n$. -/
theorem integral_orderedBetaMeasure {n : ℕ} (a b : Fin n → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin n → ℝ) → E) :
    ∫ x, f x ∂orderedBetaMeasure a b =
      (genBeta a b)⁻¹ • ∫ x in orderedSimplex n, genBetaIntegrand a b x • f x := by
  rw [orderedBetaMeasure,
    TauCeti.Probability.integral_withDensity_ofReal (measurable_orderedBetaPDFReal a b).aemeasurable
      (Filter.Eventually.of_forall (orderedBetaPDFReal_nonneg a b)) f]
  calc
    ∫ x, orderedBetaPDFReal a b x • f x
      = ∫ x, (orderedSimplex n).indicator
          (fun x ↦ (genBeta a b)⁻¹ • (genBetaIntegrand a b x • f x)) x := by
        congr 1; ext x
        by_cases hx : x ∈ orderedSimplex n
        · simp [orderedBetaPDFReal, orderedBetaUnnormDensity, hx, smul_smul]
        · simp [orderedBetaPDFReal, orderedBetaUnnormDensity, hx]
    _ = (genBeta a b)⁻¹ • ∫ x in orderedSimplex n, genBetaIntegrand a b x • f x := by
        rw [integral_indicator (measurableSet_orderedSimplex n), integral_smul]

theorem integrable_orderedBetaMeasure_iff {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → ℝ) → E} :
    Integrable f (orderedBetaMeasure a b) ↔
      IntegrableOn (fun x ↦ genBetaIntegrand a b x • f x) (orderedSimplex n) := by
  rw [orderedBetaMeasure,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_orderedBetaPDFReal a b).aemeasurable
      (Filter.Eventually.of_forall (orderedBetaPDFReal_nonneg a b))]
  have heq : (fun x ↦ orderedBetaPDFReal a b x • f x) =
      (orderedSimplex n).indicator (fun x ↦ (genBeta a b)⁻¹ • (genBetaIntegrand a b x • f x)) := by
    ext x
    by_cases hx : x ∈ orderedSimplex n
    · simp [orderedBetaPDFReal, orderedBetaUnnormDensity, hx, smul_smul]
    · simp [orderedBetaPDFReal, orderedBetaUnnormDensity, hx]
  rw [heq, integrable_indicator_iff (measurableSet_orderedSimplex n), IntegrableOn]
  refine ⟨fun h ↦ (h.smul (genBeta a b)).congr (.of_forall fun x ↦ ?_),
    fun h ↦ h.smul (genBeta a b)⁻¹⟩
  rw [Pi.smul_apply, smul_smul, mul_inv_cancel₀ (genBeta_pos ha hb).ne', one_smul]

/-- Real probability of a measurable event under `orderedBetaMeasure a b`. -/
theorem orderedBetaMeasure_real_apply {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    (orderedBetaMeasure a b).real s =
      (genBeta a b)⁻¹ * ∫ x in s ∩ orderedSimplex n, genBetaIntegrand a b x := by
  have := isProbabilityMeasure_orderedBetaMeasure ha hb
  rw [← integral_indicator_one hs, integral_orderedBetaMeasure a b, smul_eq_mul]
  congr 1
  rw [← integral_indicator (measurableSet_orderedSimplex n),
    ← integral_indicator (hs.inter (measurableSet_orderedSimplex n))]
  congr 1; ext x
  by_cases hxs : x ∈ s <;> by_cases hxo : x ∈ orderedSimplex n <;> simp [hxs, hxo]

/-- Almost every point under `orderedBetaMeasure a b` lies in the open unit cube $(0, 1)^n$ and
the ordered simplex $\Delta_*^n$. -/
theorem ae_mem_orderedSimplex_inter_pi_Ioo {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∀ᵐ x ∂orderedBetaMeasure a b,
      x ∈ orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo 0 1) := by
  have := isProbabilityMeasure_orderedBetaMeasure ha hb
  have hm : MeasurableSet
      (orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)) :=
    (measurableSet_orderedSimplex n).inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  rw [ae_iff]
  have hcompl : {x : Fin n → ℝ |
      ¬ x ∈ orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo 0 1)} =
      (orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo 0 1))ᶜ := rfl
  rw [hcompl, measure_compl hm (measure_ne_top _ _), measure_univ]
  suffices h1 : (orderedBetaMeasure a b).real
      (orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo 0 1)) = 1 by
    rw [measureReal_def] at h1
    have h_eq : orderedBetaMeasure a b
        (orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo 0 1)) = 1 :=
      (ENNReal.toReal_eq_one_iff _).mp h1
    rw [h_eq]
    exact tsub_self 1
  rw [orderedBetaMeasure_real_apply ha hb hm]
  have hinter : (orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo 0 1)) ∩
      orderedSimplex n =
      orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo 0 1) := by
    ext x; simp
  rw [hinter]
  have hae : orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) =ᵐ[volume]
      orderedSimplex n := by
    filter_upwards [pi_Ioo_ae_eq_pi_Icc n] with x hx
    simp only [mem_inter_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.mpr (orderedSimplex_subset_pi_Icc h)⟩⟩
  rw [setIntegral_congr_set hae]
  change (genBeta a b)⁻¹ * genBeta a b = 1
  exact inv_mul_cancel₀ (genBeta_pos ha hb).ne'

private lemma withDensity_prod_pi_univ {n : ℕ} (f : Fin n → ℝ → ℝ)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i x, 0 ≤ f i x)
    (s : Fin n → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    (volume : Measure (Fin n → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i : Fin n, f i (x i))) (Set.pi Set.univ s) =
      ∏ i : Fin n, (volume.withDensity fun t ↦ ENNReal.ofReal (f i t)) (s i) := by
  induction n with
  | zero =>
    have huniv : Set.pi Set.univ s = Set.univ := by ext x; simp
    rw [huniv, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, lintegral_const,
      one_mul]
    change (Measure.pi fun _ : Fin 0 ↦ volume) Set.univ = 1
    exact Measure.pi_empty_univ _
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hpre : e ⁻¹' (s (Fin.last n) ×ˢ Set.pi Set.univ fun i : Fin n ↦ s i.castSucc) =
        Set.pi Set.univ s := by
      ext t
      simp only [mem_preimage, mem_prod, mem_univ_pi, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, Fin.succAbove_last,
        Fin.forall_fin_succ']
      exact ⟨fun ⟨hl, hi⟩ ↦ ⟨hi, hl⟩, fun ⟨hi, hl⟩ ↦ ⟨hl, hi⟩⟩
    have hs_prod : MeasurableSet (s (Fin.last n) ×ˢ Set.pi Set.univ fun i : Fin n ↦ s i.castSucc) :=
      (hs (Fin.last n)).prod (MeasurableSet.univ_pi fun i ↦ hs i.castSucc)
    have hmeas_g : Measurable
        (fun p : ℝ × (Fin n → ℝ) ↦ ENNReal.ofReal (∏ i : Fin (n + 1), f i (e.symm p i))) :=
      (Finset.measurable_prod Finset.univ fun i _ ↦
        (hf_meas i).comp ((measurable_pi_apply i).comp e.symm.measurable)).ennreal_ofReal
    have hcongr : ∀ x : Fin (n + 1) → ℝ,
        ENNReal.ofReal (∏ i : Fin (n + 1), f i (x i)) =
          ENNReal.ofReal (∏ i : Fin (n + 1), f i (e.symm (e x) i)) := by
      intro x; simp
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      setLIntegral_congr_fun (MeasurableSet.univ_pi hs) fun x _ ↦ hcongr x,
      ← hpre, ← setLIntegral_map hs_prod hmeas_g e.measurable, he.map_eq]
    have h_eq : ∀ p : ℝ × (Fin n → ℝ),
        ENNReal.ofReal (∏ i : Fin (n + 1), f i (e.symm p i)) =
          ENNReal.ofReal (f (Fin.last n) p.1) *
            ENNReal.ofReal (∏ i : Fin n, f i.castSucc (p.2 i)) := by
      intro p
      rw [Fin.prod_univ_castSucc, mul_comm, ← ENNReal.ofReal_mul (hf_nn (Fin.last n) _)]
      simp [e]
    simp_rw [h_eq]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hm1 : Measurable fun y : ℝ ↦ ENNReal.ofReal (f (Fin.last n) y) :=
      (hf_meas (Fin.last n)).ennreal_ofReal
    have hm2 : Measurable fun u : Fin n → ℝ ↦
        ENNReal.ofReal (∏ i : Fin n, f i.castSucc (u i)) :=
      (Finset.measurable_prod Finset.univ fun i _ ↦
        (hf_meas i.castSucc).comp (measurable_pi_apply i)).ennreal_ofReal
    rw [lintegral_prod
      (fun p : ℝ × (Fin n → ℝ) ↦ ENNReal.ofReal (f (Fin.last n) p.1) *
        ENNReal.ofReal (∏ i : Fin n, f i.castSucc (p.2 i)))
      ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable]
    dsimp only
    simp_rw [lintegral_const_mul _ hm2]
    rw [lintegral_mul_const _ hm1]
    rw [← withDensity_apply _ (hs (Fin.last n)),
      ← withDensity_apply
        (fun a : Fin n → ℝ ↦ ENNReal.ofReal (∏ i : Fin n, f i.castSucc (a i)))
        (MeasurableSet.univ_pi fun i : Fin n ↦ hs i.castSucc),
      ih (fun i ↦ f i.castSucc) (fun i ↦ hf_meas i.castSucc) (fun i ↦ hf_nn i.castSucc)
        (fun i ↦ s i.castSucc) (fun i ↦ hs i.castSucc),
      Fin.prod_univ_castSucc, mul_comm]

/-- **Conditioned independent Beta representation** (Equation `def_beta_distr_simplex2`):
if $Y_i \sim \mathrm{Beta}(a_i, b_i)$ are independent, then the conditional distribution of
$\mathbf{Y} = (Y_1, \dots, Y_n)$ given $\mathbf{Y} \in \Delta_*^n$ equals
`orderedBetaMeasure a b`. -/
theorem orderedBetaMeasure_eq_cond_pi_betaMeasure {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    orderedBetaMeasure a b =
      (Measure.pi fun i : Fin n ↦
        ProbabilityTheory.betaMeasure (a i) (b i))[|orderedSimplex n] := by
  let μY : Measure (Fin n → ℝ) :=
    Measure.pi fun i : Fin n ↦ ProbabilityTheory.betaMeasure (a i) (b i)
  have : ∀ i, IsProbabilityMeasure (ProbabilityTheory.betaMeasure (a i) (b i)) :=
    fun i ↦ isProbabilityMeasureBeta (ha i) (hb i)
  have : IsProbabilityMeasure μY := Measure.pi.instIsProbabilityMeasure _
  let K : ℝ := ∏ i : Fin n, (ProbabilityTheory.beta (a i) (b i))⁻¹
  have hK_pos : 0 < K := Finset.prod_pos fun i _ ↦ inv_pos.mpr (beta_pos (ha i) (hb i))
  have hμY_dens : μY = volume.withDensity fun x ↦
      ENNReal.ofReal (∏ i : Fin n, ProbabilityTheory.betaPDFReal (a i) (b i) (x i)) := by
    have hpi : ∀ i : Fin n, ProbabilityTheory.betaMeasure (a i) (b i) =
        volume.withDensity fun t ↦ ENNReal.ofReal (ProbabilityTheory.betaPDFReal (a i) (b i) t) :=
      fun i ↦ TauCeti.Probability.betaMeasure_eq_withDensity_ofReal (a i) (b i)
    simp_rw [μY, hpi]
    refine Measure.pi_eq fun s hs ↦ ?_
    exact withDensity_prod_pi_univ (fun i t ↦ ProbabilityTheory.betaPDFReal (a i) (b i) t)
      (fun i ↦ measurable_betaPDFReal (a i) (b i))
      (fun i t ↦ TauCeti.Probability.betaPDFReal_nonneg (ha i) (hb i) t) s hs
  have h_ind_eq : (fun x : Fin n → ℝ ↦
      ∏ i : Fin n, ProbabilityTheory.betaPDFReal (a i) (b i) (x i)) =
      (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1).indicator
        (fun x ↦ K * genBetaIntegrand a b x) := by
    ext x
    by_cases hx : x ∈ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)
    · rw [indicator_of_mem hx]
      simp only [K, genBetaIntegrand, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hxi := hx i (mem_univ i)
      simp [ProbabilityTheory.betaPDFReal, hxi.1, hxi.2, mul_assoc]
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, mem_Ioo, not_forall, not_and_or, not_lt] at hx
      obtain ⟨i, hi⟩ := hx
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [ProbabilityTheory.betaPDFReal,
        ite_eq_right (by rintro ⟨h1, h2⟩; rcases hi with h0 | h1' <;> linarith)]
  have hμY_eval : ∀ s : Set (Fin n → ℝ), MeasurableSet s →
      μY s = ENNReal.ofReal (K * ∫ x in s ∩ Set.pi Set.univ (fun _ ↦ Set.Ioo 0 1),
        genBetaIntegrand a b x) := by
    intro s hs
    rw [hμY_dens, withDensity_apply _ hs]
    have hint_s : IntegrableOn
        (fun x : Fin n → ℝ ↦ ∏ i : Fin n, ProbabilityTheory.betaPDFReal (a i) (b i) (x i)) s := by
      refine IntegrableOn.mono_set ?_ (subset_univ s)
      rw [h_ind_eq, IntegrableOn, Measure.restrict_univ,
        integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
      exact (integrableOn_genBetaIntegrand_pi_Ioo ha hb).const_mul K
    have hnn : 0 ≤ᵐ[volume.restrict s]
        (fun x : Fin n → ℝ ↦ ∏ i : Fin n, ProbabilityTheory.betaPDFReal (a i) (b i) (x i)) :=
      Filter.Eventually.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦
        TauCeti.Probability.betaPDFReal_nonneg (ha i) (hb i) (x i)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s hnn]
    congr 1
    rw [setIntegral_congr_fun hs (fun x _ ↦ congr_fun h_ind_eq x),
      setIntegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo),
      Set.inter_comm, integral_const_mul]
  have h_simplex_ae : orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo 0 1) =ᵐ[volume]
      orderedSimplex n := by
    filter_upwards [pi_Ioo_ae_eq_pi_Icc n] with x hx
    simp only [mem_inter_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.mpr (orderedSimplex_subset_pi_Icc h)⟩⟩
  have hμY_simp : μY (orderedSimplex n) = ENNReal.ofReal (K * genBeta a b) := by
    rw [hμY_eval (orderedSimplex n) (measurableSet_orderedSimplex n),
      setIntegral_congr_set h_simplex_ae]
    rfl
  ext s hs
  rw [cond_apply (measurableSet_orderedSimplex n) μY s, hμY_simp,
    hμY_eval (orderedSimplex n ∩ s) ((measurableSet_orderedSimplex n).inter hs)]
  have hinter_ae : (orderedSimplex n ∩ s) ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo 0 1) =ᵐ[volume]
      s ∩ orderedSimplex n := by
    filter_upwards [h_simplex_ae] with x hx
    simp only [mem_inter_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨⟨h1, h2⟩, (hx.mpr h1).2⟩
  rw [setIntegral_congr_set hinter_ae,
    ← ENNReal.ofReal_inv_of_pos (mul_pos hK_pos (genBeta_pos ha hb)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hK_pos (genBeta_pos ha hb)).le)]
  have hcancel : (K * genBeta a b)⁻¹ *
      (K * ∫ x in s ∩ orderedSimplex n, genBetaIntegrand a b x) =
      (genBeta a b)⁻¹ * ∫ x in s ∩ orderedSimplex n, genBetaIntegrand a b x := by
    rw [mul_inv, mul_comm K⁻¹, mul_assoc, ← mul_assoc K⁻¹ K, inv_mul_cancel₀ hK_pos.ne', one_mul]
  rw [hcancel]
  have := isProbabilityMeasure_orderedBetaMeasure ha hb
  rw [← orderedBetaMeasure_real_apply ha hb hs, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ### Bayesian Binomial–OrderedBeta Conjugacy (Section 1, lines 165–170) -/

/-- Clamping a real number to the unit interval $[0, 1]$. -/
noncomputable def clampUnitInterval (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

@[simp]
theorem clampUnitInterval_coe_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clampUnitInterval x : ℝ) = x := by
  simp [clampUnitInterval, min_eq_right hx.2, max_eq_right hx.1]

theorem measurable_clampUnitInterval : Measurable clampUnitInterval :=
  (measurable_const.max (measurable_const.min measurable_id)).subtype_mk

/-- Product binomial observation kernel $S_i \mid X \sim \mathrm{Binomial}(m_i + k_i, X_i)$
($i = 1, \dots, n$). -/
noncomputable def binomialProdKernel {n : ℕ} (m k : Fin n → ℕ) :
    ProbabilityTheory.Kernel (Fin n → ℝ) (Fin n → ℕ) where
  toFun x := Measure.pi fun i : Fin n ↦
    ProbabilityTheory.binomial (m i + k i) (clampUnitInterval (x i))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hs_eq : s = ⋃ y ∈ s, ({y} : Set (Fin n → ℕ)) := (Set.biUnion_of_singleton s).symm
    have hdisj : s.PairwiseDisjoint (fun y : Fin n → ℕ ↦ ({y} : Set (Fin n → ℕ))) :=
      fun y₁ _ y₂ _ hne ↦ Set.disjoint_singleton.mpr hne
    have hmeas_sing : ∀ y : Fin n → ℕ, Measurable fun x : Fin n → ℝ ↦
        (Measure.pi fun i : Fin n ↦
          ProbabilityTheory.binomial (m i + k i) (clampUnitInterval (x i))) {y} := by
      intro y
      have hsing : ({y} : Set (Fin n → ℕ)) = Set.pi Set.univ (fun i : Fin n ↦ {y i}) := by
        ext z; simp [funext_iff]
      simp_rw [hsing, Measure.pi_pi]
      refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
      simp_rw [ProbabilityTheory.binomial_singleton]
      refine Measurable.ennreal_ofReal ?_
      have hcl : Measurable fun x : Fin n → ℝ ↦ (clampUnitInterval (x i) : ℝ) :=
        continuous_subtype_val.measurable.comp
          (measurable_clampUnitInterval.comp (measurable_pi_apply i))
      exact ((measurable_const.mul (hcl.pow_const _)).mul
        ((measurable_const.sub hcl).pow_const _))
    have hsum : (fun x : Fin n → ℝ ↦
        (Measure.pi fun i : Fin n ↦
          ProbabilityTheory.binomial (m i + k i) (clampUnitInterval (x i))) s) =
        fun x : Fin n → ℝ ↦
          ∑' y : s, (Measure.pi fun i : Fin n ↦
            ProbabilityTheory.binomial (m i + k i) (clampUnitInterval (x i))) {y.1} := by
      ext x
      conv_lhs => rw [hs_eq]
      rw [measure_biUnion (Set.to_countable s) hdisj (fun _ _ ↦ measurableSet_singleton _)]
    rw [hsum]
    exact Measurable.tsum fun y ↦ hmeas_sing y.1

instance isMarkovKernel_binomialProdKernel {n : ℕ} (m k : Fin n → ℕ) :
    ProbabilityTheory.IsMarkovKernel (binomialProdKernel m k) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (Measure.pi fun i : Fin n ↦
      ProbabilityTheory.binomial (m i + k i) (clampUnitInterval (x i)))
    infer_instance

/-- **Bayesian conjugacy of the ordered beta distribution** (Section 1, lines 165–170):
if the prior distribution of $\mathbf{X} = (X_1, \dots, X_n)$ is $\mathrm{OrderedBeta}(a, b)$ and
conditionally on $\mathbf{X}$ the counts $S_i \sim \mathrm{Binomial}(m_i + k_i, X_i)$ are
independent, then the event $\{S = m\}$ has strictly positive probability and the posterior
distribution of $\mathbf{X}$ given $S = m$ is $\mathrm{OrderedBeta}(a + m, b + k)$. -/
theorem orderedBeta_binomial_conjugate {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (m k : Fin n → ℕ) :
    let P : Measure ((Fin n → ℝ) × (Fin n → ℕ)) :=
      orderedBetaMeasure a b ⊗ₘ binomialProdKernel m k
    0 < P {p | p.2 = m} ∧
      (P[| {p | p.2 = m}]).map Prod.fst =
        orderedBetaMeasure (fun i ↦ a i + (m i : ℝ)) (fun i ↦ b i + (k i : ℝ)) := by
  intro P
  have := isProbabilityMeasure_orderedBetaMeasure ha hb
  have ha' : ∀ i, 0 < a i + (m i : ℝ) := fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  have hb' : ∀ i, 0 < b i + (k i : ℝ) := fun i ↦ add_pos_of_pos_of_nonneg (hb i) (Nat.cast_nonneg _)
  have := isProbabilityMeasure_orderedBetaMeasure ha' hb'
  let c : ℝ := ∏ i : Fin n, ((m i + k i).choose (m i) : ℝ)
  have hc_pos : 0 < c := Finset.prod_pos fun i _ ↦
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
  have hsing_m : ({p : (Fin n → ℝ) × (Fin n → ℕ) | p.2 = m}) = Set.univ ×ˢ {m} := by
    ext p; simp
  have hkern_m : ∀ x ∈ orderedSimplex n,
      binomialProdKernel m k x {m} =
        ENNReal.ofReal (c * ∏ i : Fin n, x i ^ m i * (1 - x i) ^ k i) := by
    intro x hx
    have hpi_m : ({m} : Set (Fin n → ℕ)) = Set.pi Set.univ (fun i : Fin n ↦ {m i}) := by
      ext z; simp [funext_iff]
    change (Measure.pi fun i : Fin n ↦
      ProbabilityTheory.binomial (m i + k i) (clampUnitInterval (x i))) {m} = _
    rw [hpi_m, Measure.pi_pi]
    have hfac : ∀ i : Fin n,
        ProbabilityTheory.binomial (m i + k i) (clampUnitInterval (x i)) {m i} =
          ENNReal.ofReal (((m i + k i).choose (m i) : ℝ) * x i ^ m i * (1 - x i) ^ k i) := by
      intro i
      rw [ProbabilityTheory.binomial_singleton,
        clampUnitInterval_coe_of_mem ⟨hx.1 i, hx.2.2 i⟩, Nat.add_sub_cancel_left]
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hx.1 i) _))
        (pow_nonneg (sub_nonneg.mpr (hx.2.2 i)) _))]
    congr 1
    simp only [c, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  have h_ae_cube := ae_mem_orderedSimplex_inter_pi_Ioo ha hb
  let a' : Fin n → ℝ := fun i ↦ a i + (m i : ℝ)
  let b' : Fin n → ℝ := fun i ↦ b i + (k i : ℝ)
  let ratio : ℝ := c * genBeta a' b' / genBeta a b
  have hratio_pos : 0 < ratio :=
    div_pos (mul_pos hc_pos (genBeta_pos ha' hb')) (genBeta_pos ha hb)
  have hjoint_rect : ∀ s : Set (Fin n → ℝ), MeasurableSet s →
      P (s ×ˢ {m}) = ENNReal.ofReal ratio * orderedBetaMeasure a' b' s := by
    intro s hs
    rw [Measure.compProd_apply_prod hs (measurableSet_singleton m)]
    have h_ae : (fun x : Fin n → ℝ ↦ binomialProdKernel m k x {m})
        =ᵐ[(orderedBetaMeasure a b).restrict s]
        fun x ↦ ENNReal.ofReal (c * ∏ i : Fin n, x i ^ m i * (1 - x i) ^ k i) := by
      filter_upwards [ae_restrict_of_ae h_ae_cube] with x hx
      exact hkern_m x hx.1
    rw [lintegral_congr_ae h_ae]
    have hmeas_like : Measurable fun x : Fin n → ℝ ↦
        ENNReal.ofReal (c * ∏ i : Fin n, x i ^ m i * (1 - x i) ^ k i) := by
      refine Measurable.ennreal_ofReal (measurable_const.mul ?_)
      refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
      exact ((measurable_pi_apply i).pow_const _).mul
        ((measurable_const.sub (measurable_pi_apply i)).pow_const _)
    rw [orderedBetaMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_orderedBetaPDFReal a b).ennreal_ofReal hmeas_like hs]
    simp_rw [Pi.mul_apply]
    have h_ae_vol :
        (fun x : Fin n → ℝ ↦
          ENNReal.ofReal (orderedBetaPDFReal a b x) *
            ENNReal.ofReal (c * ∏ i : Fin n, x i ^ m i * (1 - x i) ^ k i))
        =ᵐ[volume.restrict s]
        fun x : Fin n → ℝ ↦
          ENNReal.ofReal ratio * ENNReal.ofReal (orderedBetaPDFReal a' b' x) := by
      filter_upwards [ae_restrict_of_ae (pi_Ioo_ae_eq_pi_Icc n)] with x hx
      by_cases hxs : x ∈ orderedSimplex n
      · have hx_ioo : ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1 :=
          fun i ↦ (hx.mpr (orderedSimplex_subset_pi_Icc hxs)) i (mem_univ i)
        have h1 : 0 ≤ orderedBetaPDFReal a b x := orderedBetaPDFReal_nonneg a b x
        have h2 : 0 ≤ c * ∏ i : Fin n, x i ^ m i * (1 - x i) ^ k i :=
          mul_nonneg hc_pos.le (Finset.prod_nonneg fun i _ ↦
            mul_nonneg (pow_nonneg (hxs.1 i) _) (pow_nonneg (sub_nonneg.mpr (hxs.2.2 i)) _))
        rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hratio_pos.le]
        congr 1
        simp only [orderedBetaPDFReal, orderedBetaUnnormDensity, indicator_of_mem hxs, ratio, c,
          genBetaIntegrand]
        have hprod_eq : (∏ i : Fin n, x i ^ (a i - 1) * (1 - x i) ^ (b i - 1)) *
            ((∏ i : Fin n, ((m i + k i).choose (m i) : ℝ)) *
              ∏ i : Fin n, x i ^ m i * (1 - x i) ^ k i) =
            (∏ i : Fin n, ((m i + k i).choose (m i) : ℝ)) *
              ∏ i : Fin n, x i ^ (a' i - 1) * (1 - x i) ^ (b' i - 1) := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hxi0 : 0 < x i := (hx_ioo i).1
          have hxi1 : 0 < 1 - x i := sub_pos.mpr (hx_ioo i).2
          have hxa : x i ^ (a i - 1) * x i ^ (m i : ℝ) = x i ^ (a' i - 1) := by
            rw [← Real.rpow_add hxi0]
            congr 1; simp [a']; ring
          have hxb : (1 - x i) ^ (b i - 1) * (1 - x i) ^ (k i : ℝ) = (1 - x i) ^ (b' i - 1) := by
            rw [← Real.rpow_add hxi1]
            congr 1; simp [b']; ring
          rw [← Real.rpow_natCast (x i), ← Real.rpow_natCast (1 - x i)]
          calc
            x i ^ (a i - 1) * (1 - x i) ^ (b i - 1) *
                (x i ^ (m i : ℝ) * (1 - x i) ^ (k i : ℝ))
              = (x i ^ (a i - 1) * x i ^ (m i : ℝ)) *
                  ((1 - x i) ^ (b i - 1) * (1 - x i) ^ (k i : ℝ)) := by ring
            _ = x i ^ (a' i - 1) * (1 - x i) ^ (b' i - 1) := by rw [hxa, hxb]
        rw [mul_assoc, hprod_eq]
        have hgb : genBeta a' b' ≠ 0 := (genBeta_pos ha' hb').ne'
        have hga : genBeta a b ≠ 0 := (genBeta_pos ha hb).ne'
        field_simp [hgb, hga]
      · simp [orderedBetaPDFReal, orderedBetaUnnormDensity, hxs]
    rw [lintegral_congr_ae h_ae_vol, lintegral_const_mul _
      (measurable_orderedBetaPDFReal a' b').ennreal_ofReal,
      orderedBetaMeasure, withDensity_apply _ hs]
  have hP_m : P {p | p.2 = m} = ENNReal.ofReal ratio := by
    rw [hsing_m, hjoint_rect Set.univ MeasurableSet.univ, measure_univ, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hP_m]
    exact ENNReal.ofReal_pos.mpr hratio_pos
  · ext s hs
    have hm_meas : MeasurableSet ({p : (Fin n → ℝ) × (Fin n → ℕ) | p.2 = m}) := by
      rw [hsing_m]; exact MeasurableSet.univ.prod (measurableSet_singleton m)
    rw [Measure.map_apply measurable_fst hs, cond_apply hm_meas P (Prod.fst ⁻¹' s)]
    have hinter : {p : (Fin n → ℝ) × (Fin n → ℕ) | p.2 = m} ∩ (Prod.fst ⁻¹' s) = s ×ˢ {m} := by
      ext p; simp; tauto
    rw [hinter, hP_m, hjoint_rect s hs, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hratio_pos).ne' ENNReal.ofReal_ne_top,
      one_mul]

end Papers.arxiv_2305_00846
