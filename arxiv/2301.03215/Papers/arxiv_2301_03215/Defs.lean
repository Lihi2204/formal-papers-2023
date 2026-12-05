module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourav Arora, Rajesh Kumar, Youcef Mammeri,
   "Elzaki Transform Based Accelerated Homotopy Perturbation Method for Multi-dimensional
   Smoluchowski's Coagulation and Coupled Coagulation-fragmentation Equations",
   arXiv:2301.03215v1, https://arxiv.org/abs/2301.03215. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.03215/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.Coagulation.Basic
public import PaperLib.Analysis.LaplaceTransform.ElzakiTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Population Balance Operators, Elzaki Homotopies, and AHPETM Recursions (`arXiv:2301.03215v1`)

This module formalizes Sections 1--4 and the abstract Banach-space Picard contraction engine for
Section 5 of Gourav Arora, Rajesh Kumar, and Youcef Mammeri, *"Elzaki Transform Based Accelerated
Homotopy Perturbation Method for Multi-dimensional Smoluchowski's Coagulation and Coupled
Coagulation-fragmentation Equations"* (`arXiv:2301.03215v1`), under standard Lean axioms.

## Main declarations

- **Section 1 (Population balance operators, kernels, and moments)**:
  `prodKernel`, `breakageGainOp`, `breakageLossOp`, `breakageOp`, `ccfeOp`, `moment`,
  `integral_mul_breakageOp_eq_zero`, `integral_smoluchowskiOp_constKernel_one`,
  `integral_breakageOp_binary`, `bivariateGainOp`, `bivariateLossOp`, `bivariateCoagOp`,
  `bivariateConstKernel`, `bivariateMoment`.
- **Section 2 (Elzaki transform domain and properties)**:
  `elzakiSetA`, `elzaki_table_one`, `elzaki_table_pow`, `elzaki_table_exp`, `elzaki_table_add`,
  `elzaki_table_iteratedDeriv`.
- **Section 3 (Homotopy perturbation, accelerated He polynomials, and general AHPETM)**:
  `hpmHomotopy`, `accelHePoly`, `sum_accelHePoly_range`, `accelHePoly_of_additive`,
  `elzaki_general_pde_transformed`, `ahpetmGeneralTerm`, `ahpetmGeneralTrunc`,
  `ahpetmGeneralTrunc_succ_eq_picard`, `ahpetmTable2LiteralTerm`, `ahpetmTable2LiteralTrunc`,
  `ahpetm_table2_literal_sign_discrepancy`.
- **Section 4 (Concrete AHPETM schemes and linear collapse)**:
  `sceTerm`, `psiCE`, `psiCE_succ_eq_picard`, `elzaki_sce_transformed`,
  `feTerm`, `psiFE`, `psiFE_succ_eq_picard`, `elzaki_fe_transformed`,
  `feTerm_eq_accel_linear`, `feTerm_autonomous_eq_pow_div_factorial`,
  `ccfeTerm`, `psiCCFE`, `psiCCFE_succ_eq_picard`, `elzaki_ccfe_transformed`,
  `bsceTerm`, `psiBSCE`, `psiBSCE_succ_eq_picard`, `elzaki_bsce_transformed`.
- **Banach-space AHPETM contraction principle (Section 5 foundation)**:
  `banachAhpetmTerm`, `banachAhpetmTrunc`, `banachAhpetmTrunc_succ`,
  `banachAhpetm_existsUnique_fixedPoint_on_closed`, `banachAhpetm_convergence_on_closed`.

## Source correspondence

- `files/introduction.tex`: `\eqref{breakage_eqn}`, `\eqref{agg_eqn}`, moments $\mu_j$,
  `\eqref{2DPBE}`
- `files/definition.tex`: set $A$, Table `\label{p}`
- `files/HPM.tex`: `\eqref{homotopy}`, `\eqref{gde1}`, `\eqref{transformed}`, accelerated He
  polynomials $H_n$, Table `\label{t2}` (with repaired $-H_0$ sign in $v_1$ and literal $+H_0$
  counterexample)
- `files/AHPETM.tex`: `\eqref{Eagg}`, `\eqref{agg_iterations}`, `\eqref{agg_trn}`,
  `\eqref{breakage_transformed}`, `\eqref{breakage_iterations}`, `\eqref{FE_trn}`,
  `\eqref{agg_break_eqn}`, `\eqref{Eaggbrk}`, `\eqref{agg_break_iterations}`,
  `\eqref{agg_break_sol}`, `\eqref{E2dagg}`, `\eqref{2dagg_iterations}`, `\eqref{2dagg_sol}`
- `files/convergence.tex`: Banach contraction step for AHPETM truncations and Remark 5.1

## Formalization notes

1. In `files/HPM.tex` Table 2 (`\label{t2}`, line 70), the $v_1$ entry prints $+H_0$ instead of
   $-H_0$; `ahpetm_table2_literal_sign_discrepancy` proves on $c' + c = 0$, $c(0) = 1$ that the
   literal $+H_0$ rule fails the Picard recurrence, while `ahpetmGeneralTerm` and
   `ahpetmGeneralTrunc_succ_eq_picard` establish the repaired $-H_0$ recurrence.
2. In `files/AHPETM.tex` `\eqref{breakage_transformed}` (line 31), the factor $v$ multiplying the
   right-hand Elzaki transform (present in `\eqref{4}`, line 37) is omitted; `elzaki_fe_transformed`
   proves the identity with the required factor $v$.
-/

@[expose] public section

namespace Papers.arxiv_2301_03215

open Filter Function MeasureTheory Set Topology

/-! ### 1. Population Balance Operators, Kernels, and Moments -/

section PopulationBalance

/-- Multiplicative coagulation kernel $K(x, y) = x y$. -/
def prodKernel (x y : ℝ) : ℝ := x * y

/-- Function-level unfolding of `prodKernel`. -/
lemma prodKernel_def : prodKernel = fun x y ↦ x * y := rfl

/-- Pointwise evaluation of `prodKernel`. -/
@[simp, grind =]
lemma prodKernel_apply (x y : ℝ) : prodKernel x y = x * y := rfl

/-- The multiplicative kernel `prodKernel` is Borel measurable, nonnegative, and symmetric on
$(0, \infty)^2$. -/
theorem isSymmetricKernel_prodKernel : Coagulation.IsSymmetricKernel prodKernel :=
  ⟨measurable_fst.mul measurable_snd, fun _ _ hv hw ↦ mul_nonneg hv.le hw.le,
    fun v w _ _ ↦ mul_comm v w⟩

/-- One-dimensional fragmentation birth operator
$\int_x^\infty B(x, y) S(y) f(y)\,\mathrm{d}y$. -/
noncomputable def breakageGainOp (B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioi x, B x y * S y * f y

/-- Function-level unfolding of `breakageGainOp`. -/
lemma breakageGainOp_def (B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) :
    breakageGainOp B S f = fun x ↦ ∫ y in Ioi x, B x y * S y * f y := rfl

/-- Pointwise evaluation of `breakageGainOp`. -/
@[simp, grind =]
lemma breakageGainOp_apply (B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) (x : ℝ) :
    breakageGainOp B S f x = ∫ y in Ioi x, B x y * S y * f y := rfl

/-- One-dimensional fragmentation death operator $S(x) f(x)$. -/
def breakageLossOp (S f : ℝ → ℝ) (x : ℝ) : ℝ := S x * f x

/-- Function-level unfolding of `breakageLossOp`. -/
lemma breakageLossOp_def (S f : ℝ → ℝ) : breakageLossOp S f = fun x ↦ S x * f x := rfl

/-- Pointwise evaluation of `breakageLossOp`. -/
@[simp, grind =]
lemma breakageLossOp_apply (S f : ℝ → ℝ) (x : ℝ) : breakageLossOp S f x = S x * f x := rfl

/-- Full one-dimensional pure fragmentation operator
$(\mathcal{B} f)(x) = \int_x^\infty B(x, y) S(y) f(y)\,\mathrm{d}y - S(x) f(x)$. -/
noncomputable def breakageOp (B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) (x : ℝ) : ℝ :=
  breakageGainOp B S f x - breakageLossOp S f x

/-- Function-level unfolding of `breakageOp`. -/
lemma breakageOp_def (B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) :
    breakageOp B S f = fun x ↦ breakageGainOp B S f x - breakageLossOp S f x := rfl

/-- Pointwise evaluation of `breakageOp`. -/
@[simp, grind =]
lemma breakageOp_apply (B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) (x : ℝ) :
    breakageOp B S f x = breakageGainOp B S f x - breakageLossOp S f x := rfl

/-- `breakageOp` maps the zero density to zero. -/
theorem breakageOp_zero (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (x : ℝ) :
    breakageOp B S 0 x = 0 := by simp

/-- Real scalar homogeneity of `breakageOp`. -/
theorem breakageOp_smul (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    breakageOp B S (c • f) x = c * breakageOp B S f x := by
  simp only [breakageOp_apply, breakageGainOp_apply, breakageLossOp_apply, Pi.smul_apply,
    smul_eq_mul]
  have hgain : (fun y : ℝ ↦ B x y * S y * (c * f y)) = fun y ↦ c * (B x y * S y * f y) :=
    funext fun _ ↦ by ring
  rw [hgain, integral_const_mul]
  ring

/-- Additivity of `breakageOp` under integrability of the breakage birth integrands on
$(x, \infty)$. -/
theorem breakageOp_add {B : ℝ → ℝ → ℝ} {S f g : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn (fun y ↦ B x y * S y * f y) (Ioi x))
    (hg : IntegrableOn (fun y ↦ B x y * S y * g y) (Ioi x)) :
    breakageOp B S (f + g) x = breakageOp B S f x + breakageOp B S g x := by
  simp only [breakageOp_apply, breakageGainOp_apply, breakageLossOp_apply, Pi.add_apply]
  have hsum : (fun y : ℝ ↦ B x y * S y * (f y + g y)) =
      fun y ↦ B x y * S y * f y + B x y * S y * g y := funext fun _ ↦ by ring
  rw [hsum, integral_add hf hg]
  ring

/-- Subtraction linearity of `breakageOp` under integrability on $(x, \infty)$. -/
theorem breakageOp_sub {B : ℝ → ℝ → ℝ} {S f g : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn (fun y ↦ B x y * S y * f y) (Ioi x))
    (hg : IntegrableOn (fun y ↦ B x y * S y * g y) (Ioi x)) :
    breakageOp B S (f - g) x = breakageOp B S f x - breakageOp B S g x := by
  simp only [breakageOp_apply, breakageGainOp_apply, breakageLossOp_apply, Pi.sub_apply]
  have hsub : (fun y : ℝ ↦ B x y * S y * (f y - g y)) =
      fun y ↦ B x y * S y * f y - B x y * S y * g y := funext fun _ ↦ by ring
  rw [hsub, integral_sub hf hg]
  ring

/-- Finite-sum linearity of `breakageOp` under termwise integrability on $(x, \infty)$. -/
theorem breakageOp_finset_sum {ι : Type*} (s : Finset ι) {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (fun y ↦ B x y * S y * f i y) (Ioi x)) :
    breakageOp B S (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, breakageOp B S (f i) x := by
  simp only [breakageOp_apply, breakageGainOp_apply, breakageLossOp_apply, Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact congrArg (· - _) (integral_finsetSum s hf)

/-- One-dimensional coupled coagulation--fragmentation operator combining the Smoluchowski
coagulation operator and pure fragmentation operator. -/
noncomputable def ccfeOp (K B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Coagulation.smoluchowskiOp K f x + breakageOp B S f x

/-- Function-level unfolding of `ccfeOp`. -/
lemma ccfeOp_def (K B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) :
    ccfeOp K B S f = fun x ↦ Coagulation.smoluchowskiOp K f x + breakageOp B S f x := rfl

/-- Pointwise evaluation of `ccfeOp`. -/
@[simp, grind =]
lemma ccfeOp_apply (K B : ℝ → ℝ → ℝ) (S f : ℝ → ℝ) (x : ℝ) :
    ccfeOp K B S f x = Coagulation.smoluchowskiOp K f x + breakageOp B S f x := rfl

/-- $j$-th raw moment $\mu_j(f) = \int_0^\infty x^j f(x)\,\mathrm{d}x$ of a one-dimensional
particle size density. -/
noncomputable def moment (j : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), x ^ j * f x

/-- Function-level unfolding of `moment`. -/
lemma moment_def (j : ℕ) (f : ℝ → ℝ) : moment j f = ∫ x in Ioi (0 : ℝ), x ^ j * f x := rfl

/-- Evaluation of `moment`. -/
@[simp, grind =]
lemma moment_apply (j : ℕ) (f : ℝ → ℝ) : moment j f = ∫ x in Ioi (0 : ℝ), x ^ j * f x := rfl

/-- Zeroth moment $\mu_0(f) = \int_0^\infty f(x)\,\mathrm{d}x$ (total particle number). -/
theorem moment_zero_eq (f : ℝ → ℝ) : moment 0 f = ∫ x in Ioi (0 : ℝ), f x := by simp

/-- First moment $\mu_1(f) = \int_0^\infty x f(x)\,\mathrm{d}x$ (total system mass). -/
theorem moment_one_eq (f : ℝ → ℝ) : moment 1 f = ∫ x in Ioi (0 : ℝ), x * f x := by simp

/-- Mass conservation for pure fragmentation: when $(x, y) \mapsto x B(x, y) S(y) f(y)$ is
integrable on $\{0 < x < y\}$, $x \mapsto x S(x) f(x)$ is integrable on $(0, \infty)$, and
$\int_0^y x B(x, y)\,\mathrm{d}x = y$ for all $y > 0$, the first-moment rate
$\int_0^\infty x (\mathcal{B} f)(x)\,\mathrm{d}x$ vanishes. -/
theorem integral_mul_breakageOp_eq_zero {B : ℝ → ℝ → ℝ} {S f : ℝ → ℝ}
    (hgain_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * B p.1 p.2 * S p.2 * f p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2})
    (hloss_int : IntegrableOn (fun x ↦ x * S x * f x) (Ioi 0))
    (hB : ∀ y > 0, (∫ x in Ioo 0 y, x * B x y) = y) :
    (∫ x in Ioi (0 : ℝ), x * breakageOp B S f x) = 0 := by
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}
  have hT_meas : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  let G : ℝ × ℝ → ℝ := T.indicator fun p ↦ p.1 * B p.1 p.2 * S p.2 * f p.2
  have hG_int : Integrable G (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ, integrable_indicator_iff hT_meas]
    exact hgain_int
  have hslice_x : ∀ x > 0, (∫ y, G (x, y)) = x * breakageGainOp B S f x := fun x hx ↦ by
    have heq : (fun y : ℝ ↦ G (x, y)) =
        (Ioi x).indicator (fun y ↦ x * (B x y * S y * f y)) := funext fun y ↦ by
      by_cases hxy : x < y
      · have hm : (x, y) ∈ T := ⟨hx, hxy⟩
        rw [show G (x, y) = _ from indicator_of_mem hm _, indicator_of_mem hxy]; ring
      · have hm : (x, y) ∉ T := fun h ↦ hxy h.2
        rw [show G (x, y) = _ from indicator_of_notMem hm _, indicator_of_notMem hxy]
    rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul, breakageGainOp_apply]
  have hgain_x_int : IntegrableOn (fun x ↦ x * breakageGainOp B S f x) (Ioi 0) :=
    (hG_int.integral_prod_left.integrableOn).congr_fun
      (fun x hx ↦ hslice_x x hx) measurableSet_Ioi
  have hleft : (∫ x, ∫ y, G (x, y)) = ∫ x in Ioi (0 : ℝ), x * breakageGainOp B S f x := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx]; exact hslice_x x hx
    · rw [indicator_of_notMem hx]
      have hz : (fun y : ℝ ↦ G (x, y)) = 0 :=
        funext fun y ↦ indicator_of_notMem (fun h : (x, y) ∈ T ↦ hx h.1) _
      simp [hz]
  have hright : (∫ y, ∫ x, G (x, y)) = ∫ y in Ioi (0 : ℝ), y * S y * f y := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : 0 < y
    · rw [indicator_of_mem hy]
      dsimp only
      have heq : (fun x : ℝ ↦ G (x, y)) =
          (Ioo 0 y).indicator (fun x ↦ (x * B x y) * (S y * f y)) := funext fun x ↦ by
        by_cases hx : x ∈ Ioo 0 y
        · have hm : (x, y) ∈ T := hx
          rw [show G (x, y) = _ from indicator_of_mem hm _, indicator_of_mem hx]; ring
        · have hm : (x, y) ∉ T := hx
          rw [show G (x, y) = _ from indicator_of_notMem hm _, indicator_of_notMem hx]
      rw [heq, integral_indicator measurableSet_Ioo, integral_mul_const, hB y hy]
      ring
    · rw [indicator_of_notMem hy]
      have hz : (fun x : ℝ ↦ G (x, y)) = 0 := funext fun x ↦
        indicator_of_notMem (fun h : (x, y) ∈ T ↦ hy (h.1.trans h.2)) _
      simp [hz]
  have hswap : (∫ x in Ioi (0 : ℝ), x * breakageGainOp B S f x) =
      ∫ x in Ioi (0 : ℝ), x * S x * f x := by
    rw [← hleft, integral_integral_swap (f := fun x y ↦ G (x, y)) hG_int, hright]
  have hcongr : EqOn (fun x ↦ x * breakageOp B S f x)
      (fun x ↦ x * breakageGainOp B S f x - x * S x * f x) (Ioi 0) := fun x _ ↦ by
    simp only [breakageOp_apply, breakageLossOp_apply]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hgain_x_int hloss_int,
    hswap, sub_self]

private def shearSubEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.shearSubRight ℝ).trans MeasurableEquiv.prodComm)

@[simp] private lemma shearSubEquiv_apply (p : ℝ × ℝ) :
    shearSubEquiv p = (p.1 - p.2, p.2) := rfl

private lemma measurePreserving_shearSubEquiv :
    MeasurePreserving shearSubEquiv volume volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]; exact measurePreserving_sub_prod volume volume

/-- Zeroth-moment decay identity for constant-kernel Smoluchowski coagulation ($K \equiv 1$):
for every integrable $f$ on $(0, \infty)$,
$\int_0^\infty Q(1, f)(x)\,\mathrm{d}x = -\frac{1}{2} \mu_0(f)^2$. -/
theorem integral_smoluchowskiOp_constKernel_one {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), Coagulation.smoluchowskiOp (Coagulation.constKernel 1) f x) =
      -(1 / 2) * (moment 0 f) ^ 2 := by
  let Qpos : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hpre : shearSubEquiv ⁻¹' Qpos = S := by
    ext ⟨x, y⟩
    simp only [Qpos, S, mem_preimage, shearSubEquiv_apply, mem_prod, mem_Ioi, mem_ofPred]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩
  let Φ : ℝ × ℝ → ℝ := fun p ↦ f p.1 * f p.2
  have hΦ_prod : Integrable Φ ((volume.prod volume).restrict Qpos) := by
    rw [← Measure.prod_restrict]
    exact hf.mul_prod hf
  have hΦ_int : IntegrableOn Φ Qpos := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ]
    exact hΦ_prod
  have hΦ_val : (∫ p in Qpos, Φ p) = (moment 0 f) ^ 2 := by
    rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ hΦ_prod]
    simp only [Φ, integral_mul_const, integral_const_mul, moment_zero_eq, sq]
  let Ψ : ℝ × ℝ → ℝ := Φ ∘ shearSubEquiv
  have hΨ_S : IntegrableOn Ψ S := by
    rw [← hpre]
    exact (measurePreserving_shearSubEquiv.integrableOn_comp_preimage
      shearSubEquiv.measurableEmbedding).mpr hΦ_int
  have hΨ_val : (∫ q in S, Ψ q) = (moment 0 f) ^ 2 := by
    rw [← hΦ_val, ← hpre]
    exact measurePreserving_shearSubEquiv.setIntegral_preimage_emb
      shearSubEquiv.measurableEmbedding Φ Qpos
  have hInd : Integrable (S.indicator Ψ) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ, integrable_indicator_iff hS_meas]; exact hΨ_S
  have hslice : ∀ x > 0, (∫ y, S.indicator Ψ (x, y)) =
      ∫ y in Ioo 0 x, f (x - y) * f y := fun x _ ↦ by
    have heq : (fun y : ℝ ↦ S.indicator Ψ (x, y)) =
        (Ioo 0 x).indicator (fun y ↦ f (x - y) * f y) := funext fun y ↦ by
      by_cases hy : y ∈ Ioo 0 x
      · have hm : (x, y) ∈ S := ⟨hy.1, hy.2⟩
        simp [Ψ, Φ, hm, hy]
      · have hm : (x, y) ∉ S := fun h ↦ hy ⟨h.1, h.2⟩
        rw [indicator_of_notMem hm, indicator_of_notMem hy]
    rw [heq, integral_indicator measurableSet_Ioo]
  have hgain_eq : EqOn (Coagulation.gainOp (Coagulation.constKernel 1) f)
      (fun x ↦ (1 / 2) * ∫ y, S.indicator Ψ (x, y)) (Ioi 0) := fun x hx ↦ by
    simp only [Coagulation.gainOp_apply, Coagulation.constKernel_apply, one_mul, hslice x hx]
  have hgain_int : IntegrableOn (Coagulation.gainOp (Coagulation.constKernel 1) f) (Ioi 0) :=
    ((hInd.integral_prod_left.const_mul (1 / 2)).integrableOn).congr_fun hgain_eq.symm
      measurableSet_Ioi
  have hgain_val : (∫ x in Ioi (0 : ℝ),
      Coagulation.gainOp (Coagulation.constKernel 1) f x) = (1 / 2) * (moment 0 f) ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hgain_eq, integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    have hfull : (∫ x, (Ioi (0 : ℝ)).indicator (fun x ↦ ∫ y, S.indicator Ψ (x, y)) x) =
        ∫ x, ∫ y, S.indicator Ψ (x, y) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : 0 < x
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        have hz : (fun y : ℝ ↦ S.indicator Ψ (x, y)) = 0 := funext fun y ↦
          indicator_of_notMem (fun h : (x, y) ∈ S ↦ hx (h.1.trans h.2)) _
        simp [hz]
    rw [hfull, ← integral_prod _ hInd, ← Measure.volume_eq_prod ℝ ℝ,
      integral_indicator hS_meas, hΨ_val]
  have hloss_eq : Coagulation.lossOp (Coagulation.constKernel 1) f =
      fun x ↦ f x * moment 0 f := funext fun x ↦ by
    simp [Coagulation.lossOp_apply, Coagulation.lossRate_apply]
  have hloss_int : IntegrableOn (Coagulation.lossOp (Coagulation.constKernel 1) f) (Ioi 0) := by
    rw [hloss_eq]; exact hf.mul_const _
  rw [Coagulation.smoluchowskiOp_def, integral_sub hgain_int hloss_int, hgain_val, hloss_eq,
    integral_mul_const, ← moment_zero_eq]
  ring

/-- Zeroth-moment growth identity for uniform binary fragmentation $B(x, y) = 2 / y$:
if $y \mapsto S(y) f(y)$ is integrable on $(0, \infty)$, then
$\int_0^\infty (\mathcal{B} f)(x)\,\mathrm{d}x = \int_0^\infty S(y) f(y)\,\mathrm{d}y$. -/
theorem integral_breakageOp_binary {S f : ℝ → ℝ}
    (hSf : IntegrableOn (fun y ↦ S y * f y) (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), breakageOp (fun _ y ↦ 2 / y) S f x) =
      ∫ y in Ioi (0 : ℝ), S y * f y := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let R : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hR_meas : MeasurableSet R := measurableSet_lt measurable_fst measurable_snd
  let K : ℝ × ℝ → ℝ := R.indicator fun p ↦ (2 / p.2) * (S p.2 * f p.2)
  have h2div_meas : Measurable (fun p : ℝ × ℝ ↦ 2 / p.2) := measurable_const.div measurable_snd
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    (h2div_meas.aestronglyMeasurable.mul hSf.aestronglyMeasurable.comp_snd).indicator hR_meas
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · have hslice : (fun x : ℝ ↦ K (x, y)) =
          (Iio y).indicator (fun _ ↦ (2 / y) * (S y * f y)) := funext fun x ↦ by
        by_cases hxy : x < y <;> simp [K, R, hxy]
      rw [hslice, integrable_indicator_iff measurableSet_Iio]
      have hfin : μ (Iio y) < ⊤ := by
        rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi]
        simp
      exact integrableOn_const hfin.ne
    · refine (hSf.norm.const_mul 2).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hslice : (fun x : ℝ ↦ ‖K (x, y)‖) =
          (Iio y).indicator (fun _ ↦ (2 / y) * ‖S y * f y‖) := funext fun x ↦ by
        by_cases hxy : x < y
        · simp [K, R, hxy, abs_of_pos hy]
        · simp [K, R, hxy]
      rw [hslice, integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, setIntegral_const,
        Real.volume_real_Ioo_of_le hy.le, sub_zero, smul_eq_mul]
      field_simp [hy.ne']
  have hgain_ae : (fun x ↦ ∫ y, K (x, y) ∂μ) =ᵐ[μ]
      breakageGainOp (fun _ y ↦ 2 / y) S f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hslice : (fun y : ℝ ↦ K (x, y)) =
        (Ioi x).indicator (fun y ↦ (2 / y) * S y * f y) := funext fun y ↦ by
      by_cases hxy : x < y
      · simp [K, R, hxy, mul_assoc]
      · simp [K, R, hxy]
    have hinter : Ioi x ∩ Ioi (0 : ℝ) = Ioi x :=
      inter_eq_left.mpr (Ioi_subset_Ioi hx.le)
    rw [hslice, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, hinter, breakageGainOp_apply]
  have hgain_int : IntegrableOn (breakageGainOp (fun _ y ↦ 2 / y) S f) (Ioi 0) :=
    hK_int.integral_prod_left.congr hgain_ae
  have hgain_val : (∫ x in Ioi (0 : ℝ), breakageGainOp (fun _ y ↦ 2 / y) S f x) =
      2 * ∫ y in Ioi (0 : ℝ), S y * f y := by
    rw [← integral_congr_ae hgain_ae,
      integral_integral_swap (f := fun x y ↦ K (x, y)) hK_int, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hslice : (fun x : ℝ ↦ K (x, y)) =
        (Iio y).indicator (fun _ ↦ (2 / y) * (S y * f y)) := funext fun x ↦ by
      by_cases hxy : x < y <;> simp [K, R, hxy]
    rw [hslice, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, setIntegral_const,
      Real.volume_real_Ioo_of_le hy.le, sub_zero, smul_eq_mul]
    field_simp [hy.ne']
  simp_rw [breakageOp_apply, breakageLossOp_apply]
  rw [integral_sub hgain_int hSf, hgain_val]
  ring

/-- Two-dimensional bivariate Smoluchowski gain operator on $(0, \infty)^2$. -/
noncomputable def bivariateGainOp (K : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / 2) * ∫ p in Ioo 0 x ×ˢ Ioo 0 y,
    K (x - p.1) (y - p.2) p.1 p.2 * f (x - p.1) (y - p.2) * f p.1 p.2

/-- Function-level unfolding of `bivariateGainOp`. -/
lemma bivariateGainOp_def (K : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    bivariateGainOp K f = fun x y ↦ (1 / 2) * ∫ p in Ioo 0 x ×ˢ Ioo 0 y,
      K (x - p.1) (y - p.2) p.1 p.2 * f (x - p.1) (y - p.2) * f p.1 p.2 := rfl

/-- Pointwise evaluation of `bivariateGainOp`. -/
@[simp, grind =]
lemma bivariateGainOp_apply (K : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    bivariateGainOp K f x y = (1 / 2) * ∫ p in Ioo 0 x ×ˢ Ioo 0 y,
      K (x - p.1) (y - p.2) p.1 p.2 * f (x - p.1) (y - p.2) * f p.1 p.2 := rfl

/-- Two-dimensional bivariate Smoluchowski loss operator on $(0, \infty)^2$. -/
noncomputable def bivariateLossOp (K : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  f x y * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), K x p.1 y p.2 * f p.1 p.2

/-- Function-level unfolding of `bivariateLossOp`. -/
lemma bivariateLossOp_def (K : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    bivariateLossOp K f = fun x y ↦
      f x y * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), K x p.1 y p.2 * f p.1 p.2 := rfl

/-- Pointwise evaluation of `bivariateLossOp`. -/
@[simp, grind =]
lemma bivariateLossOp_apply (K : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    bivariateLossOp K f x y =
      f x y * ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), K x p.1 y p.2 * f p.1 p.2 := rfl

/-- Full two-dimensional bivariate Smoluchowski coagulation operator. -/
noncomputable def bivariateCoagOp (K : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  bivariateGainOp K f x y - bivariateLossOp K f x y

/-- Function-level unfolding of `bivariateCoagOp`. -/
lemma bivariateCoagOp_def (K : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    bivariateCoagOp K f = fun x y ↦ bivariateGainOp K f x y - bivariateLossOp K f x y := rfl

/-- Pointwise evaluation of `bivariateCoagOp`. -/
@[simp, grind =]
lemma bivariateCoagOp_apply (K : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    bivariateCoagOp K f x y = bivariateGainOp K f x y - bivariateLossOp K f x y := rfl

/-- Constant four-variable bivariate coagulation kernel $K(x_1, y_1, x_2, y_2) = c$. -/
def bivariateConstKernel (c : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ c

/-- Function-level unfolding of `bivariateConstKernel`. -/
lemma bivariateConstKernel_def (c : ℝ) : bivariateConstKernel c = fun _ _ _ _ ↦ c := rfl

/-- Pointwise evaluation of `bivariateConstKernel`. -/
@[simp, grind =]
lemma bivariateConstKernel_apply (c x₁ y₁ x₂ y₂ : ℝ) :
    bivariateConstKernel c x₁ y₁ x₂ y₂ = c := rfl

/-- Joint $(i, j)$-moment $\mu_{i,j}(f) = \int_0^\infty \int_0^\infty x^i y^j f(x, y)\,
\mathrm{d}x\,\mathrm{d}y$ of a bivariate density. -/
noncomputable def bivariateMoment (i j : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), p.1 ^ i * p.2 ^ j * f p.1 p.2

/-- Function-level unfolding of `bivariateMoment`. -/
lemma bivariateMoment_def (i j : ℕ) (f : ℝ → ℝ → ℝ) :
    bivariateMoment i j f = ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), p.1 ^ i * p.2 ^ j * f p.1 p.2 :=
  rfl

/-- Evaluation of `bivariateMoment`. -/
@[simp, grind =]
lemma bivariateMoment_apply (i j : ℕ) (f : ℝ → ℝ → ℝ) :
    bivariateMoment i j f = ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), p.1 ^ i * p.2 ^ j * f p.1 p.2 :=
  rfl

end PopulationBalance

/-! ### 2. Elzaki Transform Domain and Standard Evaluations -/

section ElzakiTable

/-- Two-sided scalar Elzaki function set $A$ consisting of functions of exponential order on both
$(-\infty, 0]$ and $[0, \infty)$. -/
def elzakiSetA : Set (ℝ → ℝ) := {f | ElzakiTransform.IsTwoSidedElzakiClass f}

/-- Unfolding of `elzakiSetA`. -/
lemma elzakiSetA_def : elzakiSetA = {f | ElzakiTransform.IsTwoSidedElzakiClass f} := rfl

/-- Membership characterization for `elzakiSetA`. -/
@[simp, grind =]
lemma mem_elzakiSetA_iff {f : ℝ → ℝ} :
    f ∈ elzakiSetA ↔ ElzakiTransform.IsTwoSidedElzakiClass f := Iff.rfl

/-- Elzaki transform of the constant $1$: $\mathcal{E}[1](v) = v^2$ for $v > 0$. -/
theorem elzaki_table_one {v : ℝ} (hv : 0 < v) :
    ElzakiTransform.elzakiTransform (fun _ : ℝ ↦ (1 : ℝ)) v = v ^ 2 :=
  ElzakiTransform.elzakiTransform_one hv

/-- Elzaki transform of $t^n$: $\mathcal{E}[t^n](v) = n!\,v^{n+2}$ for $v > 0$. -/
theorem elzaki_table_pow (n : ℕ) {v : ℝ} (hv : 0 < v) :
    ElzakiTransform.elzakiTransform (fun t : ℝ ↦ t ^ n) v = (Nat.factorial n : ℝ) * v ^ (n + 2) :=
  ElzakiTransform.elzakiTransform_pow n hv

/-- Elzaki transform of $\mathrm{e}^{a t}$: $\mathcal{E}[\mathrm{e}^{a t}](v) = v^2 / (1 - a v)$
for $v > 0$ and $a v < 1$. -/
theorem elzaki_table_exp {a v : ℝ} (hv : 0 < v) (hav : a * v < 1) :
    ElzakiTransform.elzakiTransform (fun t : ℝ ↦ Real.exp (a * t)) v = v ^ 2 / (1 - a * v) :=
  ElzakiTransform.elzakiTransform_exp hv hav

/-- Additivity of the scalar Elzaki transform: $\mathcal{E}[f + g](v) = \mathcal{E}[f](v) +
\mathcal{E}[g](v)$. -/
theorem elzaki_table_add {f g : ℝ → ℝ} {v : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-t / v) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-t / v) * g t) (Ioi 0)) :
    ElzakiTransform.elzakiTransform (f + g) v =
      ElzakiTransform.elzakiTransform f v + ElzakiTransform.elzakiTransform g v :=
  ElzakiTransform.elzakiTransform_add hf hg

/-- Elzaki transform of the $n$-th derivative $f^{(n)}$ for $0 < v < k$. -/
theorem elzaki_table_iteratedDeriv (n : ℕ) {f : ℝ → ℝ} {M : ℕ → ℝ} {v k : ℝ}
    (hf : ContDiff ℝ n f) (hv : 0 < v) (hvk : v < k)
    (hbound : ∀ j ≤ n, ∀ t ≥ 0, |iteratedDeriv j f t| ≤ M j * Real.exp (t / k)) :
    ElzakiTransform.elzakiTransform (iteratedDeriv n f) v =
      ElzakiTransform.elzakiTransform f v / v ^ n -
        ∑ j ∈ Finset.range n, v ^ ((2 : ℤ) - n + j) * iteratedDeriv j f 0 :=
  ElzakiTransform.elzakiTransform_iteratedDeriv n hf hv hvk hbound

end ElzakiTable

/-! ### 3. Homotopy Perturbation, Accelerated He Polynomials, and General AHPETM -/

section HomotopyAndAHPETM

/-- Homotopy perturbation operator
$H(v, p) = (1 - p)(L v - L c_0) + p(L v + N v - h)$ for $p \in \mathbb{R}$. -/
def hpmHomotopy {V W : Type*} [AddCommGroup W] [Module ℝ W]
    (L N : V → W) (h : W) (c₀ v : V) (p : ℝ) : W :=
  (1 - p) • (L v - L c₀) + p • (L v + N v - h)

/-- Function-level unfolding of `hpmHomotopy`. -/
lemma hpmHomotopy_def {V W : Type*} [AddCommGroup W] [Module ℝ W]
    (L N : V → W) (h : W) (c₀ v : V) :
    hpmHomotopy L N h c₀ v = fun p ↦ (1 - p) • (L v - L c₀) + p • (L v + N v - h) := rfl

/-- Pointwise evaluation of `hpmHomotopy`. -/
@[grind =]
lemma hpmHomotopy_apply {V W : Type*} [AddCommGroup W] [Module ℝ W]
    (L N : V → W) (h : W) (c₀ v : V) (p : ℝ) :
    hpmHomotopy L N h c₀ v p = (1 - p) • (L v - L c₀) + p • (L v + N v - h) := rfl

/-- At $p = 0$, the HPM homotopy reduces to the linear auxiliary residual $L v - L c_0$. -/
@[simp, grind =]
lemma hpmHomotopy_zero {V W : Type*} [AddCommGroup W] [Module ℝ W]
    (L N : V → W) (h : W) (c₀ v : V) :
    hpmHomotopy L N h c₀ v 0 = L v - L c₀ := by simp [hpmHomotopy_apply]

/-- At $p = 1$, the HPM homotopy recovers the full nonlinear residual $L v + N v - h$. -/
@[simp, grind =]
lemma hpmHomotopy_one {V W : Type*} [AddCommGroup W] [Module ℝ W]
    (L N : V → W) (h : W) (c₀ v : V) :
    hpmHomotopy L N h c₀ v 1 = L v + N v - h := by simp [hpmHomotopy_apply]

/-- Accelerated He polynomials $H_n$ associated to an operator $N : U \to W$ and sequence
$v : \mathbb{N} \to U$, defined recursively by $H_0 = N(v_0)$ and
$H_{n+1} = N(\sum_{i=0}^{n+1} v_i) - \sum_{i=0}^n H_i$. -/
def accelHePoly {U W : Type*} [AddCommGroup U] [AddCommGroup W] (N : U → W) (v : ℕ → U) :
    ℕ → W
  | 0 => N (v 0)
  | n + 1 =>
    N (∑ i ∈ Finset.range (n + 2), v i) -
      ∑ i ∈ (Finset.range (n + 1)).attach, accelHePoly N v i.1
termination_by m => m
decreasing_by
  exact Finset.mem_range.mp i.2

/-- Zeroth accelerated He polynomial: $H_0 = N(v_0)$. -/
@[simp, grind =]
lemma accelHePoly_zero {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    (N : U → W) (v : ℕ → U) : accelHePoly N v 0 = N (v 0) := by
  rw [accelHePoly]

/-- Recursive unfolding of the $(n + 1)$-st accelerated He polynomial:
$H_{n+1} = N(\sum_{i=0}^{n+1} v_i) - \sum_{i=0}^n H_i$. -/
theorem accelHePoly_succ {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    (N : U → W) (v : ℕ → U) (n : ℕ) :
    accelHePoly N v (n + 1) =
      N (∑ i ∈ Finset.range (n + 2), v i) - ∑ i ∈ Finset.range (n + 1), accelHePoly N v i := by
  conv_lhs => rw [accelHePoly]
  rw [Finset.sum_attach (Finset.range (n + 1)) (fun i ↦ accelHePoly N v i)]

/-- Telescoping partial-sum identity for accelerated He polynomials:
$\sum_{i=0}^n H_i = N(\sum_{i=0}^n v_i)$. -/
@[simp]
theorem sum_accelHePoly_range {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    (N : U → W) (v : ℕ → U) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), accelHePoly N v i = N (∑ i ∈ Finset.range (n + 1), v i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, accelHePoly_succ, ih, add_sub_cancel]

/-- Closed two-term difference formula for accelerated He polynomials:
$H_{n+1} = N(\sum_{i=0}^{n+1} v_i) - N(\sum_{i=0}^n v_i)$. -/
theorem accelHePoly_succ_eq_sub {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    (N : U → W) (v : ℕ → U) (n : ℕ) :
    accelHePoly N v (n + 1) =
      N (∑ i ∈ Finset.range (n + 2), v i) - N (∑ i ∈ Finset.range (n + 1), v i) := by
  rw [accelHePoly_succ, sum_accelHePoly_range]

/-- Congruence of `accelHePoly N v n` when two sequences agree on indices $0 \le i \le n$. -/
theorem accelHePoly_congr {U W : Type*} [AddCommGroup U] [AddCommGroup W] (N : U → W)
    {v₁ v₂ : ℕ → U} {n : ℕ} (h : ∀ i ≤ n, v₁ i = v₂ i) :
    accelHePoly N v₁ n = accelHePoly N v₂ n := by
  rcases n with _ | m
  · simp [h 0 le_rfl]
  · rw [accelHePoly_succ_eq_sub, accelHePoly_succ_eq_sub]
    have h1 : ∑ i ∈ Finset.range (m + 2), v₁ i = ∑ i ∈ Finset.range (m + 2), v₂ i :=
      Finset.sum_congr rfl fun i hi ↦ h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have h2 : ∑ i ∈ Finset.range (m + 1), v₁ i = ∑ i ∈ Finset.range (m + 1), v₂ i :=
      Finset.sum_congr rfl fun i hi ↦
        h i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (Nat.le_succ m))
    rw [h1, h2]

/-- For any additive operator $N$, the $n$-th accelerated He polynomial collapses to $N(v_n)$. -/
theorem accelHePoly_of_additive {U W : Type*} [AddCommGroup U] [AddCommGroup W] {N : U → W}
    (hN : ∀ a b, N (a + b) = N a + N b) (v : ℕ → U) (n : ℕ) :
    accelHePoly N v n = N (v n) := by
  rcases n with _ | m
  · simp
  · rw [accelHePoly_succ_eq_sub, Finset.sum_range_succ, hN, add_sub_cancel_left]

/-- Elzaki-transformed identity for the general $n$-th order evolution equation
$\partial_t^n c(x, t) + L[c](x, t) + N[c](x, t) = b(x)$ on $(0, \infty)$ for $0 < v < k$. -/
theorem elzaki_general_pde_transformed {α : Type*} (n : ℕ)
    {c : α → ℝ → ℝ} {L N : (α → ℝ → ℝ) → α → ℝ → ℝ} {b : α → ℝ} {x : α}
    {M : ℕ → ℝ} {v k : ℝ}
    (hc : ContDiff ℝ n (c x)) (hv : 0 < v) (hvk : v < k)
    (hbound : ∀ j ≤ n, ∀ t ≥ 0, |iteratedDeriv j (c x) t| ≤ M j * Real.exp (t / k))
    (hpde : ∀ t > 0, iteratedDeriv n (c x) t + L c x t + N c x t = b x) :
    ElzakiTransform.elzakiTransform (c x) v =
      (∑ j ∈ Finset.range n, v ^ (j + 2) * iteratedDeriv j (c x) 0) +
        v ^ n * ElzakiTransform.elzakiTransform (fun t ↦ b x - L c x t - N c x t) v := by
  have hrhs_eq : ElzakiTransform.elzakiTransform (iteratedDeriv n (c x)) v =
      ElzakiTransform.elzakiTransform (fun t ↦ b x - L c x t - N c x t) v := by
    simp only [ElzakiTransform.elzakiTransform_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have h := hpde t ht
    have hval : iteratedDeriv n (c x) t = b x - L c x t - N c x t := by linarith
    simp [hval]
  have hiter := ElzakiTransform.elzakiTransform_iteratedDeriv n hc hv hvk hbound
  rw [hrhs_eq] at hiter
  have hv_pow_ne : v ^ n ≠ 0 := pow_ne_zero n hv.ne'
  have hmul := congr_arg (fun z : ℝ ↦ v ^ n * z) hiter
  have hdiv : v ^ n * (ElzakiTransform.elzakiTransform (c x) v / v ^ n) =
      ElzakiTransform.elzakiTransform (c x) v := mul_div_cancel₀ _ hv_pow_ne
  have hsum : v ^ n * (∑ j ∈ Finset.range n, v ^ ((2 : ℤ) - n + j) * iteratedDeriv j (c x) 0) =
      ∑ j ∈ Finset.range n, v ^ (j + 2) * iteratedDeriv j (c x) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc]
    congr 1
    rw [← zpow_natCast v n, ← zpow_add₀ hv.ne']
    have hexp : (n : ℤ) + ((2 : ℤ) - n + j) = ((j + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_natCast]
  rw [mul_sub, hdiv, hsum] at hmul
  linarith

/-- Repaired general AHPETM series components $v_m(x, t)$ for the $n$-th order equation
$\partial_t^n c + L[c] + N[c] = b(x)$ with initial jet $c^{(k)}(x, 0) = g_k(x)$:
$v_0(x, t) = g_0(x)$,
$v_1(x, t) = \sum_{k=1}^{n-1} \frac{t^k}{k!} g_k(x)
  + V^n(b(x) - L[v_0](x, \cdot) - H_0(x, \cdot))(t)$,
and $v_{m+1}(x, t) = -V^n(L[v_m](x, \cdot) + H_m(x, \cdot))(t)$ for $m \ge 1$. -/
noncomputable def ahpetmGeneralTerm {α : Type*} (n : ℕ)
    (L N : (α → ℝ → ℝ) → α → ℝ → ℝ) (b : α → ℝ) (g : ℕ → α → ℝ) : ℕ → α → ℝ → ℝ
  | 0 => fun x _ ↦ g 0 x
  | 1 =>
    let v₀ : α → ℝ → ℝ := fun x' _ ↦ g 0 x'
    fun x t ↦ (∑ k ∈ (Finset.range n).erase 0, t ^ k / (Nat.factorial k : ℝ) * g k x) +
      ElzakiTransform.iteratedVolterra n (fun s ↦ b x - L v₀ x s - N v₀ x s) t
  | m + 2 =>
    let v : ℕ → α → ℝ → ℝ :=
      fun i ↦ if _hi : i ≤ m + 1 then ahpetmGeneralTerm n L N b g i else 0
    fun x t ↦ -ElzakiTransform.iteratedVolterra n
      (fun s ↦ L (v (m + 1)) x s + accelHePoly N v (m + 1) x s) t
termination_by k => k
decreasing_by exact Nat.lt_succ_of_le _hi

/-- Zeroth component of `ahpetmGeneralTerm`: $v_0(x, t) = g_0(x)$. -/
@[simp, grind =]
lemma ahpetmGeneralTerm_zero {α : Type*} (n : ℕ)
    (L N : (α → ℝ → ℝ) → α → ℝ → ℝ) (b : α → ℝ) (g : ℕ → α → ℝ) (x : α) (t : ℝ) :
    ahpetmGeneralTerm n L N b g 0 x t = g 0 x := by rw [ahpetmGeneralTerm]

/-- First component of `ahpetmGeneralTerm` (with the repaired $-H_0$ sign). -/
theorem ahpetmGeneralTerm_one {α : Type*} (n : ℕ)
    (L N : (α → ℝ → ℝ) → α → ℝ → ℝ) (b : α → ℝ) (g : ℕ → α → ℝ) (x : α) (t : ℝ) :
    ahpetmGeneralTerm n L N b g 1 x t =
      (∑ k ∈ (Finset.range n).erase 0, t ^ k / (Nat.factorial k : ℝ) * g k x) +
        ElzakiTransform.iteratedVolterra n
          (fun s ↦ b x - L (ahpetmGeneralTerm n L N b g 0) x s -
            accelHePoly N (ahpetmGeneralTerm n L N b g) 0 x s) t := by
  conv_lhs => rw [ahpetmGeneralTerm]
  have hv₀ : ahpetmGeneralTerm n L N b g 0 = fun x' _ ↦ g 0 x' := by ext x' t'; simp
  rw [accelHePoly_zero, hv₀]

/-- Higher components $v_{m+2}$ ($m \ge 0$) of `ahpetmGeneralTerm`. -/
theorem ahpetmGeneralTerm_succ_succ {α : Type*} (n : ℕ)
    (L N : (α → ℝ → ℝ) → α → ℝ → ℝ) (b : α → ℝ) (g : ℕ → α → ℝ) (m : ℕ) (x : α) (t : ℝ) :
    ahpetmGeneralTerm n L N b g (m + 2) x t =
      -ElzakiTransform.iteratedVolterra n
        (fun s ↦ L (ahpetmGeneralTerm n L N b g (m + 1)) x s +
          accelHePoly N (ahpetmGeneralTerm n L N b g) (m + 1) x s) t := by
  conv_lhs => rw [ahpetmGeneralTerm]
  dsimp only
  have hv : (if _hi : m + 1 ≤ m + 1 then ahpetmGeneralTerm n L N b g (m + 1) else 0) =
      ahpetmGeneralTerm n L N b g (m + 1) := by simp
  have hH := accelHePoly_congr N
    (v₁ := fun i ↦ if _hi : i ≤ m + 1 then ahpetmGeneralTerm n L N b g i else 0)
    (v₂ := ahpetmGeneralTerm n L N b g) (n := m + 1) fun i hi ↦ by simp [hi]
  rw [hv, hH]

/-- $m$-term truncated solution $\Psi_m(x, t) = \sum_{j=0}^m v_j(x, t)$ of `ahpetmGeneralTerm`. -/
noncomputable def ahpetmGeneralTrunc {α : Type*} (n : ℕ)
    (L N : (α → ℝ → ℝ) → α → ℝ → ℝ) (b : α → ℝ) (g : ℕ → α → ℝ) (m : ℕ) (x : α) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ahpetmGeneralTerm n L N b g j x t

/-- Zeroth truncation of `ahpetmGeneralTrunc`: $\Psi_0(x, t) = g_0(x)$. -/
@[simp, grind =]
lemma ahpetmGeneralTrunc_zero {α : Type*} (n : ℕ)
    (L N : (α → ℝ → ℝ) → α → ℝ → ℝ) (b : α → ℝ) (g : ℕ → α → ℝ) (x : α) (t : ℝ) :
    ahpetmGeneralTrunc n L N b g 0 x t = g 0 x := by simp [ahpetmGeneralTrunc]

/-- Picard telescoping identity for the repaired general AHPETM truncation (`n ≥ 1`): when $L$ is
additive and each stage integrand is locally integrable on $(0, B]$,
$$\Psi_{m+1}(x, t) = \sum_{k=0}^{n-1} \frac{t^k}{k!} g_k(x)
  + V^n\bigl(b(x) - L[\Psi_m](x, \cdot) - N[\Psi_m](x, \cdot)\bigr)(t).$$ -/
theorem ahpetmGeneralTrunc_succ_eq_picard {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {L N : (α → ℝ → ℝ) → α → ℝ → ℝ} (b : α → ℝ) (g : ℕ → α → ℝ) (m : ℕ) (x : α) (t : ℝ)
    (hL_add : ∀ u w, L (u + w) = L u + L w)
    (hint₀ : ∀ B > 0, IntegrableOn
      (fun s ↦ b x - L (ahpetmGeneralTerm n L N b g 0) x s -
        accelHePoly N (ahpetmGeneralTerm n L N b g) 0 x s) (Ioc 0 B))
    (hint_pos : ∀ j < m, ∀ B > 0, IntegrableOn
      (fun s ↦ L (ahpetmGeneralTerm n L N b g (j + 1)) x s +
        accelHePoly N (ahpetmGeneralTerm n L N b g) (j + 1) x s) (Ioc 0 B)) :
    ahpetmGeneralTrunc n L N b g (m + 1) x t =
      (∑ k ∈ Finset.range n, t ^ k / (Nat.factorial k : ℝ) * g k x) +
        ElzakiTransform.iteratedVolterra n
          (fun s ↦ b x - L (ahpetmGeneralTrunc n L N b g m) x s -
            N (ahpetmGeneralTrunc n L N b g m) x s) t := by
  have hjet : g 0 x + (∑ k ∈ (Finset.range n).erase 0, t ^ k / (Nat.factorial k : ℝ) * g k x) =
      ∑ k ∈ Finset.range n, t ^ k / (Nat.factorial k : ℝ) * g k x := by
    simpa using Finset.add_sum_erase (Finset.range n)
      (fun k : ℕ ↦ t ^ k / (Nat.factorial k : ℝ) * g k x) (Finset.mem_range.mpr hn)
  have hL_sum : ∀ r : ℕ, L (∑ j ∈ Finset.range (r + 1), ahpetmGeneralTerm n L N b g j) =
      ∑ j ∈ Finset.range (r + 1), L (ahpetmGeneralTerm n L N b g j) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ (f := ahpetmGeneralTerm n L N b g), hL_add, ih,
        ← Finset.sum_range_succ]
  have htrunc_eq : ∀ r : ℕ, ahpetmGeneralTrunc n L N b g r =
      ∑ j ∈ Finset.range (r + 1), ahpetmGeneralTerm n L N b g j := fun r ↦ by
    ext x' t'; simp [ahpetmGeneralTrunc]
  induction m with
  | zero =>
    rw [ahpetmGeneralTrunc, Finset.sum_range_succ, Finset.sum_range_one,
      ahpetmGeneralTerm_zero, ahpetmGeneralTerm_one, ← add_assoc, hjet, htrunc_eq 0,
      Finset.sum_range_one, accelHePoly_zero]
  | succ r ih =>
    have ih_step := ih fun j hj ↦ hint_pos j (hj.trans (Nat.lt_succ_self r))
    have hsum_split : ahpetmGeneralTrunc n L N b g (r + 2) x t =
        ahpetmGeneralTrunc n L N b g (r + 1) x t +
          ahpetmGeneralTerm n L N b g (r + 2) x t := by
      simp [ahpetmGeneralTrunc, Finset.sum_range_succ]
    have hprev_int : ∀ B > 0, IntegrableOn
        (fun s ↦ b x - L (ahpetmGeneralTrunc n L N b g r) x s -
          N (ahpetmGeneralTrunc n L N b g r) x s) (Ioc 0 B) := fun B hB ↦ by
      have hcongr_fn : (fun s ↦ b x - L (ahpetmGeneralTrunc n L N b g r) x s -
            N (ahpetmGeneralTrunc n L N b g r) x s) =
          (fun s ↦ b x - L (ahpetmGeneralTerm n L N b g 0) x s -
            accelHePoly N (ahpetmGeneralTerm n L N b g) 0 x s) -
          fun s ↦ ∑ j ∈ Finset.range r,
            (L (ahpetmGeneralTerm n L N b g (j + 1)) x s +
              accelHePoly N (ahpetmGeneralTerm n L N b g) (j + 1) x s) := by
        ext s; dsimp only [Pi.sub_apply]
        rw [htrunc_eq r, ← sum_accelHePoly_range N (ahpetmGeneralTerm n L N b g) r, hL_sum r]
        simp only [Finset.sum_apply, Finset.sum_range_succ', Finset.sum_add_distrib]; ring
      rw [hcongr_fn]
      exact (hint₀ B hB).sub (integrable_finsetSum (Finset.range r) fun j hj ↦
        hint_pos j ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self r)) B hB)
    rw [hsum_split, ih_step, ahpetmGeneralTerm_succ_succ, add_assoc]
    congr 1
    have hsub_volt := congr_fun
      (ElzakiTransform.iteratedVolterra_sub n hprev_int (hint_pos r (Nat.lt_succ_self r))) t
    simp only [Pi.sub_apply] at hsub_volt
    rw [← sub_eq_add_neg, ← hsub_volt]
    refine congr_fun (congr_arg (ElzakiTransform.iteratedVolterra n) (funext fun s ↦ ?_)) t
    dsimp only [Pi.sub_apply]
    have hN_step : accelHePoly N (ahpetmGeneralTerm n L N b g) (r + 1) x s =
        N (ahpetmGeneralTrunc n L N b g (r + 1)) x s -
          N (ahpetmGeneralTrunc n L N b g r) x s := by
      rw [accelHePoly_succ_eq_sub, ← htrunc_eq (r + 1), ← htrunc_eq r, Pi.sub_apply, Pi.sub_apply]
    have hL_step : L (ahpetmGeneralTrunc n L N b g (r + 1)) x s =
        L (ahpetmGeneralTrunc n L N b g r) x s +
          L (ahpetmGeneralTerm n L N b g (r + 1)) x s := by
      have heq_tr : ahpetmGeneralTrunc n L N b g (r + 1) =
          ahpetmGeneralTrunc n L N b g r + ahpetmGeneralTerm n L N b g (r + 1) := by
        rw [htrunc_eq (r + 1), htrunc_eq r, Finset.sum_range_succ]
      rw [heq_tr, hL_add, Pi.add_apply, Pi.add_apply]
    rw [hN_step, hL_step]; ring

/-- Unrepaired literal general AHPETM recursion containing $+H_0$ in place of $-H_0$ in $v_1$. -/
noncomputable def ahpetmTable2LiteralTerm {α : Type*} (n : ℕ)
    (L N : (α → ℝ → ℝ) → α → ℝ → ℝ) (b : α → ℝ) (g : ℕ → α → ℝ) : ℕ → α → ℝ → ℝ
  | 0 => fun x _ ↦ g 0 x
  | 1 =>
    let v₀ : α → ℝ → ℝ := fun x' _ ↦ g 0 x'
    fun x t ↦ (∑ k ∈ (Finset.range n).erase 0, t ^ k / (Nat.factorial k : ℝ) * g k x) +
      ElzakiTransform.iteratedVolterra n (fun s ↦ b x - L v₀ x s + N v₀ x s) t
  | m + 2 =>
    let v : ℕ → α → ℝ → ℝ :=
      fun i ↦ if _hi : i ≤ m + 1 then ahpetmTable2LiteralTerm n L N b g i else 0
    fun x t ↦ -ElzakiTransform.iteratedVolterra n
      (fun s ↦ L (v (m + 1)) x s + accelHePoly N v (m + 1) x s) t
termination_by k => k
decreasing_by exact Nat.lt_succ_of_le _hi

/-- Truncated sum $\Psi_m^{\mathrm{lit}} = \sum_{j=0}^m v_j^{\mathrm{lit}}$ of
`ahpetmTable2LiteralTerm`. -/
noncomputable def ahpetmTable2LiteralTrunc {α : Type*} (n : ℕ)
    (L N : (α → ℝ → ℝ) → α → ℝ → ℝ) (b : α → ℝ) (g : ℕ → α → ℝ) (m : ℕ) (x : α) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ahpetmTable2LiteralTerm n L N b g j x t

/-- Counterexample witnessing the $+H_0$ sign discrepancy in `ahpetmTable2LiteralTerm`: for
$n = 1$, $L = 0$, $b = 0$, $N(c) = c$, and $g_0 = 1$ (representing $c' + c = 0$, $c(0) = 1$), at
$t = 1$ the literal truncation $\Psi_2^{\mathrm{lit}}(1) = 3 / 2$ differs from the Picard iterate
$1 - \int_0^1 \Psi_1^{\mathrm{lit}}(s)\,\mathrm{d}s = -1 / 2$. -/
theorem ahpetm_table2_literal_sign_discrepancy :
    let L0 : (Unit → ℝ → ℝ) → Unit → ℝ → ℝ := fun _ _ _ ↦ 0
    let N1 : (Unit → ℝ → ℝ) → Unit → ℝ → ℝ := id
    let b0 : Unit → ℝ := fun _ ↦ 0
    let g1 : ℕ → Unit → ℝ := fun _ _ ↦ 1
    ahpetmTable2LiteralTrunc 1 L0 N1 b0 g1 2 () 1 ≠
      1 - ElzakiTransform.volterraIntegral
        (ahpetmTable2LiteralTrunc 1 L0 N1 b0 g1 1 ()) 1 := by
  intro L0 N1 b0 g1
  have hv0 : ∀ t : ℝ, ahpetmTable2LiteralTerm 1 L0 N1 b0 g1 0 () t = 1 := fun _ ↦ by
    rw [ahpetmTable2LiteralTerm]
  have hv1_pos : ∀ t ≥ (0 : ℝ), ahpetmTable2LiteralTerm 1 L0 N1 b0 g1 1 () t = t := fun t ht ↦ by
    conv_lhs => rw [ahpetmTable2LiteralTerm]
    dsimp only [b0, L0, N1, g1, id_eq]
    simp only [Finset.range_one, Finset.erase_singleton, Finset.sum_empty, zero_add,
      ElzakiTransform.iteratedVolterra_succ, ElzakiTransform.iteratedVolterra_zero, sub_zero,
      ElzakiTransform.volterraIntegral_apply, setIntegral_const, Real.volume_real_Ioc_of_le ht,
      smul_eq_mul, mul_one]
  have hint_id : IntegrableOn (fun s : ℝ ↦ s) (Ioc 0 1) :=
    continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) := by simp
  have hint_id_val : (∫ s : ℝ in Ioc 0 1, s) = 1 / 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]; simp
  have hv2_at_1 : ahpetmTable2LiteralTerm 1 L0 N1 b0 g1 2 () 1 = -(1 / 2) := by
    conv_lhs => rw [ahpetmTable2LiteralTerm]
    have hH := accelHePoly_congr N1
      (v₁ := fun i ↦ if _hi : i ≤ 1 then ahpetmTable2LiteralTerm 1 L0 N1 b0 g1 i else 0)
      (v₂ := ahpetmTable2LiteralTerm 1 L0 N1 b0 g1) (n := 1) fun i hi ↦ by simp [hi]
    dsimp only
    rw [hH]
    simp only [L0, N1, zero_add, ElzakiTransform.iteratedVolterra_succ,
      ElzakiTransform.iteratedVolterra_zero, ElzakiTransform.volterraIntegral_apply]
    have hH1 : EqOn (fun s ↦ accelHePoly id (ahpetmTable2LiteralTerm 1 L0 N1 b0 g1) 1 () s)
        (fun s ↦ s) (Ioc 0 1) := fun s hs ↦ by
      rw [accelHePoly_succ_eq_sub]; simp [Finset.sum_range_succ, hv0 s, hv1_pos s hs.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioc hH1, hint_id_val]
  have hpsi2 : ahpetmTable2LiteralTrunc 1 L0 N1 b0 g1 2 () 1 = 3 / 2 := by
    simp only [ahpetmTable2LiteralTrunc, Finset.sum_range_succ,
      hv0 1, hv1_pos 1 zero_le_one, hv2_at_1]; norm_num
  have hpicard : 1 - ElzakiTransform.volterraIntegral
        (ahpetmTable2LiteralTrunc 1 L0 N1 b0 g1 1 ()) 1 = -(1 / 2) := by
    rw [ElzakiTransform.volterraIntegral_apply]
    have hpsi1 : EqOn (ahpetmTable2LiteralTrunc 1 L0 N1 b0 g1 1 ())
        (fun s ↦ 1 + s) (Ioc 0 1) := fun s hs ↦ by
      simp [ahpetmTable2LiteralTrunc, Finset.sum_range_succ, hv0 s, hv1_pos s hs.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioc hpsi1, integral_add hint_const hint_id,
      setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, hint_id_val]; norm_num
  rw [hpsi2, hpicard]; norm_num

end HomotopyAndAHPETM

/-! ### 4. Concrete AHPETM Recursions and Truncated Solutions -/

section ConcreteAHPETM

/-- AHPETM component sequence $v_n(x, t)$ for the one-dimensional Smoluchowski coagulation
equation: $v_0(x, t) = u_0(x)$ and $v_{n+1}(x, t) = V(H_n(x, \cdot))(t)$. -/
noncomputable def sceTerm (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun x _ ↦ u₀ x
  | n + 1 => fun x t ↦
    ElzakiTransform.volterraIntegral
      (accelHePoly (fun w x' s ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s) x')
        (fun i ↦ if _hi : i ≤ n then sceTerm K u₀ i else 0) n x) t
termination_by m => m
decreasing_by exact Nat.lt_succ_of_le _hi

/-- Zeroth SCE component: $v_0(x, t) = u_0(x)$. -/
@[simp, grind =]
lemma sceTerm_zero (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    sceTerm K u₀ 0 x t = u₀ x := by rw [sceTerm]

/-- Recursive step for SCE components: $v_{n+1}(x, t) = V(H_n(x, \cdot))(t)$. -/
theorem sceTerm_succ (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (n : ℕ) (x t : ℝ) :
    sceTerm K u₀ (n + 1) x t =
      ElzakiTransform.volterraIntegral
        (accelHePoly (fun w x' s ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s) x')
          (sceTerm K u₀) n x) t := by
  conv_lhs => rw [sceTerm]
  dsimp only
  rw [accelHePoly_congr _ (v₂ := sceTerm K u₀) fun i hi ↦ by simp [hi]]

/-- First SCE component: $v_1(x, t) = \int_{(0, t]} Q(K, u_0)(x)\,\mathrm{d}s$ (which equals
$t \, Q(K, u_0)(x)$ for $t \ge 0$). -/
theorem sceTerm_one (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    sceTerm K u₀ 1 x t =
      ElzakiTransform.volterraIntegral (fun _ ↦ Coagulation.smoluchowskiOp K u₀ x) t := by
  rw [sceTerm_succ, accelHePoly_zero]; simp only [sceTerm_zero]

/-- Explicit evaluation of `sceTerm K u₀ 1 x t` for $t \ge 0$:
$v_1(x, t) = t \, Q(K, u_0)(x)$. -/
theorem sceTerm_one_of_nonneg (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sceTerm K u₀ 1 x t = t * Coagulation.smoluchowskiOp K u₀ x := by
  rw [sceTerm_one, ElzakiTransform.volterraIntegral_apply, setIntegral_const,
    Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul]

/-- $n$-term AHPETM truncated series solution $\Psi_n^{\mathrm{CE}}(x, t) =
\sum_{j=0}^n v_j(x, t)$ for Smoluchowski coagulation. -/
noncomputable def psiCE (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), sceTerm K u₀ j x t

/-- Function-level unfolding of `psiCE`. -/
lemma psiCE_def (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (n : ℕ) :
    psiCE K u₀ n = fun x t ↦ ∑ j ∈ Finset.range (n + 1), sceTerm K u₀ j x t := rfl

/-- Zeroth SCE truncation: $\Psi_0^{\mathrm{CE}}(x, t) = u_0(x)$. -/
@[simp, grind =]
lemma psiCE_zero (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    psiCE K u₀ 0 x t = u₀ x := by simp [psiCE]

/-- Picard fixed-point recurrence for $\Psi_n^{\mathrm{CE}}$:
$\Psi_{n+1}^{\mathrm{CE}}(x, t) = u_0(x) + \int_{(0, t]} Q(K, \Psi_n^{\mathrm{CE}}(\cdot, s))(x)\,
\mathrm{d}s$. -/
theorem psiCE_succ_eq_picard (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (n : ℕ) (x t : ℝ)
    (hint : ∀ j ≤ n, IntegrableOn
      (accelHePoly (fun w x' s ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s) x')
        (sceTerm K u₀) j x) (Ioc 0 t)) :
    psiCE K u₀ (n + 1) x t =
      u₀ x + ElzakiTransform.volterraIntegral
        (fun s ↦ Coagulation.smoluchowskiOp K (fun y ↦ psiCE K u₀ n y s) x) t := by
  rw [psiCE, Finset.sum_range_succ', sceTerm_zero, add_comm]
  congr 1; simp_rw [sceTerm_succ]
  rw [← ElzakiTransform.volterraIntegral_finset_sum _ fun j hj ↦
    hint j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  refine congr_fun (congr_arg ElzakiTransform.volterraIntegral (funext fun s ↦ ?_)) t
  let G : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ :=
    fun w x' s' ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s') x'
  have hpt : (∑ j ∈ Finset.range (n + 1), accelHePoly G (sceTerm K u₀) j x s) =
      (∑ j ∈ Finset.range (n + 1), accelHePoly G (sceTerm K u₀) j) x s := by simp [Finset.sum_apply]
  rw [hpt, sum_accelHePoly_range]; simp [G, psiCE, Finset.sum_apply]

/-- Elzaki-transformed Smoluchowski coagulation equation on $(0, \infty)$ for $0 < v < k$. -/
theorem elzaki_sce_transformed {K : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {x : ℝ}
    {M₀ M₁ v k : ℝ}
    (hu : ContDiff ℝ 1 (u x)) (hv : 0 < v) (hvk : v < k) (hu0 : u x 0 = u₀ x)
    (hbd₀ : ∀ t ≥ 0, |u x t| ≤ M₀ * Real.exp (t / k))
    (hbd₁ : ∀ t ≥ 0, |deriv (u x) t| ≤ M₁ * Real.exp (t / k))
    (hpde : ∀ t > 0, deriv (u x) t = Coagulation.smoluchowskiOp K (fun y ↦ u y t) x) :
    ElzakiTransform.elzakiTransform (u x) v =
      v ^ 2 * u₀ x +
        v * ElzakiTransform.elzakiTransform
          (fun t ↦ Coagulation.smoluchowskiOp K (fun y ↦ u y t) x) v := by
  have h := elzaki_general_pde_transformed 1 (c := u) (L := fun _ _ _ ↦ 0)
    (N := fun w x' t ↦ -Coagulation.smoluchowskiOp K (fun y ↦ w y t) x') (b := fun _ ↦ 0)
    (M := fun j ↦ if j = 0 then M₀ else M₁) hu hv hvk ?_ ?_
  · simpa [hu0] using h
  · intro j hj t ht
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simpa using hbd₀ t ht
    · simpa using hbd₁ t ht
  · intro t ht; simp [hpde t ht]

/-- AHPETM component sequence $v_n(x, t)$ for the one-dimensional pure fragmentation equation:
$v_0(x, t) = u_0(x)$ and $v_{n+1}(x, t) = \int_{(0, t]} (\mathcal{B} v_n(\cdot, s))(x)\,
\mathrm{d}s$. -/
noncomputable def feTerm (B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, _ => u₀ x
  | n + 1, x, t =>
    ElzakiTransform.volterraIntegral
      (fun s ↦ breakageOp B S (fun y ↦ feTerm B S u₀ n y s) x) t

/-- Zeroth FE component: $v_0(x, t) = u_0(x)$. -/
@[simp, grind =]
lemma feTerm_zero (B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (x t : ℝ) :
    feTerm B S u₀ 0 x t = u₀ x := rfl

/-- Recursive step for FE components. -/
@[simp, grind =]
lemma feTerm_succ (B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (n : ℕ) (x t : ℝ) :
    feTerm B S u₀ (n + 1) x t =
      ElzakiTransform.volterraIntegral
        (fun s ↦ breakageOp B S (fun y ↦ feTerm B S u₀ n y s) x) t := rfl

/-- $n$-term AHPETM truncated series solution $\Psi_n^{\mathrm{FE}}(x, t) =
\sum_{j=0}^n v_j(x, t)$ for pure fragmentation. -/
noncomputable def psiFE (B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), feTerm B S u₀ j x t

/-- Function-level unfolding of `psiFE`. -/
lemma psiFE_def (B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (n : ℕ) :
    psiFE B S u₀ n = fun x t ↦ ∑ j ∈ Finset.range (n + 1), feTerm B S u₀ j x t := rfl

/-- Zeroth FE truncation: $\Psi_0^{\mathrm{FE}}(x, t) = u_0(x)$. -/
@[simp, grind =]
lemma psiFE_zero (B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (x t : ℝ) :
    psiFE B S u₀ 0 x t = u₀ x := by simp [psiFE]

/-- Picard fixed-point recurrence for $\Psi_n^{\mathrm{FE}}$. -/
theorem psiFE_succ_eq_picard (B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (n : ℕ) (x t : ℝ)
    (hgain : ∀ j ≤ n, ∀ s ∈ Ioc 0 t,
      IntegrableOn (fun y ↦ B x y * S y * feTerm B S u₀ j y s) (Ioi x))
    (htime : ∀ j ≤ n,
      IntegrableOn (fun s ↦ breakageOp B S (fun y ↦ feTerm B S u₀ j y s) x) (Ioc 0 t)) :
    psiFE B S u₀ (n + 1) x t =
      u₀ x + ElzakiTransform.volterraIntegral
        (fun s ↦ breakageOp B S (fun y ↦ psiFE B S u₀ n y s) x) t := by
  rw [psiFE, Finset.sum_range_succ', feTerm_zero, add_comm]
  congr 1; simp_rw [feTerm_succ]
  rw [← ElzakiTransform.volterraIntegral_finset_sum _ fun j hj ↦
    htime j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [ElzakiTransform.volterraIntegral_apply, ElzakiTransform.volterraIntegral_apply]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  exact (breakageOp_finset_sum (Finset.range (n + 1)) fun j hj ↦
    hgain j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) s hs).symm

/-- Elzaki-transformed pure fragmentation equation (with the required factor $v$ multiplying the
right-hand Elzaki transform) for $0 < v < k$. -/
theorem elzaki_fe_transformed {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {x : ℝ} {M₀ M₁ v k : ℝ}
    (hu : ContDiff ℝ 1 (u x)) (hv : 0 < v) (hvk : v < k) (hu0 : u x 0 = u₀ x)
    (hbd₀ : ∀ t ≥ 0, |u x t| ≤ M₀ * Real.exp (t / k))
    (hbd₁ : ∀ t ≥ 0, |deriv (u x) t| ≤ M₁ * Real.exp (t / k))
    (hpde : ∀ t > 0, deriv (u x) t = breakageOp B S (fun y ↦ u y t) x) :
    ElzakiTransform.elzakiTransform (u x) v =
      v ^ 2 * u₀ x +
        v * ElzakiTransform.elzakiTransform
          (fun t ↦ breakageOp B S (fun y ↦ u y t) x) v := by
  have h := elzaki_general_pde_transformed 1 (c := u)
    (L := fun w x' t ↦ -breakageOp B S (fun y ↦ w y t) x')
    (N := fun _ _ _ ↦ 0) (b := fun _ ↦ 0)
    (M := fun j ↦ if j = 0 then M₀ else M₁) hu hv hvk ?_ ?_
  · simpa [hu0] using h
  · intro j hj t ht
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simpa using hbd₀ t ht
    · simpa using hbd₁ t ht
  · intro t ht; simp [hpde t ht]

/-- Linear collapse of the accelerated He polynomial on `breakageOp`: because `breakageOp B S` is
linear, the AHPETM breakage step coincides identically with the unaccelerated HPM/ADM/HAM/ODM
iteration. -/
theorem feTerm_eq_accel_linear (B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (n : ℕ) (x t : ℝ)
    (hgain : ∀ j ≤ n, ∀ s ∈ Ioc 0 t,
      IntegrableOn (fun y ↦ B x y * S y * feTerm B S u₀ j y s) (Ioi x)) :
    feTerm B S u₀ (n + 1) x t =
      ElzakiTransform.volterraIntegral
        (accelHePoly (fun w x' s ↦ breakageOp B S (fun y ↦ w y s) x') (feTerm B S u₀) n x) t := by
  rw [feTerm_succ, ElzakiTransform.volterraIntegral_apply, ElzakiTransform.volterraIntegral_apply]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rcases n with _ | m
  · simp [accelHePoly_zero]
  · rw [accelHePoly_succ_eq_sub]; simp only [Pi.sub_apply, Finset.sum_apply]
    have h1 := breakageOp_finset_sum (Finset.range (m + 2)) (B := B) (S := S)
      (f := fun j y ↦ feTerm B S u₀ j y s) (x := x) fun j hj ↦
        hgain j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) s hs
    have h2 := breakageOp_finset_sum (Finset.range (m + 1)) (B := B) (S := S)
      (f := fun j y ↦ feTerm B S u₀ j y s) (x := x) fun j hj ↦
        hgain j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ m)) s hs
    rw [h1, h2, Finset.sum_range_succ, add_sub_cancel_left]

/-- Explicit power-series form of the autonomous pure fragmentation AHPETM components for
$t \ge 0$: $v_n(x, t) = \frac{t^n}{n!} (\mathcal{B}^n u_0)(x)$. -/
theorem feTerm_autonomous_eq_pow_div_factorial (B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (n : ℕ)
    (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    feTerm B S u₀ n x t =
      t ^ n / (Nat.factorial n : ℝ) * ((breakageOp B S)^[n] u₀) x := by
  induction n generalizing x t with
  | zero => simp
  | succ m ih =>
    rw [feTerm_succ, ElzakiTransform.volterraIntegral_apply]
    have hcongr : EqOn (fun s ↦ breakageOp B S (fun y ↦ feTerm B S u₀ m y s) x)
        (fun s ↦ ((breakageOp B S)^[m + 1] u₀) x / (Nat.factorial m : ℝ) * s ^ m) (Ioc 0 t) := by
      intro s hs; dsimp only
      have hfun : (fun y ↦ feTerm B S u₀ m y s) =
          (s ^ m / (Nat.factorial m : ℝ)) • ((breakageOp B S)^[m] u₀) :=
        funext fun y ↦ ih y hs.1.le
      rw [hfun, breakageOp_smul, ← Function.iterate_succ_apply' (breakageOp B S) m u₀]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero,
      Nat.factorial_succ]
    push_cast; field_simp

/-- AHPETM component sequence $v_n(x, t)$ for the one-dimensional coupled
coagulation--fragmentation equation. -/
noncomputable def ccfeTerm (K B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun x _ ↦ u₀ x
  | n + 1 =>
    let v : ℕ → ℝ → ℝ → ℝ := fun i ↦ if _hi : i ≤ n then ccfeTerm K B S u₀ i else 0
    fun x t ↦ ElzakiTransform.volterraIntegral
      (fun s ↦ accelHePoly (fun w x' s' ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s') x')
          v n x s +
        breakageOp B S (fun y ↦ v n y s) x) t
termination_by m => m
decreasing_by exact Nat.lt_succ_of_le _hi

/-- Zeroth CCFE component: $v_0(x, t) = u_0(x)$. -/
@[simp, grind =]
lemma ccfeTerm_zero (K B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (x t : ℝ) :
    ccfeTerm K B S u₀ 0 x t = u₀ x := by rw [ccfeTerm]

/-- Recursive step for CCFE components. -/
theorem ccfeTerm_succ (K B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (n : ℕ) (x t : ℝ) :
    ccfeTerm K B S u₀ (n + 1) x t =
      ElzakiTransform.volterraIntegral
        (fun s ↦ accelHePoly (fun w x' s' ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s') x')
            (ccfeTerm K B S u₀) n x s +
          breakageOp B S (fun y ↦ ccfeTerm K B S u₀ n y s) x) t := by
  conv_lhs => rw [ccfeTerm]
  dsimp only
  have hv : (if _hi : n ≤ n then ccfeTerm K B S u₀ n else 0) = ccfeTerm K B S u₀ n := by simp
  have hH := accelHePoly_congr
    (fun w x' s' ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s') x')
    (v₁ := fun i ↦ if _hi : i ≤ n then ccfeTerm K B S u₀ i else 0)
    (v₂ := ccfeTerm K B S u₀) (n := n) fun i hi ↦ by simp [hi]
  rw [hH, hv]

/-- $n$-term AHPETM truncated series solution $\Psi_n^{\mathrm{CCFE}}(x, t) =
\sum_{j=0}^n v_j(x, t)$ for coupled coagulation--fragmentation. -/
noncomputable def psiCCFE (K B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ccfeTerm K B S u₀ j x t

/-- Function-level unfolding of `psiCCFE`. -/
lemma psiCCFE_def (K B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (n : ℕ) :
    psiCCFE K B S u₀ n = fun x t ↦ ∑ j ∈ Finset.range (n + 1), ccfeTerm K B S u₀ j x t := rfl

/-- Zeroth CCFE truncation: $\Psi_0^{\mathrm{CCFE}}(x, t) = u_0(x)$. -/
@[simp, grind =]
lemma psiCCFE_zero (K B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (x t : ℝ) :
    psiCCFE K B S u₀ 0 x t = u₀ x := by simp [psiCCFE]

/-- Picard fixed-point recurrence for $\Psi_n^{\mathrm{CCFE}}$. -/
theorem psiCCFE_succ_eq_picard (K B : ℝ → ℝ → ℝ) (S u₀ : ℝ → ℝ) (n : ℕ) (x t : ℝ)
    (hgain : ∀ j ≤ n, ∀ s ∈ Ioc 0 t,
      IntegrableOn (fun y ↦ B x y * S y * ccfeTerm K B S u₀ j y s) (Ioi x))
    (htime : ∀ j ≤ n, IntegrableOn
      (fun s ↦ accelHePoly (fun w x' s' ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s') x')
          (ccfeTerm K B S u₀) j x s +
        breakageOp B S (fun y ↦ ccfeTerm K B S u₀ j y s) x) (Ioc 0 t)) :
    psiCCFE K B S u₀ (n + 1) x t =
      u₀ x + ElzakiTransform.volterraIntegral
        (fun s ↦ ccfeOp K B S (fun y ↦ psiCCFE K B S u₀ n y s) x) t := by
  rw [psiCCFE, Finset.sum_range_succ', ccfeTerm_zero, add_comm]
  congr 1; simp_rw [ccfeTerm_succ]
  rw [← ElzakiTransform.volterraIntegral_finset_sum _ fun j hj ↦
    htime j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [ElzakiTransform.volterraIntegral_apply, ElzakiTransform.volterraIntegral_apply]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [Finset.sum_add_distrib]
  let G : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ :=
    fun w x' s' ↦ Coagulation.smoluchowskiOp K (fun y ↦ w y s') x'
  have hcoag : (∑ j ∈ Finset.range (n + 1), accelHePoly G (ccfeTerm K B S u₀) j x s) =
      Coagulation.smoluchowskiOp K (fun y ↦ psiCCFE K B S u₀ n y s) x := by
    have hpt : (∑ j ∈ Finset.range (n + 1), accelHePoly G (ccfeTerm K B S u₀) j x s) =
        (∑ j ∈ Finset.range (n + 1), accelHePoly G (ccfeTerm K B S u₀) j) x s := by
      simp [Finset.sum_apply]
    rw [hpt, sum_accelHePoly_range]; simp [G, psiCCFE, Finset.sum_apply]
  have hbrk : (∑ j ∈ Finset.range (n + 1), breakageOp B S (fun y ↦ ccfeTerm K B S u₀ j y s) x) =
      breakageOp B S (fun y ↦ psiCCFE K B S u₀ n y s) x :=
    (breakageOp_finset_sum (Finset.range (n + 1)) fun j hj ↦
      hgain j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) s hs).symm
  rw [hcoag, hbrk, ccfeOp_apply]

/-- Elzaki-transformed coupled coagulation--fragmentation equation for $0 < v < k$. -/
theorem elzaki_ccfe_transformed {K B : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {x : ℝ} {M₀ M₁ v k : ℝ}
    (hu : ContDiff ℝ 1 (u x)) (hv : 0 < v) (hvk : v < k) (hu0 : u x 0 = u₀ x)
    (hbd₀ : ∀ t ≥ 0, |u x t| ≤ M₀ * Real.exp (t / k))
    (hbd₁ : ∀ t ≥ 0, |deriv (u x) t| ≤ M₁ * Real.exp (t / k))
    (hpde : ∀ t > 0, deriv (u x) t = ccfeOp K B S (fun y ↦ u y t) x) :
    ElzakiTransform.elzakiTransform (u x) v =
      v ^ 2 * u₀ x +
        v * ElzakiTransform.elzakiTransform
          (fun t ↦ ccfeOp K B S (fun y ↦ u y t) x) v := by
  have h := elzaki_general_pde_transformed 1 (c := u)
    (L := fun w x' t ↦ -breakageOp B S (fun y ↦ w y t) x')
    (N := fun w x' t ↦ -Coagulation.smoluchowskiOp K (fun y ↦ w y t) x') (b := fun _ ↦ 0)
    (M := fun j ↦ if j = 0 then M₀ else M₁) hu hv hvk ?_ ?_
  · have hrhs : (fun t ↦ 0 - -breakageOp B S (fun y ↦ u y t) x -
        -Coagulation.smoluchowskiOp K (fun y ↦ u y t) x) =
        fun t ↦ ccfeOp K B S (fun y ↦ u y t) x := funext fun t ↦ by rw [ccfeOp_apply]; ring
    rw [hrhs] at h; simpa [hu0] using h
  · intro j hj t ht
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simpa using hbd₀ t ht
    · simpa using hbd₁ t ht
  · intro t ht; rw [iteratedDeriv_one, hpde t ht, ccfeOp_apply]; ring

/-- AHPETM component sequence $v_n(x, y, t)$ for the two-dimensional bivariate Smoluchowski
coagulation equation. -/
noncomputable def bsceTerm (K : ℝ → ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0 => fun x y _ ↦ u₀ x y
  | n + 1 => fun x y t ↦
    ElzakiTransform.volterraIntegral
      (accelHePoly (fun w x' y' s ↦ bivariateCoagOp K (fun a b ↦ w a b s) x' y')
        (fun i ↦ if _hi : i ≤ n then bsceTerm K u₀ i else 0) n x y) t
termination_by m => m
decreasing_by exact Nat.lt_succ_of_le _hi

/-- Zeroth BSCE component: $v_0(x, y, t) = u_0(x, y)$. -/
@[simp, grind =]
lemma bsceTerm_zero (K : ℝ → ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    bsceTerm K u₀ 0 x y t = u₀ x y := by rw [bsceTerm]

/-- Recursive step for BSCE components. -/
theorem bsceTerm_succ (K : ℝ → ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ → ℝ) (n : ℕ) (x y t : ℝ) :
    bsceTerm K u₀ (n + 1) x y t =
      ElzakiTransform.volterraIntegral
        (accelHePoly (fun w x' y' s ↦ bivariateCoagOp K (fun a b ↦ w a b s) x' y')
          (bsceTerm K u₀) n x y) t := by
  conv_lhs => rw [bsceTerm]
  dsimp only
  rw [accelHePoly_congr _ (v₂ := bsceTerm K u₀) fun i hi ↦ by simp [hi]]

/-- $n$-term AHPETM truncated series solution $\Psi_n^{\mathrm{BSCE}}(x, y, t) =
\sum_{j=0}^n v_j(x, y, t)$ for bivariate coagulation. -/
noncomputable def psiBSCE (K : ℝ → ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ → ℝ) (n : ℕ) (x y t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), bsceTerm K u₀ j x y t

/-- Function-level unfolding of `psiBSCE`. -/
lemma psiBSCE_def (K : ℝ → ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ → ℝ) (n : ℕ) :
    psiBSCE K u₀ n = fun x y t ↦ ∑ j ∈ Finset.range (n + 1), bsceTerm K u₀ j x y t := rfl

/-- Zeroth BSCE truncation: $\Psi_0^{\mathrm{BSCE}}(x, y, t) = u_0(x, y)$. -/
@[simp, grind =]
lemma psiBSCE_zero (K : ℝ → ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    psiBSCE K u₀ 0 x y t = u₀ x y := by simp [psiBSCE]

/-- Picard fixed-point recurrence for $\Psi_n^{\mathrm{BSCE}}$. -/
theorem psiBSCE_succ_eq_picard (K : ℝ → ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ → ℝ) (n : ℕ) (x y t : ℝ)
    (hint : ∀ j ≤ n, IntegrableOn
      (accelHePoly (fun w x' y' s ↦ bivariateCoagOp K (fun a b ↦ w a b s) x' y')
        (bsceTerm K u₀) j x y) (Ioc 0 t)) :
    psiBSCE K u₀ (n + 1) x y t =
      u₀ x y + ElzakiTransform.volterraIntegral
        (fun s ↦ bivariateCoagOp K (fun a b ↦ psiBSCE K u₀ n a b s) x y) t := by
  rw [psiBSCE, Finset.sum_range_succ', bsceTerm_zero, add_comm]
  congr 1; simp_rw [bsceTerm_succ]
  rw [← ElzakiTransform.volterraIntegral_finset_sum _ fun j hj ↦
    hint j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  refine congr_fun (congr_arg ElzakiTransform.volterraIntegral (funext fun s ↦ ?_)) t
  let G : (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ :=
    fun w x' y' s' ↦ bivariateCoagOp K (fun a b ↦ w a b s') x' y'
  have hpt : (∑ j ∈ Finset.range (n + 1), accelHePoly G (bsceTerm K u₀) j x y s) =
      (∑ j ∈ Finset.range (n + 1), accelHePoly G (bsceTerm K u₀) j) x y s := by
    simp [Finset.sum_apply]
  rw [hpt, sum_accelHePoly_range]; simp [G, psiBSCE, Finset.sum_apply]

/-- Elzaki-transformed bivariate Smoluchowski coagulation equation on $(0, \infty)^2$ for
$0 < v < k$. -/
theorem elzaki_bsce_transformed {K : ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {u₀ : ℝ → ℝ → ℝ} {x y : ℝ} {M₀ M₁ v k : ℝ}
    (hu : ContDiff ℝ 1 (u x y)) (hv : 0 < v) (hvk : v < k) (hu0 : u x y 0 = u₀ x y)
    (hbd₀ : ∀ t ≥ 0, |u x y t| ≤ M₀ * Real.exp (t / k))
    (hbd₁ : ∀ t ≥ 0, |deriv (u x y) t| ≤ M₁ * Real.exp (t / k))
    (hpde : ∀ t > 0, deriv (u x y) t = bivariateCoagOp K (fun a b ↦ u a b t) x y) :
    ElzakiTransform.elzakiTransform (u x y) v =
      v ^ 2 * u₀ x y +
        v * ElzakiTransform.elzakiTransform
          (fun t ↦ bivariateCoagOp K (fun a b ↦ u a b t) x y) v := by
  have h := elzaki_general_pde_transformed (α := ℝ × ℝ) 1 (c := fun p ↦ u p.1 p.2)
    (L := fun _ _ _ ↦ 0)
    (N := fun w p t ↦ -bivariateCoagOp K (fun a b ↦ w (a, b) t) p.1 p.2)
    (b := fun _ ↦ 0) (x := (x, y)) (M := fun j ↦ if j = 0 then M₀ else M₁) hu hv hvk ?_ ?_
  · simpa [hu0] using h
  · intro j hj t ht
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simpa using hbd₀ t ht
    · simpa using hbd₁ t ht
  · intro t ht; simp [hpde t ht]

end ConcreteAHPETM

/-! ### 5. Banach-Space AHPETM Picard Contraction Principle -/

section BanachContraction

/-- Abstract Banach-space AHPETM component sequence $v_0 = u_0$,
$v_{n+1} = J(H_n(G, v))$ for an additive integral operator $J : X \to_+ X$. -/
def banachAhpetmTerm {X : Type*} [AddCommGroup X] (u₀ : X) (G : X → X) (J : X →+ X) : ℕ → X
  | 0 => u₀
  | n + 1 =>
    J (accelHePoly G (fun i ↦ if _hi : i ≤ n then banachAhpetmTerm u₀ G J i else 0) n)
termination_by m => m
decreasing_by exact Nat.lt_succ_of_le _hi

/-- Zeroth Banach-space AHPETM component: $v_0 = u_0$. -/
@[simp, grind =]
lemma banachAhpetmTerm_zero {X : Type*} [AddCommGroup X] (u₀ : X) (G : X → X) (J : X →+ X) :
    banachAhpetmTerm u₀ G J 0 = u₀ := by rw [banachAhpetmTerm]

/-- Recursive step for `banachAhpetmTerm`: $v_{n+1} = J(H_n(G, v))$. -/
theorem banachAhpetmTerm_succ {X : Type*} [AddCommGroup X] (u₀ : X) (G : X → X) (J : X →+ X)
    (n : ℕ) :
    banachAhpetmTerm u₀ G J (n + 1) = J (accelHePoly G (banachAhpetmTerm u₀ G J) n) := by
  conv_lhs => rw [banachAhpetmTerm]
  exact congr_arg J (accelHePoly_congr G (v₂ := banachAhpetmTerm u₀ G J) fun i hi ↦ by simp [hi])

/-- First Banach-space AHPETM component: $v_1 = J(G(u_0))$. -/
theorem banachAhpetmTerm_one {X : Type*} [AddCommGroup X] (u₀ : X) (G : X → X) (J : X →+ X) :
    banachAhpetmTerm u₀ G J 1 = J (G u₀) := by
  rw [banachAhpetmTerm_succ, accelHePoly_zero, banachAhpetmTerm_zero]

/-- $n$-term truncated sum $\Psi_n = \sum_{j=0}^n v_j$ of `banachAhpetmTerm`. -/
def banachAhpetmTrunc {X : Type*} [AddCommGroup X] (u₀ : X) (G : X → X) (J : X →+ X) (n : ℕ) : X :=
  ∑ j ∈ Finset.range (n + 1), banachAhpetmTerm u₀ G J j

/-- Zeroth Banach-space AHPETM truncation: $\Psi_0 = u_0$. -/
@[simp, grind =]
lemma banachAhpetmTrunc_zero {X : Type*} [AddCommGroup X] (u₀ : X) (G : X → X) (J : X →+ X) :
    banachAhpetmTrunc u₀ G J 0 = u₀ := by simp [banachAhpetmTrunc]

/-- Exact Picard recurrence $\Psi_{n+1} = u_0 + J(G(\Psi_n))$ for `banachAhpetmTrunc`. -/
theorem banachAhpetmTrunc_succ {X : Type*} [AddCommGroup X] (u₀ : X) (G : X → X) (J : X →+ X)
    (n : ℕ) :
    banachAhpetmTrunc u₀ G J (n + 1) = u₀ + J (G (banachAhpetmTrunc u₀ G J n)) := by
  rw [banachAhpetmTrunc, Finset.sum_range_succ', banachAhpetmTerm_zero, add_comm]
  congr 1; simp_rw [banachAhpetmTerm_succ]
  rw [← map_sum, sum_accelHePoly_range, banachAhpetmTrunc]

/-- Convergence, unique fixed-point characterization, and geometric a priori error bound for
`banachAhpetmTrunc` on a closed invariant subset $D$ of a complete normed group $X$ on which
$T(u) = u_0 + J(G(u))$ is $\Delta$-contractive ($0 \le \Delta < 1$). -/
theorem banachAhpetm_convergence_on_closed {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {u₀ : X} {G : X → X} {J : X →+ X} {D : Set X} {Δ : ℝ}
    (hD : IsClosed D) (hu₀ : u₀ ∈ D)
    (hMaps : MapsTo (fun u ↦ u₀ + J (G u)) D D)
    (hΔ_nn : 0 ≤ Δ) (hΔ_lt : Δ < 1)
    (hLip : ∀ u ∈ D, ∀ w ∈ D, ‖(u₀ + J (G u)) - (u₀ + J (G w))‖ ≤ Δ * ‖u - w‖) :
    (∀ n : ℕ, banachAhpetmTrunc u₀ G J n ∈ D) ∧
      ∃ u ∈ D, (u₀ + J (G u) = u) ∧
        (∀ w ∈ D, u₀ + J (G w) = w → w = u) ∧
        Tendsto (banachAhpetmTrunc u₀ G J) atTop (𝓝 u) ∧
        ∀ m : ℕ, ‖u - banachAhpetmTrunc u₀ G J m‖ ≤
          Δ ^ m / (1 - Δ) * ‖banachAhpetmTerm u₀ G J 1‖ := by
  let x₀ : D := ⟨u₀, hu₀⟩
  have hne : Nonempty D := ⟨x₀⟩
  have hcomp : CompleteSpace D := hD.completeSpace_coe
  let K : NNReal := ⟨Δ, hΔ_nn⟩
  have hK : (K : ℝ) = Δ := rfl
  let f : D → D := hMaps.restrict (fun u ↦ u₀ + J (G u)) D D
  have hf : ContractingWith K f := by
    refine ⟨by exact_mod_cast hΔ_lt, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    simpa [Subtype.dist_eq, dist_eq_norm, f, hK] using hLip a.1 a.2 b.1 b.2
  have hiter : ∀ n : ℕ, (f^[n] x₀).1 = banachAhpetmTrunc u₀ G J n := fun n ↦ by
    induction n with
    | zero => simp [x₀]
    | succ m ih => rw [Function.iterate_succ_apply', banachAhpetmTrunc_succ, ← ih]; rfl
  refine ⟨fun n ↦ hiter n ▸ (f^[n] x₀).2, ?_⟩
  let p : D := ContractingWith.fixedPoint f hf
  refine ⟨p.1, p.2, congr_arg Subtype.val hf.fixedPoint_isFixedPt, ?_, ?_, ?_⟩
  · intro w hw hfw
    have hfp : IsFixedPt f ⟨w, hw⟩ := Subtype.ext hfw
    exact congr_arg Subtype.val (hf.fixedPoint_unique hfp)
  · exact ((continuous_subtype_val.tendsto p).comp (hf.tendsto_iterate_fixedPoint x₀)).congr hiter
  · intro m
    have hap := hf.apriori_dist_iterate_fixedPoint_le x₀ m
    have hdist_lhs : dist (f^[m] x₀) p = ‖p.1 - banachAhpetmTrunc u₀ G J m‖ := by
      rw [Subtype.dist_eq, hiter m, dist_eq_norm, norm_sub_rev]
    have hdist_step : dist x₀ (f x₀) = ‖banachAhpetmTerm u₀ G J 1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm, banachAhpetmTerm_one]
      change ‖u₀ - (u₀ + J (G u₀))‖ = ‖J (G u₀)‖
      rw [sub_add_cancel_left, norm_neg]
    rw [hdist_lhs, hdist_step] at hap
    simpa [hK, mul_div_right_comm, mul_comm] using hap

/-- Unique fixed point $\exists! u \in D,\; u_0 + J(G(u)) = u$ under the hypotheses of
`banachAhpetm_convergence_on_closed`. -/
theorem banachAhpetm_existsUnique_fixedPoint_on_closed {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {u₀ : X} {G : X → X} {J : X →+ X} {D : Set X} {Δ : ℝ}
    (hD : IsClosed D) (hu₀ : u₀ ∈ D)
    (hMaps : MapsTo (fun u ↦ u₀ + J (G u)) D D)
    (hΔ_nn : 0 ≤ Δ) (hΔ_lt : Δ < 1)
    (hLip : ∀ u ∈ D, ∀ w ∈ D, ‖(u₀ + J (G u)) - (u₀ + J (G w))‖ ≤ Δ * ‖u - w‖) :
    ∃! u, u ∈ D ∧ u₀ + J (G u) = u := by
  obtain ⟨_, u, huD, hfix, huniq, _, _⟩ :=
    banachAhpetm_convergence_on_closed hD hu₀ hMaps hΔ_nn hΔ_lt hLip
  exact ⟨u, ⟨huD, hfix⟩, fun w ⟨hwD, hwfix⟩ ↦ huniq w hwD hwfix⟩

end BanachContraction

end Papers.arxiv_2301_03215
