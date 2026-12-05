module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javad A. Asadzade, Jasarat J. Gasimov, and
Nazim I. Mahmudov, "Delayed Gronwall inequality with weakly singular kernel",
arXiv:2306.11131 (v1), https://arxiv.org/abs/2306.11131. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Young

/-!
# Preliminaries: Variable-Exponent $L^{p\pm}$ Spaces, Young Convolution, and Volterra Estimates

This module formalizes the preliminary function spaces, domains, and integral inequalities from
Javad A. Asadzade, Jasarat J. Gasimov, and Nazim I. Mahmudov, *Delayed Gronwall inequality with
weakly singular kernel* (`arXiv:2306.11131v1`).

## Main declarations

* `MemLpPlus`, `MemLpMinus`: strict right-limit and left-limit Lebesgue spaces
  $L^{p+}(\mu) = \bigcup_{r > p} L^r(\mu)$ and $L^{p-}(\mu) = \bigcap_{1 \le r < p} L^r(\mu)$,
  together with finite-measure inclusion laws (`MemLpPlus.memLp`, `MemLpPlus.mono_exponent`,
  `MemLpPlus.memLpMinus`) and sharpness on $x \mapsto x^{-1/2}$ over $(0, 1)$
  (`memLpMinus_rpow_neg_half_Ioo`, `not_memLpPlus_rpow_neg_half_Ioo`).
* `volterraSimplex`: strict lower-triangular Volterra domain
  $\Delta_T = \{(t, s) \in \mathbb{R}^2 \mid 0 \le s < t \le T\}$, measurability
  (`measurableSet_volterraSimplex`), and disjointness from the diagonal
  (`disjoint_diagonal_volterraSimplex`).
* `MemControlLp`: metric-valued admissible control class $\mathscr{U}^p[0, T]$ with
  constant-control inhabitation (`memControlLp_const`) and basepoint independence
  (`MemControlLp.of_basepoint`).
* `young_convolution_euclidean_smul`, `young_convolution_euclidean`: Young's convolution inequality
  on $\mathbb{R}^n$ in vector-valued scalar-action and scalar forms.
* `singular_volterra_lp_bound_smul`, `singular_volterra_lp_bound`:
  $L^q(a, b) \to L^p(a, a + \delta)$ estimate and almost-everywhere integrability for the weakly
  singular Volterra integral operator with kernel $(t - s)^{-(1 - \beta)}$.

## Source correspondence

* Section 2, $L^{p+}(0, T; \mathbb{R}^n)$ and $L^{p-}(0, T; \mathbb{R}^n)$:
  `MemLpPlus`, `MemLpMinus`.
* Section 2, triangular domain $\Delta$: `volterraSimplex`, `disjoint_diagonal_volterraSimplex`.
* Section 2, Lemma 2.1 (`\label{l1}`): `young_convolution_euclidean`,
  `young_convolution_euclidean_smul`.
* Section 2, Corollary 2.1 (`\label{c1}`, citing Corollary 2.2 of Lin–Yong):
  `singular_volterra_lp_bound`,
  `singular_volterra_lp_bound_smul`.
* Section 4, admissible control set $\mathscr{U}^p[0, T]$: `MemControlLp`.

## Formalization notes

None.
-/

public section

open scoped ENNReal Convolution

namespace Papers.arxiv_2306_11131

open MeasureTheory

section VariableExponentLp

section Basic

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

/-- Membership in the strict upper Lebesgue union $L^{p+}(\mu) = \bigcup_{r > p} L^r(\mu)$:
there exists a real exponent $r > p$ such that `f` belongs to $L^r(\mu)$. -/
def MemLpPlus (f : α → E) (p : ℝ) (μ : Measure α := by volume_tac) : Prop :=
  ∃ r > p, MemLp f (ENNReal.ofReal r) μ

theorem memLpPlus_def (f : α → E) (p : ℝ) (μ : Measure α) :
    MemLpPlus f p μ = ∃ r > p, MemLp f (ENNReal.ofReal r) μ := by rfl

@[simp, grind =]
theorem memLpPlus_iff {f : α → E} {p : ℝ} {μ : Measure α} :
    MemLpPlus f p μ ↔ ∃ r > p, MemLp f (ENNReal.ofReal r) μ := by rfl

/-- Membership in the strict lower Lebesgue intersection
$L^{p-}(\mu) = \bigcap_{1 \le r < p} L^r(\mu)$: for every real exponent $r \in [1, p)$, `f`
belongs to $L^r(\mu)$. -/
def MemLpMinus (f : α → E) (p : ℝ) (μ : Measure α := by volume_tac) : Prop :=
  ∀ r ∈ Set.Ico 1 p, MemLp f (ENNReal.ofReal r) μ

theorem memLpMinus_def (f : α → E) (p : ℝ) (μ : Measure α) :
    MemLpMinus f p μ = ∀ r ∈ Set.Ico 1 p, MemLp f (ENNReal.ofReal r) μ := by rfl

@[simp, grind =]
theorem memLpMinus_iff {f : α → E} {p : ℝ} {μ : Measure α} :
    MemLpMinus f p μ ↔ ∀ r ∈ Set.Ico 1 p, MemLp f (ENNReal.ofReal r) μ := by rfl

/-- Monotonicity of `MemLpPlus` in the exponent: if $p_1 \le p_2$ and $f \in L^{p_2+}(\mu)$, then
$f \in L^{p_1+}(\mu)$. -/
theorem MemLpPlus.mono_exponent {f : α → E} {p₁ p₂ : ℝ} {μ : Measure α}
    (hf : MemLpPlus f p₂ μ) (hp : p₁ ≤ p₂) :
    MemLpPlus f p₁ μ := by
  obtain ⟨r, hr, hfr⟩ := hf
  exact ⟨r, hp.trans_lt hr, hfr⟩

/-- On a finite measure space, membership in $L^{p+}(\mu)$ implies membership in $L^p(\mu)$. -/
theorem MemLpPlus.memLp {f : α → E} {p : ℝ} {μ : Measure α} [IsFiniteMeasure μ]
    (hf : MemLpPlus f p μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  obtain ⟨r, hr, hfr⟩ := hf
  exact hfr.mono_exponent (ENNReal.ofReal_le_ofReal hr.le)

/-- On a finite measure space, membership in $L^{p+}(\mu)$ implies membership in $L^{p-}(\mu)$. -/
theorem MemLpPlus.memLpMinus {f : α → E} {p : ℝ} {μ : Measure α} [IsFiniteMeasure μ]
    (hf : MemLpPlus f p μ) :
    MemLpMinus f p μ := by
  obtain ⟨s, hs, hfs⟩ := hf
  intro r hr
  exact hfs.mono_exponent (ENNReal.ofReal_le_ofReal (hr.2.le.trans hs.le))

end Basic

private lemma memLp_rpow_Ioo_iff {α δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    MemLp (fun x : ℝ ↦ x ^ α) (ENNReal.ofReal r) (volume.restrict (Set.Ioo 0 δ)) ↔
      -1 < α * r := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Ioo 0 δ) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl hx.1.ne'
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ α) (volume.restrict (Set.Ioo 0 δ)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  rw [← integrable_norm_rpow_iff hmeas hr0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  change IntegrableOn (fun x : ℝ ↦ ‖x ^ α‖ ^ r) (Set.Ioo 0 δ) volume ↔ -1 < α * r
  have hcongr : Set.EqOn (fun x : ℝ ↦ ‖x ^ α‖ ^ r) (fun x : ℝ ↦ x ^ (α * r)) (Set.Ioo 0 δ) := by
    intro x hx
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le]
  rw [integrableOn_congr_fun hcongr measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hδ]

/-- The singular power $x \mapsto x^{-1/2}$ on $(0, 1)$ belongs to $L^{2-}(0, 1)$. -/
theorem memLpMinus_rpow_neg_half_Ioo :
    MemLpMinus (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  intro r hr
  rw [memLp_rpow_Ioo_iff zero_lt_one ( zero_lt_one.trans_le hr.1 )]
  linarith [hr.2]

/-- The singular power $x \mapsto x^{-1/2}$ on $(0, 1)$ does not belong to $L^{2+}(0, 1)$,
separating $L^{2-}$ strictly from $L^{2+}$. -/
theorem not_memLpPlus_rpow_neg_half_Ioo :
    ¬ MemLpPlus (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  intro hf
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hmem := hf.memLp
  rw [memLp_rpow_Ioo_iff zero_lt_one two_pos] at hmem
  linarith

/-- The singular power $x \mapsto x^{-1/3}$ on $(0, 1)$ belongs to $L^{2+}(0, 1)$, witnessing
non-vacuity of `MemLpPlus` on an unbounded function. -/
theorem memLpPlus_rpow_neg_third_Ioo :
    MemLpPlus (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ))) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [memLpPlus_iff]
  refine ⟨5 / 2, by norm_num, ?_⟩
  rw [memLp_rpow_Ioo_iff zero_lt_one (by norm_num)]
  norm_num

end VariableExponentLp

section VolterraSimplex

/-- The strict lower-triangular Volterra simplex
$\Delta_T = \{(t, s) \in \mathbb{R}^2 \mid 0 \le s < t \le T\}$. -/
def volterraSimplex (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T}

theorem volterraSimplex_def (T : ℝ) :
    volterraSimplex T = {p | 0 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} := by rfl

@[simp, grind =]
theorem mem_volterraSimplex_iff {T t s : ℝ} :
    (t, s) ∈ volterraSimplex T ↔ 0 ≤ s ∧ s < t ∧ t ≤ T := by rfl

/-- The Volterra simplex $\Delta_T \subseteq \mathbb{R}^2$ is Borel measurable. -/
theorem measurableSet_volterraSimplex (T : ℝ) : MeasurableSet (volterraSimplex T) :=
  (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))

/-- The closed diagonal $\{(t, t) \mid t \in [0, T]\}$ is disjoint from `volterraSimplex T`. -/
theorem disjoint_diagonal_volterraSimplex (T : ℝ) :
    Disjoint {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ∈ Set.Icc 0 T} (volterraSimplex T) := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨t, s⟩ ⟨hts, -⟩ ⟨-, hlt, -⟩
  dsimp only at hts
  exact lt_irrefl _ (hts ▸ hlt)

end VolterraSimplex

section ControlSpace

/-- Membership of a trajectory $\upsilon : \mathbb{R} \to U$ in the admissible control space
$\mathscr{U}^p[0, T]$ relative to a basepoint $u_0 \in U$: $\upsilon$ is almost everywhere
measurable on $(0, T)$ and $t \mapsto \mathrm{dist}(\upsilon(t), u_0)$ belongs to $L^p(0, T)$. -/
def MemControlLp {U : Type*} [MetricSpace U] [MeasurableSpace U]
    (u₀ : U) (p T : ℝ) (υ : ℝ → U) : Prop :=
  AEMeasurable υ (volume.restrict (Set.Ioo 0 T)) ∧
    MemLp (fun t ↦ dist (υ t) u₀) (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 T))

theorem memControlLp_def {U : Type*} [MetricSpace U] [MeasurableSpace U]
    (u₀ : U) (p T : ℝ) (υ : ℝ → U) :
    MemControlLp u₀ p T υ =
      (AEMeasurable υ (volume.restrict (Set.Ioo 0 T)) ∧
        MemLp (fun t ↦ dist (υ t) u₀) (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 T))) := by
  rfl

@[simp, grind =]
theorem memControlLp_iff {U : Type*} [MetricSpace U] [MeasurableSpace U]
    {u₀ : U} {p T : ℝ} {υ : ℝ → U} :
    MemControlLp u₀ p T υ ↔
      AEMeasurable υ (volume.restrict (Set.Ioo 0 T)) ∧
        MemLp (fun t ↦ dist (υ t) u₀) (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 T)) := by
  rfl

/-- The constant control at $u_0$ belongs to `MemControlLp u₀ p T`. -/
theorem memControlLp_const {U : Type*} [MetricSpace U] [MeasurableSpace U]
    (u₀ : U) (p T : ℝ) :
    MemControlLp u₀ p T (fun _ ↦ u₀) :=
  ⟨aemeasurable_const, by simp [dist_self]⟩

/-- Basepoint independence of `MemControlLp`: if $U$ has measurable open sets, any admissible
control relative to $u_0$ is also admissible relative to any other basepoint $u_1 \in U$. -/
theorem MemControlLp.of_basepoint {U : Type*} [MetricSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace U] {u₀ u₁ : U} {p T : ℝ} {υ : ℝ → U}
    (hυ : MemControlLp u₀ p T υ) :
    MemControlLp u₁ p T υ := by
  refine ⟨hυ.1, ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hmeas : AEStronglyMeasurable (fun t ↦ dist (υ t) u₁) (volume.restrict (Set.Ioo 0 T)) :=
    ((continuous_id.dist continuous_const).measurable.comp_aemeasurable hυ.1).aestronglyMeasurable
  refine (hυ.2.add (memLp_const (dist u₀ u₁))).mono' hmeas ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact dist_triangle (υ t) u₀ u₁

end ControlSpace

section YoungAndVolterra

private lemma ofReal_inv_add_inv_eq {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / p + 1 = 1 / q + 1 / r) :
    (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal r)⁻¹ = 1 + (ENNReal.ofReal p)⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hr0,
    ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  congr 1
  simp only [one_div] at hpqr
  linarith

private lemma eLpNorm_eq_ofReal_integral_rpow {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : ℝ} (hs : 1 ≤ s)
    (hf : MemLp f (ENNReal.ofReal s) μ) :
    eLpNorm f (ENNReal.ofReal s) μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s)) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hs0.le, one_div]

private theorem memLp_and_integral_rpow_convolution_lsmul_le
    {G E : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : 1 / p + 1 = 1 / q + 1 / r)
    {f : G → ℝ} {g : G → E}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal r) μ) :
    MemLp (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) (ENNReal.ofReal p) μ ∧
      (∫ x, ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x‖ ^ p ∂μ) ^ (1 / p) ≤
        (∫ x, |f x| ^ q ∂μ) ^ (1 / q) * (∫ x, ‖g x‖ ^ r ∂μ) ^ (1 / r) := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have hexp := ofReal_inv_add_inv_eq hp hq hr hpqr
  have hle : eLpNorm (f ⋆[L, μ] g) (ENNReal.ofReal p) μ ≤
      eLpNorm f (ENNReal.ofReal q) μ * eLpNorm g (ENNReal.ofReal r) μ := by
    calc eLpNorm (f ⋆[L, μ] g) (ENNReal.ofReal p) μ
        ≤ ‖L‖ₑ * eLpNorm f (ENNReal.ofReal q) μ * eLpNorm g (ENNReal.ofReal r) μ :=
          eLpNorm_convolution_le_of_inv_add_inv_eq L (ENNReal.one_le_ofReal.mpr hq)
            (ENNReal.one_le_ofReal.mpr hr) hexp hf.aestronglyMeasurable hg.aestronglyMeasurable
      _ ≤ 1 * eLpNorm f (ENNReal.ofReal q) μ * eLpNorm g (ENNReal.ofReal r) μ := by
          gcongr
          exact ContinuousLinearMap.opENorm_lsmul_le
      _ = eLpNorm f (ENNReal.ofReal q) μ * eLpNorm g (ENNReal.ofReal r) μ := by rw [one_mul]
  have hmem : MemLp (f ⋆[L, μ] g) (ENNReal.ofReal p) μ := by
    rw [memLp_iff]
    exact hle.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)
  refine ⟨hmem, ?_⟩
  have hfq_nonneg : 0 ≤ (∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hgr_nonneg : 0 ≤ (∫ x, ‖g x‖ ^ r ∂μ) ^ (1 / r) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  rw [eLpNorm_eq_ofReal_integral_rpow hp hmem, eLpNorm_eq_ofReal_integral_rpow hq hf,
    eLpNorm_eq_ofReal_integral_rpow hr hg, ← ENNReal.ofReal_mul hfq_nonneg] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hfq_nonneg hgr_nonneg)).mp hle
  simpa only [Real.norm_eq_abs] using hreal

/-- Young's convolution inequality on $\mathbb{R}^n$ for a scalar kernel $f \in L^q(\mathbb{R}^n)$
acting by scalar multiplication on a vector-valued function $g \in L^r(\mathbb{R}^n, E)$ when
$p, q, r \ge 1$ satisfy $\frac{1}{p} + 1 = \frac{1}{q} + \frac{1}{r}$. -/
theorem young_convolution_euclidean_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / p + 1 = 1 / q + 1 / r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → E}
    (hf : MemLp f (ENNReal.ofReal q) volume) (hg : MemLp g (ENNReal.ofReal r) volume) :
    MemLp (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (ENNReal.ofReal p) volume ∧
      (∫ x, ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ^ p) ^ (1 / p) ≤
        (∫ x, |f x| ^ q) ^ (1 / q) * (∫ x, ‖g x‖ ^ r) ^ (1 / r) :=
  memLp_and_integral_rpow_convolution_lsmul_le hp hq hr hpqr hf hg

/-- Young's convolution inequality on $\mathbb{R}^n$ for scalar functions
$f \in L^q(\mathbb{R}^n)$ and $g \in L^r(\mathbb{R}^n)$ when $p, q, r \ge 1$ satisfy
$\frac{1}{p} + 1 = \frac{1}{q} + \frac{1}{r}$. -/
theorem young_convolution_euclidean {n : ℕ} {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / p + 1 = 1 / q + 1 / r) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) (hg : MemLp g (ENNReal.ofReal r) volume) :
    MemLp (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) (ENNReal.ofReal p) volume ∧
      (∫ x, |(f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x| ^ p) ^ (1 / p) ≤
        (∫ x, |f x| ^ q) ^ (1 / q) * (∫ x, |g x| ^ r) ^ (1 / r) := by
  have hmul : (ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      ContinuousLinearMap.lsmul ℝ ℝ := by
    ext
    simp
  rw [hmul]
  simpa only [Real.norm_eq_abs] using young_convolution_euclidean_smul hp hq hr hpqr hf hg

private lemma singular_kernel_indicator_smul_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {β a δ t : ℝ} (ht : t ∈ Set.Ioo a (a + δ)) (φ : ℝ → E) (s : ℝ) :
    (Set.Ioo 0 δ).indicator (fun u : ℝ ↦ u ^ (-(1 - β))) (t - s) •
        (Set.Ioo a (a + δ)).indicator φ s =
      (Set.Ioo a t).indicator (fun s ↦ (t - s) ^ (-(1 - β)) • φ s) s := by
  by_cases hs : s ∈ Set.Ioo a t
  · have hts : t - s ∈ Set.Ioo 0 δ := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
    have hsa : s ∈ Set.Ioo a (a + δ) := ⟨hs.1, hs.2.trans ht.2⟩
    simp [hs, hts, hsa]
  · rw [Set.indicator_of_notMem hs]
    by_cases hsa : s ≤ a
    · have hnot : s ∉ Set.Ioo a (a + δ) := fun h ↦ hsa.not_gt h.1
      simp [hnot]
    · have hts : t - s ∉ Set.Ioo 0 δ := by
        intro h
        exact hs ⟨ lt_of_not_ge hsa, sub_pos.mp h.1 ⟩
      simp [hts]

private lemma ae_lt_top_of_eLpNorm_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) (hmeas : AEMeasurable F μ)
    (heLp : eLpNorm F (ENNReal.ofReal p) μ < ⊤) :
    ∀ᵐ x ∂μ, F x < ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
    hmeas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at heLp
  simp only [eNorm_eq_self] at heLp
  have hlint : ∫⁻ x, F x ^ p ∂μ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at heLp
    exact lt_irrefl _ heLp
  filter_upwards [ae_lt_top' (hmeas.pow_const p) hlint] with x hx
  by_contra hFx
  rw [eq_top_iff.mpr (le_of_not_gt hFx), ENNReal.top_rpow_of_pos hp0] at hx
  exact lt_irrefl _ hx

/-- Weakly singular fractional Volterra $L^q \to L^p$ estimate for vector-valued functions: for
$\beta \in (0, 1)$, $1 \le r < \frac{1}{1 - \beta}$, $p, q \ge 1$ with
$\frac{1}{p} + 1 = \frac{1}{q} + \frac{1}{r}$, $0 < \delta \le b - a$, and
$\varphi \in L^q(a, b; E)$, the singular integral
$t \mapsto \int_a^t (t - s)^{-(1 - \beta)} \varphi(s)\,ds$ is integrable for almost every
$t \in (a, a + \delta)$, belongs to $L^p(a, a + \delta; E)$, and satisfies the explicit norm
bound with constant $\bigl(\frac{\delta^{1 - r(1 - \beta)}}{1 - r(1 - \beta)}\bigr)^{1/r}$. -/
theorem singular_volterra_lp_bound_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β p q r a b δ : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hr1 : 1 ≤ r) (hr2 : r < 1 / (1 - β))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 / p + 1 = 1 / q + 1 / r)
    (hδ0 : 0 < δ) (hδ : δ ≤ b - a) {φ : ℝ → E}
    (hφ : MemLp φ (ENNReal.ofReal q) (volume.restrict (Set.Ioo a b))) :
    (∀ᵐ t ∂volume.restrict (Set.Ioo a (a + δ)),
      IntegrableOn (fun s ↦ (t - s) ^ (-(1 - β)) • φ s) (Set.Ioo a t) volume) ∧
    MemLp (fun t ↦ ∫ s in Set.Ioo a t, (t - s) ^ (-(1 - β)) • φ s)
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo a (a + δ))) ∧
    (∫ t in Set.Ioo a (a + δ), ‖∫ s in Set.Ioo a t, (t - s) ^ (-(1 - β)) • φ s‖ ^ p) ^ (1 / p) ≤
      (δ ^ (1 - r * (1 - β)) / (1 - r * (1 - β))) ^ (1 / r) *
        (∫ s in Set.Ioo a b, ‖φ s‖ ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hrβ : r * (1 - β) < 1 := (lt_div_iff₀ (sub_pos.mpr hβ.2)).mp hr2
  have hexp : -1 < -(1 - β) * r := by linarith
  have hexp_pos : 0 < 1 - r * (1 - β) := by linarith
  let k : ℝ → ℝ := (Set.Ioo 0 δ).indicator fun u ↦ u ^ (-(1 - β))
  let φ₁ : ℝ → E := (Set.Ioo a (a + δ)).indicator φ
  have hk : MemLp k (ENNReal.ofReal r) volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
      memLp_rpow_Ioo_iff hδ0 hr0]
    exact hexp
  have hsub : Set.Ioo a (a + δ) ⊆ Set.Ioo a b :=
    Set.Ioo_subset_Ioo_right (by linarith)
  have hφ₁ : MemLp φ₁ (ENNReal.ofReal q) volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
    exact hφ.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hpqr' : 1 / p + 1 = 1 / r + 1 / q := hpqr.trans (add_comm _ _)
  obtain ⟨hconv_mem, hconv_le⟩ :=
    memLp_and_integral_rpow_convolution_lsmul_le hp hr1 hq hpqr' hk hφ₁
  have hae_int : ∀ᵐ t ∂volume.restrict (Set.Ioo a (a + δ)),
      IntegrableOn (fun s ↦ (t - s) ^ (-(1 - β)) • φ s) (Set.Ioo a t) volume := by
    let Lconv := ((fun u ↦ ‖k u‖ₑ) ⋆ₗ[volume] fun s ↦ ‖φ₁ s‖ₑ)
    have hLconv_meas : AEMeasurable Lconv volume :=
      aemeasurable_lconvolution hk.aestronglyMeasurable.eNorm hφ₁.aestronglyMeasurable.eNorm
    have hLconv_lt : eLpNorm Lconv (ENNReal.ofReal p) volume < ⊤ := by
      refine (eLpNorm_lconvolution_le (ENNReal.one_le_ofReal.mpr hr1)
        (ENNReal.one_le_ofReal.mpr hq) (ofReal_inv_add_inv_eq hp hr1 hq hpqr')
        hk.aestronglyMeasurable.eNorm hφ₁.aestronglyMeasurable.eNorm).trans_lt ?_
      rw [eLpNorm_eNorm k hk.aestronglyMeasurable, eLpNorm_eNorm φ₁ hφ₁.aestronglyMeasurable]
      exact ENNReal.mul_lt_top hk.eLpNorm_lt_top hφ₁.eLpNorm_lt_top
    have hae_vol : ∀ᵐ t ∂volume, Lconv t < ⊤ :=
      ae_lt_top_of_eLpNorm_lt_top hp hLconv_meas hLconv_lt
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_vol] with t ht hlt
    rw [← integrable_indicator_iff measurableSet_Ioo]
    have hfun : (Set.Ioo a t).indicator (fun s ↦ (t - s) ^ (-(1 - β)) • φ s) =
        fun s ↦ k (t - s) • φ₁ s := by
      ext s
      exact (singular_kernel_indicator_smul_eq ht φ s).symm
    rw [hfun]
    refine ⟨hk.aestronglyMeasurable.convolution_integrand_swap_snd
      (ContinuousLinearMap.lsmul ℝ ℝ) hφ₁.aestronglyMeasurable t, ?_⟩
    change ∫⁻ s, ‖k (t - s) • φ₁ s‖ₑ < ⊤
    have hlint_eq : (∫⁻ s, ‖k (t - s) • φ₁ s‖ₑ) = Lconv t := by
      simp_rw [eNorm_smul]
      rw [← lintegral_sub_left_eq_self (fun s ↦ ‖k (t - s)‖ₑ * ‖φ₁ s‖ₑ) t]
      refine lintegral_congr fun u ↦ ?_
      rw [sub_sub_cancel, sub_eq_neg_add]
    rwa [hlint_eq]
  have hconv_eq : ∀ t ∈ Set.Ioo a (a + δ),
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ₁) t =
        ∫ s in Set.Ioo a t, (t - s) ^ (-(1 - β)) • φ s := by
    intro t ht
    rw [convolution_lsmul_swap, ← integral_indicator measurableSet_Ioo]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦
      singular_kernel_indicator_smul_eq ht φ s)
  have hV_mem : MemLp (fun t ↦ ∫ s in Set.Ioo a t, (t - s) ^ (-(1 - β)) • φ s)
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo a (a + δ))) := by
    refine (hconv_mem.mono_measure Measure.restrict_le_self).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hconv_eq t ht
  have hk_int : ∫ u, |k u| ^ r = δ ^ (1 - r * (1 - β)) / (1 - r * (1 - β)) := by
    have hk_ind : (fun u ↦ |k u| ^ r) =
        (Set.Ioo 0 δ).indicator (fun u : ℝ ↦ u ^ (-(1 - β) * r)) := by
      ext u
      by_cases hu : u ∈ Set.Ioo 0 δ
      · simp only [k, Set.indicator_of_mem hu, abs_of_nonneg (Real.rpow_nonneg hu.1.le _),
          ← Real.rpow_mul hu.1.le]
      · simp [k, hu, Real.zero_rpow hr0.ne']
    rw [hk_ind, integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hδ0.le, integral_rpow (Or.inl hexp)]
    have hexp_eq : -(1 - β) * r + 1 = 1 - r * (1 - β) := by ring
    rw [hexp_eq, Real.zero_rpow hexp_pos.ne', sub_zero]
  have hφ₁_int : ∫ s, ‖φ₁ s‖ ^ q ≤ ∫ s in Set.Ioo a b, ‖φ s‖ ^ q := by
    have hφ₁_ind : (fun s ↦ ‖φ₁ s‖ ^ q) = (Set.Ioo a (a + δ)).indicator (fun s ↦ ‖φ s‖ ^ q) := by
      ext s
      by_cases hs : s ∈ Set.Ioo a (a + δ)
      · simp [φ₁, hs]
      · simp [φ₁, hs, Real.zero_rpow hq0.ne']
    rw [hφ₁_ind, integral_indicator measurableSet_Ioo]
    have hint_φ : IntegrableOn (fun s ↦ ‖φ s‖ ^ q) (Set.Ioo a b) volume := by
      rw [IntegrableOn]
      simpa [ENNReal.toReal_ofReal hq0.le] using
        hφ.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    exact setIntegral_mono_set hint_φ (Filter.Eventually.of_forall fun _ ↦ by positivity)
      hsub.eventuallySubset
  have hV_int : ∫ t in Set.Ioo a (a + δ), ‖∫ s in Set.Ioo a t, (t - s) ^ (-(1 - β)) • φ s‖ ^ p ≤
      ∫ t, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ₁) t‖ ^ p := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [← hconv_eq t ht]]
    have hint_conv : Integrable (fun t ↦
        ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ₁) t‖ ^ p) volume := by
      simpa [ENNReal.toReal_ofReal hp0.le] using
        hconv_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    exact setIntegral_le_integral hint_conv (Filter.Eventually.of_forall fun _ ↦ by positivity)
  refine ⟨hae_int, hV_mem, ?_⟩
  calc (∫ t in Set.Ioo a (a + δ), ‖∫ s in Set.Ioo a t, (t - s) ^ (-(1 - β)) • φ s‖ ^ p) ^ (1 / p)
      ≤ (∫ t, ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ₁) t‖ ^ p) ^ (1 / p) := by
        gcongr
    _ ≤ (∫ u, |k u| ^ r) ^ (1 / r) * (∫ s, ‖φ₁ s‖ ^ q) ^ (1 / q) := hconv_le
    _ ≤ (δ ^ (1 - r * (1 - β)) / (1 - r * (1 - β))) ^ (1 / r) *
          (∫ s in Set.Ioo a b, ‖φ s‖ ^ q) ^ (1 / q) := by
        rw [hk_int]
        gcongr

/-- Weakly singular fractional Volterra $L^q \to L^p$ estimate for real-valued functions: for
$\beta \in (0, 1)$, $1 \le r < \frac{1}{1 - \beta}$, $p, q \ge 1$ with
$\frac{1}{p} + 1 = \frac{1}{q} + \frac{1}{r}$, $0 < \delta \le b - a$, and
$\varphi \in L^q(a, b)$, the singular integral
$t \mapsto \int_a^t \frac{\varphi(s)}{(t - s)^{1 - \beta}}\,ds$ is integrable for almost every
$t \in (a, a + \delta)$, belongs to $L^p(a, a + \delta)$, and satisfies the norm estimate with
constant $\bigl(\frac{\delta^{1 - r(1 - \beta)}}{1 - r(1 - \beta)}\bigr)^{1/r}$. -/
theorem singular_volterra_lp_bound {β p q r a b δ : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) (hr1 : 1 ≤ r) (hr2 : r < 1 / (1 - β))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 / p + 1 = 1 / q + 1 / r)
    (hδ0 : 0 < δ) (hδ : δ ≤ b - a) {φ : ℝ → ℝ}
    (hφ : MemLp φ (ENNReal.ofReal q) (volume.restrict (Set.Ioo a b))) :
    (∀ᵐ t ∂volume.restrict (Set.Ioo a (a + δ)),
      IntegrableOn (fun s ↦ φ s / (t - s) ^ (1 - β)) (Set.Ioo a t) volume) ∧
    MemLp (fun t ↦ ∫ s in Set.Ioo a t, φ s / (t - s) ^ (1 - β))
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo a (a + δ))) ∧
    (∫ t in Set.Ioo a (a + δ), |∫ s in Set.Ioo a t, φ s / (t - s) ^ (1 - β)| ^ p) ^ (1 / p) ≤
      (δ ^ (1 - r * (1 - β)) / (1 - r * (1 - β))) ^ (1 / r) *
        (∫ s in Set.Ioo a b, |φ s| ^ q) ^ (1 / q) := by
  have hpt : ∀ t, Set.EqOn (fun s : ℝ ↦ (t - s) ^ (-(1 - β)) • φ s)
      (fun s : ℝ ↦ φ s / (t - s) ^ (1 - β)) (Set.Ioo a t) := by
    intro t s hs
    dsimp only
    rw [smul_eq_mul, Real.rpow_neg (sub_pos.mpr hs.2).le, inv_mul_eq_div]
  have hint_eq : ∀ t,
      (∫ s in Set.Ioo a t, (t - s) ^ (-(1 - β)) • φ s) =
        ∫ s in Set.Ioo a t, φ s / (t - s) ^ (1 - β) :=
    fun t ↦ setIntegral_congr_fun measurableSet_Ioo (hpt t)
  obtain ⟨hae, hmem, hbound⟩ :=
    singular_volterra_lp_bound_smul hβ hr1 hr2 hp hq hpqr hδ0 hδ hφ
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hae] with t ht
    exact ht.congr_fun (hpt t) measurableSet_Ioo
  · simpa only [hint_eq] using hmem
  · simpa only [hint_eq, Real.norm_eq_abs] using hbound

end YoungAndVolterra

end Papers.arxiv_2306_11131
