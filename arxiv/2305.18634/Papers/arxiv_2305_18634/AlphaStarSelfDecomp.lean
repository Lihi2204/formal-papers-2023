module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.InfinitelyDivisible
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.MomentsAndSelfDecomp

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Self-Decomposability and $\alpha$-Times Self-Decomposable Distributions

Formalization of self-decomposability (`eq: self dec`), the recursive classes $L_n$, and the
fractional decomposition and inclusion properties of $L_\alpha$ from Section 2
(`\label{sec: alpha times SD}`) of Grabchak and Zhang (`arXiv:2305.18634`) using standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2305.18634».IsSelfDecomposable`,
  `Papers.«arxiv-2305.18634».isSelfDecomposable_iff_charFun`:
  self-decomposability ($L_1$) and its characteristic-function characterization.
- `Papers.«arxiv-2305.18634».IsRecAlphaSelfDecomposable`:
  recursive class $L_n$ ($L_0 = \mathrm{ID}$).
- `Papers.«arxiv-2305.18634».isAlphaSelfDecomposable_decomp_of_one_lt`:
  fractional decomposition $L_\alpha \subset L_{\alpha-1}$ for $\alpha > 1$.
- `Papers.«arxiv-2305.18634».isAlphaSelfDecomposable_decomp_of_one`:
  decomposition of $L_1$ into $T_c \mu \ast \rho_c$ with $\rho_c \in \mathrm{ID}$.
- `Papers.«arxiv-2305.18634».isAlphaSelfDecomposable_isSelfDecomposable`:
  inclusion $L_\alpha \subset L_1$ for $\alpha \ge 1$.
- `Papers.«arxiv-2305.18634».isAlphaSelfDecomposable_of_nat_succ`:
  inclusion of $L_n$ into the recursive class `IsRecAlphaSelfDecomposable n` for $n \ge 1$.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 97–115 (`eq: self dec`, Definition 1).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-- A probability measure $\mu$ on $\mathbb{R}^d$ is self-decomposable ($L_1$) if for every
$c \in (0, 1)$ there exists a probability measure $\rho_c$ with $\mu = (T_c \mu) \ast \rho_c$
(`GrabchakZhangArXiv.tex` equation `eq: self dec`). -/
def IsSelfDecomposable {d : ℕ} (μ : Measure (Vec d)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ c ∈ Ioo (0 : ℝ) 1, ∃ ρ : Measure (Vec d), IsProbabilityMeasure ρ ∧ μ = (μ.map (c • ·)) ∗ ρ

/-- Definitional characterization of `IsSelfDecomposable`. -/
@[simp, grind =]
theorem isSelfDecomposable_iff {d : ℕ} {μ : Measure (Vec d)} :
    IsSelfDecomposable μ ↔
      IsProbabilityMeasure μ ∧
        ∀ c ∈ Ioo (0 : ℝ) 1, ∃ ρ : Measure (Vec d),
          IsProbabilityMeasure ρ ∧ μ = (μ.map (c • ·)) ∗ ρ :=
  Iff.rfl

/-- Characteristic-function characterization of self-decomposability
(`GrabchakZhangArXiv.tex` equation `eq: self dec`). -/
theorem isSelfDecomposable_iff_charFun {d : ℕ} {μ : Measure (Vec d)} :
    IsSelfDecomposable μ ↔
      IsProbabilityMeasure μ ∧
        ∀ c ∈ Ioo (0 : ℝ) 1, ∃ ρ : Measure (Vec d), IsProbabilityMeasure ρ ∧
          ∀ z : Vec d, charFun μ z = charFun μ (c • z) * charFun ρ z := by
  rw [isSelfDecomposable_iff]
  refine and_congr_right fun hμ ↦ forall₂_congr fun c _ ↦ exists_congr fun ρ ↦
    and_congr_right fun hρ ↦ ?_
  have _ : IsProbabilityMeasure (μ.map (c • ·)) := inferInstance
  constructor
  · intro heq z; conv_lhs => rw [heq]
    rw [charFun_conv, charFun_map_smul]
  · intro hchar; refine Measure.ext_of_charFun (funext fun z ↦ ?_)
    rw [hchar z, charFun_conv, charFun_map_smul]

/-- Recursive class $L_n$ (`GrabchakZhangArXiv.tex` lines 101–102): $L_0 = \mathrm{ID}$ and
$\mu \in L_{n+1}$ iff for every $c \in (0, 1)$ there is $\rho_c \in L_n$ with
$\mu = (T_c \mu) \ast \rho_c$. -/
def IsRecAlphaSelfDecomposable {d : ℕ} : ℕ → Measure (Vec d) → Prop
  | 0, μ => ProbabilityTheory.IsInfinitelyDivisible μ
  | n + 1, μ =>
      IsProbabilityMeasure μ ∧
        ∀ c ∈ Ioo (0 : ℝ) 1,
          ∃ ρ : Measure (Vec d), IsRecAlphaSelfDecomposable n ρ ∧ μ = (μ.map (c • ·)) ∗ ρ

/-- Base case $n = 0$ of `IsRecAlphaSelfDecomposable`: $L_0 = \mathrm{ID}$. -/
@[simp, grind =]
theorem isRecAlphaSelfDecomposable_zero {d : ℕ} (μ : Measure (Vec d)) :
    IsRecAlphaSelfDecomposable 0 μ ↔ ProbabilityTheory.IsInfinitelyDivisible μ := Iff.rfl

/-- Successor case $n + 1$ of `IsRecAlphaSelfDecomposable`. -/
@[simp, grind =]
theorem isRecAlphaSelfDecomposable_succ {d : ℕ} (n : ℕ) (μ : Measure (Vec d)) :
    IsRecAlphaSelfDecomposable (n + 1) μ ↔
      IsProbabilityMeasure μ ∧
        ∀ c ∈ Ioo (0 : ℝ) 1,
          ∃ ρ : Measure (Vec d), IsRecAlphaSelfDecomposable n ρ ∧ μ = (μ.map (c • ·)) ∗ ρ :=
  Iff.rfl

/-- Every distribution in $L_n$ is a probability measure. -/
theorem IsRecAlphaSelfDecomposable.isProbabilityMeasure {d : ℕ} {n : ℕ} {μ : Measure (Vec d)}
    (hμ : IsRecAlphaSelfDecomposable n μ) : IsProbabilityMeasure μ := by
  cases n with
  | zero => exact ProbabilityTheory.IsInfinitelyDivisible.isProbabilityMeasure hμ
  | succ _ => exact hμ.1

private lemma integrableOn_id_annulus_of_isLevyMeasure {d : ℕ} {M : Measure (Vec d)}
    (hM : ProbabilityTheory.IsLevyMeasure M) {c : ℝ} :
    IntegrableOn (fun x : Vec d ↦ x) {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹} M := by
  let S : Set (Vec d) := {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}
  have hS_sub : S ⊆ {x : Vec d | 1 ≤ ‖x‖} := fun _ hx ↦ hx.1.le
  have _ : IsFiniteMeasure (M.restrict {x : Vec d | 1 ≤ ‖x‖}) :=
    hM.isFiniteMeasure_restrict_norm_ge zero_lt_one
  have _ : IsFiniteMeasure (M.restrict S) := by
    refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (M.restrict {x : Vec d | 1 ≤ ‖x‖}) Set.univ)⟩
    simpa only [Measure.restrict_apply_univ] using measure_mono hS_sub
  refine Integrable.of_bound aestronglyMeasurable_id c⁻¹ ?_
  filter_upwards [ae_restrict_mem ((measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const))] with x hx
  exact hx.2

private lemma infDivDist_eq_map_smul_conv_of_levyMeasure_add {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) {M Mρ : Measure (Vec d)}
    (hM : ProbabilityTheory.IsLevyMeasure M) (hMρ : ProbabilityTheory.IsLevyMeasure Mρ)
    (b : Vec d) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hadd : Mρ + M.map (c • ·) = M) :
    let hAρ : ((1 - c ^ 2) • A).PosSemidef := hA.smul (by nlinarith)
    let bρ : Vec d := b - c • b - ∫ x in {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}, (c • x) ∂M
    infDivDist A hA M hM b =
      ((infDivDist A hA M hM b).map (c • ·)) ∗ infDivDist ((1 - c ^ 2) • A) hAρ Mρ hMρ bρ := by
  intro hAρ bρ
  let μ := infDivDist A hA M hM b
  let ρ := infDivDist ((1 - c ^ 2) • A) hAρ Mρ hMρ bρ
  have hsmul : Measurable (fun x : Vec d ↦ c • x) := measurable_const_smul c
  have _ : IsProbabilityMeasure (μ.map (c • ·)) := inferInstance
  refine Measure.ext_of_charFun (funext fun z ↦ ?_)
  rw [charFun_conv, charFun_map_smul, charFun_infDivDist, charFun_infDivDist, charFun_infDivDist,
    ← Complex.exp_add]
  congr 1
  simp only [infDivCgf_def]
  let K : Vec d → Vec d → ℂ := fun u x ↦
    Complex.exp ((⟪u, x⟫ : ℂ) * Complex.I) - 1 -
      ((({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ ⟪u, x⟫) x : ℝ) : ℂ) * Complex.I)
  have hint_z : Integrable (K z) M := by
    have he := ProbabilityTheory.integrable_levyKhintchineKernel hM z
    have hdiff : Integrable (fun x : Vec d ↦
        (((({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x - 1 / (1 + ‖x‖ ^ 2)) *
          ⟪x, z⟫ : ℝ) : ℂ) * Complex.I)) M := by
      have hm_ind : Measurable ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ))) :=
        measurable_const.indicator (measurableSet_le measurable_norm measurable_const)
      have hm_den : Measurable (fun x : Vec d ↦ (1 : ℝ) / (1 + ‖x‖ ^ 2)) :=
        measurable_const.div (measurable_const.add (measurable_norm.pow_const 2))
      have hm_in : Measurable (fun x : Vec d ↦ ⟪x, z⟫) :=
        (continuous_id.inner continuous_const).measurable
      have hmin := (hM.integrable_min_one_norm_sq.const_mul ‖z‖).mono'
        (((hm_ind.sub hm_den).mul hm_in).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by
          simp only [Pi.mul_apply, Pi.sub_apply]
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |{y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x -
              1 / (1 + ‖x‖ ^ 2)| * |⟪x, z⟫| ≤
              ‖({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x -
                1 / (1 + ‖x‖ ^ 2)) • x‖ * ‖z‖ := by
            rw [norm_smul, Real.norm_eq_abs, mul_assoc]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x z) (abs_nonneg _)
          have h2 : ‖({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x -
                1 / (1 + ‖x‖ ^ 2)) • x‖ ≤ min (1 : ℝ) (‖x‖ ^ 2) := by
            by_cases hx : ‖x‖ ≤ 1
            · rw [Set.indicator_of_mem (show x ∈ {y : Vec d | ‖y‖ ≤ 1} from hx),
                norm_smul, Real.norm_eq_abs]
              have hd : 0 < 1 + ‖x‖ ^ 2 := by positivity
              rw [one_sub_div hd.ne', add_sub_cancel_left, abs_of_nonneg (by positivity)]
              refine le_min ?_ ?_
              · rw [div_mul_eq_mul_div, div_le_one hd]; nlinarith [sq_nonneg ‖x‖, norm_nonneg x]
              · rw [div_mul_eq_mul_div, div_le_iff₀ hd]; nlinarith [sq_nonneg ‖x‖, norm_nonneg x]
            · push Not at hx
              rw [Set.indicator_of_notMem (show x ∉ {y : Vec d | ‖y‖ ≤ 1} from not_le.mpr hx),
                zero_sub, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs]
              have hd : 0 < 1 + ‖x‖ ^ 2 := by positivity
              rw [abs_of_pos (one_div_pos.mpr hd), one_div_mul_eq_div]
              refine le_min ?_ ?_
              · rw [div_le_one hd]; nlinarith [sq_nonneg (‖x‖ - 1)]
              · rw [div_le_iff₀ hd]; nlinarith [sq_nonneg ‖x‖]
          exact h1.trans (by nlinarith [norm_nonneg z]))
      exact hmin.ofReal.mul_const Complex.I
    refine (he.sub hdiff).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [ProbabilityTheory.levyKhintchineKernel_def]
    by_cases hx : ‖x‖ ≤ 1
    · simp only [K, Set.indicator_of_mem (show x ∈ {y : Vec d | ‖y‖ ≤ 1} from hx),
        real_inner_comm x z]; push_cast; ring
    · simp only [K, Set.indicator_of_notMem (show x ∉ {y : Vec d | ‖y‖ ≤ 1} from hx),
        real_inner_comm x z]; push_cast; ring
  have hint_Mρ : Integrable (K z) Mρ :=
    hint_z.mono_measure (by rw [← hadd]; exact Measure.le_add_right le_rfl)
  have hint_Mmap : Integrable (K z) (M.map (c • ·)) := hint_z.mono_measure <| by
    conv_rhs => rw [← hadd]
    exact Measure.le_add_left le_rfl
  have hsplit : ∫ x, K z x ∂M = (∫ x, K z x ∂Mρ) + ∫ x, K z x ∂(M.map (c • ·)) := by
    conv_lhs => rw [← hadd]
    exact integral_add_measure hint_Mρ hint_Mmap
  have hmap_int : ∫ w, K z w ∂(M.map (c • ·)) =
      (∫ x, K (c • z) x ∂M) -
        ((⟪∫ x in {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}, (c • x) ∂M, z⟫ : ℝ) : ℂ) * Complex.I := by
    have hm_Kz : AEStronglyMeasurable (K z) (M.map (c • ·)) := hint_Mmap.aestronglyMeasurable
    rw [integral_map hsmul.aemeasurable hm_Kz]
    have hint_ann : IntegrableOn (fun x : Vec d ↦ c • x) {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹} M :=
      (integrableOn_id_annulus_of_isLevyMeasure hM).smul c
    have hm_ann : MeasurableSet {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹} :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    have hint_ann' : Integrable ({x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}.indicator (fun x ↦ c • x)) M :=
      (integrable_indicator_iff hm_ann).mpr hint_ann
    have hint_ind_ann : Integrable (fun x : Vec d ↦
        (({x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}.indicator (fun x ↦ ⟪c • x, z⟫) x : ℝ) : ℂ) *
          Complex.I) M := by
      refine (((innerSL ℝ (E := Vec d) z).integrable_comp hint_ann').ofReal.mul_const
        Complex.I).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}
      · simp only [Set.indicator_of_mem hx, innerSL_apply_apply, real_inner_comm z (c • x)]; rfl
      · simp [Set.indicator_of_notMem hx]
    have hinner_ann :
        ⟪∫ x in {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}, (c • x) ∂M, z⟫ =
          ∫ x, {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}.indicator (fun x ↦ ⟪c • x, z⟫) x ∂M := by
      rw [real_inner_comm, ← integral_indicator hm_ann, ← innerSL_apply_apply (𝕜 := ℝ) z,
        ← (innerSL ℝ (E := Vec d) z).integral_comp_comm hint_ann']
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}
      · simp only [Set.indicator_of_mem hx, innerSL_apply_apply, real_inner_comm z (c • x)]
      · simp [Set.indicator_of_notMem hx]
    have hpt_K : ∀ x : Vec d, K z (c • x) = K (c • z) x -
        (({x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}.indicator
          (fun x ↦ ⟪c • x, z⟫) x : ℝ) : ℂ) * Complex.I := by
      intro x
      dsimp only [K]
      rw [real_inner_smul_left, real_inner_smul_right]
      by_cases hx1 : ‖x‖ ≤ 1
      · have hcx : ‖c • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0]; nlinarith
        have hnot : x ∉ {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹} := fun h ↦ not_lt_of_ge hx1 h.1
        simp [show x ∈ {y : Vec d | ‖y‖ ≤ 1} from hx1,
          show c • x ∈ {y : Vec d | ‖y‖ ≤ 1} from hcx, Set.indicator_of_notMem hnot]
      · push Not at hx1
        by_cases hcx : ‖c • x‖ ≤ 1
        · have hx_c : ‖x‖ ≤ c⁻¹ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, mul_comm, ← le_div_iff₀ hc0,
              one_div] at hcx
            exact hcx
          have hmem : x ∈ {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹} := ⟨hx1, hx_c⟩
          simp only [Set.indicator_of_mem (show c • x ∈ {y : Vec d | ‖y‖ ≤ 1} from hcx),
            Set.indicator_of_notMem (show x ∉ {y : Vec d | ‖y‖ ≤ 1} from not_le.mpr hx1),
            Set.indicator_of_mem hmem, real_inner_comm x z, real_inner_smul_left]
          push_cast; ring
        · have hnot : x ∉ {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹} := fun h ↦ hcx (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, mul_comm, ← le_div_iff₀ hc0, one_div]
            exact h.2)
          simp only [Set.indicator_of_notMem (show x ∉ {y : Vec d | ‖y‖ ≤ 1} from not_le.mpr hx1),
            Set.indicator_of_notMem (show c • x ∉ {y : Vec d | ‖y‖ ≤ 1} from hcx),
            Set.indicator_of_notMem hnot, Complex.ofReal_zero, zero_mul, sub_zero]
    have hint_Kcz : Integrable (K (c • z)) M := by
      have hint_comp := (integrable_map_measure hm_Kz hsmul.aemeasurable).mp hint_Mmap
      refine (hint_comp.add hint_ind_ann).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Pi.add_apply, Function.comp_apply, hpt_K x, sub_add_cancel]
    rw [hinner_ann, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_sub hint_Kcz hint_ind_ann]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt_K)
  change -((z.ofLp ⬝ᵥ A.mulVec z.ofLp : ℝ) : ℂ) + (⟪b, z⟫ : ℂ) * Complex.I + ∫ x, K z x ∂M =
    (-(((c • z).ofLp ⬝ᵥ A.mulVec (c • z).ofLp : ℝ) : ℂ) +
      (⟪b, c • z⟫ : ℂ) * Complex.I + ∫ x, K (c • z) x ∂M) +
    (-((z.ofLp ⬝ᵥ ((1 - c ^ 2) • A).mulVec z.ofLp : ℝ) : ℂ) +
      (⟪bρ, z⟫ : ℂ) * Complex.I + ∫ x, K z x ∂Mρ)
  have hquad1 : (c • z).ofLp ⬝ᵥ A.mulVec (c • z).ofLp = c ^ 2 * (z.ofLp ⬝ᵥ A.mulVec z.ofLp) := by
    simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
  have hquad2 : z.ofLp ⬝ᵥ ((1 - c ^ 2) • A).mulVec z.ofLp =
      (1 - c ^ 2) * (z.ofLp ⬝ᵥ A.mulVec z.ofLp) := by simp [Matrix.smul_mulVec, dotProduct_smul]
  have hb_eq : ⟪b, c • z⟫ + ⟪bρ, z⟫ =
      ⟪b, z⟫ - ⟪∫ x in {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}, (c • x) ∂M, z⟫ := by
    dsimp only [bρ]; simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right]; ring
  rw [hsplit, hmap_int, hquad1, hquad2]
  have hlin : (⟪b, c • z⟫ : ℂ) * Complex.I + (⟪bρ, z⟫ : ℂ) * Complex.I =
      (⟪b, z⟫ : ℂ) * Complex.I -
        ((⟪∫ x in {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}, (c • x) ∂M, z⟫ : ℝ) : ℂ) * Complex.I := by
    rw [← add_mul, ← Complex.ofReal_add, hb_eq, Complex.ofReal_sub, sub_mul]
  push_cast; linear_combination -hlin

private noncomputable def scaledTruncMeasure {d : ℕ} (a : ℝ) (ν : Measure (Vec d)) :
    Measure (Vec d) :=
  Measure.ofMeasurable
    (fun B _ ↦ ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) a, B.indicator 1 (Real.exp (-t) • y) ∂volume ∂ν)
    (by simp)
    (fun f hf hdisj ↦ by
      have hm_outer : ∀ i, Measurable (fun y : Vec d ↦ ∫⁻ t in Ioo (0 : ℝ) a,
          (f i).indicator 1 (Real.exp (-t) • y) ∂volume) := fun i ↦
        (measurable_const.indicator (((Real.measurable_exp.comp measurable_snd.neg).smul
          measurable_fst) (hf i))).lintegral_prod_right'
      have hinner : ∀ y : Vec d,
          (∫⁻ t in Ioo (0 : ℝ) a, (⋃ i, f i).indicator 1 (Real.exp (-t) • y) ∂volume) =
            ∑' i, ∫⁻ t in Ioo (0 : ℝ) a, (f i).indicator 1 (Real.exp (-t) • y) ∂volume := by
        intro y
        let s : ℕ → Set ℝ := fun i ↦ (fun t : ℝ ↦ Real.exp (-t) • y) ⁻¹' f i
        have hs_m : ∀ i, MeasurableSet (s i) := fun i ↦
          ((Real.measurable_exp.comp measurable_neg).smul_const y) (hf i)
        have hs_d : Pairwise (Function.onFun Disjoint s) := fun i j hij ↦ (hdisj hij).preimage _
        have h1 : (fun t : ℝ ↦ (⋃ i, f i).indicator (1 : Vec d → ℝ≥0∞) (Real.exp (-t) • y)) =
            (⋃ i, s i).indicator 1 := by
          ext t; by_cases ht : Real.exp (-t) • y ∈ ⋃ i, f i
          · have ht' : t ∈ ⋃ i, s i := by simpa [s] using ht
            simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
          · have ht' : t ∉ ⋃ i, s i := by simpa [s] using ht
            rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
        have h2 : ∀ i, (fun t : ℝ ↦ (f i).indicator (1 : Vec d → ℝ≥0∞) (Real.exp (-t) • y)) =
            (s i).indicator 1 := by
          intro i; ext t; by_cases ht : Real.exp (-t) • y ∈ f i <;> simp [s, ht]
        rw [h1, lintegral_indicator (MeasurableSet.iUnion hs_m), lintegral_iUnion hs_m hs_d]
        congr 1 with i
        rw [h2 i, lintegral_indicator (hs_m i)]
      simp_rw [hinner]
      exact lintegral_tsum fun i ↦ (hm_outer i).aemeasurable)

private lemma scaledTruncMeasure_apply {d : ℕ} (a : ℝ) (ν : Measure (Vec d))
    {B : Set (Vec d)} (hB : MeasurableSet B) :
    scaledTruncMeasure a ν B =
      ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) a, B.indicator 1 (Real.exp (-t) • y) ∂volume ∂ν :=
  Measure.ofMeasurable_apply B hB

private lemma lintegral_scaledTruncMeasure {d : ℕ} (a : ℝ) (ν : Measure (Vec d))
    {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂scaledTruncMeasure a ν =
      ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) a, f (Real.exp (-t) • y) ∂volume ∂ν := by
  have hsimple : ∀ s : SimpleFunc (Vec d) ℝ≥0∞,
      ∫⁻ x, s x ∂scaledTruncMeasure a ν =
        ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) a, s (Real.exp (-t) • y) ∂volume ∂ν := by
    intro s
    refine SimpleFunc.induction (fun c B hB ↦ ?_) (fun s₁ s₂ _ ih₁ ih₂ ↦ ?_) s
    · have hpw : ⇑(SimpleFunc.piecewise B hB (SimpleFunc.const (Vec d) c)
          (SimpleFunc.const (Vec d) 0)) = B.indicator fun _ ↦ c := by
        ext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [hpw, lintegral_indicator_const hB, scaledTruncMeasure_apply a ν hB]
      have hm_ind : Measurable (fun y : Vec d ↦ ∫⁻ t in Ioo (0 : ℝ) a,
          B.indicator 1 (Real.exp (-t) • y) ∂volume) :=
        (measurable_const.indicator (((Real.measurable_exp.comp measurable_snd.neg).smul
          measurable_fst) hB)).lintegral_prod_right'
      rw [← lintegral_const_mul c hm_ind]
      refine lintegral_congr fun y ↦ ?_
      have hm : Measurable (fun t : ℝ ↦ B.indicator (1 : Vec d → ℝ≥0∞) (Real.exp (-t) • y)) :=
        measurable_const.indicator
          (((Real.measurable_exp.comp measurable_neg).smul_const y) hB)
      rw [← lintegral_const_mul c hm]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      by_cases ht : Real.exp (-t) • y ∈ B <;> simp [ht]
    · simp only [FunLike.coe_add, Pi.add_apply]
      have hm1 : Measurable (fun y : Vec d ↦
          ∫⁻ t in Ioo (0 : ℝ) a, s₁ (Real.exp (-t) • y) ∂volume) :=
        (s₁.measurable.comp ((Real.measurable_exp.comp measurable_snd.neg).smul
          measurable_fst)).lintegral_prod_right'
      rw [lintegral_add_left s₁.measurable, ih₁, ih₂, ← lintegral_add_left hm1]
      exact lintegral_congr fun y ↦ (lintegral_add_left
        (s₁.measurable.comp ((Real.measurable_exp.comp measurable_neg).smul_const y)) _).symm
  let seq := SimpleFunc.eapprox f
  have hmono : Monotone seq := SimpleFunc.monotone_eapprox f
  have hsup : ∀ x, ⨆ n, (seq n x : ℝ≥0∞) = f x := SimpleFunc.iSup_eapprox_apply hf
  calc ∫⁻ x, f x ∂scaledTruncMeasure a ν
      = ⨆ n, ∫⁻ x, seq n x ∂scaledTruncMeasure a ν := by
        simp_rw [← hsup]
        exact lintegral_iSup (fun n ↦ (seq n).measurable) (fun _ _ h x ↦ hmono h x)
    _ = ⨆ n, ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) a, seq n (Real.exp (-t) • y) ∂volume ∂ν := by
        simp_rw [hsimple]
    _ = ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) a, f (Real.exp (-t) • y) ∂volume ∂ν := by
        have hm_y : ∀ n, Measurable (fun y : Vec d ↦
            ∫⁻ t in Ioo (0 : ℝ) a, seq n (Real.exp (-t) • y) ∂volume) := fun n ↦
          ((seq n).measurable.comp ((Real.measurable_exp.comp measurable_snd.neg).smul
            measurable_fst)).lintegral_prod_right'
        rw [← lintegral_iSup hm_y (fun _ _ h _ ↦ lintegral_mono fun _ ↦ hmono h _)]
        refine lintegral_congr fun y ↦ ?_
        have hm_t : ∀ n, Measurable (fun t : ℝ ↦ seq n (Real.exp (-t) • y)) := fun n ↦
          (seq n).measurable.comp ((Real.measurable_exp.comp measurable_neg).smul_const y)
        rw [← lintegral_iSup hm_t (fun _ _ h _ ↦ hmono h _)]
        exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hsup _

private lemma measure_gt_two_lt_top_of_isBDLM {d : ℕ} {α : ℝ} (hα : 0 < α)
    {ν : Measure (Vec d)} (hν : IsBDLM α ν) : ν {y : Vec d | 2 < ‖y‖} < ∞ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm2 : MeasurableSet {y : Vec d | 2 < ‖y‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hc : ENNReal.ofReal ((Real.log 2) ^ α) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hlog2 _)).ne'
  have hle : ENNReal.ofReal ((Real.log 2) ^ α) * ν {y : Vec d | 2 < ‖y‖} ≤
      ∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hm2 fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_rpow hlog2.le (Real.log_le_log (by norm_num) hy.le) hα.le
  rcases eq_or_ne (ν {y : Vec d | 2 < ‖y‖}) ⊤ with htop | hne
  · rw [htop, ENNReal.mul_top hc] at hle
    exact absurd (hle.trans_lt (ENNReal.add_lt_top.mp (isBDLM_iff.mp hν).2).2) (lt_irrefl ⊤)
  · exact lt_top_iff_ne_top.mpr hne

private lemma isBDLM_smul_scaledTruncMeasure {d : ℕ} {α c : ℝ} (hα : 1 < α)
    (hc0 : 0 < c) (hc1 : c < 1) {ν : Measure (Vec d)} (hν : IsBDLM α ν) :
    IsBDLM (α - 1) (ENNReal.ofReal (α - 1) • scaledTruncMeasure (-Real.log c) ν) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let a := -Real.log c
  let νc := ENNReal.ofReal (α - 1) • scaledTruncMeasure a ν
  have h0 : νc {0} = 0 := by
    rw [smul_apply, smul_eq_mul, scaledTruncMeasure_apply a ν (measurableSet_singleton 0)]
    have hm : Measurable (fun y : Vec d ↦ ∫⁻ t in Ioo (0 : ℝ) a,
        ({0} : Set (Vec d)).indicator 1 (Real.exp (-t) • y) ∂volume) :=
      (measurable_const.indicator (((Real.measurable_exp.comp measurable_snd.neg).smul
        measurable_fst) (measurableSet_singleton 0))).lintegral_prod_right'
    have hzero : ∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) a,
        ({0} : Set (Vec d)).indicator 1 (Real.exp (-t) • y) ∂volume ∂ν = 0 := by
      rw [lintegral_eq_zero_iff hm]
      have hae : ∀ᵐ y ∂ν, y ≠ 0 := by rw [ae_iff]; simpa using (isBDLM_iff.mp hν).1
      filter_upwards [hae] with y hy
      refine setLIntegral_eq_zero measurableSet_Ioo fun t _ ↦ ?_
      simp [smul_ne_zero (Real.exp_pos _).ne' hy]
    rw [hzero, mul_zero]
  have hm2_le : MeasurableSet {x : Vec d | ‖x‖ ≤ 2} :=
    measurableSet_le measurable_norm measurable_const
  have hm2_gt : MeasurableSet {x : Vec d | 2 < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hdisj2 : Disjoint {y : Vec d | ‖y‖ ≤ 2} {y : Vec d | 2 < ‖y‖} :=
    Set.disjoint_left.mpr fun _ (h1 : ‖_‖ ≤ 2) (h2 : 2 < ‖_‖) ↦ not_lt_of_ge h1 h2
  have hunion2 : {y : Vec d | ‖y‖ ≤ 2} ∪ {y : Vec d | 2 < ‖y‖} = Set.univ := by
    ext y; simp [le_or_gt]
  have hsmall : (∫⁻ x in {x : Vec d | ‖x‖ ≤ 2}, ENNReal.ofReal (‖x‖ ^ 2) ∂νc) < ∞ := by
    have hm_small : Measurable (fun x : Vec d ↦
        {x : Vec d | ‖x‖ ≤ 2}.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ 2)) x) :=
      (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const 2)).indicator hm2_le
    rw [← lintegral_indicator hm2_le, lintegral_smul_measure, smul_eq_mul,
      lintegral_scaledTruncMeasure a ν hm_small]
    have hsplit :
        (∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) a, {x : Vec d | ‖x‖ ≤ 2}.indicator
          (fun x ↦ ENNReal.ofReal (‖x‖ ^ 2)) (Real.exp (-t) • y) ∂volume ∂ν) =
          (∫⁻ y in {y : Vec d | ‖y‖ ≤ 2}, ∫⁻ t in Ioo (0 : ℝ) a,
            {x : Vec d | ‖x‖ ≤ 2}.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ 2))
              (Real.exp (-t) • y) ∂volume ∂ν) +
          (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ∫⁻ t in Ioo (0 : ℝ) a,
            {x : Vec d | ‖x‖ ≤ 2}.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ 2))
              (Real.exp (-t) • y) ∂volume ∂ν) := by
      rw [← lintegral_union hm2_gt hdisj2, hunion2, setLIntegral_univ]
    have hpart1 :
        (∫⁻ y in {y : Vec d | ‖y‖ ≤ 2}, ∫⁻ t in Ioo (0 : ℝ) a,
          {x : Vec d | ‖x‖ ≤ 2}.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ 2))
            (Real.exp (-t) • y) ∂volume ∂ν) < ∞ := by
      have ha_ne : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
      calc _ ≤ ∫⁻ y in {y : Vec d | ‖y‖ ≤ 2}, ENNReal.ofReal a * ENNReal.ofReal (‖y‖ ^ 2) ∂ν := by
            refine setLIntegral_mono' hm2_le fun y _ ↦ ?_
            calc ∫⁻ t in Ioo (0 : ℝ) a, {x : Vec d | ‖x‖ ≤ 2}.indicator
                  (fun x ↦ ENNReal.ofReal (‖x‖ ^ 2)) (Real.exp (-t) • y) ∂volume
                ≤ ∫⁻ _ in Ioo (0 : ℝ) a, ENNReal.ofReal (‖y‖ ^ 2) ∂volume := by
                  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
                  by_cases hmem : ‖Real.exp (-t) • y‖ ≤ 2
                  · rw [Set.indicator_of_mem (show Real.exp (-t) • y ∈ {x | ‖x‖ ≤ 2} from hmem)]
                    refine ENNReal.ofReal_le_ofReal ?_
                    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
                    have hexp1 : (Real.exp (-t)) ^ 2 ≤ 1 := by
                      have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
                      nlinarith [Real.exp_pos (-t)]
                    exact mul_le_of_le_one_left (sq_nonneg _) hexp1
                  · rw [Set.indicator_of_notMem (show Real.exp (-t) • y ∉ _ from hmem)]
                    exact zero_le
              _ = ENNReal.ofReal a * ENNReal.ofReal (‖y‖ ^ 2) := by
                  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
        _ = ENNReal.ofReal a * ∫⁻ y in {y : Vec d | ‖y‖ ≤ 2}, ENNReal.ofReal (‖y‖ ^ 2) ∂ν :=
            lintegral_const_mul' _ _ ha_ne
        _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ha_ne)
            (ENNReal.add_lt_top.mp (isBDLM_iff.mp hν).2).1
    have hpart2 :
        (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ∫⁻ t in Ioo (0 : ℝ) a,
          {x : Vec d | ‖x‖ ≤ 2}.indicator (fun x ↦ ENNReal.ofReal (‖x‖ ^ 2))
            (Real.exp (-t) • y) ∂volume ∂ν) < ∞ := by
      calc _ ≤ ∫⁻ _ in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal (4 * a) ∂ν := by
            refine setLIntegral_mono' hm2_gt fun y _ ↦ ?_
            calc ∫⁻ t in Ioo (0 : ℝ) a, {x : Vec d | ‖x‖ ≤ 2}.indicator
                  (fun x ↦ ENNReal.ofReal (‖x‖ ^ 2)) (Real.exp (-t) • y) ∂volume
                ≤ ∫⁻ _ in Ioo (0 : ℝ) a, ENNReal.ofReal 4 ∂volume := by
                  refine setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_
                  by_cases hmem : ‖Real.exp (-t) • y‖ ≤ 2
                  · rw [Set.indicator_of_mem (show Real.exp (-t) • y ∈ {x | ‖x‖ ≤ 2} from hmem)]
                    exact ENNReal.ofReal_le_ofReal
                      (by nlinarith [norm_nonneg (Real.exp (-t) • y)])
                  · simp [show Real.exp (-t) • y ∉ {x : Vec d | ‖x‖ ≤ 2} from hmem]
              _ = ENNReal.ofReal (4 * a) := by
                  rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
                    ← ENNReal.ofReal_mul (by norm_num), mul_comm]
        _ = ENNReal.ofReal (4 * a) * ν {y : Vec d | 2 < ‖y‖} := setLIntegral_const _ _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (measure_gt_two_lt_top_of_isBDLM hα_pos hν)
    rw [hsplit]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hpart1, hpart2⟩)
  have hlarge : (∫⁻ x in {x : Vec d | 2 < ‖x‖},
      ENNReal.ofReal ((Real.log ‖x‖) ^ (α - 1)) ∂νc) < ∞ := by
    have hm_large : Measurable (fun x : Vec d ↦ {x : Vec d | 2 < ‖x‖}.indicator
        (fun x ↦ ENNReal.ofReal ((Real.log ‖x‖) ^ (α - 1))) x) :=
      (ENNReal.measurable_ofReal.comp
        ((Real.measurable_log.comp measurable_norm).pow_const (α - 1))).indicator hm2_gt
    rw [← lintegral_indicator hm2_gt, lintegral_smul_measure, smul_eq_mul,
      lintegral_scaledTruncMeasure a ν hm_large]
    have hbound :
        (∫⁻ y, ∫⁻ t in Ioo (0 : ℝ) a, {x : Vec d | 2 < ‖x‖}.indicator
          (fun x ↦ ENNReal.ofReal ((Real.log ‖x‖) ^ (α - 1))) (Real.exp (-t) • y) ∂volume ∂ν) ≤
          ∫⁻ y in {y : Vec d | 2 < ‖y‖},
            ENNReal.ofReal a * ENNReal.ofReal (1 + (Real.log ‖y‖) ^ α) ∂ν := by
      rw [← setLIntegral_univ, ← hunion2, lintegral_union hm2_gt hdisj2]
      have hzero_le2 :
          (∫⁻ y in {y : Vec d | ‖y‖ ≤ 2}, ∫⁻ t in Ioo (0 : ℝ) a,
            {x : Vec d | 2 < ‖x‖}.indicator
              (fun x ↦ ENNReal.ofReal ((Real.log ‖x‖) ^ (α - 1)))
              (Real.exp (-t) • y) ∂volume ∂ν) = 0 := by
        refine setLIntegral_eq_zero hm2_le fun y (hy : ‖y‖ ≤ 2) ↦
          setLIntegral_eq_zero measurableSet_Ioo fun t ht ↦ ?_
        have hle2 : ‖Real.exp (-t) • y‖ ≤ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
          nlinarith [norm_nonneg y]
        exact Set.indicator_of_notMem (not_lt.mpr hle2) _
      rw [hzero_le2, zero_add]
      refine setLIntegral_mono' hm2_gt fun y (hy : 2 < ‖y‖) ↦ ?_
      calc ∫⁻ t in Ioo (0 : ℝ) a, {x : Vec d | 2 < ‖x‖}.indicator
            (fun x ↦ ENNReal.ofReal ((Real.log ‖x‖) ^ (α - 1))) (Real.exp (-t) • y) ∂volume
          ≤ ∫⁻ _ in Ioo (0 : ℝ) a, ENNReal.ofReal (1 + (Real.log ‖y‖) ^ α) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            by_cases hmem : 2 < ‖Real.exp (-t) • y‖
            · rw [Set.indicator_of_mem (show Real.exp (-t) • y ∈ {x | 2 < ‖x‖} from hmem)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hle_y : ‖Real.exp (-t) • y‖ ≤ ‖y‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                exact mul_le_of_le_one_left (norm_nonneg y)
                  (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le))
              have hlog_le : Real.log ‖Real.exp (-t) • y‖ ≤ Real.log ‖y‖ :=
                Real.log_le_log (by linarith) hle_y
              have hpow1 : (Real.log ‖Real.exp (-t) • y‖) ^ (α - 1) ≤
                  (Real.log ‖y‖) ^ (α - 1) :=
                Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_le hα1.le
              rcases le_total (Real.log ‖y‖) 1 with h1 | h1
              · exact hpow1.trans (le_trans (Real.rpow_le_one (Real.log_nonneg (by linarith)) h1
                  hα1.le) (le_add_of_nonneg_right
                  (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)))
              · have hpow2 : (Real.log ‖y‖) ^ (α - 1) ≤ (Real.log ‖y‖) ^ α :=
                  Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
                exact hpow1.trans (hpow2.trans (le_add_of_nonneg_left zero_le_one))
            · rw [Set.indicator_of_notMem (show Real.exp (-t) • y ∉ _ from hmem)]
              exact zero_le
        _ = ENNReal.ofReal a * ENNReal.ofReal (1 + (Real.log ‖y‖) ^ α) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    have ha_ne : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsum_fin : (∫⁻ y in {y : Vec d | 2 < ‖y‖},
        ENNReal.ofReal a * ENNReal.ofReal (1 + (Real.log ‖y‖) ^ α) ∂ν) < ∞ := by
      rw [lintegral_const_mul' _ _ ha_ne]
      have hle_add : (∫⁻ y in {y : Vec d | 2 < ‖y‖},
          ENNReal.ofReal (1 + (Real.log ‖y‖) ^ α) ∂ν) =
          ν {y : Vec d | 2 < ‖y‖} +
            ∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν := by
        rw [← one_mul (ν _), ← setLIntegral_const, ← lintegral_add_left measurable_const]
        refine setLIntegral_congr_fun hm2_gt fun y (hy : 2 < ‖y‖) ↦ ?_
        rw [ENNReal.ofReal_add zero_le_one
          (Real.rpow_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ ‖y‖)) _),
          ENNReal.ofReal_one]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ha_ne)
        (hle_add.le.trans_lt (ENNReal.add_lt_top.mpr ⟨measure_gt_two_lt_top_of_isBDLM hα_pos hν,
          (ENNReal.add_lt_top.mp (isBDLM_iff.mp hν).2).2⟩))
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hbound.trans_lt hsum_fin)
  exact isBDLM_iff.mpr ⟨h0, ENNReal.add_lt_top.mpr ⟨hsmall, hlarge⟩⟩

private lemma lintegral_Ioi_add_const (a : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi a, g s ∂volume = ∫⁻ r in Ioi (0 : ℝ), g (r + a) ∂volume := by
  have himg : (fun r : ℝ ↦ r + a) '' Ioi (0 : ℝ) = Ioi a := by
    ext s; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨r, hr, h⟩ ↦ by linarith, fun hs ↦ ⟨s - a, by linarith, by ring⟩⟩
  have hder : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x + a) 1 (Ioi 0) r :=
    fun r _ ↦ ((hasDerivAt_id r).add_const a).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ ↦ r + a) (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ add_right_cancel h
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj]; simp

private lemma bdlmMeasure_map_smul_add_eq {d : ℕ} {α c : ℝ} (hα : 1 < α)
    (hc0 : 0 < c) (hc1 : c < 1) (ν : Measure (Vec d)) :
    bdlmMeasure (α - 1) (ENNReal.ofReal (α - 1) • scaledTruncMeasure (-Real.log c) ν) +
      (bdlmMeasure α ν).map (c • ·) = bdlmMeasure α ν := by
  let a := -Real.log c
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hc0 hc1)
  have hexp_a : Real.exp (-a) = c := by dsimp [a]; rw [neg_neg, Real.exp_log hc0]
  ext B hB
  rw [add_apply, bdlmMeasure_eq_lintegral_exp (α - 1) _ hB,
    Measure.map_apply (measurable_const_smul c) hB,
    bdlmMeasure_eq_lintegral_exp α ν ((measurable_const_smul c) hB),
    bdlmMeasure_eq_lintegral_exp α ν hB]
  have hm_f : Measurable (fun x : Vec d ↦ ∫⁻ u in Ioi (0 : ℝ),
      B.indicator (fun _ ↦ ENNReal.ofReal (u ^ ((α - 1) - 1))) (Real.exp (-u) • x) ∂volume) :=
    ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const ((α - 1) - 1))).indicator
      (((Real.measurable_exp.comp measurable_snd.neg).smul
        measurable_fst) hB)).lintegral_prod_right'
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_scaledTruncMeasure a ν hm_f,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hleft_y : ∀ y : Vec d,
      (ENNReal.ofReal (α - 1) * ∫⁻ t in Ioo (0 : ℝ) a, ∫⁻ u in Ioi (0 : ℝ),
        B.indicator (fun _ ↦ ENNReal.ofReal (u ^ ((α - 1) - 1)))
          (Real.exp (-u) • (Real.exp (-t) • y)) ∂volume ∂volume) =
      ∫⁻ s in Ioi (0 : ℝ),
        B.indicator (fun _ ↦ ENNReal.ofReal (s ^ (α - 1) - (max (s - a) 0) ^ (α - 1)))
          (Real.exp (-s) • y) ∂volume := by
    intro y
    have hinner_t : ∀ t ∈ Ioo (0 : ℝ) a,
        (∫⁻ u in Ioi (0 : ℝ), B.indicator (fun _ ↦ ENNReal.ofReal (u ^ ((α - 1) - 1)))
          (Real.exp (-u) • (Real.exp (-t) • y)) ∂volume) =
        ∫⁻ s in Ioi (0 : ℝ), (Ioi t).indicator (fun s ↦
          B.indicator 1 (Real.exp (-s) • y) * ENNReal.ofReal ((s - t) ^ (α - 2))) s ∂volume := by
      intro t ht
      have hch :
          (∫⁻ u in Ioi (0 : ℝ), B.indicator (fun _ ↦ ENNReal.ofReal (u ^ ((α - 1) - 1)))
            (Real.exp (-u) • (Real.exp (-t) • y)) ∂volume) =
          ∫⁻ s in Ioi t, B.indicator (fun _ ↦ ENNReal.ofReal ((s - t) ^ (α - 2)))
            (Real.exp (-s) • y) ∂volume := by
        rw [lintegral_Ioi_add_const t]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        rw [add_sub_cancel_right, smul_smul, ← Real.exp_add, show -u + -t = -(u + t) by ring,
          show (α - 1) - 1 = α - 2 by ring]
      rw [hch, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs0 : 0 < s
      · by_cases hst : t < s
        · have h1 : B.indicator (fun _ ↦ ENNReal.ofReal ((s - t) ^ (α - 2))) (Real.exp (-s) • y) =
              B.indicator 1 (Real.exp (-s) • y) * ENNReal.ofReal ((s - t) ^ (α - 2)) := by
            by_cases hm : Real.exp (-s) • y ∈ B <;> simp [hm]
          simp [hs0, hst, h1]
        · simp [hs0, hst]
      · simp [hs0, show s ∉ Ioi t from fun h ↦ hs0 (ht.1.trans h)]
    have hstep1 :
        (∫⁻ t in Ioo (0 : ℝ) a, ∫⁻ u in Ioi (0 : ℝ),
          B.indicator (fun _ ↦ ENNReal.ofReal (u ^ ((α - 1) - 1)))
            (Real.exp (-u) • (Real.exp (-t) • y)) ∂volume ∂volume) =
        ∫⁻ t in Ioo (0 : ℝ) a, ∫⁻ s in Ioi (0 : ℝ),
          (Ioi t).indicator (fun s ↦
            B.indicator 1 (Real.exp (-s) • y) * ENNReal.ofReal ((s - t) ^ (α - 2))) s ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioo hinner_t
    have hm_prod : Measurable (fun p : ℝ × ℝ ↦ (Ioi p.1).indicator (fun s ↦
        B.indicator 1 (Real.exp (-s) • y) * ENNReal.ofReal ((s - p.1) ^ (α - 2))) p.2) := by
      have hs : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      have hfn : (fun p : ℝ × ℝ ↦ (Ioi p.1).indicator (fun s ↦
          B.indicator 1 (Real.exp (-s) • y) * ENNReal.ofReal ((s - p.1) ^ (α - 2))) p.2) =
          {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p : ℝ × ℝ ↦
            B.indicator 1 (Real.exp (-p.2) • y) * ENNReal.ofReal ((p.2 - p.1) ^ (α - 2))) := by
        ext ⟨t, s⟩; by_cases hts : t < s <;> simp [hts]
      rw [hfn]
      exact ((measurable_const.indicator
        (((Real.measurable_exp.comp measurable_snd.neg).smul_const y) hB)).mul
        (ENNReal.measurable_ofReal.comp
          ((measurable_snd.sub measurable_fst).pow_const (α - 2)))).indicator hs
    rw [hstep1, lintegral_lintegral_swap hm_prod.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := hs
    have hpull : (∫⁻ t in Ioo (0 : ℝ) a, (Ioi t).indicator (fun s ↦
          B.indicator 1 (Real.exp (-s) • y) * ENNReal.ofReal ((s - t) ^ (α - 2))) s ∂volume) =
        B.indicator 1 (Real.exp (-s) • y) *
          ∫⁻ t in Ioo (0 : ℝ) (min s a), ENNReal.ofReal ((s - t) ^ (α - 2)) ∂volume := by
      have hm_t : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((s - t) ^ (α - 2))) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const (α - 2))
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_const_mul _ (hm_t.indicator measurableSet_Ioo)]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht0a : t ∈ Ioo 0 a
      · by_cases hts : t < s
        · simp [ht0a, hts, (⟨ht0a.1, lt_min hts ht0a.2⟩ : t ∈ Ioo 0 (min s a))]
        · simp [ht0a, hts, show t ∉ Ioo 0 (min s a) from
            fun h ↦ hts (lt_of_lt_of_le h.2 (min_le_left _ _))]
      · simp [ht0a, show t ∉ Ioo 0 (min s a) from
          fun h ↦ ht0a ⟨h.1, lt_of_lt_of_le h.2 (min_le_right _ _)⟩]
    have hch_v : (∫⁻ t in Ioo (0 : ℝ) (min s a), ENNReal.ofReal ((s - t) ^ (α - 2)) ∂volume) =
        ∫⁻ v in Ioo (max (s - a) 0) s, ENNReal.ofReal (v ^ (α - 2)) ∂volume := by
      have himg : (fun t : ℝ ↦ s - t) '' Ioo (0 : ℝ) (min s a) = Ioo (max (s - a) 0) s := by
        ext v; simp only [mem_image, mem_Ioo, max_lt_iff]
        exact ⟨fun ⟨t, ⟨ht0, htmin⟩, h⟩ ↦
          ⟨⟨by linarith [min_le_right s a], by linarith [min_le_left s a]⟩, by linarith⟩,
          fun ⟨⟨hsa, hv0⟩, hvs⟩ ↦ ⟨s - v, ⟨by linarith, lt_min (by linarith) (by linarith)⟩,
            by ring⟩⟩
      have hder : ∀ t ∈ Ioo (0 : ℝ) (min s a),
          HasDerivWithinAt (fun x : ℝ ↦ s - x) (-1) (Ioo 0 (min s a)) t := fun t _ ↦
        ((hasDerivAt_const t s).sub (hasDerivAt_id t)).hasDerivWithinAt.congr_deriv (by ring)
      have hinj : InjOn (fun t : ℝ ↦ s - t) (Ioo (0 : ℝ) (min s a)) :=
        fun _ _ _ _ h ↦ by linarith
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hder hinj]
      simp
    have hval : ENNReal.ofReal (α - 1) *
        (∫⁻ v in Ioo (max (s - a) 0) s, ENNReal.ofReal (v ^ (α - 2)) ∂volume) =
        ENNReal.ofReal (s ^ (α - 1) - (max (s - a) 0) ^ (α - 1)) := by
      have hle : max (s - a) 0 ≤ s := max_le (by linarith) hs_pos.le
      have hint_0s : IntervalIntegrable (fun v : ℝ ↦ v ^ (α - 2)) volume 0 s :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 2)
      have hint_us : IntervalIntegrable (fun v : ℝ ↦ v ^ (α - 2)) volume (max (s - a) 0) s :=
        hint_0s.mono_set (uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨le_max_right (s - a) 0, hle⟩)) Set.right_mem_uIcc)
      have hint_on : IntegrableOn (fun v : ℝ ↦ v ^ (α - 2)) (Ioo (max (s - a) 0) s) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp hint_us
      have heq_int : (∫ v in Ioo (max (s - a) 0) s, v ^ (α - 2)) =
          (s ^ (α - 1) - (max (s - a) 0) ^ (α - 1)) / (α - 1) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 2)),
          show α - 2 + 1 = α - 1 by ring]
      have hnn_int : ∀ v ∈ Ioo (max (s - a) 0) s, 0 ≤ v ^ (α - 2) := fun v hv ↦
        Real.rpow_nonneg ((le_max_right (s - a) 0).trans hv.1.le) _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
          (ae_restrict_of_forall_mem measurableSet_Ioo hnn_int),
        heq_int, ← ENNReal.ofReal_mul (sub_pos.mpr hα).le,
        mul_div_cancel₀ _ (sub_pos.mpr hα).ne']
    rw [hpull, hch_v, ← mul_assoc, mul_comm (ENNReal.ofReal (α - 1)), mul_assoc, hval]
    by_cases hm : Real.exp (-s) • y ∈ B <;> simp [hm]
  have hright_y : ∀ y : Vec d,
      (∫⁻ r in Ioi (0 : ℝ), ((fun x : Vec d ↦ c • x) ⁻¹' B).indicator
        (fun _ ↦ ENNReal.ofReal (r ^ (α - 1))) (Real.exp (-r) • y) ∂volume) =
      ∫⁻ s in Ioi a, B.indicator (fun _ ↦ ENNReal.ofReal ((s - a) ^ (α - 1)))
        (Real.exp (-s) • y) ∂volume := by
    intro y
    rw [lintegral_Ioi_add_const a]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [add_sub_cancel_right, neg_add, Real.exp_add, mul_smul, hexp_a,
      smul_comm (Real.exp (-r)) c y]
    by_cases hm : c • (Real.exp (-r) • y) ∈ B <;> simp [hm]
  have hm_L : Measurable (fun y : Vec d ↦ ∫⁻ s in Ioi (0 : ℝ),
      B.indicator (fun _ ↦ ENNReal.ofReal (s ^ (α - 1) - (max (s - a) 0) ^ (α - 1)))
        (Real.exp (-s) • y) ∂volume) :=
    ((ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const (α - 1)).sub
      (((measurable_snd.sub measurable_const).max measurable_const).pow_const (α - 1)))).indicator
      (((Real.measurable_exp.comp measurable_snd.neg).smul
        measurable_fst) hB)).lintegral_prod_right'
  simp_rw [hleft_y, hright_y]
  rw [← lintegral_add_left hm_L]
  refine lintegral_congr fun y ↦ ?_
  have hm_Ls : Measurable (fun s : ℝ ↦
      B.indicator (fun _ ↦ ENNReal.ofReal (s ^ (α - 1) - (max (s - a) 0) ^ (α - 1)))
        (Real.exp (-s) • y)) :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const (α - 1)).sub
      (((measurable_id.sub measurable_const).max measurable_const).pow_const (α - 1)))).indicator
      (((Real.measurable_exp.comp measurable_neg).smul_const y) hB)
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left (hm_Ls.indicator measurableSet_Ioi)]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs0 : 0 < s
  · simp only [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs0)]
    by_cases hsa : a < s
    · simp only [Set.indicator_of_mem (show s ∈ Ioi a from hsa)]
      by_cases hm : Real.exp (-s) • y ∈ B
      · simp only [Set.indicator_of_mem hm, max_eq_left (sub_nonneg.mpr hsa.le)]
        have hsub_le : (s - a) ^ (α - 1) ≤ s ^ (α - 1) :=
          Real.rpow_le_rpow (sub_nonneg.mpr hsa.le) (by linarith) (sub_pos.mpr hα).le
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hsub_le)
          (Real.rpow_nonneg (sub_nonneg.mpr hsa.le) _), sub_add_cancel]
      · simp [hm]
    · simp only [Set.indicator_of_notMem (show s ∉ Ioi a from hsa), add_zero]
      by_cases hm : Real.exp (-s) • y ∈ B
      · simp [hm, max_eq_right (sub_nonpos.mpr (not_lt.mp hsa)),
          Real.zero_rpow (sub_pos.mpr hα).ne']
      · simp [hm]
  · have hnot_a : s ∉ Ioi a := fun h ↦ hs0 (ha.trans h)
    simp only [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs0),
      Set.indicator_of_notMem hnot_a, add_zero]

/-- Fractional self-decomposability (`GrabchakZhangArXiv.tex` lines 103–115):
for $\alpha > 1$, every $\mu \in L_\alpha$ decomposes for each $c \in (0, 1)$ as
$\mu = (T_c \mu) \ast \rho_c$ with $\rho_c \in L_{\alpha - 1}$. -/
theorem isAlphaSelfDecomposable_decomp_of_one_lt {d : ℕ} {α : ℝ} (hα : 1 < α)
    {μ : Measure (Vec d)} (hμ : IsAlphaSelfDecomposable α μ) :
    ∀ c ∈ Ioo (0 : ℝ) 1, ∃ ρ : Measure (Vec d),
      IsAlphaSelfDecomposable (α - 1) ρ ∧ μ = (μ.map (c • ·)) ∗ ρ := by
  obtain ⟨_, A, hA, b, ν, hν, hM, rfl⟩ := (isAlphaSelfDecomposable_iff).mp hμ
  intro c ⟨hc0, hc1⟩
  let νc := ENNReal.ofReal (α - 1) • scaledTruncMeasure (-Real.log c) ν
  have hνc : IsBDLM (α - 1) νc := isBDLM_smul_scaledTruncMeasure hα hc0 hc1 hν
  have hMc := isLevyMeasure_bdlmMeasure (sub_pos.mpr hα) hνc
  have hadd := bdlmMeasure_map_smul_add_eq hα hc0 hc1 ν
  let Aρ := (1 - c ^ 2) • A
  have hAρ : Aρ.PosSemidef := hA.smul (by nlinarith)
  let bρ := b - c • b - ∫ x in {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}, (c • x) ∂(bdlmMeasure α ν)
  refine ⟨infDivDist Aρ hAρ (bdlmMeasure (α - 1) νc) hMc bρ,
    (isAlphaSelfDecomposable_iff).mpr ⟨sub_pos.mpr hα, Aρ, hAρ, bρ, νc, hνc, hMc, rfl⟩,
    infDivDist_eq_map_smul_conv_of_levyMeasure_add hA hM hMc b hc0 hc1 hadd⟩

/-- For $\alpha = 1$, every $\mu \in L_1$ is self-decomposable, with residual factor $\rho_c$
infinitely divisible. -/
theorem isAlphaSelfDecomposable_decomp_of_one {d : ℕ} {μ : Measure (Vec d)}
    (hμ : IsAlphaSelfDecomposable 1 μ) :
    IsSelfDecomposable μ ∧ ∀ c ∈ Ioo (0 : ℝ) 1, ∃ ρ : Measure (Vec d),
      ProbabilityTheory.IsInfinitelyDivisible ρ ∧ μ = (μ.map (c • ·)) ∗ ρ := by
  obtain ⟨_, A, hA, b, ν, _, hM, rfl⟩ := (isAlphaSelfDecomposable_iff).mp hμ
  have hfact : ∀ c ∈ Ioo (0 : ℝ) 1, ∃ ρ : Measure (Vec d),
      ProbabilityTheory.IsInfinitelyDivisible ρ ∧
        infDivDist A hA (bdlmMeasure 1 ν) hM b =
          ((infDivDist A hA (bdlmMeasure 1 ν) hM b).map (c • ·)) ∗ ρ := by
    intro c ⟨hc0, hc1⟩
    let a := -Real.log c
    have ha : 0 < a := neg_pos.mpr (Real.log_neg hc0 hc1)
    have hexp_a : Real.exp (-a) = c := by dsimp [a]; rw [neg_neg, Real.exp_log hc0]
    let Mc := scaledTruncMeasure a ν
    have hadd : Mc + (bdlmMeasure 1 ν).map (c • ·) = bdlmMeasure 1 ν := by
      ext B hB
      rw [add_apply, scaledTruncMeasure_apply a ν hB,
        Measure.map_apply (measurable_const_smul c) hB,
        bdlmMeasure_eq_lintegral_exp 1 ν ((measurable_const_smul c) hB),
        bdlmMeasure_eq_lintegral_exp 1 ν hB]
      have hright_y : ∀ y : Vec d,
          (∫⁻ r in Ioi (0 : ℝ), ((fun x : Vec d ↦ c • x) ⁻¹' B).indicator
            (fun _ ↦ ENNReal.ofReal (r ^ ((1 : ℝ) - 1))) (Real.exp (-r) • y) ∂volume) =
          ∫⁻ s in Ioi a, B.indicator 1 (Real.exp (-s) • y) ∂volume := by
        intro y; rw [lintegral_Ioi_add_const a]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [sub_self, Real.rpow_zero, ENNReal.ofReal_one, neg_add, Real.exp_add, mul_smul, hexp_a,
          smul_comm (Real.exp (-r)) c y]
        by_cases hm : c • (Real.exp (-r) • y) ∈ B <;> simp [hm]
      have hm_L : Measurable (fun y : Vec d ↦ ∫⁻ s in Ioo (0 : ℝ) a,
          B.indicator 1 (Real.exp (-s) • y) ∂volume) :=
        (measurable_const.indicator (((Real.measurable_exp.comp measurable_snd.neg).smul
          measurable_fst) hB)).lintegral_prod_right'
      simp_rw [hright_y]
      rw [← lintegral_add_left hm_L]
      refine lintegral_congr fun y ↦ ?_
      have hdisj : Disjoint (Ioo (0 : ℝ) a) (Ioi a) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.2.le ht2
      have hae : (Ioo (0 : ℝ) a ∪ Ioi a : Set ℝ) =ᵐ[volume] Ioi (0 : ℝ) := by
        have hdiff1 : (Ioi (0 : ℝ) \ (Ioo 0 a ∪ Ioi a)) ⊆ {a} := by
          intro x ⟨hx0, hnot⟩
          simp only [mem_union, mem_Ioo, mem_Ioi, not_or, not_and, not_lt] at hnot
          exact le_antisymm (hnot.2) (hnot.1 hx0)
        have hdiff2 : ((Ioo (0 : ℝ) a ∪ Ioi a) \ Ioi 0) = ∅ := by
          ext x; simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioi]
          exact ⟨fun ⟨h, h0⟩ ↦ h.elim (fun h1 ↦ h0 h1.1) (fun h1 ↦ h0 (ha.trans h1)), False.elim⟩
        exact ae_eq_set.mpr
          ⟨by simp [hdiff2], measure_mono_null hdiff1 (measure_singleton a)⟩
      rw [← setLIntegral_congr hae, lintegral_union measurableSet_Ioi hdisj]
      refine congrArg₂ (· + ·)
        (setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
          by_cases hm : Real.exp (-t) • y ∈ B <;> simp [hm])
        (setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
          by_cases hm : Real.exp (-s) • y ∈ B <;> simp [hm])
    have hMc_levy : ProbabilityTheory.IsLevyMeasure Mc := by
      have hle : Mc ≤ bdlmMeasure 1 ν := by rw [← hadd]; exact Measure.le_add_right le_rfl
      rw [ProbabilityTheory.isLevyMeasure_iff]
      refine ⟨le_antisymm ((hle {0}).trans_eq hM.measure_singleton_zero) bot_le,
        (lintegral_mono' hle le_rfl).trans_lt
          (by simpa using (ProbabilityTheory.isLevyMeasure_iff.mp hM).2)⟩
    let Aρ := (1 - c ^ 2) • A
    have hAρ : Aρ.PosSemidef := hA.smul (by nlinarith)
    let bρ := b - c • b - ∫ x in {x : Vec d | 1 < ‖x‖ ∧ ‖x‖ ≤ c⁻¹}, (c • x) ∂(bdlmMeasure 1 ν)
    refine ⟨infDivDist Aρ hAρ Mc hMc_levy bρ, ?_,
      infDivDist_eq_map_smul_conv_of_levyMeasure_add hA hM hMc_levy b hc0 hc1 hadd⟩
    rw [infDivDist_def]
    exact ProbabilityTheory.isInfinitelyDivisible_levyKhintchineSemigroup _ 1
  exact ⟨⟨inferInstance, fun c hc ↦
    let ⟨ρ, hρ, heq⟩ := hfact c hc; ⟨ρ, hρ.isProbabilityMeasure, heq⟩⟩, hfact⟩

/-- Every $\alpha$-times self-decomposable distribution with $\alpha \ge 1$ is
self-decomposable. -/
theorem isAlphaSelfDecomposable_isSelfDecomposable {d : ℕ} {α : ℝ} (hα : 1 ≤ α)
    {μ : Measure (Vec d)} (hμ : IsAlphaSelfDecomposable α μ) : IsSelfDecomposable μ := by
  rcases eq_or_lt_of_le hα with rfl | hgt
  · exact (isAlphaSelfDecomposable_decomp_of_one hμ).1
  · obtain ⟨_, A, hA, b, ν, hν, hM, rfl⟩ := (isAlphaSelfDecomposable_iff).mp hμ
    refine (isSelfDecomposable_iff).mpr ⟨inferInstance, fun c hc ↦ ?_⟩
    obtain ⟨ρ, hρ, heq⟩ := isAlphaSelfDecomposable_decomp_of_one_lt hgt
      ((isAlphaSelfDecomposable_iff).mpr ⟨zero_lt_one.trans hgt, A, hA, b, ν, hν, hM, rfl⟩) c hc
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (isAlphaSelfDecomposable_iff).mp hρ
    exact ⟨_, inferInstance, heq⟩

/-- For any positive integer $n \ge 1$, every distribution in $L_n$ belongs to the recursive
class `IsRecAlphaSelfDecomposable n`. -/
theorem isAlphaSelfDecomposable_of_nat_succ {d : ℕ} :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {μ : Measure (Vec d)},
      IsAlphaSelfDecomposable (n : ℝ) μ → IsRecAlphaSelfDecomposable n μ
  | 0, hn, _, _ => absurd hn (by norm_num)
  | 1, _, μ, hμ => by
    have h1 := (isAlphaSelfDecomposable_decomp_of_one (by simpa using hμ)).2
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (isAlphaSelfDecomposable_iff).mp hμ
    exact (isRecAlphaSelfDecomposable_succ 0 _).mpr ⟨inferInstance, fun c hc ↦ h1 c hc⟩
  | n + 2, _, μ, hμ => by
    have hgt : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hprob : IsProbabilityMeasure μ := by
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (isAlphaSelfDecomposable_iff).mp hμ; infer_instance
    refine (isRecAlphaSelfDecomposable_succ (n + 1) μ).mpr ⟨hprob, fun c hc ↦ ?_⟩
    obtain ⟨ρ, hρ, heq⟩ := isAlphaSelfDecomposable_decomp_of_one_lt hgt hμ c hc
    have hsub : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub] at hρ; exact ⟨ρ, isAlphaSelfDecomposable_of_nat_succ (by omega) hρ, heq⟩

end

end Papers.arxiv_2305_18634
