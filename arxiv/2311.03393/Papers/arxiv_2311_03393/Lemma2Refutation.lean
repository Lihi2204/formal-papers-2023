module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Chia Michael Yeh, Yan Zheng, Menghai
   Pan, Huiyuan Chen, Zhongfang Zhuang, Junpeng Wang, Liang Wang, Wei Zhang, Jeff M. Phillips,
   Eamonn Keogh, "Sketching Multidimensional Time Series for Fast Discord Mining",
   arXiv:2311.03393v3, https://arxiv.org/abs/2311.03393. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2311_03393.Defs
public import Papers.arxiv_2311_03393.PeriodicNoise
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutations of Lemma 2 (`lem:noise`) and Joint Non-Vacuity

This module proves formal standard-Lean-axioms refutations of Lemma 2 (`lem:noise`,
`main.tex:753-813`, summarized at `main.tex:422`) and of its diagonal fourth-moment proof step
(`main.tex:781-787`) in Yeh et al. (`arXiv:2311.03393v3`), together with an unconditional
non-degenerate joint witness for all standing hypotheses.

## Main results

* `Papers.arxiv_2311_03393.lemma_noise_fourth_moment_step_counterexample`: refutes the diagonal
  independence step `𝔼[Δ(t)² Δ(t')²] = 𝔼[Δ(t)²] 𝔼[Δ(t')²]` and claimed bound
  `Var[‖Δ‖²] ≤ 4 m⁴ η⁴` (`main.tex:781-787`).
* `Papers.arxiv_2311_03393.lemma_noise_refutation`: refutation of Lemma 2 (`lem:noise`,
  `main.tex:753-755`) under all standing hypotheses of `EtaPeriodicModel` (`d = 1`, `k = 1`,
  `P = 1`, `m = 2`, `η = 1`, `n_train = 15`, `n_test = 4`, mutually independent i.i.d. mean-`0`
  variance-`1` noise), showing both exact and sketched detection probabilities fall strictly below
  `1 - d n_test / 2 ^ (n_train / P)`.
* `Papers.arxiv_2311_03393.lemma_noise_sketched_bounded_refutation`: second refutation of
  Lemma 2 (`main.tex:422, 753-755`) under bounded `±1` Rademacher noise (`d = 6`, `k = 1`, `P = 1`,
  `m = 1`, `η = 1`, `n_train = 45`, `n_test = 2`), showing that even without heavy tails, the
  `d`-independent threshold `2 η m` fails in the sketched series `R^{(g)}` due to collision noise.
* `Papers.arxiv_2311_03393.standing_hypotheses_nonvacuous`: unconditional non-degenerate joint
  standing-hypothesis witness (`d = 4`, `k = 2`, `m = 2`, `P = 2`, `n_train = 6`, `n_test = 4`,
  `η = 1`).
-/

public section

namespace Papers.arxiv_2311_03393

open Finset MeasureTheory ProbabilityTheory Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Discrete Measures and Product-Space Helpers -/

section DiscreteMeasures

/-- Symmetric 3-point discrete probability measure on `{-10, 0, +10}` with weights
`(1/200, 99/100, 1/200)`, having mean `0` and variance `1`. -/
private noncomputable def threePointMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 200) • Measure.dirac (-10 : ℝ) +
    ENNReal.ofReal (99 / 100) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 / 200) • Measure.dirac (10 : ℝ)

private theorem threePointMeasure_univ : threePointMeasure Set.univ = 1 := by
  simp only [threePointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem isProb_threePoint : IsProbabilityMeasure threePointMeasure :=
  ⟨threePointMeasure_univ⟩

private theorem integral_threePoint (f : ℝ → ℝ) :
    ∫ x, f x ∂threePointMeasure =
      (1 / 200 : ℝ) * f (-10) + (99 / 100 : ℝ) * f 0 + (1 / 200 : ℝ) * f 10 := by
  have hsmul : ∀ (r a : ℝ), Integrable f (ENNReal.ofReal r • Measure.dirac a) := fun r a ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [threePointMeasure,
    integral_add_measure ((hsmul _ _).add_measure (hsmul _ _)) (hsmul _ _),
    integral_add_measure (hsmul _ _) (hsmul _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 200),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 99 / 100)]

private theorem memLp_id_threePoint : MemLp (id : ℝ → ℝ) 2 threePointMeasure := by
  let _ : IsProbabilityMeasure threePointMeasure := isProb_threePoint
  refine memLp_of_bounded (a := -10) (b := 10) ?_ aemeasurable_id.aestronglyMeasurable 2
  rw [ae_iff]
  simp only [Set.mem_Icc, id_eq, threePointMeasure, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply,
    Set.mem_ofPred_eq, not_and_or, not_le]
  norm_num

private theorem integral_id_threePoint : ∫ x, x ∂threePointMeasure = 0 := by
  simpa using integral_threePoint (fun x ↦ x)

private theorem variance_id_threePoint : Var[(id : ℝ → ℝ); threePointMeasure] = 1 := by
  rw [variance_eq_integral aemeasurable_id]
  simp only [id_eq]
  rw [integral_id_threePoint]
  simp only [sub_zero, integral_threePoint]
  norm_num

private theorem threePointMeasure_singleton_zero :
    threePointMeasure ({0} : Set ℝ) = ENNReal.ofReal (99 / 100) := by
  simp only [threePointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff]
  norm_num

private theorem threePointMeasure_singleton_ten :
    threePointMeasure ({10} : Set ℝ) = ENNReal.ofReal (1 / 200) := by
  simp only [threePointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff]
  norm_num

private theorem threePointMeasure_support :
    threePointMeasure ({(-10 : ℝ), 0, 10} : Set ℝ) = 1 := by
  simp only [threePointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply, Set.indicator_apply, Set.mem_insert_iff,
    Set.mem_singleton_iff, true_or, or_true, ↓reduceIte, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Symmetric Rademacher probability measure on `{-1, +1}` with weights `(1/2, 1/2)`, mean `0`,
and variance `1`. -/
private noncomputable def rademacherMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)

private theorem rademacherMeasure_univ : rademacherMeasure Set.univ = 1 := by
  simp only [rademacherMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem isProb_rademacher : IsProbabilityMeasure rademacherMeasure :=
  ⟨rademacherMeasure_univ⟩

private theorem integral_rademacher (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherMeasure = (1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1 := by
  have hsmul : ∀ (r a : ℝ), Integrable f (ENNReal.ofReal r • Measure.dirac a) := fun r a ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [rademacherMeasure, integral_add_measure (hsmul _ _) (hsmul _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem memLp_id_rademacher : MemLp (id : ℝ → ℝ) 2 rademacherMeasure := by
  let _ : IsProbabilityMeasure rademacherMeasure := isProb_rademacher
  refine memLp_of_bounded (a := -1) (b := 1) ?_ aemeasurable_id.aestronglyMeasurable 2
  rw [ae_iff]
  simp only [Set.mem_Icc, id_eq, rademacherMeasure, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply,
    Set.mem_ofPred_eq, not_and_or, not_le]
  norm_num

private theorem integral_id_rademacher : ∫ x, x ∂rademacherMeasure = 0 := by
  simpa using integral_rademacher (fun x ↦ x)

private theorem variance_id_rademacher : Var[(id : ℝ → ℝ); rademacherMeasure] = 1 := by
  rw [variance_eq_integral aemeasurable_id]
  simp only [id_eq]
  rw [integral_id_rademacher]
  simp only [sub_zero, integral_rademacher]
  norm_num

private theorem rademacherMeasure_singleton_of_sq_eq_one {c : ℝ} (hc : c ^ 2 = 1) :
    rademacherMeasure ({c} : Set ℝ) = ENNReal.ofReal (1 / 2) := by
  rcases sq_eq_one_iff.mp hc with rfl | rfl <;>
  · simp only [rademacherMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff]
    norm_num

private theorem integral_map_eval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} {f : Ω → ℝ} (hmp : MeasurePreserving f μ ν)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (f ω) ∂μ = ∫ x, g x ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

private theorem variance_const_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : ℝ) : Var[fun _ : Ω ↦ c; μ] = 0 := by
  rw [variance_eq_integral aemeasurable_const, integral_const, probReal_univ, one_smul]
  simp

private theorem ennreal_one_sub_ofReal_lt {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    1 - ENNReal.ofReal b < ENNReal.ofReal (1 - a) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

private theorem clampRad_of_sq_eq_one {c : ℝ} (hc : c ^ 2 = 1) :
    (if c = 1 then (1 : ℝ) else -1) = c := by
  rcases sq_eq_one_iff.mp hc with rfl | rfl <;> norm_num

/-- Coordinate evaluation preserves `MemLp`, integral, and variance under a product measure. -/
private theorem memLp_eval_pi {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (i : ι) (hmem : MemLp (id : ℝ → ℝ) 2 (ν i)) :
    MemLp (fun ω : ι → ℝ ↦ ω i) 2 (Measure.pi ν) :=
  hmem.comp_measurePreserving (measurePreserving_eval ν i)

private theorem integral_eval_pi {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (i : ι) :
    ∫ ω : ι → ℝ, ω i ∂Measure.pi ν = ∫ x, x ∂ν i :=
  integral_map_eval (measurePreserving_eval ν i) measurable_id

private theorem variance_eval_pi {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (i : ι) :
    Var[fun ω : ι → ℝ ↦ ω i; Measure.pi ν] = Var[(id : ℝ → ℝ); ν i] := by
  have hmp := measurePreserving_eval ν i
  have hm : AEMeasurable (fun ω : ι → ℝ ↦ ω i) (Measure.pi ν) :=
    (measurable_pi_apply i).aemeasurable
  rw [variance_eq_integral hm, variance_eq_integral aemeasurable_id, integral_eval_pi]
  simp only [id_eq]
  exact integral_map_eval hmp ((measurable_id.sub measurable_const).pow_const 2)

/-- Nested product measure `Measure.pi (fun a ↦ Measure.pi (fun b ↦ ν a b))` has mutually
independent coordinates `(b, a) ↦ (fun ω ↦ ω a b)`. -/
private theorem iIndepFun_pi_pi {A B : Type*} [Fintype A] [Fintype B]
    (ν : A → B → Measure ℝ) [∀ a b, IsProbabilityMeasure (ν a b)] :
    iIndepFun (fun idx : B × A ↦ fun ω : A → B → ℝ ↦ ω idx.2 idx.1)
      (Measure.pi fun a ↦ Measure.pi fun b ↦ ν a b) := by
  classical
  let μ : Measure (A → B → ℝ) := Measure.pi fun a ↦ Measure.pi fun b ↦ ν a b
  rw [iIndepFun_iff]
  intro s f' hmeas
  choose U hU_meas hU_eq using fun (p : B × A) (hp : p ∈ s) ↦ hmeas p hp
  have hinter :
      (⋂ p ∈ s, f' p) =
        Set.pi Set.univ fun a : A ↦
          Set.pi Set.univ fun b : B ↦
            if hp : (b, a) ∈ s then U (b, a) hp else Set.univ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hω a b
      split_ifs with hp
      · have hmem := hω (b, a) hp
        rw [← hU_eq (b, a) hp] at hmem
        exact hmem
      · trivial
    · intro hω ⟨b, a⟩ hp
      rw [← hU_eq (b, a) hp, Set.mem_preimage]
      have hmem := hω a b
      simpa only [hp, ↓reduceDIte] using hmem
  have heval : ∀ (p : B × A) (hp : p ∈ s), μ (f' p) = ν p.2 p.1 (U p hp) := by
    intro p hp
    have hmp : MeasurePreserving (fun ω : A → B → ℝ ↦ ω p.2 p.1) μ (ν p.2 p.1) :=
      (measurePreserving_eval (fun b ↦ ν p.2 b) p.1).comp
        (measurePreserving_eval (fun a ↦ Measure.pi fun b ↦ ν a b) p.2)
    rw [← hU_eq p hp, hmp.measure_preimage (hU_meas p hp).nullMeasurableSet]
  rw [hinter]
  change (Measure.pi fun a ↦ Measure.pi fun b ↦ ν a b) _ = _
  rw [Measure.pi_pi]
  have hinner : ∀ a : A,
      (Measure.pi fun b ↦ ν a b)
        (Set.pi Set.univ fun b : B ↦ if hp : (b, a) ∈ s then U (b, a) hp else Set.univ) =
      ∏ b : B, if hp : (b, a) ∈ s then ν a b (U (b, a) hp) else 1 := by
    intro a
    rw [Measure.pi_pi]
    refine prod_congr rfl fun b _ ↦ ?_
    split_ifs
    · rfl
    · exact measure_univ
  simp only [hinner]
  have hswap :
      (∏ a : A, ∏ b : B, if hp : (b, a) ∈ s then ν a b (U (b, a) hp) else 1) =
        ∏ p : B × A, if hp : p ∈ s then ν p.2 p.1 (U p hp) else 1 :=
    (Fintype.prod_prod_type_right
      (fun p : B × A ↦ if hp : p ∈ s then ν p.2 p.1 (U p hp) else 1)).symm
  rw [hswap, ← prod_filter_mul_prod_filter_not univ (· ∈ s)]
  have hf1 : univ.filter (· ∈ s) = s := by ext p; simp
  have h2 : ∏ p ∈ univ.filter (· ∉ s), (if hp : p ∈ s then ν p.2 p.1 (U p hp) else 1) = 1 :=
    prod_eq_one fun p hp ↦ by
      have hnot : p ∉ s := (mem_filter.mp hp).2
      simp [hnot]
  rw [hf1, h2, mul_one]
  refine prod_congr rfl fun p hp ↦ ?_
  simp only [hp, ↓reduceDIte]
  exact (heval p hp).symm

end DiscreteMeasures

/-! ### Refutations of Lemma 2 (`lem:noise`, `main.tex:753-813`) & Fourth-Moment Step -/

section Refutations

/-- **Counterexample to the diagonal fourth-moment step in the proof of Lemma 2**
(`main.tex:781-787`): for `m = 1`, `η = 1`, and a zero-mean variance-`1` random variable `Δ`, the
proof writes `∑_{t,t'} E[Δ(t)² Δ(t')²] = ∑_{t,t'} E[Δ(t)²] E[Δ(t')²]` and concludes
`Var[‖Δ‖²] ≤ 4 m⁴ η⁴`. On `threePointMeasure` (`{-10, 0, +10}` with weights `1/200, 99/100, 1/200`),
`E[Δ] = 0` and `Var[Δ] = 1`, yet `E[Δ⁴] = 100 ≠ 1 = (E[Δ²])²` and `Var[Δ²] = 99 > 4`. -/
theorem lemma_noise_fourth_moment_step_counterexample :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      MemLp (id : ℝ → ℝ) 2 μ ∧
      (∫ x, x ∂μ) = 0 ∧
      Var[(id : ℝ → ℝ); μ] = 1 ∧
      (∫ x, x ^ 4 ∂μ) ≠ (∫ x, x ^ 2 ∂μ) ^ 2 ∧
      4 * (1 : ℝ) ^ 4 * (1 : ℝ) ^ 4 < Var[fun x : ℝ ↦ x ^ 2; μ] := by
  refine ⟨threePointMeasure, isProb_threePoint, memLp_id_threePoint,
    integral_id_threePoint, variance_id_threePoint, ?_, ?_⟩
  · simp only [integral_threePoint]
    norm_num
  · have hm : AEMeasurable (fun x : ℝ ↦ x ^ 2) threePointMeasure :=
      (measurable_id.pow_const 2).aemeasurable
    rw [variance_eq_integral hm]
    simp only [integral_threePoint]
    norm_num

/-- **Refutation of Lemma 2 (`lem:noise`, `main.tex:753-755`, summary at `main.tex:422`)**:
under **all** standing and local hypotheses of the `η`-periodic model (`d = 1`, `k = 1`, joint
period `P = 1`, subsequence length `m = 2`, noise scale `η = 1`, `n_train = 15`, `n_test = 4`,
mutually independent i.i.d. mean-`0` variance-`1` noise across every training and non-discord test
coordinate), with a single discord subsequence at index `0` whose 1NN Euclidean distance exceeds
`2 η m = 4` on **every** realization, the probability that index `0` is detected as the discord —
both in the exact time series and in the Count-Sketch projection for every sign `s(0) ∈ {-1, +1}` —
is strictly smaller than the claimed bound `1 - d n_test / 2 ^ (n_train / P) = 1 - 4 / 2¹⁵`. -/
theorem lemma_noise_refutation :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (M : EtaPeriodicModel μ 1 15 4 1 1),
      (∀ t : Fin 4, M.isNormalTest 0 t = true ↔ 2 ≤ t.1) ∧
      (∀ ω : Ω,
        2 * (1 : ℝ) * (2 : ℕ) <
          oneNNDistEuclid (by omega : 2 ≤ 15)
            (multiSubsequence (by omega : 2 ≤ 4) (M.testSeries ω) 0 0) (M.trainSeries ω 0)) ∧
      μ {ω | IsTimeSeriesDiscordEuclid (by omega : 2 ≤ 15) (by omega : 2 ≤ 4)
          (M.trainSeries ω 0) (M.testSeries ω 0) 0} <
        ENNReal.ofReal (1 - ((1 : ℕ) * (4 : ℕ) : ℝ) / (2 : ℝ) ^ (15 / 1)) ∧
      (∀ (h : Fin 1 → Fin 1) (s : Fin 1 → ℝ), s 0 ^ 2 = 1 →
        μ {ω | IsSketchedDiscordTime euclideanDist (by omega : 2 ≤ 15) (by omega : 2 ≤ 4)
            h s (M.trainSeries ω) (M.testSeries ω) 0 0} <
          ENNReal.ofReal (1 - ((1 : ℕ) * (4 : ℕ) : ℝ) / (2 : ℝ) ^ (15 / 1))) := by
  classical
  let _ : IsProbabilityMeasure threePointMeasure := isProb_threePoint
  let I := Fin 1 × (Fin 15 ⊕ Fin 4)
  let ν : I → Measure ℝ := fun idx ↦
    match idx.2 with
    | Sum.inl _ => threePointMeasure
    | Sum.inr t =>
      if t.1 = 0 then Measure.dirac (5 : ℝ)
      else if t.1 = 1 then Measure.dirac (0 : ℝ)
      else threePointMeasure
  have _ : ∀ idx : I, IsProbabilityMeasure (ν idx) := by
    intro ⟨j, s⟩
    cases s with
    | inl t => exact isProb_threePoint
    | inr t =>
      dsimp only [ν]
      split_ifs
      · infer_instance
      · infer_instance
      · exact isProb_threePoint
  let μ : Measure (I → ℝ) := Measure.pi ν
  have hmem_nu : ∀ idx : I, MemLp (id : ℝ → ℝ) 2 (ν idx) := by
    intro ⟨j, s⟩
    cases s with
    | inl t => exact memLp_id_threePoint
    | inr t =>
      dsimp only [ν]
      split_ifs
      · exact memLp_of_bounded (a := 5) (b := 5)
          (by rw [ae_iff]; simp [Measure.dirac_apply]) aemeasurable_id.aestronglyMeasurable 2
      · exact memLp_of_bounded (a := 0) (b := 0)
          (by rw [ae_iff]; simp [Measure.dirac_apply]) aemeasurable_id.aestronglyMeasurable 2
      · exact memLp_id_threePoint
  have htrain_ae : ∀ (j : Fin 1) (t : Fin 15),
      (fun ω : I → ℝ ↦
        if ω (j, Sum.inl t) = -10 ∨ ω (j, Sum.inl t) = 0 ∨ ω (j, Sum.inl t) = 10
        then ω (j, Sum.inl t) else 0) =ᵐ[μ] (fun ω ↦ ω (j, Sum.inl t)) := by
    intro j t
    have hmp := measurePreserving_eval ν (j, Sum.inl t)
    have hset : μ {ω | ¬(ω (j, Sum.inl t) = -10 ∨ ω (j, Sum.inl t) = 0 ∨
        ω (j, Sum.inl t) = 10)} = 0 := by
      have hpre : {ω : I → ℝ | ¬(ω (j, Sum.inl t) = -10 ∨ ω (j, Sum.inl t) = 0 ∨
          ω (j, Sum.inl t) = 10)} =
          (Function.eval (j, Sum.inl t)) ⁻¹' ({(-10 : ℝ), 0, 10} : Set ℝ)ᶜ := by
        ext ω; simp [Set.mem_insert_iff]
      have hmset : MeasurableSet ({(-10 : ℝ), 0, 10} : Set ℝ) :=
        (measurableSet_singleton _).union
          ((measurableSet_singleton _).union (measurableSet_singleton _))
      rw [hpre, hmp.measure_preimage hmset.compl.nullMeasurableSet,
        measure_compl hmset (measure_ne_top _ _)]
      change threePointMeasure Set.univ - threePointMeasure _ = 0
      rw [threePointMeasure_univ, threePointMeasure_support, tsub_self]
    filter_upwards [compl_mem_ae_iff.mpr hset] with ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hω
    simp only [hω, ↓reduceIte]
  let M' : EtaPeriodicModel μ 1 15 4 1 1 :=
    { periodPos := by omega
      etaNonneg := by norm_num
      dimPeriod := fun _ ↦ 1
      dimMult := fun _ ↦ 1
      dimPeriodPos := fun _ ↦ by omega
      dimMultPos := fun _ ↦ by omega
      jointPeriodEq := fun _ ↦ by omega
      baseline := fun _ _ ↦ 0
      baselinePeriodic := fun _ _ ↦ rfl
      train := fun j t ω ↦
        if ω (j, Sum.inl t) = -10 ∨ ω (j, Sum.inl t) = 0 ∨ ω (j, Sum.inl t) = 10
        then ω (j, Sum.inl t) else 0
      test := fun j t ω ↦
        if t.1 = 0 then 5 else if t.1 = 1 then 0 else ω (j, Sum.inr t)
      isNormalTest := fun _ t ↦ decide (2 ≤ t.1)
      trainMemLp := fun j t ↦
        (memLp_eval_pi ν (j, Sum.inl t) (hmem_nu (j, Sum.inl t))).ae_eq (htrain_ae j t).symm
      testMemLp := fun j t ↦ by
        by_cases h0 : t.1 = 0
        · simp only [h0, ↓reduceIte]; exact memLp_const 5
        · by_cases h1 : t.1 = 1
          · simp only [h1, ↓reduceIte]; exact memLp_const 0
          · simp only [h0, h1, ↓reduceIte]
            exact memLp_eval_pi ν (j, Sum.inr t) (hmem_nu (j, Sum.inr t))
      trainMean := fun j t ↦ by
        rw [integral_congr_ae (htrain_ae j t), integral_eval_pi ν (j, Sum.inl t)]
        exact integral_id_threePoint
      testMean := fun j t ht ↦ by
        simp only [decide_eq_true_eq] at ht
        have h0 : t.1 ≠ 0 := by omega
        have h1 : t.1 ≠ 1 := by omega
        simp only [h0, h1, ↓reduceIte]
        rw [integral_eval_pi ν (j, Sum.inr t)]
        simp only [ν, h0, h1, ↓reduceIte]
        exact integral_id_threePoint
      trainVarLe := fun j t ↦ by
        rw [variance_congr (htrain_ae j t), variance_eval_pi ν (j, Sum.inl t)]
        change Var[(id : ℝ → ℝ); threePointMeasure] ≤ 1 ^ 2
        rw [variance_id_threePoint]
        norm_num
      testVarLe := fun j t ↦ by
        by_cases h0 : t.1 = 0
        · simp only [h0, ↓reduceIte, variance_const_zero]; norm_num
        · by_cases h1 : t.1 = 1
          · simp only [h1, ↓reduceIte, variance_const_zero]; norm_num
          · simp only [h0, h1, ↓reduceIte]
            rw [variance_eval_pi ν (j, Sum.inr t)]
            simp only [ν, h0, h1, ↓reduceIte]
            rw [variance_id_threePoint]
            norm_num
      coordIndep := by
        let φ : I → ℝ → ℝ := fun idx x ↦
          match idx.2 with
          | Sum.inl _ => if x = -10 ∨ x = 0 ∨ x = 10 then x else 0
          | Sum.inr t => if t.1 = 0 then 5 else if t.1 = 1 then 0 else x
        have hφ_meas : ∀ idx : I, Measurable (φ idx) := by
          intro ⟨j, s⟩
          cases s with
          | inl t =>
            refine Measurable.ite ?_ measurable_id measurable_const
            exact (measurableSet_singleton _).union
              ((measurableSet_singleton _).union (measurableSet_singleton _))
          | inr t =>
            dsimp only [φ]
            split_ifs
            · exact measurable_const
            · exact measurable_const
            · exact measurable_id
        have hind := iIndepFun_pi (μ := ν) (X := φ) (fun idx ↦ (hφ_meas idx).aemeasurable)
        convert hind using 1
        ext ⟨j, s⟩ ω
        cases s <;> rfl }
  have hdisc_gt : ∀ ω : I → ℝ,
      2 * (1 : ℝ) * (2 : ℕ) <
        oneNNDistEuclid (by omega : 2 ≤ 15)
          (multiSubsequence (by omega : 2 ≤ 4) (M'.testSeries ω) 0 0) (M'.trainSeries ω 0) := by
    intro ω
    rw [oneNNDistEuclid_eq, lt_oneNNDistWith_iff]
    intro i'
    have hcoord := abs_sub_le_euclideanDist
      (multiSubsequence (by omega : 2 ≤ 4) (M'.testSeries ω) 0 0)
      (subsequence (by omega : 2 ≤ 15) (M'.trainSeries ω 0) i') 0
    have htest0 : multiSubsequence (by omega : 2 ≤ 4) (M'.testSeries ω) 0 0 0 = 5 := by
      rw [multiSubsequence_apply, M'.testSeries_apply]
      simp [M']
    have htrain0 :
        subsequence (by omega : 2 ≤ 15) (M'.trainSeries ω 0) i' 0 = -10 ∨
        subsequence (by omega : 2 ≤ 15) (M'.trainSeries ω 0) i' 0 = 0 ∨
        subsequence (by omega : 2 ≤ 15) (M'.trainSeries ω 0) i' 0 = 10 := by
      rw [subsequence_apply, M'.trainSeries_apply]
      dsimp only [M']
      split_ifs with h
      · exact h
      · exact Or.inr (Or.inl rfl)
    rw [htest0] at hcoord
    rcases htrain0 with hv | hv | hv <;> rw [hv] at hcoord <;> norm_num at hcoord ⊢ <;> linarith
  let failCyl : Set (I → ℝ) :=
    Set.pi Set.univ fun idx : I ↦
      match idx.2 with
      | Sum.inl _ => {0}
      | Sum.inr t => if t.1 = 2 then {10} else if t.1 = 3 then {0} else Set.univ
  have hfail_disj :
      ∀ ω ∈ failCyl,
        ¬IsTimeSeriesDiscordEuclid (by omega : 2 ≤ 15) (by omega : 2 ≤ 4)
          (M'.trainSeries ω 0) (M'.testSeries ω 0) 0 := by
    intro ω hω hdisc
    have htr_zero : ∀ t : Fin 15, M'.trainSeries ω 0 t = 0 := by
      intro t
      have hmem := hω (0, Sum.inl t) (Set.mem_univ _)
      simp only [Set.mem_singleton_iff] at hmem
      rw [M'.trainSeries_apply]
      simp [M', hmem]
    have ht2 : M'.testSeries ω 0 ⟨2, by omega⟩ = 10 := by
      have hmem := hω (0, Sum.inr ⟨2, by omega⟩) (Set.mem_univ _)
      simp only [↓reduceIte, Set.mem_singleton_iff] at hmem
      rw [M'.testSeries_apply]
      dsimp only [M']
      norm_num
      exact hmem
    have h0_le :
        oneNNDistEuclid (by omega : 2 ≤ 15)
          (subsequence (by omega : 2 ≤ 4) (M'.testSeries ω 0) 0) (M'.trainSeries ω 0) ≤ 5 := by
      rw [oneNNDistEuclid_eq]
      refine (oneNNDistWith_le euclideanDist (by omega : 2 ≤ 15) _ _ 0).trans ?_
      rw [euclideanDist_eq_sqrt_sum_sq, Fin.sum_univ_two]
      have ha : subsequence (by omega : 2 ≤ 4) (M'.testSeries ω 0) 0 0 = 5 := by
        rw [subsequence_apply, M'.testSeries_apply]; simp [M']
      have hb : subsequence (by omega : 2 ≤ 4) (M'.testSeries ω 0) 0 1 = 0 := by
        rw [subsequence_apply, M'.testSeries_apply]; simp [M']
      have hc : subsequence (by omega : 2 ≤ 15) (M'.trainSeries ω 0) 0 0 = 0 := by
        rw [subsequence_apply]; exact htr_zero _
      have hd : subsequence (by omega : 2 ≤ 15) (M'.trainSeries ω 0) 0 1 = 0 := by
        rw [subsequence_apply]; exact htr_zero _
      rw [ha, hb, hc, hd]
      rw [Real.sqrt_le_iff]
      norm_num
    have h2_ge :
        10 ≤ oneNNDistEuclid (by omega : 2 ≤ 15)
          (subsequence (by omega : 2 ≤ 4) (M'.testSeries ω 0) ⟨2, by omega⟩)
          (M'.trainSeries ω 0) := by
      rw [oneNNDistEuclid_eq, le_oneNNDistWith_iff]
      intro i'
      have hcoord := abs_sub_le_euclideanDist
        (subsequence (by omega : 2 ≤ 4) (M'.testSeries ω 0) ⟨2, by omega⟩)
        (subsequence (by omega : 2 ≤ 15) (M'.trainSeries ω 0) i') 0
      have ha : subsequence (by omega : 2 ≤ 4) (M'.testSeries ω 0) ⟨2, by omega⟩ 0 = 10 := by
        simpa [subsequence_apply] using ht2
      have hb : subsequence (by omega : 2 ≤ 15) (M'.trainSeries ω 0) i' 0 = 0 := by
        rw [subsequence_apply]; exact htr_zero _
      rw [ha, hb] at hcoord
      norm_num at hcoord
      exact hcoord
    have hcmp := (isTimeSeriesDiscordEuclid_iff _ _ _ _ _).mp hdisc ⟨2, by omega⟩
    linarith
  have hfail_meas :
      μ failCyl = ENNReal.ofReal ((1 / 200 : ℝ) * (99 / 100 : ℝ) ^ 16) := by
    change Measure.pi ν failCyl = _
    rw [Measure.pi_pi, Fintype.prod_prod_type, Fin.prod_univ_one, Fintype.prod_sum_type]
    have htrain_prod :
        ∏ t : Fin 15, ν (0, Sum.inl t) {0} = ENNReal.ofReal ((99 / 100 : ℝ) ^ 15) := by
      simp only [ν, threePointMeasure_singleton_zero, prod_const, card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow (by norm_num) 15).symm
    have htest_prod :
        ∏ t : Fin 4,
          ν (0, Sum.inr t) (if t.1 = 2 then {10} else if t.1 = 3 then {0} else Set.univ) =
        ENNReal.ofReal ((1 / 200 : ℝ) * (99 / 100 : ℝ)) := by
      rw [Fin.prod_univ_four]
      have h2 : ν (0, Sum.inr 2) {10} = ENNReal.ofReal (1 / 200) := by
        simpa [ν] using threePointMeasure_singleton_ten
      have h3 : ν (0, Sum.inr 3) {0} = ENNReal.ofReal (99 / 100) := by
        simpa [ν] using threePointMeasure_singleton_zero
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl]
      norm_num
      rw [h2, h3, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      norm_num
    rw [htrain_prod, htest_prod, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hfail_mset : MeasurableSet failCyl :=
    MeasurableSet.univ_pi fun ⟨j, s⟩ ↦ by
      cases s with
      | inl _ => exact measurableSet_singleton 0
      | inr t =>
        dsimp only
        split_ifs
        · exact measurableSet_singleton 10
        · exact measurableSet_singleton 0
        · exact MeasurableSet.univ
  have hprob_lt :
      μ {ω | IsTimeSeriesDiscordEuclid (by omega : 2 ≤ 15) (by omega : 2 ≤ 4)
          (M'.trainSeries ω 0) (M'.testSeries ω 0) 0} <
        ENNReal.ofReal (1 - ((1 : ℕ) * (4 : ℕ) : ℝ) / (2 : ℝ) ^ (15 / 1)) := by
    have hsub :
        {ω | IsTimeSeriesDiscordEuclid (by omega : 2 ≤ 15) (by omega : 2 ≤ 4)
          (M'.trainSeries ω 0) (M'.testSeries ω 0) 0} ⊆ failCylᶜ := by
      intro ω hω hmem
      exact hfail_disj ω hmem hω
    calc μ {ω | IsTimeSeriesDiscordEuclid (by omega : 2 ≤ 15) (by omega : 2 ≤ 4)
            (M'.trainSeries ω 0) (M'.testSeries ω 0) 0}
        ≤ μ failCylᶜ := measure_mono hsub
      _ = 1 - μ failCyl := by
          rw [measure_compl hfail_mset (measure_ne_top μ _), measure_univ]
      _ = 1 - ENNReal.ofReal ((1 / 200 : ℝ) * (99 / 100 : ℝ) ^ 16) := by rw [hfail_meas]
      _ < ENNReal.ofReal (1 - ((1 : ℕ) * (4 : ℕ) : ℝ) / (2 : ℝ) ^ (15 / 1)) :=
          ennreal_one_sub_ofReal_lt (by positivity) (by norm_num) (by norm_num)
  refine ⟨I → ℝ, inferInstance, μ, inferInstance, M',
    fun _ ↦ by simp [M'], hdisc_gt, hprob_lt, ?_⟩
  intro h s hs
  have hset_eq :
      {ω | IsSketchedDiscordTime euclideanDist (by omega : 2 ≤ 15) (by omega : 2 ≤ 4)
          h s (M'.trainSeries ω) (M'.testSeries ω) 0 0} =
      {ω | IsTimeSeriesDiscordEuclid (by omega : 2 ≤ 15) (by omega : 2 ≤ 4)
          (M'.trainSeries ω 0) (M'.testSeries ω 0) 0} := by
    ext ω
    exact isSketchedDiscordTime_one_one_iff_euclid _ _ h hs _ _ 0
  rw [hset_eq]
  exact hprob_lt

/-- **Second Refutation of Lemma 2 (`lem:noise`, `main.tex:422, 753-755`) under bounded `±1`
Rademacher noise**: even when every noise coordinate is bounded in `[-1, +1]` (eliminating heavy
tails completely), with `d = 6`, `k = 1`, `P = 1`, `m = 1`, `η = 1`, `n_train = 45`, `n_test = 2`,
and a unique discord of magnitude `3 > 2 η m = 2` in dimension `0`, the Count-Sketch projection
adds `5` independent `±1` noise dimensions to group `0`, causing Phase-1 sketched discord detection
to fail with probability strictly greater than `d n_test / 2 ^ (n_train / P) = 12 / 2⁴⁵` for every
hash `h : Fin 6 → Fin 1` and every sign vector `s : Fin 6 → ℝ` with `s(j)² = 1`. -/
theorem lemma_noise_sketched_bounded_refutation :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (M : EtaPeriodicModel μ 6 45 2 1 1),
      (∀ (j : Fin 6) (t : Fin 2), M.isNormalTest j t = true ↔ ¬(j = 0 ∧ t.1 = 0)) ∧
      (∀ (j : Fin 6) (t : Fin 45) (ω : Ω), |M.train j t ω| ≤ 1) ∧
      (∀ (j : Fin 6) (t : Fin 2) (ω : Ω), M.isNormalTest j t = true → |M.test j t ω| ≤ 1) ∧
      (∀ ω : Ω,
        2 * (1 : ℝ) * (1 : ℕ) <
          oneNNDistEuclid (by omega : 1 ≤ 45)
            (multiSubsequence (by omega : 1 ≤ 2) (M.testSeries ω) 0 0) (M.trainSeries ω 0)) ∧
      (∀ (h : Fin 6 → Fin 1) (s : Fin 6 → ℝ), (∀ j, s j ^ 2 = 1) →
        μ {ω | IsSketchedDiscordTime euclideanDist (by omega : 1 ≤ 45) (by omega : 1 ≤ 2)
            h s (M.trainSeries ω) (M.testSeries ω) 0 0} <
          ENNReal.ofReal (1 - ((6 : ℕ) * (2 : ℕ) : ℝ) / (2 : ℝ) ^ (45 / 1))) := by
  classical
  let _ : IsProbabilityMeasure rademacherMeasure := isProb_rademacher
  let Tidx := Fin 45 ⊕ Fin 2
  let ν : Tidx → Fin 6 → Measure ℝ := fun t j ↦
    if j = 0 then
      match t with
      | Sum.inl _ => Measure.dirac (0 : ℝ)
      | Sum.inr u => if u.1 = 0 then Measure.dirac (3 : ℝ) else Measure.dirac (0 : ℝ)
    else rademacherMeasure
  have _ : ∀ t j, IsProbabilityMeasure (ν t j) := by
    intro t j
    dsimp only [ν]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      cases t with
      | inl _ => infer_instance
      | inr u => dsimp only; split_ifs <;> infer_instance
    · simp only [hj, ↓reduceIte]
      exact isProb_rademacher
  let μStep : Tidx → Measure (Fin 6 → ℝ) := fun t ↦ Measure.pi (ν t)
  let μ : Measure (Tidx → Fin 6 → ℝ) := Measure.pi μStep
  let clampRad : ℝ → ℝ := fun x ↦ if x = 1 then 1 else -1
  have hclamp_meas : Measurable clampRad :=
    Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  have hclamp_ae : clampRad =ᵐ[rademacherMeasure] (id : ℝ → ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    simp only [clampRad, id_eq, rademacherMeasure, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply,
      Set.mem_ofPred_eq]
    norm_num
  have hmp_coord : ∀ (t : Tidx) (j : Fin 6),
      MeasurePreserving (fun ω : Tidx → Fin 6 → ℝ ↦ ω t j) μ (ν t j) := fun t j ↦
    (measurePreserving_eval (ν t) j).comp (measurePreserving_eval μStep t)
  have htrain_ae : ∀ (j : Fin 6) (t : Fin 45), j ≠ 0 →
      (fun ω : Tidx → Fin 6 → ℝ ↦ clampRad (ω (Sum.inl t) j)) =ᵐ[μ]
        (fun ω ↦ ω (Sum.inl t) j) := by
    intro j t hj
    have hmp := hmp_coord (Sum.inl t) j
    have hnu : ν (Sum.inl t) j = rademacherMeasure := by simp [ν, hj]
    rw [hnu] at hmp
    exact hmp.quasiMeasurePreserving.ae_eq_comp hclamp_ae
  have htest_ae : ∀ (j : Fin 6) (t : Fin 2), j ≠ 0 →
      (fun ω : Tidx → Fin 6 → ℝ ↦ clampRad (ω (Sum.inr t) j)) =ᵐ[μ]
        (fun ω ↦ ω (Sum.inr t) j) := by
    intro j t hj
    have hmp := hmp_coord (Sum.inr t) j
    have hnu : ν (Sum.inr t) j = rademacherMeasure := by simp [ν, hj]
    rw [hnu] at hmp
    exact hmp.quasiMeasurePreserving.ae_eq_comp hclamp_ae
  let M : EtaPeriodicModel μ 6 45 2 1 1 :=
    { periodPos := by omega
      etaNonneg := by norm_num
      dimPeriod := fun _ ↦ 1
      dimMult := fun _ ↦ 1
      dimPeriodPos := fun _ ↦ by omega
      dimMultPos := fun _ ↦ by omega
      jointPeriodEq := fun _ ↦ by omega
      baseline := fun _ _ ↦ 0
      baselinePeriodic := fun _ _ ↦ rfl
      train := fun j t ω ↦ if j = 0 then 0 else clampRad (ω (Sum.inl t) j)
      test := fun j t ω ↦
        if j = 0 then (if t.1 = 0 then 3 else 0) else clampRad (ω (Sum.inr t) j)
      isNormalTest := fun j t ↦ !decide (j = 0 ∧ t.1 = 0)
      trainMemLp := fun j t ↦ by
        by_cases hj : j = 0
        · simp only [hj, ↓reduceIte]; exact memLp_const 0
        · simp only [hj, ↓reduceIte]
          have hmp := hmp_coord (Sum.inl t) j
          have hnu : ν (Sum.inl t) j = rademacherMeasure := by simp [ν, hj]
          rw [hnu] at hmp
          exact (memLp_id_rademacher.comp_measurePreserving hmp).ae_eq (htrain_ae j t hj).symm
      testMemLp := fun j t ↦ by
        by_cases hj : j = 0
        · simp only [hj, ↓reduceIte]; split_ifs <;> exact memLp_const _
        · simp only [hj, ↓reduceIte]
          have hmp := hmp_coord (Sum.inr t) j
          have hnu : ν (Sum.inr t) j = rademacherMeasure := by simp [ν, hj]
          rw [hnu] at hmp
          exact (memLp_id_rademacher.comp_measurePreserving hmp).ae_eq (htest_ae j t hj).symm
      trainMean := fun j t ↦ by
        by_cases hj : j = 0
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          rw [integral_congr_ae (htrain_ae j t hj)]
          have hmp := hmp_coord (Sum.inl t) j
          have hnu : ν (Sum.inl t) j = rademacherMeasure := by simp [ν, hj]
          rw [hnu] at hmp
          exact (integral_map_eval hmp measurable_id).trans integral_id_rademacher
      testMean := fun j t ht ↦ by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at ht
        by_cases hj : j = 0
        · have ht0 : t.1 ≠ 0 := fun h0 ↦ ht ⟨hj, h0⟩
          simp [hj, ht0]
        · simp only [hj, ↓reduceIte]
          rw [integral_congr_ae (htest_ae j t hj)]
          have hmp := hmp_coord (Sum.inr t) j
          have hnu : ν (Sum.inr t) j = rademacherMeasure := by simp [ν, hj]
          rw [hnu] at hmp
          exact (integral_map_eval hmp measurable_id).trans integral_id_rademacher
      trainVarLe := fun j t ↦ by
        by_cases hj : j = 0
        · simp only [hj, ↓reduceIte, variance_const_zero]; norm_num
        · simp only [hj, ↓reduceIte]
          rw [variance_congr (htrain_ae j t hj)]
          have hmp := hmp_coord (Sum.inl t) j
          have hnu : ν (Sum.inl t) j = rademacherMeasure := by simp [ν, hj]
          rw [hnu] at hmp
          have hm : AEMeasurable (fun ω : Tidx → Fin 6 → ℝ ↦ ω (Sum.inl t) j) μ :=
            hmp.measurable.aemeasurable
          rw [variance_eq_integral hm]
          have hint0 : ∫ ω : Tidx → Fin 6 → ℝ, ω (Sum.inl t) j ∂μ = 0 :=
            (integral_map_eval hmp measurable_id).trans integral_id_rademacher
          rw [hint0]
          simp only [sub_zero]
          rw [integral_map_eval hmp (g := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2)]
          have hv : ∫ x : ℝ, x ^ 2 ∂rademacherMeasure = 1 := by
            rw [integral_rademacher]; norm_num
          rw [hv]; norm_num
      testVarLe := fun j t ↦ by
        by_cases hj : j = 0
        · simp only [hj, ↓reduceIte]; split_ifs <;> simp [variance_const_zero]
        · simp only [hj, ↓reduceIte]
          rw [variance_congr (htest_ae j t hj)]
          have hmp := hmp_coord (Sum.inr t) j
          have hnu : ν (Sum.inr t) j = rademacherMeasure := by simp [ν, hj]
          rw [hnu] at hmp
          have hm : AEMeasurable (fun ω : Tidx → Fin 6 → ℝ ↦ ω (Sum.inr t) j) μ :=
            hmp.measurable.aemeasurable
          rw [variance_eq_integral hm]
          have hint0 : ∫ ω : Tidx → Fin 6 → ℝ, ω (Sum.inr t) j ∂μ = 0 :=
            (integral_map_eval hmp measurable_id).trans integral_id_rademacher
          rw [hint0]
          simp only [sub_zero]
          rw [integral_map_eval hmp (g := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2)]
          have hv : ∫ x : ℝ, x ^ 2 ∂rademacherMeasure = 1 := by
            rw [integral_rademacher]; norm_num
          rw [hv]; norm_num
      coordIndep := by
        have hind := iIndepFun_pi_pi ν
        let φ : Fin 6 × Tidx → ℝ → ℝ := fun idx x ↦
          if idx.1 = 0 then
            match idx.2 with
            | Sum.inl _ => 0
            | Sum.inr u => if u.1 = 0 then 3 else 0
          else clampRad x
        have hφ_meas : ∀ idx : Fin 6 × Tidx, Measurable (φ idx) := by
          intro ⟨j, s⟩
          dsimp only [φ]
          by_cases hj : j = 0
          · simp only [hj, ↓reduceIte]
            cases s with
            | inl _ => exact measurable_const
            | inr u => dsimp only; split_ifs <;> exact measurable_const
          · simp only [hj, ↓reduceIte]
            exact hclamp_meas
        have hind' := hind.comp φ hφ_meas
        convert hind' using 1
        ext ⟨j, s⟩ ω
        cases s <;> rfl }
  have htr_bdd : ∀ j t ω, |M.train j t ω| ≤ 1 := by
    intro j t ω
    dsimp only [M, clampRad]
    split_ifs <;> norm_num
  have hte_bdd : ∀ j t ω, M.isNormalTest j t = true → |M.test j t ω| ≤ 1 := by
    intro j t ω hnorm
    dsimp only [M, clampRad] at hnorm ⊢
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnorm
    by_cases hj : j = 0
    · have ht0 : t.1 ≠ 0 := fun h0 ↦ hnorm ⟨hj, h0⟩
      simp [hj, ht0]
    · simp only [hj, ↓reduceIte]; split_ifs <;> norm_num
  have hdisc_gt : ∀ ω,
      2 * (1 : ℝ) * (1 : ℕ) <
        oneNNDistEuclid (by omega : 1 ≤ 45)
          (multiSubsequence (by omega : 1 ≤ 2) (M.testSeries ω) 0 0) (M.trainSeries ω 0) := by
    intro ω
    rw [oneNNDistEuclid_eq, lt_oneNNDistWith_iff]
    intro i'
    rw [euclideanDist_eq_sqrt_sum_sq, Fin.sum_univ_one]
    have ha : multiSubsequence (by omega : 1 ≤ 2) (M.testSeries ω) 0 0 0 = 3 := by
      rw [multiSubsequence_apply, M.testSeries_apply]; simp [M]
    have hb : subsequence (by omega : 1 ≤ 45) (M.trainSeries ω 0) i' 0 = 0 := by
      rw [subsequence_apply, M.trainSeries_apply]; simp [M]
    rw [ha, hb]
    norm_num
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨Tidx → Fin 6 → ℝ, inferInstance, μ, inferInstance, M,
    fun _ _ ↦ by simp [M, imp_iff_not_or],
    htr_bdd, hte_bdd, hdisc_gt, ?_⟩
  intro h s hs
  let noiseSum : (Fin 6 → ℝ) → ℝ := fun v ↦
    ∑ r : Fin 5, s r.succ * clampRad (v r.succ)
  let targetVec (s0val : ℝ) (b : Fin 5 → Bool) : Fin 6 → ℝ :=
    Fin.cons s0val fun r ↦ s r.succ * (if b r then 1 else -1)
  have htarget_eval : ∀ (s0val : ℝ) (b : Fin 5 → Bool) (r : Fin 5),
      clampRad (targetVec s0val b r.succ) = s r.succ * (if b r then 1 else -1) := by
    intro s0val b r
    simp only [targetVec, Fin.cons_succ, clampRad]
    refine clampRad_of_sq_eq_one ?_
    rw [mul_pow, hs r.succ, one_mul]
    cases b r <;> norm_num
  have htarget_sum : ∀ (s0val : ℝ) (b : Fin 5 → Bool),
      noiseSum (targetVec s0val b) = ∑ r : Fin 5, (if b r then (1 : ℝ) else -1) := by
    intro s0val b
    refine sum_congr rfl fun r _ ↦ ?_
    rw [htarget_eval, ← mul_assoc, ← sq, hs r.succ, one_mul]
  let balSet : Finset (Fin 5 → Bool) :=
    univ.filter fun b ↦
      let c := #{r : Fin 5 | b r = true}
      c = 2 ∨ c = 3
  have hbal_card : #balSet = 20 := by decide
  have hbal_sum : ∀ b ∈ balSet,
      (∑ r : Fin 5, (if b r then (1 : ℝ) else -1)) = -1 ∨
      (∑ r : Fin 5, (if b r then (1 : ℝ) else -1)) = 1 := by
    intro b hb
    have hcnt : #{r : Fin 5 | b r = true} = 2 ∨ #{r : Fin 5 | b r = true} = 3 :=
      (mem_filter.mp hb).2
    have hsum_eq : (∑ r : Fin 5, (if b r then (1 : ℝ) else -1)) =
        2 * (#{r : Fin 5 | b r = true} : ℝ) - 5 := by
      have hite : ∀ r : Fin 5, (if b r then (1 : ℝ) else -1) =
          (if b r = true then (2 : ℝ) else 0) - 1 := fun r ↦ by cases b r <;> norm_num
      simp only [hite, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      push_cast
      ring
    rw [hsum_eq]
    rcases hcnt with h2 | h3
    · left; rw [h2]; norm_num
    · right; rw [h3]; norm_num
  let trainSet : Set (Fin 6 → ℝ) :=
    ⋃ b ∈ balSet, {v : Fin 6 → ℝ | ∀ r : Fin 5, v r.succ = targetVec 0 b r.succ}
  let discSet : Set (Fin 6 → ℝ) :=
    {v : Fin 6 → ℝ | ∀ r : Fin 5, v r.succ = (if r = 0 then s 0 else -s 0) * s r.succ}
  let normSet : Set (Fin 6 → ℝ) :=
    {v : Fin 6 → ℝ | ∀ r : Fin 5, v r.succ = s r.succ}
  let tailBox (val : Fin 5 → ℝ) : Fin 6 → Set ℝ := Fin.cons Set.univ fun r ↦ {val r}
  have htailBox_eq : ∀ val : Fin 5 → ℝ,
      {v : Fin 6 → ℝ | ∀ r : Fin 5, v r.succ = val r} = Set.pi Set.univ (tailBox val) :=
    fun val ↦ by
      ext v
      simp only [tailBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
        Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Set.mem_singleton_iff, true_and]
  have htailBox_meas : ∀ val : Fin 5 → ℝ,
      MeasurableSet {v : Fin 6 → ℝ | ∀ r : Fin 5, v r.succ = val r} := fun val ↦ by
    rw [htailBox_eq]
    exact MeasurableSet.univ_pi (Fin.cases MeasurableSet.univ fun r ↦ measurableSet_singleton _)
  have hcyl_meas : ∀ (t : Tidx) (val : Fin 5 → ℝ), (∀ r, val r ^ 2 = 1) →
      μStep t {v : Fin 6 → ℝ | ∀ r : Fin 5, v r.succ = val r} = ENNReal.ofReal (1 / 32) := by
    intro t val hval
    rw [htailBox_eq]
    change Measure.pi (ν t) _ = _
    rw [Measure.pi_pi, Fin.prod_univ_succ]
    simp only [tailBox, Fin.cons_zero, Fin.cons_succ, measure_univ, one_mul]
    have hterm : ∀ r : Fin 5, ν t r.succ {val r} = ENNReal.ofReal (1 / 2) := fun r ↦ by
      have hne : r.succ ≠ 0 := Fin.succ_ne_zero r
      simp only [ν, hne, ↓reduceIte]
      exact rademacherMeasure_singleton_of_sq_eq_one (hval r)
    rw [prod_congr rfl fun r _ ↦ hterm r, prod_const, card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have htrain_meas : ∀ t : Fin 45, μStep (Sum.inl t) trainSet = ENNReal.ofReal (5 / 8) := by
    intro t
    have hdisj : Set.PairwiseDisjoint (balSet : Set (Fin 5 → Bool))
        (fun b ↦ {v : Fin 6 → ℝ | ∀ r : Fin 5, v r.succ = targetVec 0 b r.succ}) := by
      intro b₁ _ b₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro v hv₁ hv₂
      apply hne
      ext r
      have heq : targetVec 0 b₁ r.succ = targetVec 0 b₂ r.succ := (hv₁ r).symm.trans (hv₂ r)
      simp only [targetVec, Fin.cons_succ] at heq
      have hsne : s r.succ ≠ 0 := fun h0 ↦ by have := hs r.succ; rw [h0] at this; norm_num at this
      have hbool := mul_left_cancel₀ hsne heq
      cases hb1 : b₁ r <;> cases hb2 : b₂ r <;> simp [hb1, hb2] at hbool ⊢ <;> norm_num at hbool
    have hm : ∀ b ∈ balSet,
        MeasurableSet {v : Fin 6 → ℝ | ∀ r : Fin 5, v r.succ = targetVec 0 b r.succ} :=
      fun b _ ↦ htailBox_meas fun r ↦ targetVec 0 b r.succ
    rw [measure_biUnion_finset hdisj hm]
    have hterm : ∀ b ∈ balSet,
        μStep (Sum.inl t) {v : Fin 6 → ℝ | ∀ r : Fin 5, v r.succ = targetVec 0 b r.succ} =
          ENNReal.ofReal (1 / 32) := fun b _ ↦ by
      refine hcyl_meas (Sum.inl t) (fun r ↦ targetVec 0 b r.succ) fun r ↦ ?_
      simp only [targetVec, Fin.cons_succ, mul_pow, hs r.succ, one_mul]
      cases b r <;> norm_num
    rw [sum_congr rfl hterm, sum_const, hbal_card, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hdisc_meas : μStep (Sum.inr 0) discSet = ENNReal.ofReal (1 / 32) := by
    refine hcyl_meas (Sum.inr 0) _ fun r ↦ ?_
    rw [mul_pow, hs r.succ, mul_one]
    split_ifs <;> simp [hs 0]
  have hnorm_meas : μStep (Sum.inr 1) normSet = ENNReal.ofReal (1 / 32) :=
    hcyl_meas (Sum.inr 1) _ fun r ↦ hs r.succ
  let failCyl : Set (Tidx → Fin 6 → ℝ) :=
    Set.pi Set.univ fun t : Tidx ↦
      match t with
      | Sum.inl _ => trainSet
      | Sum.inr u => if u = 0 then discSet else normSet
  have hfail_mset : MeasurableSet failCyl := by
    refine MeasurableSet.univ_pi fun t ↦ ?_
    cases t with
    | inl _ =>
      exact Finset.measurableSet_biUnion _ fun b _ ↦ htailBox_meas fun r ↦ targetVec 0 b r.succ
    | inr u =>
      dsimp only
      split_ifs
      · exact htailBox_meas fun r ↦ (if r = 0 then s 0 else -s 0) * s r.succ
      · exact htailBox_meas fun r ↦ s r.succ
  have hfail_meas : μ failCyl = ENNReal.ofReal ((1 / 1024 : ℝ) * (5 / 8 : ℝ) ^ 45) := by
    change Measure.pi μStep failCyl = _
    rw [Measure.pi_pi, Fintype.prod_sum_type]
    have h1 : ∏ t : Fin 45, μStep (Sum.inl t) trainSet = ENNReal.ofReal ((5 / 8 : ℝ) ^ 45) := by
      rw [prod_congr rfl fun t _ ↦ htrain_meas t, prod_const, card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by norm_num)]
    have h2 :
        ∏ u : Fin 2, μStep (Sum.inr u) (if u = 0 then discSet else normSet) =
          ENNReal.ofReal (1 / 1024) := by
      rw [Fin.prod_univ_two]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      rw [hdisc_meas, hnorm_meas, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      norm_num
    rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hfail_disj :
      ∀ ω ∈ failCyl,
        ¬IsSketchedDiscordTime euclideanDist (by omega : 1 ≤ 45) (by omega : 1 ≤ 2)
          h s (M.trainSeries ω) (M.testSeries ω) 0 0 := by
    intro ω hω hdisc
    have hR_train : ∀ t : Fin 45,
        sketchSeries h s (M.trainSeries ω) 0 t = -1 ∨
        sketchSeries h s (M.trainSeries ω) 0 t = 1 := by
      intro t
      have hmem : ω (Sum.inl t) ∈ trainSet := hω (Sum.inl t) (Set.mem_univ _)
      simp only [trainSet, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
      obtain ⟨b, hb, hv⟩ := hmem
      have hval : sketchSeries h s (M.trainSeries ω) 0 t = noiseSum (targetVec 0 b) := by
        rw [sketchSeries_eq_sum_ite, Fin.sum_univ_succ]
        have h0 : h 0 = 0 := Subsingleton.elim _ _
        simp only [h0, ↓reduceIte, M.trainSeries_apply, M, zero_mul, zero_add]
        refine sum_congr rfl fun r _ ↦ ?_
        have hr0 : r.succ ≠ 0 := Fin.succ_ne_zero r
        have hhr : h r.succ = 0 := Subsingleton.elim _ _
        simp only [hr0, hhr, ↓reduceIte, hv r, mul_comm]
      rw [hval, htarget_sum]
      exact hbal_sum b hb
    have hR_test0 : sketchSeries h s (M.testSeries ω) 0 0 = 0 := by
      have hmem : ω (Sum.inr 0) ∈ discSet := by
        simpa using hω (Sum.inr 0) (Set.mem_univ _)
      rw [sketchSeries_eq_sum_ite, Fin.sum_univ_succ]
      have h0 : h 0 = 0 := Subsingleton.elim _ _
      simp only [h0, ↓reduceIte, M.testSeries_apply, M, Fin.val_zero]
      have hsum5 :
          ∑ r : Fin 5,
            (if h r.succ = 0 then clampRad (ω (Sum.inr 0) r.succ) * s r.succ else 0) =
          -(3 * s 0) := by
        have hterm : ∀ r : Fin 5,
            (if h r.succ = 0 then clampRad (ω (Sum.inr 0) r.succ) * s r.succ else 0) =
              if r = 0 then s 0 else -s 0 := fun r ↦ by
          have hhr : h r.succ = 0 := Subsingleton.elim _ _
          simp only [hhr, ↓reduceIte, hmem r]
          have hcl : clampRad ((if r = 0 then s 0 else -s 0) * s r.succ) =
              (if r = 0 then s 0 else -s 0) * s r.succ := by
            refine clampRad_of_sq_eq_one ?_
            rw [mul_pow, hs r.succ, mul_one]
            split_ifs <;> simp [hs 0]
          rw [hcl, mul_assoc, ← sq, hs r.succ, mul_one]
        rw [sum_congr rfl fun r _ ↦ hterm r, Fin.sum_univ_five]
        simp only [↓reduceIte, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
          show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide]
        ring
      have hsucc : ∀ r : Fin 5, r.succ ≠ 0 := Fin.succ_ne_zero
      simp only [hsucc, ↓reduceIte]
      rw [hsum5]
      ring
    have hR_test1 : sketchSeries h s (M.testSeries ω) 0 1 = 5 := by
      have hmem : ω (Sum.inr 1) ∈ normSet := by
        simpa [show (1 : Fin 2) ≠ 0 by decide] using hω (Sum.inr 1) (Set.mem_univ _)
      rw [sketchSeries_eq_sum_ite, Fin.sum_univ_succ]
      have h0 : h 0 = 0 := Subsingleton.elim _ _
      simp only [h0, ↓reduceIte, M.testSeries_apply, M, Fin.val_one, one_ne_zero, zero_mul,
        zero_add]
      have hterm : ∀ r : Fin 5,
          (if h r.succ = 0 then
            (if r.succ = 0 then (0 : ℝ) else clampRad (ω (Sum.inr 1) r.succ)) * s r.succ
          else 0) = 1 := fun r ↦ by
        have hhr : h r.succ = 0 := Subsingleton.elim _ _
        have hr0 : r.succ ≠ 0 := Fin.succ_ne_zero r
        simp only [hhr, hr0, ↓reduceIte, hmem r]
        have hcl : clampRad (s r.succ) = s r.succ := clampRad_of_sq_eq_one (hs r.succ)
        rw [hcl, ← sq, hs r.succ]
      rw [sum_congr rfl fun r _ ↦ hterm r, sum_const, card_univ, Fintype.card_fin]
      norm_num
    have h0_le :
        oneNNDistWith euclideanDist (by omega : 1 ≤ 45)
          (multiSubsequence (by omega : 1 ≤ 2) (sketchSeries h s (M.testSeries ω)) 0 0)
          (sketchSeries h s (M.trainSeries ω) 0) ≤ 1 := by
      refine (oneNNDistWith_le euclideanDist (by omega : 1 ≤ 45) _ _ 0).trans ?_
      rw [euclideanDist_eq_sqrt_sum_sq, Fin.sum_univ_one]
      have ha : multiSubsequence (by omega : 1 ≤ 2) (sketchSeries h s (M.testSeries ω)) 0 0 0 =
          0 := by simpa [multiSubsequence_apply] using hR_test0
      have hb : subsequence (by omega : 1 ≤ 45) (sketchSeries h s (M.trainSeries ω) 0) 0 0 = -1 ∨
          subsequence (by omega : 1 ≤ 45) (sketchSeries h s (M.trainSeries ω) 0) 0 0 = 1 := by
        simpa [subsequence_apply] using hR_train 0
      rw [ha]
      rcases hb with h1 | h1 <;> rw [h1] <;> norm_num
    have h1_ge :
        4 ≤ oneNNDistWith euclideanDist (by omega : 1 ≤ 45)
          (multiSubsequence (by omega : 1 ≤ 2) (sketchSeries h s (M.testSeries ω)) 0 1)
          (sketchSeries h s (M.trainSeries ω) 0) := by
      rw [le_oneNNDistWith_iff]
      intro i'
      rw [euclideanDist_eq_sqrt_sum_sq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      have ha : multiSubsequence (by omega : 1 ≤ 2) (sketchSeries h s (M.testSeries ω)) 0 1 0 =
          5 := by simpa [multiSubsequence_apply] using hR_test1
      have hb : subsequence (by omega : 1 ≤ 45) (sketchSeries h s (M.trainSeries ω) 0) i' 0 = -1 ∨
          subsequence (by omega : 1 ≤ 45) (sketchSeries h s (M.trainSeries ω) 0) i' 0 = 1 := by
        simpa [subsequence_apply] using hR_train ⟨i'.1, by omega⟩
      rw [ha]
      rcases hb with h1 | h1 <;> rw [h1] <;> norm_num
    have hcmp := (isSketchedDiscordTime_iff _ _ _ _ _ _ _ _ _).mp hdisc 0 1
    linarith
  have hsub :
      {ω | IsSketchedDiscordTime euclideanDist (by omega : 1 ≤ 45) (by omega : 1 ≤ 2)
          h s (M.trainSeries ω) (M.testSeries ω) 0 0} ⊆ failCylᶜ := by
    intro ω hω hmem
    exact hfail_disj ω hmem hω
  calc μ {ω | IsSketchedDiscordTime euclideanDist (by omega : 1 ≤ 45) (by omega : 1 ≤ 2)
          h s (M.trainSeries ω) (M.testSeries ω) 0 0}
      ≤ μ failCylᶜ := measure_mono hsub
    _ = 1 - μ failCyl := by
        rw [measure_compl hfail_mset (measure_ne_top μ _), measure_univ]
    _ = 1 - ENNReal.ofReal ((1 / 1024 : ℝ) * (5 / 8 : ℝ) ^ 45) := by rw [hfail_meas]
    _ < ENNReal.ofReal (1 - ((6 : ℕ) * (2 : ℕ) : ℝ) / (2 : ℝ) ^ (45 / 1)) :=
        ennreal_one_sub_ofReal_lt (by positivity) (by norm_num) (by norm_num)

end Refutations

/-! ### Standing-Hypothesis Joint Non-Vacuity Witness -/

/-- **Unconditional non-degenerate standing-hypothesis witness**: inhabits simultaneously on a
non-degenerate multidimensional setup (`d = 4`, `k = 2`, `m = 2`, `P = 2`, `n_train = 6`,
`n_test = 4`, `η = 1`):
* a pairwise independent (hence 2-universal) bucket hash family `h : ι → Fin 4 → Fin 2`;
* an independent pairwise independent unbiased sign hash family `ε ∘ g` on `Fin 4`;
* a genuine `EtaPeriodicModel` with non-constant period-`2` baseline `(-1)^r` (`p_j ∈ {1, 2}` with
  `p_j * a_j = 2`), strictly positive coordinate variance `Var = 1 = η²`, and a multidimensional
  discord on every realization. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (M : EtaPeriodicModel μ 4 6 4 2 1)
      (h : (Fin 4 → Fin 2) → Fin 4 → Fin 2)
      (g : (Fin 4 → Bool) → Fin 4 → Bool)
      (ε : Bool → ℝ),
      IsPairwiseIndependentHash h ∧
      IsKWiseIndependentHash 2 g ∧
      (∀ y, ε y ^ 2 = 1) ∧
      (𝔼 y, ε y = 0) ∧
      M.baseline 0 0 ≠ M.baseline 0 1 ∧
      (∀ j t, Var[M.train j t; μ] = 1) ∧
      (∀ ω : Ω, ∃ jStar iStar,
        IsMultiDiscordEuclid (by omega : 2 ≤ 6) (by omega : 2 ≤ 4)
          (M.trainSeries ω) (M.testSeries ω) jStar iStar) := by
  classical
  let _ : IsProbabilityMeasure rademacherMeasure := isProb_rademacher
  let I := Fin 4 × (Fin 6 ⊕ Fin 4)
  let ν : I → Measure ℝ := fun _ ↦ rademacherMeasure
  let μ : Measure (I → ℝ) := Measure.pi ν
  let base : Fin 4 → Fin 2 → ℝ := fun j r ↦ if j.1 % 2 = 0 then (if r = 0 then 1 else -1) else 0
  have hshift_memLp : ∀ (idx : I) (c : ℝ), MemLp (fun ω : I → ℝ ↦ c + ω idx) 2 μ := fun idx c ↦
    (memLp_const c).add (memLp_eval_pi ν idx memLp_id_rademacher)
  have hshift_mean : ∀ (idx : I) (c : ℝ), ∫ ω : I → ℝ, (c + ω idx) ∂μ = c := fun idx c ↦ by
    rw [integral_add (integrable_const c)
      ((memLp_eval_pi ν idx memLp_id_rademacher).integrable one_le_two),
      integral_const, probReal_univ, one_smul, integral_eval_pi ν idx,
      integral_id_rademacher, add_zero]
  have hshift_var : ∀ (idx : I) (c : ℝ), Var[fun ω : I → ℝ ↦ c + ω idx; μ] = 1 := fun idx c ↦ by
    have hcomm : (fun ω : I → ℝ ↦ c + ω idx) = fun ω ↦ ω idx + c := funext fun ω ↦ add_comm _ _
    rw [hcomm, variance_add_const (measurable_pi_apply idx).aestronglyMeasurable c,
      variance_eval_pi ν idx, variance_id_rademacher]
  let M : EtaPeriodicModel μ 4 6 4 2 1 :=
    { periodPos := by omega
      etaNonneg := by norm_num
      dimPeriod := fun j ↦ if j.1 % 2 = 0 then 2 else 1
      dimMult := fun j ↦ if j.1 % 2 = 0 then 1 else 2
      dimPeriodPos := fun j ↦ by split_ifs <;> omega
      dimMultPos := fun j ↦ by split_ifs <;> omega
      jointPeriodEq := fun j ↦ by split_ifs <;> omega
      baseline := base
      baselinePeriodic := fun j r ↦ by
        dsimp only [base]
        by_cases hj : j.1 % 2 = 0
        · simp only [hj, ↓reduceIte, Fin.ext_iff, Fin.val_zero, Nat.mod_eq_of_lt r.2]
        · simp only [hj, ↓reduceIte]
      train := fun j t ω ↦ base j ⟨t.1 % 2, Nat.mod_lt _ (by omega)⟩ + ω (j, Sum.inl t)
      test := fun j t ω ↦ base j ⟨t.1 % 2, Nat.mod_lt _ (by omega)⟩ + ω (j, Sum.inr t)
      isNormalTest := fun _ _ ↦ true
      trainMemLp := fun j t ↦ hshift_memLp (j, Sum.inl t) _
      testMemLp := fun j t ↦ hshift_memLp (j, Sum.inr t) _
      trainMean := fun j t ↦ hshift_mean (j, Sum.inl t) _
      testMean := fun j t _ ↦ hshift_mean (j, Sum.inr t) _
      trainVarLe := fun j t ↦ by rw [hshift_var]; norm_num
      testVarLe := fun j t ↦ by rw [hshift_var]; norm_num
      coordIndep := by
        let φ : I → ℝ → ℝ := fun idx x ↦
          match idx.2 with
          | Sum.inl t => base idx.1 ⟨t.1 % 2, Nat.mod_lt _ (by omega)⟩ + x
          | Sum.inr t => base idx.1 ⟨t.1 % 2, Nat.mod_lt _ (by omega)⟩ + x
        have hφ_meas : ∀ idx : I, Measurable (φ idx) := by
          intro ⟨j, s⟩
          cases s <;> exact measurable_const.add measurable_id
        have hind := iIndepFun_pi (μ := ν) (X := φ) (fun idx ↦ (hφ_meas idx).aemeasurable)
        convert hind using 1
        ext ⟨j, s⟩ ω
        cases s <;> rfl }
  refine ⟨I → ℝ, inferInstance, μ, inferInstance, M, id, id, (fun b ↦ if b then 1 else -1),
    (isKWiseIndependentHash_id 2).isPairwiseIndependentHash le_rfl,
    isKWiseIndependentHash_id 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; cases y <;> norm_num
  · rw [Fintype.expect_eq_sum_div_card]; simp
  · simp [M, base]; norm_num
  · intro j t; exact hshift_var (j, Sum.inl t) _
  · intro ω
    obtain ⟨jStar, iStar, h⟩ := exists_multiDiscordWith (by omega : 0 < 4) euclideanDist
      (by omega : 2 ≤ 6) (by omega : 2 ≤ 4) (M.trainSeries ω) (M.testSeries ω)
    exact ⟨jStar, iStar, (isMultiDiscordEuclid_iff _ _ _ _ _ _).mpr h⟩

end Papers.arxiv_2311_03393
