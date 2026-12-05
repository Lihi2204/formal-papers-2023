module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Rezaee, Ludovic Renson, "Noninvasive
   Adaptive Control of a Class of Nonlinear Systems With Unknown Parameters", arXiv:2307.09806,
   https://arxiv.org/abs/2307.09806, DOI: https://doi.org/10.1137/23m1587774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09806.Benchmarks
public import Papers.arxiv_2307_09806.PartTwo

import PaperLib.Analysis.ODE.NonautonomousFlow

/-!
# Duffing Oscillator Closed-Loop Witness (arXiv:2307.09806)

This module formalizes the joint intended-domain closed-loop witness for the forced bi-stable
Duffing oscillator (`\label{Ex1Sys}`, Section 5.1) of Rezaee–Renson (arXiv:2307.09806):

* `Papers.arxiv_2307_09806.exists_duffing_closedLoop_witness`: constructs a global closed-loop
  trajectory `(x, θhat, φ)` with `d = 1, p = 1, m = 3`, `σ = 0`, `xr = 0`, and
  `x 0 0 = 0.5 • eUnit ≠ 0` via Picard flow of a `clampBall 50`-truncated vector field and a
  two-step Lyapunov trapping argument proving `‖w t‖ < 45` for all `t ≥ 0`, then applies
  `Papers.arxiv_2307_09806.IsClosedLoop.theoremmain_part1_of_isNaturalResponse` to obtain
  asymptotic stabilization of the unstable origin and noninvasiveness.

## Main declarations

* `Papers.arxiv_2307_09806.exists_duffing_closedLoop_witness`

## Source correspondence

- Specification file: `docsiamonline.tex`.
- Section 5.1 (`\label{Ex1Sys}`, lines 526–564):
  `Papers.arxiv_2307_09806.exists_duffing_closedLoop_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ODE Polynomial Set Topology
open scoped Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_09806

/-! ### 1. Local Lipschitz and Euclidean Helpers -/

section Helpers

private noncomputable def eUnit : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(1 : ℝ)]

private lemma norm_eUnit : ‖eUnit‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [eUnit]

private lemma norm_smul_eUnit (c : ℝ) : ‖c • eUnit‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_eUnit, mul_one]

private lemma smul_eUnit_ne_zero {c : ℝ} (hc : c ≠ 0) : c • eUnit ≠ 0 := by
  refine smul_ne_zero hc ?_
  intro h
  have hnorm : ‖eUnit‖ = 0 := by rw [h, norm_zero]
  rw [norm_eUnit] at hnorm
  norm_num at hnorm

private lemma satVec_smul_eUnit (ε c : ℝ) :
    satVec ε (c • eUnit) = satScalar ε c • eUnit := by
  ext i
  fin_cases i
  simp [satVec_apply, eUnit]

private lemma norm_stateVec_zero_eq (x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ‖stateVec 0 x t‖ = ‖x 0 t‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_stateVec, Fin.sum_univ_one]
  rfl

private lemma posDef_one_fin {m : ℕ} : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := by
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (1 : Matrix (Fin m) (Fin m) ℝ) i j * xj) = ∑ i : Fin m, (x i) ^ 2 := by
    simp [Finsupp.sum_fintype, sq, Matrix.one_apply]
  rw [hsum]
  have hne : ∃ i : Fin m, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (Finsupp.ext h)
  obtain ⟨i, hi⟩ := hne
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_iff.mpr hi⟩

private lemma hurwitz_singleton_one :
    ∀ z : ℂ, Polynomial.aeval z (Polynomial.monicFromCoeffs (![1] : Fin 1 → ℝ)) = 0 → z.re < 0 :=
  fun z hz ↦ by
    rw [Polynomial.monicFromCoeffs_def, Fin.sum_univ_one, pow_one, Fin.val_zero, pow_zero,
      mul_one] at hz
    simp only [Matrix.cons_val_zero, map_add, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, one_smul] at hz
    have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left hz
    rw [hz_eq]
    norm_num

private lemma locallyLipschitz_coord_piLp {ι : Type*} [Fintype ι] (idx : ι) :
    LocallyLipschitz (fun w : EuclideanSpace ℝ ι ↦ w idx) := by
  refine (LipschitzWith.mk_one fun u v ↦ ?_).locallyLipschitz
  simpa only [Real.dist_eq, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (u - v) idx

private lemma locallyLipschitz_add_real {E : Type*} [PseudoEMetricSpace E]
    {f g : E → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x + g x) := by
  intro x
  obtain ⟨Kf, tf, htf, hKf⟩ := hf x
  obtain ⟨Kg, tg, htg, hKg⟩ := hg x
  refine ⟨Kf + Kg, tf ∩ tg, inter_mem htf htg, fun u hu v hv ↦ ?_⟩
  have htri : |f u + g u - (f v + g v)| ≤ |f u - f v| + |g u - g v| := by
    rw [show f u + g u - (f v + g v) = (f u - f v) + (g u - g v) by ring]
    exact abs_add_le _ _
  calc edist (f u + g u) (f v + g v)
    _ = ENNReal.ofReal |f u + g u - (f v + g v)| := by simp [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (|f u - f v| + |g u - g v|) := ENNReal.ofReal_le_ofReal htri
    _ = edist (f u) (f v) + edist (g u) (g v) := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        simp [edist_dist, Real.dist_eq]
    _ ≤ (Kf : ENNReal) * edist u v + (Kg : ENNReal) * edist u v :=
        add_le_add (hKf hu.1 hv.1) (hKg hu.2 hv.2)
    _ = ((Kf + Kg : ℝ≥0) : ENNReal) * edist u v := by rw [ENNReal.coe_add, add_mul]

private lemma locallyLipschitz_sub_real {E : Type*} [PseudoEMetricSpace E]
    {f g : E → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x - g x) :=
  locallyLipschitz_add_real hf
    ((LipschitzWith.mk_one (f := fun r : ℝ ↦ -r) fun _ _ ↦ by
      simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using le_rfl).locallyLipschitz.comp hg)

private lemma locallyLipschitz_mul_real {E : Type*} [PseudoEMetricSpace E]
    {f g : E → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x * g x) := by
  intro x
  obtain ⟨Kf, tf, htf, hKf⟩ := hf x
  obtain ⟨Kg, tg, htg, hKg⟩ := hg x
  have hbf : f ⁻¹' Metric.ball (f x) 1 ∈ 𝓝 x :=
    hf.continuous.continuousAt (Metric.ball_mem_nhds (f x) one_pos)
  have hbg : g ⁻¹' Metric.ball (g x) 1 ∈ 𝓝 x :=
    hg.continuous.continuousAt (Metric.ball_mem_nhds (g x) one_pos)
  let cgNN : ℝ≥0 := ⟨|g x| + 1, by positivity⟩
  let cfNN : ℝ≥0 := ⟨|f x| + 1, by positivity⟩
  let s := tf ∩ tg ∩ (f ⁻¹' Metric.ball (f x) 1) ∩ (g ⁻¹' Metric.ball (g x) 1)
  refine ⟨cgNN * Kf + cfNN * Kg, s,
    inter_mem (inter_mem (inter_mem htf htg) hbf) hbg, fun u hu v hv ↦ ?_⟩
  have hgu : |g u| ≤ |g x| + 1 := by
    have h1 : |g u - g x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu.2
    linarith [abs_sub_abs_le_abs_sub (g u) (g x)]
  have hfv : |f v| ≤ |f x| + 1 := by
    have h1 : |f v - f x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hv.1.2
    linarith [abs_sub_abs_le_abs_sub (f v) (f x)]
  have hmul : |f u * g u - f v * g v| ≤
      (|g x| + 1) * |f u - f v| + (|f x| + 1) * |g u - g v| := by
    rw [show f u * g u - f v * g v = (f u - f v) * g u + f v * (g u - g v) by ring]
    calc |(f u - f v) * g u + f v * (g u - g v)|
      _ ≤ |f u - f v| * |g u| + |f v| * |g u - g v| := by
          simpa only [abs_mul] using abs_add_le ((f u - f v) * g u) (f v * (g u - g v))
      _ ≤ (|g x| + 1) * |f u - f v| + (|f x| + 1) * |g u - g v| := by
          nlinarith [abs_nonneg (f u - f v), abs_nonneg (g u - g v)]
  have hcg : ENNReal.ofReal (|g x| + 1) = (cgNN : ENNReal) := by
    change ENNReal.ofReal (cgNN : ℝ) = (cgNN : ENNReal)
    exact ENNReal.ofReal_coe_nnreal
  have hcf : ENNReal.ofReal (|f x| + 1) = (cfNN : ENNReal) := by
    change ENNReal.ofReal (cfNN : ℝ) = (cfNN : ENNReal)
    exact ENNReal.ofReal_coe_nnreal
  calc edist (f u * g u) (f v * g v)
    _ = ENNReal.ofReal |f u * g u - f v * g v| := by simp [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal ((|g x| + 1) * |f u - f v| + (|f x| + 1) * |g u - g v|) :=
        ENNReal.ofReal_le_ofReal hmul
    _ = (cgNN : ENNReal) * edist (f u) (f v) + (cfNN : ENNReal) * edist (g u) (g v) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hcg, hcf]
        simp [edist_dist, Real.dist_eq]
    _ ≤ (cgNN : ENNReal) * (Kf * edist u v) + (cfNN : ENNReal) * (Kg * edist u v) := by
        have h1 := hKf hu.1.1.1 hv.1.1.1
        have h2 := hKg hu.1.1.2 hv.1.1.2
        gcongr
    _ = ((cgNN * Kf + cfNN * Kg : ℝ≥0) : ENNReal) * edist u v := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul, add_mul, mul_assoc, mul_assoc]

private lemma locallyLipschitz_const_mul_real {E : Type*} [PseudoEMetricSpace E]
    (c : ℝ) {f : E → ℝ} (hf : LocallyLipschitz f) :
    LocallyLipschitz (fun x ↦ c * f x) :=
  locallyLipschitz_mul_real (LocallyLipschitz.const c) hf

private lemma locallyLipschitz_pow_real {E : Type*} [PseudoEMetricSpace E]
    {f : E → ℝ} (hf : LocallyLipschitz f) : ∀ n : ℕ, LocallyLipschitz (fun x ↦ f x ^ n)
  | 0 => by simpa only [pow_zero] using LocallyLipschitz.const (1 : ℝ)
  | n + 1 => by
      simpa only [pow_succ] using
        locallyLipschitz_mul_real (locallyLipschitz_pow_real hf n) hf

private lemma locallyLipschitz_abs_real {E : Type*} [PseudoEMetricSpace E]
    {f : E → ℝ} (hf : LocallyLipschitz f) : LocallyLipschitz (fun x ↦ |f x|) :=
  (LipschitzWith.mk_one (f := (abs : ℝ → ℝ)) fun u v ↦ by
    simpa only [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub u v).locallyLipschitz.comp hf

private lemma locallyLipschitz_piLp_toLp {E : Type*} [PseudoEMetricSpace E] {n : ℕ}
    {f : Fin n → E → ℝ} (hf : ∀ i : Fin n, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x ↦ WithLp.toLp 2 fun i ↦ f i x) := by
  intro x
  choose K t ht hK using fun i ↦ hf i x
  refine ⟨∑ i : Fin n, K i, ⋂ i : Fin n, t i, Filter.iInter_mem.mpr ht, fun u hu v hv ↦ ?_⟩
  have hnorm_sum : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ ≤ ∑ i : Fin n, |w i| := fun w ↦ by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_sq : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ),
        (∀ a ∈ s, 0 ≤ g a) → ∑ a ∈ s, (g a) ^ 2 ≤ (∑ a ∈ s, g a) ^ 2 := fun s g hg ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
        have h1 := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
        have h2 : 0 ≤ 2 * g a * ∑ b ∈ s, g b :=
          mul_nonneg (mul_nonneg zero_le_two (hg a (Finset.mem_insert_self _ _)))
            (Finset.sum_nonneg fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
        linarith
    simpa only [Real.norm_eq_abs] using
      hsum_sq Finset.univ (fun i ↦ |w i|) fun _ _ ↦ abs_nonneg _
  have hdist : edist (WithLp.toLp 2 fun i ↦ f i u) (WithLp.toLp 2 fun i ↦ f i v) ≤
      ∑ i : Fin n, edist (f i u) (f i v) := by
    rw [edist_dist, dist_eq_norm]
    calc ENNReal.ofReal ‖(WithLp.toLp 2 fun i ↦ f i u) - (WithLp.toLp 2 fun i ↦ f i v)‖
      _ ≤ ENNReal.ofReal (∑ i : Fin n, |f i u - f i v|) :=
          ENNReal.ofReal_le_ofReal (hnorm_sum _)
      _ = ∑ i : Fin n, edist (f i u) (f i v) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
          simp [edist_dist, Real.dist_eq]
  calc edist (WithLp.toLp 2 fun i ↦ f i u) (WithLp.toLp 2 fun i ↦ f i v)
    _ ≤ ∑ i : Fin n, edist (f i u) (f i v) := hdist
    _ ≤ ∑ i : Fin n, (K i : ENNReal) * edist u v :=
        Finset.sum_le_sum fun i _ ↦ hK i (Set.mem_iInter.mp hu i) (Set.mem_iInter.mp hv i)
    _ = ((∑ i : Fin n, K i : ℝ≥0) : ENNReal) * edist u v := by
        rw [← Finset.sum_mul]; norm_cast

private lemma lipschitzWith_comp_clampBall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LocallyLipschitz f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzWith K (fun w ↦ f (clampBall R w)) := by
  obtain ⟨K₀, hK₀⟩ :=
    (hf.locallyLipschitzOn.mono (subset_univ _)).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
  refine ⟨K₀ * 2, fun u v ↦ ?_⟩
  have hu : clampBall R u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_clampBall_le hR u
  have hv : clampBall R v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_clampBall_le hR v
  have h1 := hK₀ hu hv
  have h2 := lipschitzWith_clampBall (E := EuclideanSpace ℝ (Fin n)) hR u v
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (by simpa only [ENNReal.coe_ofNat] using h2)
    (by positivity))


end Helpers

/-! ### 2. Duffing Oscillator Closed-Loop Witness -/

section DuffingWitness

private noncomputable def duffingVF (w : EuclideanSpace ℝ (Fin 7)) :
    EuclideanSpace ℝ (Fin 7) :=
  let x0 := w 0
  let x1 := w 1
  let z := w 2
  let th0 := w 3
  let th1 := w 4
  let th2 := w 5
  let ph := w 6
  let y := x1 + x0
  let fth := (-0.1 : ℝ) * x1 + 4 * x0 + (-2 : ℝ) * x0 ^ 3
  let fthhat := x1 * th0 + x0 * th1 + x0 ^ 3 * th2
  let g := |fthhat| + 1
  let η := -x1 - ph * y - g * satScalar 1 y
  WithLp.toLp 2 ![x1, fth - z + η, fth - fthhat - z, x1 * z, x0 * z, x0 ^ 3 * z, y ^ 2]

private lemma duffingVF_apply (w : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    duffingVF w i =
      let x0 := w 0
      let x1 := w 1
      let z := w 2
      let th0 := w 3
      let th1 := w 4
      let th2 := w 5
      let ph := w 6
      let y := x1 + x0
      let fth := (-0.1 : ℝ) * x1 + 4 * x0 + (-2 : ℝ) * x0 ^ 3
      let fthhat := x1 * th0 + x0 * th1 + x0 ^ 3 * th2
      let g := |fthhat| + 1
      let η := -x1 - ph * y - g * satScalar 1 y
      ![x1, fth - z + η, fth - fthhat - z, x1 * z, x0 * z, x0 ^ 3 * z, y ^ 2] i := rfl

private lemma locallyLipschitz_duffingVF : LocallyLipschitz duffingVF := by
  have hx0 := locallyLipschitz_coord_piLp (0 : Fin 7)
  have hx1 := locallyLipschitz_coord_piLp (1 : Fin 7)
  have hz := locallyLipschitz_coord_piLp (2 : Fin 7)
  have hth0 := locallyLipschitz_coord_piLp (3 : Fin 7)
  have hth1 := locallyLipschitz_coord_piLp (4 : Fin 7)
  have hth2 := locallyLipschitz_coord_piLp (5 : Fin 7)
  have hph := locallyLipschitz_coord_piLp (6 : Fin 7)
  have hx0_3 := locallyLipschitz_pow_real hx0 3
  have hy := locallyLipschitz_add_real hx1 hx0
  have hfth := locallyLipschitz_add_real
    (locallyLipschitz_add_real (locallyLipschitz_const_mul_real (-0.1) hx1)
      (locallyLipschitz_const_mul_real 4 hx0))
    (locallyLipschitz_const_mul_real (-2) hx0_3)
  have hfthhat := locallyLipschitz_add_real
    (locallyLipschitz_add_real (locallyLipschitz_mul_real hx1 hth0)
      (locallyLipschitz_mul_real hx0 hth1))
    (locallyLipschitz_mul_real hx0_3 hth2)
  have hg := locallyLipschitz_add_real (locallyLipschitz_abs_real hfthhat)
    (LocallyLipschitz.const 1)
  have hsat : LocallyLipschitz (fun w : EuclideanSpace ℝ (Fin 7) ↦ satScalar 1 (w 1 + w 0)) :=
    (lipschitzWith_satScalar one_pos).locallyLipschitz.comp hy
  have hη := locallyLipschitz_sub_real
    (locallyLipschitz_sub_real (locallyLipschitz_const_mul_real (-1) hx1)
      (locallyLipschitz_mul_real hph hy))
    (locallyLipschitz_mul_real hg hsat)
  have hcoords : ∀ i : Fin 7, LocallyLipschitz (fun w ↦ duffingVF w i) := fun i ↦ by
    fin_cases i <;> simp only [duffingVF_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    · exact hx1
    · exact locallyLipschitz_add_real (locallyLipschitz_sub_real hfth hz)
        (by simpa only [neg_one_mul] using hη)
    · exact locallyLipschitz_sub_real (locallyLipschitz_sub_real hfth hfthhat) hz
    · exact locallyLipschitz_mul_real hx1 hz
    · exact locallyLipschitz_mul_real hx0 hz
    · exact locallyLipschitz_mul_real hx0_3 hz
    · exact locallyLipschitz_pow_real hy 2
  have heq : duffingVF = fun w ↦ WithLp.toLp 2 fun i : Fin 7 ↦ duffingVF w i := by
    ext w i
    rfl
  rw [heq]
  exact locallyLipschitz_piLp_toLp hcoords

private lemma duffing_coord_hasDerivAt {w : ℝ → EuclideanSpace ℝ (Fin 7)} {t : ℝ}
    (hw : HasDerivAt w (duffingVF (w t)) t) (i : Fin 7) :
    HasDerivAt (fun s ↦ w s i) (duffingVF (w t) i) t :=
  (PiLp.proj 2 (fun _ : Fin 7 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hw

private lemma duffing_lyapOne_bound {w : ℝ → EuclideanSpace ℝ (Fin 7)} {T : ℝ}
    (hT : 0 ≤ T) (hw0 : w 0 = WithLp.toLp 2 ![(0.5 : ℝ), 0, 0, 0, 0, 0, 0])
    (hw_deriv : ∀ t ∈ Icc 0 T, HasDerivAt w (duffingVF (w t)) t) :
    (∀ t ∈ Icc 0 T,
      (w t 2) ^ 2 ≤ 20.01 ∧
        (w t 3 + 0.1) ^ 2 + (w t 4 - 4) ^ 2 + (w t 5 + 2) ^ 2 ≤ 20.01) ∧
    ∫ t in (0 : ℝ)..T, (w t 2) ^ 2 ≤ 10.005 := by
  let V : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * (w t 2) ^ 2 +
      (1 / 2 : ℝ) * ((w t 3 + 0.1) ^ 2 + (w t 4 - 4) ^ 2 + (w t 5 + 2) ^ 2)
  have hVd : ∀ t ∈ Icc 0 T, HasDerivAt V (-(w t 2) ^ 2) t := fun t ht ↦ by
    have hd := hw_deriv t ht
    have hpow := ((duffing_coord_hasDerivAt hd 2).pow 2).const_mul (1 / 2 : ℝ)
    have hsum := ((((duffing_coord_hasDerivAt hd 3).add_const 0.1).pow 2).add
      (((duffing_coord_hasDerivAt hd 4).sub_const 4).pow 2) |>.add
      (((duffing_coord_hasDerivAt hd 5).add_const 2).pow 2)).const_mul (1 / 2 : ℝ)
    refine (hpow.add hsum).congr_deriv ?_
    simp only [duffingVF_apply, Fin.isValue, Matrix.cons_val]
    ring
  have hV_nonneg : ∀ t, 0 ≤ V t := fun t ↦ by dsimp [V]; positivity
  have hV0 : V 0 = 10.005 := by dsimp [V]; rw [hw0]; norm_num
  have hV_le : ∀ t ∈ Icc 0 T, V t ≤ V 0 := fun t ht ↦ by
    have hint : IntervalIntegrable (fun s ↦ -(w s 2) ^ 2) volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1 fun s hs ↦
        ((duffing_coord_hasDerivAt (hw_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
          2).continuousAt.continuousWithinAt.pow 2).neg
    have hmono := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hVd s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩) hint
    have hint_nonpos : ∫ s in (0 : ℝ)..t, -(w s 2) ^ 2 ≤ 0 := by
      have h0 := intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
        fun s _ ↦ neg_nonpos.mpr (sq_nonneg _)
      simpa only [intervalIntegral.integral_zero] using h0
    linarith
  have hbd : ∀ t ∈ Icc 0 T,
      (w t 2) ^ 2 ≤ 20.01 ∧
        (w t 3 + 0.1) ^ 2 + (w t 4 - 4) ^ 2 + (w t 5 + 2) ^ 2 ≤ 20.01 := fun t ht ↦ by
    have hVt := hV_le t ht
    rw [hV0] at hVt
    dsimp [V] at hVt
    constructor <;> nlinarith [sq_nonneg (w t 2), sq_nonneg (w t 3 + 0.1),
      sq_nonneg (w t 4 - 4), sq_nonneg (w t 5 + 2)]
  have hint : ∫ t in (0 : ℝ)..T, (w t 2) ^ 2 ≤ 10.005 := by
    have hcont : ContinuousOn (fun t ↦ -(w t 2) ^ 2) (Icc 0 T) := fun s hs ↦
      ((duffing_coord_hasDerivAt (hw_deriv s hs) 2).continuousAt.continuousWithinAt.pow 2).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hVd s (uIcc_of_le hT ▸ hs)) (hcont.intervalIntegrable_of_Icc hT)
    rw [intervalIntegral.integral_neg] at hftc
    linarith [hV_nonneg T, hV0]
  exact ⟨hbd, hint⟩

private lemma duffing_lyapTwo_bound {w : ℝ → EuclideanSpace ℝ (Fin 7)} {T : ℝ}
    (hT : 0 ≤ T) (hw0 : w 0 = WithLp.toLp 2 ![(0.5 : ℝ), 0, 0, 0, 0, 0, 0])
    (hw_cont : Continuous w)
    (hw_deriv : ∀ t ∈ Icc 0 T, HasDerivAt w (duffingVF (w t)) t)
    (hint_z : ∫ t in (0 : ℝ)..T, (w t 2) ^ 2 ≤ 10.005) :
    (w T 1 + w T 0) ^ 2 / 2 + (w T 0) ^ 4 / 2 + 5 * (w T 0) ^ 2 / 2 +
      (w T 6 - 10) ^ 2 / 2 ≤ 55.78375 := by
  let L : ℝ → ℝ := fun t ↦
    (w t 1 + w t 0) ^ 2 / 2 + (w t 0) ^ 4 / 2 + 5 * (w t 0) ^ 2 / 2 + (w t 6 - 10) ^ 2 / 2
  let L' : ℝ → ℝ := fun t ↦
    (w t 1 + w t 0) * (duffingVF (w t) 1 + duffingVF (w t) 0) +
      2 * (w t 0) ^ 3 * (duffingVF (w t) 0) +
      5 * (w t 0) * (duffingVF (w t) 0) +
      (w t 6 - 10) * (duffingVF (w t) 6)
  have hLd : ∀ t ∈ Icc 0 T, HasDerivAt L (L' t) t := fun t ht ↦ by
    have hd := hw_deriv t ht
    have d0 := duffing_coord_hasDerivAt hd 0
    have d1 := duffing_coord_hasDerivAt hd 1
    have d6 := (duffing_coord_hasDerivAt hd 6).sub_const 10
    have h1 := ((d1.add d0).pow 2).div_const 2
    have h2 := (d0.pow 4).div_const 2
    have h3 := ((d0.pow 2).const_mul 5).div_const 2
    have h4 := (d6.pow 2).div_const 2
    refine (((h1.add h2).add h3).add h4).congr_deriv ?_
    dsimp [L']
    ring
  have hL'_le : ∀ t : ℝ, L' t ≤ (1 / 2 : ℝ) * (w t 2) ^ 2 := fun t ↦ by
    let x0 := w t 0
    let x1 := w t 1
    let z := w t 2
    let ph := w t 6
    let y := x1 + x0
    let fthhat := x1 * w t 3 + x0 * w t 4 + x0 ^ 3 * w t 5
    let g := |fthhat| + 1
    have hg_nn : 0 ≤ g := by dsimp [g]; positivity
    have hgsat_nn : 0 ≤ g * (satScalar 1 y * y) :=
      mul_nonneg hg_nn (satScalar_mul_self_nonneg 1 y)
    have hid : L' t + 2 * x0 ^ 4 + g * (satScalar 1 y * y) +
        2.5 * (x0 - 0.82 * y) ^ 2 + 2.5 * (x0 - y) ^ 2 +
        0.5 * (y + z) ^ 2 + 5.419 * y ^ 2 = (1 / 2 : ℝ) * z ^ 2 := by
      dsimp only [L', x0, x1, z, ph, y, fthhat, g]
      simp only [duffingVF_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    nlinarith [sq_nonneg (x0 ^ 2), sq_nonneg (x0 - 0.82 * y), sq_nonneg (x0 - y),
      sq_nonneg (y + z), sq_nonneg y]
  have hVF_cont : Continuous (fun t ↦ duffingVF (w t)) :=
    locallyLipschitz_duffingVF.continuous.comp hw_cont
  have hL'_cont : Continuous L' := by
    have hc : ∀ i : Fin 7, Continuous (fun t ↦ w t i) := fun i ↦
      (PiLp.continuous_apply 2 _ i).comp hw_cont
    have hdc : ∀ i : Fin 7, Continuous (fun t ↦ duffingVF (w t) i) := fun i ↦
      (PiLp.continuous_apply 2 _ i).comp hVF_cont
    exact (((((hc 1).add (hc 0)).mul ((hdc 1).add (hdc 0))).add
      (((continuous_const.mul ((hc 0).pow 3)).mul (hdc 0)))).add
      ((continuous_const.mul (hc 0)).mul (hdc 0))).add
      (((hc 6).sub continuous_const).mul (hdc 6))
  have hz_cont : Continuous (fun t ↦ (1 / 2 : ℝ) * (w t 2) ^ 2) :=
    continuous_const.mul (((PiLp.continuous_apply 2 _ 2).comp hw_cont).pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hLd s (uIcc_of_le hT ▸ hs)) (hL'_cont.intervalIntegrable 0 T)
  have hint_mono : ∫ t in (0 : ℝ)..T, L' t ≤ ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (w t 2) ^ 2 :=
    intervalIntegral.integral_mono_on hT (hL'_cont.intervalIntegrable 0 T)
      (hz_cont.intervalIntegrable 0 T) fun t _ ↦ hL'_le t
  have hL0 : L 0 = 50.78125 := by dsimp [L]; rw [hw0]; norm_num
  have hmul_int : ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (w t 2) ^ 2 =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, (w t 2) ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have hLT : L T ≤ 55.78375 := by linarith [hftc, hint_mono, hmul_int, hint_z, hL0]
  exact hLT

private lemma duffing_quad_contradiction {a0 a1 a2 a3 a4 a5 a6 : ℝ}
    (hz : a2 ^ 2 ≤ 20.01)
    (hth : (a3 + 0.1) ^ 2 + (a4 - 4) ^ 2 + (a5 + 2) ^ 2 ≤ 20.01)
    (hL : (a1 + a0) ^ 2 / 2 + a0 ^ 4 / 2 + 5 * a0 ^ 2 / 2 + (a6 - 10) ^ 2 / 2 ≤ 55.78375)
    (hge : (45 : ℝ) ^ 2 ≤ a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) :
    False := by
  have ha0 : a0 ^ 2 ≤ 22.4 := by
    nlinarith [sq_nonneg (a1 + a0), sq_nonneg (a0 ^ 2), sq_nonneg (a6 - 10)]
  have hy : (a1 + a0) ^ 2 ≤ 112 := by
    nlinarith [sq_nonneg (a0 ^ 2), sq_nonneg a0, sq_nonneg (a6 - 10)]
  have ha1 : a1 ^ 2 ≤ 268.8 := by
    have h1 : a1 ^ 2 ≤ 2 * (a1 + a0) ^ 2 + 2 * a0 ^ 2 := by nlinarith [sq_nonneg (a1 + 2 * a0)]
    linarith
  have ha6 : a6 ^ 2 ≤ 424 := by
    have h1 : (a6 - 10) ^ 2 ≤ 112 := by
      nlinarith [sq_nonneg (a1 + a0), sq_nonneg (a0 ^ 2), sq_nonneg a0]
    nlinarith [sq_nonneg (a6 - 20)]
  have hth_sq : a3 ^ 2 + a4 ^ 2 + a5 ^ 2 ≤ 80.04 := by
    have h1 : a3 ^ 2 ≤ 2 * (a3 + 0.1) ^ 2 + 0.02 := by nlinarith [sq_nonneg (a3 + 0.2)]
    have h2 : a4 ^ 2 ≤ 2 * (a4 - 4) ^ 2 + 32 := by nlinarith [sq_nonneg (a4 - 8)]
    have h3 : a5 ^ 2 ≤ 2 * (a5 + 2) ^ 2 + 8 := by nlinarith [sq_nonneg (a5 + 4)]
    linarith
  linarith

private lemma duffing_trap_45 {w : ℝ → EuclideanSpace ℝ (Fin 7)}
    (hw0 : w 0 = WithLp.toLp 2 ![(0.5 : ℝ), 0, 0, 0, 0, 0, 0])
    (hw_cont : Continuous w)
    (hw_deriv : ∀ t : ℝ, HasDerivAt w (duffingVF (clampBall 50 (w t))) t) :
    ∀ t ≥ (0 : ℝ), ‖w t‖ < 45 := by
  have hw_norm0 : ‖w 0‖ = 0.5 := by
    rw [hw0, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 7, ‖(WithLp.toLp 2 ![(0.5 : ℝ), 0, 0, 0, 0, 0, 0] :
        EuclideanSpace ℝ (Fin 7)) i‖ ^ 2 = (0.5 : ℝ) ^ 2 := by
      simp [Fin.sum_univ_succ]
    rw [hsq, Real.sqrt_sq (by norm_num)]
  by_contra hnot
  push Not at hnot
  let Sbad : Set ℝ := {t : ℝ | 0 ≤ t ∧ 45 ≤ ‖w t‖}
  have hSbad_closed : IsClosed Sbad :=
    isClosed_Ici.inter (isClosed_le continuous_const hw_cont.norm)
  have hSbad_bdd : BddBelow Sbad := ⟨0, fun _ ht ↦ ht.1⟩
  let T := sInf Sbad
  have hT_mem : T ∈ Sbad := hSbad_closed.csInf_mem hnot hSbad_bdd
  have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 ↦ by
    have hge := hT_mem.2
    rw [← h0, hw_norm0] at hge
    norm_num at hge
  have hlt_on : ∀ t ∈ Ico 0 T, ‖w t‖ < 45 := fun t ht ↦ by
    by_contra hge
    exact (not_le_of_gt ht.2) (csInf_le hSbad_bdd ⟨ht.1, le_of_not_gt hge⟩)
  have hT_le : ‖w T‖ ≤ 45 := by
    have hev : ∀ᶠ t in 𝓝[<] T, ‖w t‖ ≤ 45 :=
      eventually_of_mem (Ioo_mem_nhdsLT hT_pos) fun t ht ↦ (hlt_on t ⟨ht.1.le, ht.2⟩).le
    exact le_of_tendsto (hw_cont.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hle_50 : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ 50 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · linarith
    · exact (hlt_on t ⟨ht.1, hlt⟩).le.trans (by norm_num)
  have hw_unclamped : ∀ t ∈ Icc 0 T, HasDerivAt w (duffingVF (w t)) t := fun t ht ↦ by
    have hd := hw_deriv t
    rwa [clampBall_eq_self (by norm_num) (hle_50 t ht)] at hd
  obtain ⟨hV_bd, hint_z⟩ := duffing_lyapOne_bound hT_mem.1 hw0 hw_unclamped
  have hL_bd := duffing_lyapTwo_bound hT_mem.1 hw0 hw_cont hw_unclamped hint_z
  have hVT := hV_bd T (right_mem_Icc.mpr hT_mem.1)
  have hnorm_sq_T : ‖w T‖ ^ 2 =
      (w T 0) ^ 2 + (w T 1) ^ 2 + (w T 2) ^ 2 + (w T 3) ^ 2 + (w T 4) ^ 2 +
        (w T 5) ^ 2 + (w T 6) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    ring
  have h45_sq : (45 : ℝ) ^ 2 ≤ ‖w T‖ ^ 2 := by nlinarith [hT_mem.2]
  rw [hnorm_sq_T] at h45_sq
  exact duffing_quad_contradiction hVT.1 hVT.2 hL_bd h45_sq

private lemma duffingReg_mulVec_apply (ξ : EuclideanSpace ℝ (Fin 2 × Fin 1))
    (v : EuclideanSpace ℝ (Fin 3)) :
    (duffingRegressor ξ *ᵥ v.ofLp) 0 =
      ξ (0, 0) * v 0 + ξ (1, 0) * v 1 + (ξ (1, 0)) ^ 3 * v 2 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, duffingRegressor_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma duffingReg_transpose_mulVec (ξ : EuclideanSpace ℝ (Fin 2 × Fin 1)) (z : ℝ) :
    (WithLp.toLp 2 ((duffingRegressor ξ)ᵀ *ᵥ ![z]) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![ξ (0, 0) * z, ξ (1, 0) * z, (ξ (1, 0)) ^ 3 * z] := by
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, duffingRegressor_apply]

private lemma duffing_aux_eq {w : ℝ → EuclideanSpace ℝ (Fin 7)}
    (hw0 : w 0 = WithLp.toLp 2 ![(0.5 : ℝ), 0, 0, 0, 0, 0, 0])
    (hw_cont : Continuous w)
    (hw_unclamped : ∀ t ≥ (0 : ℝ), HasDerivAt w (duffingVF (w t)) t)
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)} {θhat : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ}
    (hx1_eq : ∀ t : ℝ, x 1 t = w t 1 • eUnit)
    (hFthhat_vec : ∀ t : ℝ,
      WithLp.toLp 2 (duffingRegressor (stateVec 1 x t) *ᵥ (θhat t).ofLp) =
      (w t 1 * w t 3 + w t 0 * w t 4 + (w t 0) ^ 3 * w t 5) • eUnit)
    (hη_eq : ∀ t : ℝ,
      adaptiveFeedback duffingRegressor (fun _ _ ↦ 0) ![1] 1 1 x θhat φ t =
      (-w t 1 - w t 6 * (w t 1 + w t 0) -
        (|w t 1 * w t 3 + w t 0 * w t 4 + (w t 0) ^ 3 * w t 5| + 1) *
          satScalar 1 (w t 1 + w t 0)) • eUnit) :
    ∀ t ≥ (0 : ℝ),
      adaptiveAux 1 duffingRegressor (fun _ ↦ 0) (fun _ _ ↦ 0) ![1] 1 1 x θhat φ t =
      w t 2 • eUnit := fun t ht ↦ by
  let integrand : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦
    WithLp.toLp 2 (duffingRegressor (stateVec 1 x s) *ᵥ (θhat s).ofLp) + 0 +
      adaptiveFeedback duffingRegressor (fun _ _ ↦ 0) ![1] 1 1 x θhat φ s
  have hint_eq : ∀ s : ℝ,
      integrand s = ((w s 1 * w s 3 + w s 0 * w s 4 + (w s 0) ^ 3 * w s 5) +
        (-w s 1 - w s 6 * (w s 1 + w s 0) -
          (|w s 1 * w s 3 + w s 0 * w s 4 + (w s 0) ^ 3 * w s 5| + 1) *
            satScalar 1 (w s 1 + w s 0))) • eUnit := fun s ↦ by
    dsimp only [integrand]
    rw [hFthhat_vec s, add_zero, hη_eq s, ← add_smul]
  have hint_cont : Continuous integrand := by
    rw [show integrand = fun s ↦ ((w s 1 * w s 3 + w s 0 * w s 4 + (w s 0) ^ 3 * w s 5) +
        (-w s 1 - w s 6 * (w s 1 + w s 0) -
          (|w s 1 * w s 3 + w s 0 * w s 4 + (w s 0) ^ 3 * w s 5| + 1) *
            satScalar 1 (w s 1 + w s 0))) • eUnit from funext hint_eq]
    have hc : ∀ j : Fin 7, Continuous (fun s ↦ w s j) := fun j ↦
      (PiLp.continuous_apply 2 _ j).comp hw_cont
    have hs := (continuous_satScalar 1).comp ((hc 1).add (hc 0))
    have hf := (((hc 1).mul (hc 3)).add ((hc 0).mul (hc 4))).add (((hc 0).pow 3).mul (hc 5))
    exact (hf.add ((((hc 1).neg).sub ((hc 6).mul ((hc 1).add (hc 0)))).sub
      ((hf.abs.add continuous_const).mul hs))).smul continuous_const
  let zdiff : ℝ → EuclideanSpace ℝ (Fin 1) := fun u ↦
    adaptiveAux 1 duffingRegressor (fun _ ↦ 0) (fun _ _ ↦ 0) ![1] 1 1 x θhat φ u -
      w u 2 • eUnit
  have hzdiff_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt zdiff 0 (Ici 0) s := fun s hs ↦ by
    have hd := hw_unclamped s hs
    have hd1 : HasDerivAt (x 1) (duffingVF (w s) 1 • eUnit) s := by
      rw [show x 1 = fun u ↦ w u 1 • eUnit from funext hx1_eq]
      exact (duffing_coord_hasDerivAt hd 1).smul_const eUnit
    have hd2 : HasDerivAt (fun u ↦ w u 2 • eUnit) (duffingVF (w s) 2 • eUnit) s :=
      (duffing_coord_hasDerivAt hd 2).smul_const eUnit
    have hprim : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, integrand τ) (integrand s) s :=
      (hint_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
    have hz_eq_fun : zdiff = fun u ↦ (x 1 u - ∫ τ in (0 : ℝ)..u, integrand τ) - w u 2 • eUnit :=
      funext fun u ↦ by simp only [zdiff, adaptiveAux_def, integrand]
    rw [hz_eq_fun]
    refine ((hd1.sub hprim).sub hd2).hasDerivWithinAt.congr_deriv ?_
    rw [hint_eq s, ← sub_smul, ← sub_smul]
    have h0 : duffingVF (w s) 1 -
        ((w s 1 * w s 3 + w s 0 * w s 4 + (w s 0) ^ 3 * w s 5) +
          (-w s 1 - w s 6 * (w s 1 + w s 0) -
            (|w s 1 * w s 3 + w s 0 * w s 4 + (w s 0) ^ 3 * w s 5| + 1) *
              satScalar 1 (w s 1 + w s 0))) -
        duffingVF (w s) 2 = 0 := by
      simp only [duffingVF_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [h0, zero_smul]
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hzdiff_deriv (fun _ _ ↦ norm_zero.le) h0_mem ht
  have hzdiff0 : zdiff 0 = 0 := by
    rw [show zdiff 0 = x 1 0 - 0 - w 0 2 • eUnit by simp [zdiff, adaptiveAux_def], hx1_eq 0, hw0]
    simp
  rw [hzdiff0, sub_zero, zero_mul, norm_le_zero_iff] at hmvt
  exact sub_eq_zero.mp hmvt

private lemma duffing_isClosedLoop {w : ℝ → EuclideanSpace ℝ (Fin 7)}
    (hw0 : w 0 = WithLp.toLp 2 ![(0.5 : ℝ), 0, 0, 0, 0, 0, 0])
    (hw_cont : Continuous w)
    (hw_unclamped : ∀ t ≥ (0 : ℝ), HasDerivAt w (duffingVF (w t)) t) :
    let xr : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let σ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun j t ↦
      match j with
      | 0 => WithLp.toLp 2 ![w t 0]
      | 1 => WithLp.toLp 2 ![w t 1]
      | _ => 0
    let θhat : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![w t 3, w t 4, w t 5]
    let φ : ℝ → ℝ := fun t ↦ w t 6
    IsClosedLoop 1 duffingRegressor duffingTheta σ xr ![1] 1 1 1 1 1 x θhat φ := by
  intro xr σ x θhat φ
  have hx0_eq : ∀ t : ℝ, x 0 t = w t 0 • eUnit := fun t ↦ by
    ext i; fin_cases i; simp [x, eUnit]
  have hx1_eq : ∀ t : ℝ, x 1 t = w t 1 • eUnit := fun t ↦ by
    ext i; fin_cases i; simp [x, eUnit]
  have hstate_eq : ∀ t : ℝ,
      (stateVec 1 x t) (0, 0) = w t 1 ∧ (stateVec 1 x t) (1, 0) = w t 0 := fun t ↦ by
    simp [stateVec_apply, x]
  have hstate_zero : ∀ t : ℝ, stateVec 1 xr t = 0 := fun t ↦ by
    ext ⟨k, i⟩; simp [stateVec_apply, xr]
  have hF0 : duffingRegressor (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)) = 0 := by
    ext i j; fin_cases i; fin_cases j <;> simp [duffingRegressor_apply]
  have hFth_vec : ∀ t : ℝ,
      WithLp.toLp 2 (duffingRegressor (stateVec 1 x t) *ᵥ duffingTheta.ofLp) =
      ((-0.1 : ℝ) * w t 1 + 4 * w t 0 + (-2 : ℝ) * (w t 0) ^ 3) • eUnit := fun t ↦ by
    rw [PiLp.ext_iff, Fin.forall_fin_one]
    have h := duffingRhs_eq (stateVec 1 x t)
    rw [(hstate_eq t).1, (hstate_eq t).2] at h
    simpa [eUnit] using h
  have hFthhat_vec : ∀ t : ℝ,
      WithLp.toLp 2 (duffingRegressor (stateVec 1 x t) *ᵥ (θhat t).ofLp) =
      (w t 1 * w t 3 + w t 0 * w t 4 + (w t 0) ^ 3 * w t 5) • eUnit := fun t ↦ by
    rw [PiLp.ext_iff, Fin.forall_fin_one]
    have h := duffingReg_mulVec_apply (stateVec 1 x t) (θhat t)
    rw [(hstate_eq t).1, (hstate_eq t).2] at h
    simpa [θhat, eUnit] using h
  have hy_eq : ∀ t : ℝ, slidingOutput ![1] x xr t = (w t 1 + w t 0) • eUnit := fun t ↦ by
    rw [slidingOutput_eq, Fin.sum_univ_one]
    simp only [trackingError_def, xr, sub_zero, Fin.val_zero, Matrix.cons_val_zero, one_smul]
    rw [hx1_eq t, hx0_eq t, ← add_smul]
  have hg_eq : ∀ t : ℝ,
      adaptiveGain duffingRegressor (stateVec 1 x) (stateVec 1 xr) θhat 1 t =
      |w t 1 * w t 3 + w t 0 * w t 4 + (w t 0) ^ 3 * w t 5| + 1 := fun t ↦ by
    rw [adaptiveGain_def, hstate_zero t, hF0, sub_zero, hFthhat_vec t, norm_smul_eUnit]
  have hη_eq : ∀ t : ℝ,
      adaptiveFeedback duffingRegressor xr ![1] 1 1 x θhat φ t =
      (-w t 1 - w t 6 * (w t 1 + w t 0) -
        (|w t 1 * w t 3 + w t 0 * w t 4 + (w t 0) ^ 3 * w t 5| + 1) *
          satScalar 1 (w t 1 + w t 0)) • eUnit := fun t ↦ by
    rw [adaptiveFeedback_def, Fin.sum_univ_one, hy_eq t, hg_eq t, satVec_smul_eUnit]
    simp only [trackingError_def, xr, Fin.val_zero, zero_add, Matrix.cons_val_zero, one_smul,
      smul_smul, sub_eq_add_neg]
    rw [hx1_eq t, neg_zero, add_zero]
    simp_rw [← neg_smul]
    rw [← add_smul, ← add_smul]
  have hz_eq : ∀ t ≥ (0 : ℝ),
      adaptiveAux 1 duffingRegressor σ xr ![1] 1 1 x θhat φ t = w t 2 • eUnit :=
    duffing_aux_eq hw0 hw_cont hw_unclamped hx1_eq hFthhat_vec hη_eq
  rw [isClosedLoop_iff]
  refine ⟨one_pos, one_pos, one_pos, one_pos, posDef_one_fin, hurwitz_singleton_one,
    ?_, ?_, ?_, ?_⟩
  · intro j hj t ht
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    rw [show x 0 = fun u ↦ w u 0 • eUnit from funext hx0_eq]
    refine (duffing_coord_hasDerivAt (hw_unclamped t ht) 0).hasDerivWithinAt.smul_const
      eUnit |>.congr_deriv ?_
    rw [hx1_eq t]
    simp [duffingVF_apply]
  · intro t ht
    rw [show x 1 = fun u ↦ w u 1 • eUnit from funext hx1_eq]
    refine (duffing_coord_hasDerivAt (hw_unclamped t ht) 1).hasDerivWithinAt.smul_const
      eUnit |>.congr_deriv ?_
    rw [hFth_vec t, show σ t = 0 from rfl, add_zero, adaptiveControl_def, hz_eq t ht,
      show xr 1 0 = 0 from rfl, sub_zero, hη_eq t, smul_smul, ← add_smul, ← add_smul]
    congr 1
    simp only [duffingVF_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro t ht
    have hd := hw_unclamped t ht
    have hz' := hz_eq t ht
    have hxr0 : xr 1 0 = 0 := rfl
    have hfun : θhat = fun u ↦ w u 3 • WithLp.toLp 2 ![(1 : ℝ), 0, 0] +
        w u 4 • WithLp.toLp 2 ![0, (1 : ℝ), 0] + w u 5 • WithLp.toLp 2 ![0, 0, (1 : ℝ)] := by
      ext u j; fin_cases j <;> simp [θhat]
    rw [hz', hxr0, sub_zero, Matrix.one_mulVec, hfun]
    have hsum := (((duffing_coord_hasDerivAt hd 3).smul_const
      (WithLp.toLp 2 ![(1 : ℝ), 0, 0])).add
      ((duffing_coord_hasDerivAt hd 4).smul_const (WithLp.toLp 2 ![0, (1 : ℝ), 0]))).add
      ((duffing_coord_hasDerivAt hd 5).smul_const (WithLp.toLp 2 ![0, 0, (1 : ℝ)]))
    refine hsum.hasDerivWithinAt.congr_deriv ?_
    have hof : (w t 2 • eUnit).ofLp = ![w t 2] := by
      ext i; fin_cases i; simp [eUnit]
    rw [hof, duffingReg_transpose_mulVec, (hstate_eq t).1, (hstate_eq t).2]
    ext j
    fin_cases j <;> simp [duffingVF_apply]
  · intro t ht
    refine (duffing_coord_hasDerivAt (hw_unclamped t ht) 6).hasDerivWithinAt.congr_deriv ?_
    rw [hy_eq t, norm_smul_eUnit, sq_abs, one_mul]
    simp [duffingVF_apply]

/-- **Duffing oscillator closed-loop tracking and noninvasiveness witness**: there exists a global
closed-loop trajectory `(x, θhat, φ)` of the forced bi-stable Duffing oscillator `\eqref{Ex1Sys}`
starting away from the origin (`x 0 0 = 0.5 • eUnit ≠ 0`) that asymptotically stabilizes the
unstable origin (`stateVec 1 x t → 0`) while keeping `φ` and `adaptiveControl` uniformly bounded
and driving `adaptiveControl` to `0`. -/
theorem exists_duffing_closedLoop_witness :
    ∃ (x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1))
      (θhat : ℝ → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → ℝ),
      IsSmoothRef 1 (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) ∧
      IsNaturalResponse 1 duffingRegressor duffingTheta (fun _ ↦ 0) (fun _ _ ↦ 0) ∧
      x 0 0 = WithLp.toLp 2 ![(0.5 : ℝ)] ∧
      x 0 0 ≠ 0 ∧
      IsClosedLoop 1 duffingRegressor duffingTheta (fun _ ↦ 0) (fun _ _ ↦ 0)
        ![1] 1 1 1 1 1 x θhat φ ∧
      Tendsto (fun t ↦ stateVec 1 x t - stateVec 1 (fun _ _ ↦ 0) t) atTop (𝓝 0) ∧
      (∃ Bφ : ℝ, ∀ t ≥ (0 : ℝ), |φ t| ≤ Bφ) ∧
      (∃ Bu : ℝ, ∀ t ≥ (0 : ℝ),
        ‖adaptiveControl 1 duffingRegressor (fun _ ↦ 0) (fun _ _ ↦ 0)
          ![1] 1 1 1 x θhat φ t‖ ≤ Bu) ∧
      Tendsto (adaptiveControl 1 duffingRegressor (fun _ ↦ 0) (fun _ _ ↦ 0)
        ![1] 1 1 1 x θhat φ) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ :=
    lipschitzWith_comp_clampBall locallyLipschitz_duffingVF (by norm_num : (0 : ℝ) ≤ 50)
  let Fflow : ℝ → EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) :=
    fun _ w ↦ duffingVF (clampBall 50 w)
  have hFflow_cont : Continuous (Function.uncurry Fflow) :=
    hK.continuous.comp continuous_snd
  have hFflow_lip : ∀ τ : ℝ, ∀ u v, ‖Fflow τ u - Fflow τ v‖ ≤ (K : ℝ) * ‖u - v‖ :=
    fun _ u v ↦ by simpa only [Fflow, dist_eq_norm] using hK.dist_le_mul u v
  let w_init : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 ![(0.5 : ℝ), 0, 0, 0, 0, 0, 0]
  let w : ℝ → EuclideanSpace ℝ (Fin 7) := nonautFlowGlobal Fflow 0 w_init
  have hw0 : w 0 = w_init := nonautFlowGlobal_init Fflow 0 w_init
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (duffingVF (clampBall 50 (w t))) t := fun t ↦
    hasDerivAt_nonautFlowGlobal hFflow_cont hFflow_lip 0 w_init t
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦
    (hw_deriv t).continuousAt
  have hw_trap := duffing_trap_45 hw0 hw_cont hw_deriv
  have hw_unclamped : ∀ t ≥ (0 : ℝ), HasDerivAt w (duffingVF (w t)) t := fun t ht ↦ by
    have hd := hw_deriv t
    rwa [clampBall_eq_self (by norm_num) ((hw_trap t ht).le.trans (by norm_num))] at hd
  let xr : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let σ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun j t ↦
    match j with
    | 0 => WithLp.toLp 2 ![w t 0]
    | 1 => WithLp.toLp 2 ![w t 1]
    | _ => 0
  let θhat : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![w t 3, w t 4, w t 5]
  let φ : ℝ → ℝ := fun t ↦ w t 6
  have hxr_smooth : IsSmoothRef 1 xr := by
    rw [isSmoothRef_iff]
    exact ⟨fun j hj t ht ↦ hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin 1)),
      continuousOn_const⟩
  have hstate_zero : ∀ t : ℝ, stateVec 1 xr t = 0 := fun t ↦ by
    ext ⟨k, i⟩
    simp [stateVec_apply, xr]
  have hxr_nat : IsNaturalResponse 1 duffingRegressor duffingTheta σ xr := by
    rw [isNaturalResponse_iff]
    refine ⟨fun j hj t ht ↦ hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin 1)),
      fun t ht ↦ ?_⟩
    have hF0 : duffingRegressor (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)) = 0 := by
      ext i j; fin_cases i; fin_cases j <;> simp [duffingRegressor_apply]
    have hrhs : WithLp.toLp 2 (duffingRegressor (stateVec 1 xr t) *ᵥ duffingTheta.ofLp) + σ t =
        (0 : EuclideanSpace ℝ (Fin 1)) := by
      ext i; fin_cases i
      simp [hstate_zero t, hF0, σ]
    rw [hrhs]
    exact hasDerivWithinAt_const t (Ici 0) (0 : EuclideanSpace ℝ (Fin 1))
  have hx00 : x 0 0 = WithLp.toLp 2 ![(0.5 : ℝ)] := by
    ext i
    fin_cases i
    simp [x, hw0, w_init]
  have hx00_ne : x 0 0 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    rw [hx00] at hval
    norm_num at hval
  have hcl := duffing_isClosedLoop hw0 hw_cont hw_unclamped
  obtain ⟨hstate, hφ, hu_bd, hu_lim⟩ :=
    hcl.theoremmain_part1_of_isNaturalResponse locallyLipschitz_duffingRegressor continuousOn_const
      hxr_nat ⟨0, fun t _ ↦ by rw [hstate_zero t, norm_zero]⟩ hxr_smooth
      (fun _ _ ↦ rfl)
  exact ⟨x, θhat, φ, hxr_smooth, hxr_nat, hx00, hx00_ne, hcl, hstate, hφ, hu_bd, hu_lim⟩

end DuffingWitness

end Papers.arxiv_2307_09806
