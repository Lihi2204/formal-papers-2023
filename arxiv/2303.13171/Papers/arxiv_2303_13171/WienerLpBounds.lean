module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.WienerIntegral

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.VariationalSPDE.CylindricalAlgebra
import PaperLib.Probability.VariationalSPDE.CylindricalBdg
import PaperLib.Probability.VariationalSPDE.CylindricalDensity
import PaperLib.Probability.VariationalSPDE.CylindricalExistence
import PaperLib.Probability.VariationalSPDE.CylindricalGrid
import PaperLib.Probability.VariationalSPDE.CylindricalIntegral
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# General $L^p$ ($p > 1$) Increment and Doob Maximal Bounds for Cylindrical Wiener Integrals

This module extends `Papers.arxiv_2303_13171.WienerIntegral` from $L^2$ to arbitrary $L^p$
($1 < p < \infty$) via centered Gaussian scaling, Fatou's lemma from elementary step
approximants, and continuous-time Doob $L^p$ maximal inequalities (`TauCeti`), supporting the
arbitrary-exponent Lemma 1 (`lemma_sol_lp`) and increment regularity bounds
(`integral_rpow_truncSol_sub_le`, `integral_rpow_sol_sub_le`) for Łukasz Stępień,
*Adaptive step-size control for global approximation of SDEs driven by countably dimensional
Wiener process* (`arXiv:2303.13171v1`, submitted 2023-03-23) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13171.memLp_rpow_wienerInt_sub`: uniform $L^p$ ($1 < p$) membership and
  $O((s - u)^{p/2})$ increment bound for `wienerInt`.
* `Papers.arxiv_2303_13171.memLp_rpow_wienerIntInf_sub`: $L^p$ ($1 < p$) membership and
  $O((s - u)^{p/2})$ increment bound for `wienerIntInf`.
* `Papers.arxiv_2303_13171.integral_rpow_sSup_wienerInt_le`: uniform Doob $L^p$ ($1 < p$)
  maximal bound on `[0, T]` for `wienerInt`.
* `Papers.arxiv_2303_13171.integral_rpow_sSup_wienerIntInf_le`: Doob $L^p$ ($1 < p$) maximal
  bound on `[0, T]` for `wienerIntInf`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2303_13171

section LpBounds

private noncomputable instance instSeparableSpaceSeqL2Lp :
    TopologicalSpace.SeparableSpace SeqL2 := by
  refine ⟨Set.range (fun p : Σ M : ℕ, (Fin M → ℚ) ↦
    ∑ i : Fin p.1, (p.2 i : ℝ) • seqBasis i.1), Set.countable_range _, ?_⟩
  rw [Metric.dense_iff]
  intro v ε hε
  obtain ⟨N, hN⟩ := tendsto_atTop_nhds.mp (seqBasis.hasSum_repr v).tendsto_sum_nat
    (Metric.ball v (ε / 2)) (Metric.mem_ball_self (half_pos hε)) Metric.isOpen_ball
  let M : ℕ := max N 1
  have hM : N ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hball1 : dist (∑ i ∈ Finset.range M, seqBasis.repr v i • seqBasis i) v < ε / 2 :=
    Metric.mem_ball.mp (hN M hM)
  have hex : ∀ i : Fin M, ∃ q : ℚ, |seqBasis.repr v i.1 - (q : ℝ)| < ε / (2 * (M : ℝ)) := by
    intro i
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (sub_lt_self (seqBasis.repr v i.1) (show 0 < ε / (2 * (M : ℝ)) by positivity))
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hex
  refine ⟨∑ i : Fin M, (q i : ℝ) • seqBasis i.1, ?_, ⟨⟨M, q⟩, rfl⟩⟩
  rw [Metric.mem_ball]
  have hsum_eq : ∑ i ∈ Finset.range M, seqBasis.repr v i • seqBasis i =
      ∑ i : Fin M, seqBasis.repr v i.1 • seqBasis i.1 := by
    rw [← Fin.sum_univ_eq_sum_range]
  have hdiff : dist (∑ i : Fin M, (q i : ℝ) • seqBasis i.1)
      (∑ i ∈ Finset.range M, seqBasis.repr v i • seqBasis i) < ε / 2 := by
    rw [hsum_eq, dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin M, ((q i : ℝ) • seqBasis i.1 - seqBasis.repr v i.1 • seqBasis i.1)‖
        ≤ ∑ i : Fin M, ‖(q i : ℝ) • seqBasis i.1 - seqBasis.repr v i.1 • seqBasis i.1‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin M, |seqBasis.repr v i.1 - (q i : ℝ)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm,
            seqBasis.orthonormal.1 i.1, mul_one]
      _ < ∑ _ : Fin M, (ε / (2 * (M : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ hq i
      _ = (M : ℝ) * (ε / (2 * (M : ℝ))) := by simp
      _ = ε / 2 := by field_simp
  exact (dist_triangle _ _ _).trans_lt (by linarith)

private noncomputable def stdGaussAbsMoment (p : ℝ) : ℝ :=
  ∫ x : ℝ, |x| ^ p ∂gaussianReal 0 1

private lemma stdGaussAbsMoment_pos {p : ℝ} (hp : 0 ≤ p) :
    0 < stdGaussAbsMoment p := by
  have hint : Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal 0 1) := by
    have hmem : MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) (gaussianReal 0 1) :=
      memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp
    · simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp] using
        hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Ne.symm fun h0 ↦ ?_)
  have hae : ∀ᵐ x ∂gaussianReal 0 1, |x| ^ p = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hint).mp h0
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · obtain ⟨x, hx⟩ := hae.exists
    norm_num at hx
  · have hae2 : ∀ᵐ x ∂gaussianReal 0 1, x ^ 2 = 0 := by
      filter_upwards [hae] with x hx
      have habs : |x| = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg x) (Ne.symm hne)) p).ne' hx
      simp [abs_eq_zero.mp habs]
    have h2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 0 :=
      (integral_congr_ae hae2).trans (by simp)
    have hsq := integral_sq_gaussianReal (0 : ℝ) (1 : ℝ≥0)
    norm_num at hsq
    linarith

private lemma stdGaussAbsMoment_nonneg (p : ℝ) : 0 ≤ stdGaussAbsMoment p :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _

private lemma hasLaw_zero_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] :
    HasLaw (fun _ : Ω ↦ (0 : ℝ)) (gaussianReal 0 0) P := by
  refine ⟨aemeasurable_const, ?_⟩
  rw [gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]

private lemma hasLaw_gaussianReal_finset_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0}
    (s : Finset ℕ) (hmeas : ∀ m, Measurable (f m)) (hind : iIndepFun f P)
    (hlaw : ∀ m ∈ s, HasLaw (f m) (gaussianReal 0 (v m)) P) :
    HasLaw (fun ω ↦ ∑ m ∈ s, f m ω) (gaussianReal 0 (∑ m ∈ s, v m)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLaw_zero_gaussianReal P
  | insert a s ha ih =>
    have hdisj : Disjoint ({a} : Finset ℕ) s := Finset.disjoint_singleton_left.mpr ha
    have hind_fs := hind.indepFun_finset ({a} : Finset ℕ) s hdisj hmeas
    let φ₁ : (({a} : Finset ℕ) → ℝ) → ℝ := fun g ↦ g ⟨a, Finset.mem_singleton_self a⟩
    let φ₂ : (s → ℝ) → ℝ := fun g ↦ ∑ x : s, g x
    have hφ₁ : Measurable φ₁ := measurable_pi_apply _
    have hφ₂ : Measurable φ₂ := Finset.measurable_sum _ fun x _ ↦ measurable_pi_apply x
    have hind_ab : IndepFun (f a) (fun ω ↦ ∑ m ∈ s, f m ω) P := by
      have hc := hind_fs.comp hφ₁ hφ₂
      have heq₂ : (φ₂ ∘ fun ω (x : s) ↦ f x.1 ω) = fun ω ↦ ∑ m ∈ s, f m ω := by
        ext ω
        dsimp only [Function.comp_apply, φ₂]
        exact Finset.sum_coe_sort s (fun m ↦ f m ω)
      rwa [heq₂] at hc
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_ab
      (hlaw a (Finset.mem_insert_self a s))
      (ih fun m hm ↦ hlaw m (Finset.mem_insert_of_mem hm))
    rw [zero_add] at hmap
    have hsum : HasLaw (f a + fun ω ↦ ∑ m ∈ s, f m ω)
        (gaussianReal 0 (v a + ∑ m ∈ s, v m)) P :=
      ⟨(hlaw a (Finset.mem_insert_self a s)).aemeasurable.add
        (ih fun m hm ↦ hlaw m (Finset.mem_insert_of_mem hm)).aemeasurable, hmap⟩
    have hfn : (fun ω ↦ ∑ m ∈ insert a s, f m ω) =
        f a + fun ω ↦ ∑ m ∈ s, f m ω := by
      ext ω; simp [Finset.sum_insert ha]
    rwa [hfn, Finset.sum_insert ha]

private lemma hasLaw_elem_sub_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (c : ℕ → ℕ → ℝ) (M n : ℕ)
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Iic n)) {u s : ℝ≥0} (_hus : u ≤ s) :
    ∃ V : ℝ≥0, HasLaw
      (fun ω ↦ ∑ i ∈ Finset.range n, ∑ m ∈ Finset.range M,
        c i m * (W m (max u (min (τ (i + 1)) s)) ω - W m (max u (min (τ i) s)) ω))
      (gaussianReal 0 V) P := by
  have := hW.isProbabilityMeasure
  let a : ℕ → ℝ≥0 := fun i ↦ max u (min (τ i) s)
  let b : ℕ → ℝ≥0 := fun i ↦ max u (min (τ (i + 1)) s)
  have hab (i : ℕ) (hi : i < n) : a i ≤ b i :=
    max_le_max_left u (min_le_min_right s
      (hτ (mem_Iic.mpr hi.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)))
  have hba (i k : ℕ) (hik : i < k) (hk : k ≤ n) : b i ≤ a k :=
    max_le_max_left u (min_le_min_right s
      (hτ (mem_Iic.mpr ((Nat.succ_le_of_lt hik).trans hk)) (mem_Iic.mpr hk)
        (Nat.succ_le_of_lt hik)))
  let Z : ℕ → Ω → ℝ := fun i ω ↦ ∑ m ∈ Finset.range M, c i m * (W m (b i) ω - W m (a i) ω)
  have hZ_law (i : ℕ) (hi : i < n) : ∃ v : ℝ≥0, HasLaw (Z i) (gaussianReal 0 v) P := by
    let v_m : ℕ → ℝ≥0 := fun m ↦ ⟨(c i m) ^ 2, sq_nonneg _⟩ * (b i - a i)
    refine ⟨∑ m ∈ Finset.range M, v_m m, ?_⟩
    let fm : ℕ → Ω → ℝ := fun m ω ↦ c i m * (W m (b i) ω - W m (a i) ω)
    have hfm_meas (m : ℕ) : Measurable (fm m) :=
      measurable_const.mul
        (((hW.isCylindricalPreBrownian.adapted m (b i)).mono (ℱ.le _) le_rfl).sub
          ((hW.isCylindricalPreBrownian.adapted m (a i)).mono (ℱ.le _) le_rfl))
    have hfm_ind : iIndepFun fm P :=
      hW.iIndepFun.comp
        (fun m (g : ℝ≥0 → ℝ) ↦ c i m * (g (b i) - g (a i)))
        (fun m ↦ measurable_const.mul ((measurable_pi_apply (b i)).sub (measurable_pi_apply (a i))))
    have hfm_law (m : ℕ) (_ : m ∈ Finset.range M) : HasLaw (fm m) (gaussianReal 0 (v_m m)) P := by
      have hw := (hW.isBrownianReal m).toIsPreBrownianReal.hasLaw_sub_of_le (hab i hi)
      dsimp only [fm, v_m]
      convert gaussianReal_const_mul hw (c i m) using 2
      · rw [mul_zero]
      · rfl
    exact hasLaw_gaussianReal_finset_sum (Finset.range M) hfm_meas hfm_ind hfm_law
  suffices hrec : ∀ k ≤ n,
      StronglyMeasurable[ℱ (a k)] (fun ω ↦ ∑ i ∈ Finset.range k, Z i ω) ∧
      ∃ V : ℝ≥0, HasLaw (fun ω ↦ ∑ i ∈ Finset.range k, Z i ω) (gaussianReal 0 V) P from
    (hrec n le_rfl).2
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simp [stronglyMeasurable_const], 0, ?_⟩
    simpa using hasLaw_zero_gaussianReal P
  | succ k ih =>
    obtain ⟨hS_sm, V_k, hS_law⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨v_k, hv_k⟩ := hZ_law k (Nat.lt_of_succ_le hk)
    let S_k : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range k, Z i ω
    have hZ_sm_b : StronglyMeasurable[ℱ (b k)] (Z k) := by
      refine Finset.stronglyMeasurable_fun_sum (Finset.range M) fun m _ ↦ ?_
      refine StronglyMeasurable.const_mul ?_ (c k m)
      exact ((hW.isCylindricalPreBrownian.stronglyAdapted m (b k)).sub
        ((hW.isCylindricalPreBrownian.stronglyAdapted m (a k)).mono (ℱ.mono (hab k
          (Nat.lt_of_succ_le hk)))))
    have hbk_le : b k ≤ a (k + 1) := hba k (k + 1) (Nat.lt_succ_self k) hk
    have hak_le : a k ≤ a (k + 1) := (hab k (Nat.lt_of_succ_le hk)).trans hbk_le
    have hsum_fn : (fun ω ↦ ∑ i ∈ Finset.range (k + 1), Z i ω) = S_k + Z k := by
      ext ω; simp [S_k, Finset.sum_range_succ]
    refine ⟨?_, V_k + v_k, ?_⟩
    · rw [hsum_fn]
      exact (hS_sm.mono (ℱ.mono hak_le)).add (hZ_sm_b.mono (ℱ.mono hbk_le))
    · have hind_SZ : IndepFun S_k (Z k) P := by
        have hind_pi :=
          (hW.isCylindricalPreBrownian.indep_pi_sub (hab k (Nat.lt_of_succ_le hk))).symm
        let φ : (ℕ → ℝ) → ℝ := fun g ↦ ∑ m ∈ Finset.range M, c k m * g m
        have hφ : Measurable φ :=
          Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (measurable_pi_apply m)
        have hZ_comp : Z k = φ ∘ fun ω m ↦ W m (b k) ω - W m (a k) ω := rfl
        rw [IndepFun_iff_Indep]
        refine indep_of_indep_of_le_left
          (indep_of_indep_of_le_right hind_pi ?_) hS_sm.measurable.comap_le
        rw [hZ_comp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hφ.comap_le
      have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_SZ hS_law hv_k
      rw [zero_add] at hmap
      have hadd : HasLaw (S_k + Z k) (gaussianReal 0 (V_k + v_k)) P :=
        ⟨hS_law.aemeasurable.add hv_k.aemeasurable, hmap⟩
      rwa [hsum_fn]

private lemma integral_rpow_abs_eq_std_mul_of_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G : Ω → ℝ} {V : ℝ≥0} (hG : HasLaw G (gaussianReal 0 V) P)
    {p : ℝ} (hp : 0 < p) :
    MemLp G (ENNReal.ofReal p) P ∧
      ∫ ω, |G ω| ^ p ∂P = stdGaussAbsMoment p * (∫ ω, (G ω) ^ 2 ∂P) ^ (p / 2) := by
  have hmem : MemLp G (ENNReal.ofReal p) P :=
    hG.memLp (memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
  refine ⟨hmem, ?_⟩
  have h2 : ∫ ω, (G ω) ^ 2 ∂P = (V : ℝ) := by
    have hc := hG.integral_comp (f := fun x : ℝ ↦ x ^ 2)
      ((continuous_pow 2).measurable.aestronglyMeasurable)
    dsimp only [Function.comp_def] at hc
    rw [hc, integral_sq_gaussianReal]
    ring
  have hp_int : ∫ ω, |G ω| ^ p ∂P = ∫ x : ℝ, |x| ^ p ∂gaussianReal 0 V :=
    hG.integral_comp (by fun_prop : Continuous fun x : ℝ ↦ |x| ^ p).aestronglyMeasurable
  let c : ℝ := Real.sqrt (V : ℝ)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hmap : gaussianReal 0 V = (gaussianReal 0 1).map (fun x ↦ c * x) := by
    rw [gaussianReal_map_const_mul c]
    congr 1
    · simp
    · ext; simp [c, Real.sq_sqrt (NNReal.coe_nonneg _)]
  rw [hp_int, hmap, integral_map (by fun_prop : Continuous fun x : ℝ ↦ c * x).aemeasurable
    (by fun_prop : Continuous fun x : ℝ ↦ |x| ^ p).aestronglyMeasurable]
  have hpt (x : ℝ) : |c * x| ^ p = c ^ p * |x| ^ p := by
    rw [abs_mul, abs_of_nonneg hc_nn, Real.mul_rpow hc_nn (abs_nonneg x)]
  simp_rw [hpt, integral_const_mul]
  have hcp : c ^ p = (V : ℝ) ^ (p / 2) := by
    dsimp only [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg _), one_div_mul_eq_div]
  rw [hcp, h2, mul_comm, stdGaussAbsMoment]

private lemma memLp_rpow_wienerInt_sub_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) (M : ℕ) {p : ℝ} (hp : 1 < p)
    {u s : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hs : s ≤ T) :
    MemLp (fun ω ↦ wienerInt ℱ W P T σ M s.toNNReal ω -
      wienerInt ℱ W P T σ M u.toNNReal ω) (ENNReal.ofReal p) P ∧
      ∫ ω, |wienerInt ℱ W P T σ M s.toNNReal ω -
        wienerInt ℱ W P T σ M u.toNNReal ω| ^ p ∂P ≤
        stdGaussAbsMoment p * ((C₂ * (1 + T)) ^ 2 * (s - u)) ^ (p / 2) := by
  have := hW.isProbabilityMeasure
  have hp_pos : 0 < p := by linarith
  have hI := isCylindricalHSWienerIntegral_wienerInt hW hσ M
  let u₀ : ℝ≥0 := u.toNNReal
  let s₀ : ℝ≥0 := s.toNNReal
  let T₀ : ℝ≥0 := ⟨T, hσ.pos_T.le⟩
  have hu₀s₀ : u₀ ≤ s₀ := Real.toNNReal_le_toNNReal hus
  have hs₀T : s₀ ≤ T₀ := Real.toNNReal_le_iff_le_coe.mpr hs
  have hu₀T : u₀ ≤ T₀ := hu₀s₀.trans hs₀T
  let ΔI : Ω → ℝ := fun ω ↦ wienerInt ℱ W P T σ M s₀ ω - wienerInt ℱ W P T σ M u₀ ω
  have hΔI_mem2 : MemLp ΔI 2 P :=
    (hI.hasContinuousSupMoment.memLp_eval hs₀T).sub (hI.hasContinuousSupMoment.memLp_eval hu₀T)
  let nSeq : ℕ → ℕ := fun N ↦ N + 1
  let FSeq : ℕ → Finset ℕ := fun _ ↦ Finset.range M
  let τSeq : ℕ → ℕ → ℝ≥0 := fun N i ↦ ((i : ℝ) * T / (N + 1 : ℝ)).toNNReal
  let ΨSeq : ℕ → ℕ → Ω → (SeqL2 →L[ℝ] ℝ) := fun N i ω ↦ diffOp M σ (τSeq N i) ω
  have hτ_mono (N : ℕ) : MonotoneOn (τSeq N) (Iic (nSeq N)) := fun i _ j _ hij ↦ by
    apply Real.toNNReal_le_toNNReal
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hσ.pos_T.le) (by positivity)
  have hΨ_const (N i k : ℕ) :
      (fun ω : Ω ↦ ΨSeq N i ω (seqBasis k)) =
        fun _ ↦ (projL2 M (σ (τSeq N i : ℝ)) : SeqL2) k := by
    ext ω; dsimp only [ΨSeq]; rw [diffOp_apply_seqBasis, projL2_apply]
  have hΨ_sm (N : ℕ) (i : ℕ) (_ : i < nSeq N) (k : ℕ) (_ : k ∈ FSeq N) :
      StronglyMeasurable[ℱ (τSeq N i)] (fun ω ↦ ΨSeq N i ω (seqBasis k)) := by
    rw [hΨ_const]; exact stronglyMeasurable_const
  have hΨ_mem (N : ℕ) (i : ℕ) (_ : i < nSeq N) (k : ℕ) (_ : k ∈ FSeq N) :
      MemLp (fun ω ↦ ΨSeq N i ω (seqBasis k)) 2 P := by
    rw [hΨ_const]; exact memLp_const _
  have hstep_eq (N : ℕ) (r : ℝ) (hr : r ∈ Ioc 0 T) (ω : Ω) :
      ∃ i < N + 1, r ∈ Ioc (τSeq N i : ℝ) (τSeq N (i + 1) : ℝ) ∧
        hsStepApprox seqBasis (Finset.range M) (τSeq N) (ΨSeq N) (N + 1) r ω =
          diffOp M σ (τSeq N i) ω := by
    have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    let q : ℝ := r * (N + 1 : ℝ) / T
    have hq_pos : 0 < q := div_pos (mul_pos hr.1 hNpos) hσ.pos_T
    have hq_le : q ≤ (N + 1 : ℝ) := by
      dsimp only [q]
      rw [div_le_iff₀ hσ.pos_T, mul_comm (N + 1 : ℝ) T]
      exact mul_le_mul_of_nonneg_right hr.2 hNpos.le
    let i₀ : ℕ := min N (Nat.ceil q - 1)
    have hi₀_lt : i₀ < N + 1 := Nat.lt_succ_of_le (min_le_left _ _)
    have hceil_pos : 1 ≤ Nat.ceil q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
    have hceil_le : Nat.ceil q ≤ N + 1 := Nat.ceil_le.mpr (by exact_mod_cast hq_le)
    have hi₀_eq : i₀ = Nat.ceil q - 1 := min_eq_right (by omega)
    have hτ_coe (j : ℕ) : (τSeq N j : ℝ) = (j : ℝ) * T / (N + 1 : ℝ) :=
      Real.coe_toNNReal _ (by positivity [hσ.pos_T.le])
    have hr_mem : r ∈ Ioc (τSeq N i₀ : ℝ) (τSeq N (i₀ + 1) : ℝ) := by
      rw [mem_Ioc, hτ_coe, hτ_coe]
      have h1 : (i₀ : ℝ) < q := by
        have hlt : ((Nat.ceil q - 1 : ℕ) : ℝ) < q := by
          have := Nat.ceil_lt_add_one hq_pos.le
          have hcast : ((Nat.ceil q - 1 : ℕ) : ℝ) = (Nat.ceil q : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hceil_pos
          linarith
        rwa [hi₀_eq]
      have h2 : q ≤ ((i₀ + 1 : ℕ) : ℝ) := by
        have hsucc : i₀ + 1 = Nat.ceil q := by omega
        rw [hsucc]; exact Nat.le_ceil q
      constructor
      · have hm := mul_lt_mul_of_pos_right h1 hσ.pos_T
        have hdiv := (div_lt_div_iff_of_pos_right hNpos).mpr hm
        have hqT : q * T / (N + 1 : ℝ) = r := by
          dsimp only [q]; field_simp [hσ.pos_T.ne', hNpos.ne']
        linarith
      · have hm := mul_le_mul_of_nonneg_right h2 hσ.pos_T.le
        have hdiv := div_le_div_of_nonneg_right hm hNpos.le
        have hqT : q * T / (N + 1 : ℝ) = r := by
          dsimp only [q]; field_simp [hσ.pos_T.ne', hNpos.ne']
        linarith
    refine ⟨i₀, hi₀_lt, hr_mem, ?_⟩
    rw [hsStepApprox_def, Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hr_mem]
      refine clm_eq_of_hilbertBasis seqBasis fun k ↦ ?_
      rw [finiteRank_apply_hilbertBasis]
      by_cases hk : k ∈ Finset.range M
      · simp [hk, ΨSeq]
      · have hk' : ¬ k < M := mt Finset.mem_range.mpr hk
        rw [ite_eq_right hk, diffOp_apply_seqBasis, ite_eq_right hk']
    · intro j hj hne
      have hj_lt : j < N + 1 := Finset.mem_range.mp hj
      have hnot : r ∉ Ioc (τSeq N j : ℝ) (τSeq N (j + 1) : ℝ) := by
        intro hrj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := hτ_mono N (mem_Iic.mpr (Nat.succ_le_of_lt hj_lt))
            (mem_Iic.mpr hi₀_lt.le) (Nat.succ_le_of_lt hlt)
          exact hr_mem.1.not_ge (hrj.2.trans (NNReal.coe_le_coe.mpr hle))
        · have hle := hτ_mono N (mem_Iic.mpr (Nat.succ_le_of_lt hi₀_lt))
            (mem_Iic.mpr hj_lt.le) (Nat.succ_le_of_lt hgt)
          exact hrj.1.not_ge (hr_mem.2.trans (NNReal.coe_le_coe.mpr hle))
      exact Set.indicator_of_notMem hnot _
    · intro hnot; exact absurd (Finset.mem_range.mpr hi₀_lt) hnot
  have hlim_T : Tendsto (fun N ↦ ∫ ω, (∫ r in Icc (0 : ℝ) T₀,
      (diffOp M σ r.toNNReal ω -
        hsStepApprox seqBasis (FSeq N) (τSeq N) (ΨSeq N) (nSeq N) r ω).hilbertSchmidtNorm ^ 2)
        ∂P) atTop (𝓝 0) := by
    have hzero : Tendsto (fun N : ℕ ↦ (C₂ * (T / (N + 1 : ℝ))) ^ 2 * T) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ ↦ T / (N + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ((hdiv.const_mul C₂).pow 2).mul_const T
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) (fun N ↦ ?_) hzero
    obtain ⟨hd_ae, hd_int⟩ := integrable_hs_sub_step_norm_sq seqBasis T₀
      hI.isStronglyProgressiveOn (fun q hq ω ↦ hI.isHilbertSchmidt hq ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
      (hτ_mono N) (hΨ_sm N) (hΨ_mem N)
    refine (integral_mono_ae hd_int
      (integrable_const ((C₂ * (T / (N + 1 : ℝ))) ^ 2 * T)) ?_).trans_eq (by simp)
    filter_upwards [hd_ae] with ω hω
    change IntegrableOn _ (Icc (0 : ℝ) T) at hω
    have hIoc_eq : ∫ r in Icc (0 : ℝ) T₀,
        (diffOp M σ r.toNNReal ω -
          hsStepApprox seqBasis (FSeq N) (τSeq N) (ΨSeq N) (nSeq N) r ω).hilbertSchmidtNorm ^ 2 =
        ∫ r in Ioc (0 : ℝ) T,
          (diffOp M σ r.toNNReal ω -
            hsStepApprox seqBasis (FSeq N) (τSeq N) (ΨSeq N) (nSeq N) r ω).hilbertSchmidtNorm
              ^ 2 := by
      change ∫ r in Icc (0 : ℝ) T, _ = _
      exact integral_Icc_eq_integral_Ioc
    rw [hIoc_eq]
    refine (setIntegral_mono_on (hω.mono_set Ioc_subset_Icc_self)
      (integrableOn_const (C := (C₂ * (T / (N + 1 : ℝ))) ^ 2) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun r hr ↦ ?_).trans_eq ?_
    · obtain ⟨i₀, hi₀_lt, hr_i₀, hS_eq⟩ := hstep_eq N r hr ω
      rw [hS_eq]
      have hτ_mem : (τSeq N i₀ : ℝ) ∈ Icc 0 T := by
        rw [Real.coe_toNNReal _ (by positivity [hσ.pos_T.le])]
        refine ⟨by positivity [hσ.pos_T.le], ?_⟩
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < N + 1)]
        have hi₀_le : (i₀ : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hi₀_lt.le
        linarith [mul_le_mul_of_nonneg_right hi₀_le hσ.pos_T.le]
      have hhs_sub : (diffOp M σ r.toNNReal ω - diffOp M σ (τSeq N i₀) ω).hilbertSchmidtNorm ≤
          C₂ * (T / (N + 1 : ℝ)) := by
        have hdiff_eq : (diffOp M σ r.toNNReal ω - diffOp M σ (τSeq N i₀) ω).hilbertSchmidtNorm =
            ‖projL2 M (σ r) - projL2 M (σ (τSeq N i₀ : ℝ))‖ := by
          have heq_op : diffOp M σ r.toNNReal ω - diffOp M σ (τSeq N i₀) ω =
              innerSL ℝ (projL2 M (σ r) - projL2 M (σ (τSeq N i₀ : ℝ))) := by
            ext v
            simp [Real.coe_toNNReal r hr.1.le]
          rw [heq_op, hilbertSchmidtNorm_innerSL]
        rw [hdiff_eq]
        have hr_le : r - (τSeq N i₀ : ℝ) ≤ T / (N + 1 : ℝ) := by
          have h1 := hr_i₀.2
          rw [Real.coe_toNNReal _ (by positivity [hσ.pos_T.le])] at h1
          rw [Real.coe_toNNReal _ (by positivity [hσ.pos_T.le])]
          push_cast at h1
          have hsplit : ((i₀ : ℝ) + 1) * T / (N + 1 : ℝ) - (i₀ : ℝ) * T / (N + 1 : ℝ) =
              T / (N + 1 : ℝ) := by ring
          linarith
        calc ‖projL2 M (σ r) - projL2 M (σ (τSeq N i₀ : ℝ))‖
            ≤ ‖σ r - σ (τSeq N i₀ : ℝ)‖ := norm_projL2_sub_projL2_le M _ _
          _ ≤ C₂ * |r - (τSeq N i₀ : ℝ)| := hσ.s2 r ⟨hr.1.le, hr.2⟩ _ hτ_mem
          _ = C₂ * (r - (τSeq N i₀ : ℝ)) := by rw [abs_of_nonneg (sub_nonneg.mpr hr_i₀.1.le)]
          _ ≤ C₂ * (T / (N + 1 : ℝ)) := mul_le_mul_of_nonneg_left hr_le hσ.pos_C₂.le
      exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hhs_sub 2
    · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hσ.pos_T.le, sub_zero,
        mul_comm]
  have hlim_q {q : ℝ≥0} (hq : q ≤ T₀) :
      Tendsto (fun N ↦ ∫ ω,
        ‖cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) q) (ΨSeq N) (FSeq N) (nSeq N)
          ω - wienerInt ℱ W P T σ M q ω‖ ^ 2 ∂P) atTop (𝓝 0) :=
    hI.tendsto_elemIntegral hq hτ_mono hΨ_sm hΨ_mem
      (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
        (fun N ↦ integral_hs_diff_Icc_le seqBasis T₀ hI.isStronglyProgressiveOn
          (fun v hv ω ↦ hI.isHilbertSchmidt hv ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
          hI.integrable_integral_hilbertSchmidtNorm_sq (hτ_mono N) (hΨ_sm N) (hΨ_mem N) hq)
        hlim_T)
  let G : ℕ → Ω → ℝ := fun N ω ↦
    cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) s₀) (ΨSeq N) (FSeq N) (nSeq N) ω -
    cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) u₀) (ΨSeq N) (FSeq N) (nSeq N) ω
  have hG_mem2 (N : ℕ) : MemLp (G N) 2 P :=
    (memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis (hτ_mono N)
      (hΨ_sm N) (hΨ_mem N) s₀).sub
    (memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis (hτ_mono N)
      (hΨ_sm N) (hΨ_mem N) u₀)
  have hG_L2 : Tendsto (fun N ↦ ∫ ω, ‖G N ω - ΔI ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hrhs0 : Tendsto (fun N ↦
        2 * ∫ ω, ‖cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) s₀) (ΨSeq N)
          (FSeq N) (nSeq N) ω - wienerInt ℱ W P T σ M s₀ ω‖ ^ 2 ∂P +
        2 * ∫ ω, ‖cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) u₀) (ΨSeq N)
          (FSeq N) (nSeq N) ω - wienerInt ℱ W P T σ M u₀ ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      have h := ((hlim_q hs₀T).const_mul 2).add ((hlim_q hu₀T).const_mul 2)
      rwa [mul_zero, add_zero] at h
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hrhs0
    let f1 (ω : Ω) : ℝ :=
      ‖cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) s₀) (ΨSeq N) (FSeq N)
        (nSeq N) ω - wienerInt ℱ W P T σ M s₀ ω‖ ^ 2
    let f2 (ω : Ω) : ℝ :=
      ‖cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) u₀) (ΨSeq N) (FSeq N)
        (nSeq N) ω - wienerInt ℱ W P T σ M u₀ ω‖ ^ 2
    have hi1 : Integrable f1 P :=
      ((memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis (hτ_mono N)
        (hΨ_sm N) (hΨ_mem N) s₀).sub (hI.hasContinuousSupMoment.memLp_eval hs₀T)).norm.integrable_sq
    have hi2 : Integrable f2 P :=
      ((memLp_cylindricalElemIntegral_min hW.isCylindricalPreBrownian seqBasis (hτ_mono N)
        (hΨ_sm N) (hΨ_mem N) u₀).sub (hI.hasContinuousSupMoment.memLp_eval hu₀T)).norm.integrable_sq
    have hi0 : Integrable (fun ω ↦ ‖G N ω - ΔI ω‖ ^ 2) P :=
      ((hG_mem2 N).sub hΔI_mem2).norm.integrable_sq
    refine (integral_mono hi0 ((hi1.const_mul 2).add (hi2.const_mul 2)) fun ω ↦ ?_).trans_eq ?_
    · dsimp only [G, ΔI, f1, f2, Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
      set a₁ := cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) s₀) (ΨSeq N) (FSeq N)
        (nSeq N) ω - wienerInt ℱ W P T σ M s₀ ω
      set a₂ := cylindricalElemIntegral seqBasis W (fun i ↦ min (τSeq N i) u₀) (ΨSeq N) (FSeq N)
        (nSeq N) ω - wienerInt ℱ W P T σ M u₀ ω
      nlinarith [sq_nonneg (a₁ + a₂)]
    · dsimp only [Pi.add_apply]
      rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul]
  have hG_law (N : ℕ) : ∃ V : ℝ≥0, HasLaw (G N) (gaussianReal 0 V) P := by
    obtain ⟨V, hV⟩ := hasLaw_elem_sub_gaussianReal hW (fun i m ↦ σ (τSeq N i : ℝ) m)
      M (N + 1) (hτ_mono N) hu₀s₀
    refine ⟨V, ?_⟩
    have heq : G N = fun ω ↦ ∑ i ∈ Finset.range (N + 1), ∑ m ∈ Finset.range M,
        σ (τSeq N i : ℝ) m *
          (W m (max u₀ (min (τSeq N (i + 1)) s₀)) ω - W m (max u₀ (min (τSeq N i) s₀)) ω) := by
      ext ω
      simp only [G, cylindricalElemIntegral_apply, ← Finset.sum_sub_distrib, FSeq, nSeq]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      have hi_lt : i < N + 1 := Finset.mem_range.mp hi
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hstep : τSeq N i ≤ τSeq N (i + 1) :=
        hτ_mono N (mem_Iic.mpr hi_lt.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi_lt))
          (Nat.le_succ i)
      have hψ : ΨSeq N i ω (seqBasis m) = σ (τSeq N i : ℝ) m := by
        dsimp only [ΨSeq]; rw [diffOp_apply_seqBasis, ite_eq_left hm_lt]
      rw [hψ, smul_eq_mul, smul_eq_mul, ← sub_mul, mul_comm _ (σ (τSeq N i : ℝ) m),
        sub_min_eq_sub_max_min (f := fun q ↦ W m q ω) hstep hu₀s₀]
    rwa [heq]
  have hG_mom (N : ℕ) : MemLp (G N) (ENNReal.ofReal p) P ∧
      ∫ ω, |G N ω| ^ p ∂P = stdGaussAbsMoment p * (∫ ω, (G N ω) ^ 2 ∂P) ^ (p / 2) := by
    obtain ⟨V, hV⟩ := hG_law N
    exact integral_rpow_abs_eq_std_mul_of_gaussian hV hp_pos
  have hG_int_p (N : ℕ) : Integrable (fun ω ↦ |G N ω| ^ p) P := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
      (hG_mom N).1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
  have hG_sq_lim : Tendsto (fun N ↦ ∫ ω, (G N ω) ^ 2 ∂P) atTop (𝓝 (∫ ω, (ΔI ω) ^ 2 ∂P)) := by
    have h := tendsto_setIntegral_norm_sq_of_tendsto_L2 hG_mem2 hΔI_mem2 hG_L2 (A := univ)
    simpa [Measure.restrict_univ, Real.norm_eq_abs, sq_abs] using h
  have heLp_lim : Tendsto (fun N ↦ eLpNorm (G N - ΔI) 2 P) atTop (𝓝 0) := by
    have htoReal : Tendsto (fun N ↦ (eLpNorm (G N - ΔI) 2 P).toReal) atTop (𝓝 0) := by
      have hsq : (fun N ↦ (eLpNorm (G N - ΔI) 2 P).toReal ^ 2) =
          fun N ↦ ∫ ω, ‖G N ω - ΔI ω‖ ^ 2 ∂P := by
        ext N
        exact (integral_norm_sq_eq_toReal_eLpNorm_sq ((hG_mem2 N).sub hΔI_mem2)).symm
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hG_L2
      rw [Real.sqrt_zero, ← hsq] at hsqrt
      exact hsqrt.congr fun N ↦ Real.sqrt_sq ENNReal.toReal_nonneg
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε' : 0 < (min ε 1).toReal :=
      ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' (lt_of_le_of_lt (min_le_right _ _)
        ENNReal.one_lt_top).ne
    filter_upwards [(htoReal.eventually (Iio_mem_nhds hε'))] with N hN
    have hfin : eLpNorm (G N - ΔI) 2 P ≠ ⊤ := ((hG_mem2 N).sub hΔI_mem2).eLpNorm_ne_top
    have hle : eLpNorm (G N - ΔI) 2 P ≤ min ε 1 :=
      (ENNReal.toReal_le_toReal hfin
        (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne).mp hN.le
    exact hle.trans (min_le_left _ _)
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      heLp_lim).exists_seq_tendsto_ae
  have hfatou : ∫⁻ ω, ENNReal.ofReal (|ΔI ω| ^ p) ∂P ≤
      ENNReal.ofReal (stdGaussAbsMoment p * (∫ ω, (ΔI ω) ^ 2 ∂P) ^ (p / 2)) := by
    have hae_eq : ∀ᵐ ω ∂P, ENNReal.ofReal (|ΔI ω| ^ p) =
        liminf (fun k ↦ ENNReal.ofReal (|G (ns k) ω| ^ p)) atTop := by
      filter_upwards [hns_ae] with ω hω
      have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p)) :=
        ENNReal.continuous_ofReal.comp (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le)
      exact ((hcont.tendsto (ΔI ω)).comp hω).liminf_eq.symm
    rw [lintegral_congr_ae hae_eq]
    have hmeas_k (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (|G (ns k) ω| ^ p)) P :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hG_mem2 (ns k)).aestronglyMeasurable.aemeasurable.norm.pow_const p)
    calc ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal (|G (ns k) ω| ^ p)) atTop ∂P
        ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (|G (ns k) ω| ^ p) ∂P) atTop :=
          lintegral_liminf_le' hmeas_k
      _ = ENNReal.ofReal (stdGaussAbsMoment p * (∫ ω, (ΔI ω) ^ 2 ∂P) ^ (p / 2)) := by
          have heq_k (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (|G (ns k) ω| ^ p) ∂P =
              ENNReal.ofReal (stdGaussAbsMoment p * (∫ ω, (G (ns k) ω) ^ 2 ∂P) ^ (p / 2)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hG_int_p (ns k))
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), (hG_mom (ns k)).2]
          simp_rw [heq_k]
          have hcont_rpow : Continuous (fun x : ℝ ↦ x ^ (p / 2)) :=
            continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
          exact ((ENNReal.continuous_ofReal.tendsto _).comp
            (((hcont_rpow.tendsto _).comp
              (hG_sq_lim.comp hns_mono.tendsto_atTop)).const_mul _)).liminf_eq
  have hint_p : Integrable (fun ω ↦ |ΔI ω| ^ p) P := by
    have hcont_rpow : Continuous (fun x : ℝ ↦ |x| ^ p) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le
    refine ⟨hcont_rpow.comp_aestronglyMeasurable hΔI_mem2.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hmem_p : MemLp ΔI (ENNReal.ofReal p) P := by
    refine (memLp_norm_rpow_iff hΔI_mem2.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.div_self (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable]
    refine hint_p.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs]
  refine ⟨hmem_p, ?_⟩
  have hle1 : ∫ ω, |ΔI ω| ^ p ∂P ≤
      stdGaussAbsMoment p * (∫ ω, (ΔI ω) ^ 2 ∂P) ^ (p / 2) := by
    rw [← ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (stdGaussAbsMoment_nonneg p)
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)),
      ofReal_integral_eq_lintegral_ofReal hint_p
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact hfatou
  have hle2 : ∫ ω, (ΔI ω) ^ 2 ∂P ≤ (C₂ * (1 + T)) ^ 2 * (s - u) :=
    integral_sq_wienerInt_sub_le hW hσ M hu hus hs
  have hnn : 0 ≤ ∫ ω, (ΔI ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  exact hle1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hnn hle2 (by positivity)) (stdGaussAbsMoment_nonneg p))

/-- General $L^p$ (`1 < p`) membership and $O((s - u)^{p/2})$ increment bound on `[0, T]` for
`wienerInt`, with constant independent of `M`, `u`, `s`. -/
theorem memLp_rpow_wienerInt_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {p : ℝ} (hp : 1 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, ∀ u ∈ Icc 0 T, ∀ s ∈ Icc 0 T, u ≤ s →
      MemLp (fun ω ↦ wienerInt ℱ W P T σ M s.toNNReal ω -
        wienerInt ℱ W P T σ M u.toNNReal ω) (ENNReal.ofReal p) P ∧
      ∫ ω, |wienerInt ℱ W P T σ M s.toNNReal ω -
        wienerInt ℱ W P T σ M u.toNNReal ω| ^ p ∂P ≤ B * (s - u) ^ (p / 2) := by
  have hp_pos : 0 < p := by linarith
  let B : ℝ := stdGaussAbsMoment p * (C₂ * (1 + T)) ^ p
  have hB_pos : 0 < B :=
    mul_pos (stdGaussAbsMoment_pos hp_pos.le)
      (Real.rpow_pos_of_pos (by positivity [hσ.pos_C₂, hσ.pos_T]) p)
  refine ⟨B, hB_pos, fun M u hu s hs hus ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := memLp_rpow_wienerInt_sub_aux hW hσ M hp hu.1 hus hs.2
  refine ⟨hmem, hle.trans_eq ?_⟩
  have h2p : ((2 : ℕ) : ℝ) * (p / 2) = p := by norm_num; ring
  have h1 : ((C₂ * (1 + T)) ^ 2 * (s - u)) ^ (p / 2) =
      (C₂ * (1 + T)) ^ p * (s - u) ^ (p / 2) := by
    rw [Real.mul_rpow (sq_nonneg _) (sub_nonneg.mpr hus),
      ← Real.rpow_natCast (C₂ * (1 + T)) 2,
      ← Real.rpow_mul (by positivity [hσ.pos_C₂, hσ.pos_T]), h2p]
  rw [h1]
  dsimp only [B]
  ring

private lemma memLp_rpow_wienerIntInf_sub_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {p : ℝ} (hp : 1 < p)
    {u s : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hs : s ≤ T) :
    MemLp (fun ω ↦ wienerIntInf ℱ W P T σ s.toNNReal ω -
      wienerIntInf ℱ W P T σ u.toNNReal ω) (ENNReal.ofReal p) P ∧
      ∫ ω, |wienerIntInf ℱ W P T σ s.toNNReal ω -
        wienerIntInf ℱ W P T σ u.toNNReal ω| ^ p ∂P ≤
        stdGaussAbsMoment p * ((C₂ * (1 + T)) ^ 2 * (s - u)) ^ (p / 2) := by
  have := hW.isProbabilityMeasure
  have hp_pos : 0 < p := by linarith
  let u₀ : ℝ≥0 := u.toNNReal
  let s₀ : ℝ≥0 := s.toNNReal
  let T₀ : ℝ≥0 := ⟨T, hσ.pos_T.le⟩
  have hu₀s₀ : u₀ ≤ s₀ := Real.toNNReal_le_toNNReal hus
  have hs₀T : s₀ ≤ T₀ := Real.toNNReal_le_iff_le_coe.mpr hs
  have hu₀T : u₀ ≤ T₀ := hu₀s₀.trans hs₀T
  let ΔI : Ω → ℝ := fun ω ↦ wienerIntInf ℱ W P T σ s₀ ω - wienerIntInf ℱ W P T σ u₀ ω
  let ΔIM (M : ℕ) : Ω → ℝ := fun ω ↦
    wienerInt ℱ W P T σ M s₀ ω - wienerInt ℱ W P T σ M u₀ ω
  have hI_inf := isCylindricalHSWienerIntegral_wienerIntInf hW hσ
  have hΔI_mem2 : MemLp ΔI 2 P :=
    (hI_inf.hasContinuousSupMoment.memLp_eval hs₀T).sub
      (hI_inf.hasContinuousSupMoment.memLp_eval hu₀T)
  have hΔIM_mem2 (M : ℕ) : MemLp (ΔIM M) 2 P :=
    let hI := isCylindricalHSWienerIntegral_wienerInt hW hσ M
    (hI.hasContinuousSupMoment.memLp_eval hs₀T).sub (hI.hasContinuousSupMoment.memLp_eval hu₀T)
  have hL2_lim : Tendsto (fun M ↦ ∫ ω, ‖ΔIM M ω - ΔI ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hzero : Tendsto (fun M ↦ 8 * (4 * (C₂ * δ M) ^ 2 * T)) atTop (𝓝 0) := by
      have hδ0 : Tendsto (fun M ↦ δ M) atTop (𝓝 0) := hσ.decay.tendsto
      simpa using (((hδ0.const_mul C₂).pow 2).const_mul 4 |>.mul_const T).const_mul 8
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun M ↦ ?_) hzero
    obtain ⟨hD_mem, hD_int⟩ := integral_sq_sSup_wienerIntInf_sub_wienerInt_le hW hσ M
    let D (ω : Ω) : ℝ := sSup ((fun t : ℝ≥0 ↦
      |wienerIntInf ℱ W P T σ t ω - wienerInt ℱ W P T σ M t ω|) '' Iic T₀)
    have hD_le (q : ℝ≥0) (hq : q ≤ T₀) (ω : Ω) :
        |wienerIntInf ℱ W P T σ q ω - wienerInt ℱ W P T σ M q ω| ≤ D ω :=
      abs_le_sSup_image_Iic hq
        (((isCylindricalHSWienerIntegral_wienerIntInf hW
          hσ).hasContinuousSupMoment.continuousOn_path ω).sub
          ((isCylindricalHSWienerIntegral_wienerInt hW hσ
            M).hasContinuousSupMoment.continuousOn_path ω))
    have hpt (ω : Ω) : ‖ΔIM M ω - ΔI ω‖ ^ 2 ≤ 8 * D ω ^ 2 := by
      have hs_bd := hD_le s₀ hs₀T ω
      have hu_bd := hD_le u₀ hu₀T ω
      have htri : |ΔIM M ω - ΔI ω| ≤ 2 * D ω := by
        have heq : ΔIM M ω - ΔI ω =
            -(wienerIntInf ℱ W P T σ s₀ ω - wienerInt ℱ W P T σ M s₀ ω) +
              (wienerIntInf ℱ W P T σ u₀ ω - wienerInt ℱ W P T σ M u₀ ω) := by
          dsimp only [ΔIM, ΔI]; ring
        rw [heq]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
      rw [Real.norm_eq_abs, sq_abs]
      calc (ΔIM M ω - ΔI ω) ^ 2 = |ΔIM M ω - ΔI ω| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * D ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
        _ = 4 * D ω ^ 2 := by ring
        _ ≤ 8 * D ω ^ 2 := by nlinarith [sq_nonneg (D ω)]
    have hlhs_int : Integrable (fun ω ↦ ‖ΔIM M ω - ΔI ω‖ ^ 2) P :=
      ((hΔIM_mem2 M).sub hΔI_mem2).norm.integrable_sq
    calc ∫ ω, ‖ΔIM M ω - ΔI ω‖ ^ 2 ∂P
        ≤ ∫ ω, 8 * D ω ^ 2 ∂P := integral_mono hlhs_int (hD_mem.integrable_sq.const_mul 8) hpt
      _ = 8 * ∫ ω, D ω ^ 2 ∂P := integral_const_mul _ _
      _ ≤ 8 * (4 * (C₂ * δ M) ^ 2 * T) := mul_le_mul_of_nonneg_left hD_int (by norm_num)
  have heLp_lim : Tendsto (fun M ↦ eLpNorm (ΔIM M - ΔI) 2 P) atTop (𝓝 0) := by
    have htoReal : Tendsto (fun M ↦ (eLpNorm (ΔIM M - ΔI) 2 P).toReal) atTop (𝓝 0) := by
      have hsq : (fun M ↦ (eLpNorm (ΔIM M - ΔI) 2 P).toReal ^ 2) =
          fun M ↦ ∫ ω, ‖ΔIM M ω - ΔI ω‖ ^ 2 ∂P := by
        ext M
        exact (integral_norm_sq_eq_toReal_eLpNorm_sq ((hΔIM_mem2 M).sub hΔI_mem2)).symm
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hL2_lim
      rw [Real.sqrt_zero, ← hsq] at hsqrt
      exact hsqrt.congr fun M ↦ Real.sqrt_sq ENNReal.toReal_nonneg
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε' : 0 < (min ε 1).toReal :=
      ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' (lt_of_le_of_lt (min_le_right _ _)
        ENNReal.one_lt_top).ne
    filter_upwards [(htoReal.eventually (Iio_mem_nhds hε'))] with M hM
    have hfin : eLpNorm (ΔIM M - ΔI) 2 P ≠ ⊤ := ((hΔIM_mem2 M).sub hΔI_mem2).eLpNorm_ne_top
    have hle : eLpNorm (ΔIM M - ΔI) 2 P ≤ min ε 1 :=
      (ENNReal.toReal_le_toReal hfin
        (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne).mp hM.le
    exact hle.trans (min_le_left _ _)
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      heLp_lim).exists_seq_tendsto_ae
  let B : ℝ := stdGaussAbsMoment p * ((C₂ * (1 + T)) ^ 2 * (s - u)) ^ (p / 2)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (stdGaussAbsMoment_nonneg p)
      (Real.rpow_nonneg (by positivity [sub_nonneg.mpr hus]) _)
  have hfatou : ∫⁻ ω, ENNReal.ofReal (|ΔI ω| ^ p) ∂P ≤ ENNReal.ofReal B := by
    have hae_eq : ∀ᵐ ω ∂P, ENNReal.ofReal (|ΔI ω| ^ p) =
        liminf (fun k ↦ ENNReal.ofReal (|ΔIM (ns k) ω| ^ p)) atTop := by
      filter_upwards [hns_ae] with ω hω
      have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p)) :=
        ENNReal.continuous_ofReal.comp (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le)
      exact ((hcont.tendsto (ΔI ω)).comp hω).liminf_eq.symm
    rw [lintegral_congr_ae hae_eq]
    have hmeas_k (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (|ΔIM (ns k) ω| ^ p)) P :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hΔIM_mem2 (ns k)).aestronglyMeasurable.aemeasurable.norm.pow_const p)
    calc ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal (|ΔIM (ns k) ω| ^ p)) atTop ∂P
        ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (|ΔIM (ns k) ω| ^ p) ∂P) atTop :=
          lintegral_liminf_le' hmeas_k
      _ ≤ ENNReal.ofReal B := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
          obtain ⟨k, hk⟩ := hb.exists
          obtain ⟨hmem_k, hbd_k⟩ := memLp_rpow_wienerInt_sub_aux hW hσ (ns k) hp hu hus hs
          have hint_k : Integrable (fun ω ↦ |ΔIM (ns k) ω| ^ p) P := by
            simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
              hmem_k.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
          refine hk.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal hint_k
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
          exact ENNReal.ofReal_le_ofReal hbd_k
  have hint_p : Integrable (fun ω ↦ |ΔI ω| ^ p) P := by
    have hcont_rpow : Continuous (fun x : ℝ ↦ |x| ^ p) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le
    refine ⟨hcont_rpow.comp_aestronglyMeasurable hΔI_mem2.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hmem_p : MemLp ΔI (ENNReal.ofReal p) P := by
    refine (memLp_norm_rpow_iff hΔI_mem2.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.div_self (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable]
    refine hint_p.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs]
  refine ⟨hmem_p, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB_nn,
    ofReal_integral_eq_lintegral_ofReal hint_p
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  exact hfatou

/-- General $L^p$ (`1 < p`) membership and $O((s - u)^{p/2})$ increment bound on `[0, T]` for
`wienerIntInf`. -/
theorem memLp_rpow_wienerIntInf_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {p : ℝ} (hp : 1 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ u ∈ Icc 0 T, ∀ s ∈ Icc 0 T, u ≤ s →
      MemLp (fun ω ↦ wienerIntInf ℱ W P T σ s.toNNReal ω -
        wienerIntInf ℱ W P T σ u.toNNReal ω) (ENNReal.ofReal p) P ∧
      ∫ ω, |wienerIntInf ℱ W P T σ s.toNNReal ω -
        wienerIntInf ℱ W P T σ u.toNNReal ω| ^ p ∂P ≤ B * (s - u) ^ (p / 2) := by
  have hp_pos : 0 < p := by linarith
  let B : ℝ := stdGaussAbsMoment p * (C₂ * (1 + T)) ^ p
  have hB_pos : 0 < B :=
    mul_pos (stdGaussAbsMoment_pos hp_pos.le)
      (Real.rpow_pos_of_pos (by positivity [hσ.pos_C₂, hσ.pos_T]) p)
  refine ⟨B, hB_pos, fun u hu s hs hus ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := memLp_rpow_wienerIntInf_sub_aux hW hσ hp hu.1 hus hs.2
  refine ⟨hmem, hle.trans_eq ?_⟩
  have h2p : ((2 : ℕ) : ℝ) * (p / 2) = p := by norm_num; ring
  have h1 : ((C₂ * (1 + T)) ^ 2 * (s - u)) ^ (p / 2) =
      (C₂ * (1 + T)) ^ p * (s - u) ^ (p / 2) := by
    rw [Real.mul_rpow (sq_nonneg _) (sub_nonneg.mpr hus),
      ← Real.rpow_natCast (C₂ * (1 + T)) 2,
      ← Real.rpow_mul (by positivity [hσ.pos_C₂, hσ.pos_T]), h2p]
  rw [h1]
  dsimp only [B]
  ring

private noncomputable def dyadicTimeWiener (T : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  ((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k

private lemma dyadicTimeWiener_mono (T : ℝ≥0) (k : ℕ) : Monotone (dyadicTimeWiener T k) :=
  fun _ _ hij ↦ by dsimp [dyadicTimeWiener]; gcongr

private lemma dyadicTimeWiener_le (T : ℝ≥0) (k j : ℕ) : dyadicTimeWiener T k j ≤ T := by
  dsimp [dyadicTimeWiener]; rw [div_le_iff₀ (by positivity)]
  simpa [mul_comm] using mul_le_mul_right
    (by exact_mod_cast min_le_right j (2 ^ k) : ((min j (2 ^ k) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ k) T

private lemma dyadicTimeWiener_last (T : ℝ≥0) (k : ℕ) : dyadicTimeWiener T k (2 ^ k) = T := by
  dsimp [dyadicTimeWiener]
  rw [min_self, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]

private lemma dyadicTimeWiener_step (T : ℝ≥0) (k j : ℕ) :
    dyadicTimeWiener T k j = dyadicTimeWiener T (k + 1) (2 * j) := by
  dsimp [dyadicTimeWiener]
  rw [pow_succ', Nat.mul_min_mul_left, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  field_simp

private lemma sSup_image_Iic_eq_iSup_partialSups_wiener {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (T : ℝ≥0) :
    sSup (f '' Set.Iic T) =
      ⨆ k : ℕ, partialSups (fun j ↦ f (dyadicTimeWiener T k j)) (2 ^ k) := by
  have hIic : Set.Icc (0 : ℝ≥0) T = Set.Iic T := Set.Icc_bot
  rw [← hIic]
  have hbdd : BddAbove (f '' Icc 0 T) := (isCompact_Icc.image hf).bddAbove
  have hle (k j : ℕ) : f (dyadicTimeWiener T k j) ≤ sSup (f '' Icc 0 T) :=
    le_csSup hbdd ⟨dyadicTimeWiener T k j, ⟨zero_le, dyadicTimeWiener_le T k j⟩, rfl⟩
  have hbdd_k : BddAbove
      (range fun k : ℕ ↦ partialSups (fun j ↦ f (dyadicTimeWiener T k j)) (2 ^ k)) := by
    refine ⟨sSup (f '' Icc 0 T), ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only; rw [partialSups_apply]
    exact Finset.sup'_le _ _ fun j _ ↦ hle k j
  apply le_antisymm
  · refine csSup_le ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hT_pos
    · subst hT0
      have ht0 : t = 0 := le_antisymm ht.2 (zero_le : (0 : ℝ≥0) ≤ t)
      subst ht0
      have h0 : f 0 ≤
          ⨆ m : ℕ, partialSups (fun i ↦ f (dyadicTimeWiener 0 m i)) (2 ^ m) := by
        refine le_trans ?_ (le_ciSup hbdd_k 0)
        rw [partialSups_apply]
        have hdy0 : f (dyadicTimeWiener 0 0 0) = f 0 := by simp [dyadicTimeWiener]
        rw [← hdy0]
        exact Finset.le_sup' (f := fun i ↦ f (dyadicTimeWiener 0 0 i))
          (Finset.mem_Iic.mpr (Nat.zero_le _))
      linarith
    · let t_real : Set.Icc (0 : ℝ) T := ⟨(t : ℝ), ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩⟩
      have hcont : Continuous (fun x : Set.Icc (0 : ℝ) T ↦ f ⟨x.1, x.2.1⟩) :=
        hf.comp (Continuous.subtype_mk continuous_subtype_val _)
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
      have hT_rpos : (0 : ℝ) < (T : ℝ) := hT_pos
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ hT_rpos) (by norm_num : (1 / 2 : ℝ) < 1)
      have hk_lt : (T : ℝ) / (2 : ℝ) ^ k < δ := by
        have h1 : (T : ℝ) * (1 / 2 : ℝ) ^ k < (T : ℝ) * (δ / (T : ℝ)) :=
          mul_lt_mul_of_pos_left hk hT_rpos
        have h2 : (T : ℝ) * (δ / (T : ℝ)) = δ := by field_simp [hT_rpos.ne']
        have h3 : (T : ℝ) * (1 / 2 : ℝ) ^ k = (T : ℝ) / (2 : ℝ) ^ k := by
          rw [one_div, inv_pow, div_eq_mul_inv]
        linarith
      let m : ℕ := ⌊(t : ℝ) * (2 : ℝ) ^ k / (T : ℝ)⌋₊
      let j : ℕ := min m (2 ^ k)
      have hj_le : j ≤ 2 ^ k := min_le_right _ _
      let s : ℝ≥0 := dyadicTimeWiener T k j
      have hs_mem : s ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, dyadicTimeWiener_le T k j⟩
      let s_real : Set.Icc (0 : ℝ) T := ⟨(s : ℝ), ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs_mem.2⟩⟩
      have hdist : dist s_real t_real < δ := by
        change |(s : ℝ) - (t : ℝ)| < δ
        have hs_coe : (s : ℝ) = (j : ℝ) * (T : ℝ) / (2 : ℝ) ^ k := by
          dsimp [s, dyadicTimeWiener]; rw [min_eq_left hj_le]; push_cast; rfl
        rw [hs_coe]
        by_cases hm : 2 ^ k ≤ m
        · have hj_eq : j = 2 ^ k := min_eq_right hm
          have ht_ge : (T : ℝ) ≤ (t : ℝ) := by
            have hm_le : ((2 ^ k : ℕ) : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ k / (T : ℝ) :=
              (by exact_mod_cast hm : ((2 ^ k : ℕ) : ℝ) ≤ m).trans
                (Nat.floor_le (by positivity [t.coe_nonneg]))
            have hm2 := (le_div_iff₀ hT_rpos).mp hm_le
            have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            rw [Nat.cast_pow, Nat.cast_ofNat] at hm2
            exact le_of_mul_le_mul_right (by linarith) h2k_pos
          have hs_eq_t : (j : ℝ) * (T : ℝ) / (2 : ℝ) ^ k = (t : ℝ) := by
            rw [hj_eq, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
            exact le_antisymm ht_ge (NNReal.coe_le_coe.mpr ht.2)
          simpa [hs_eq_t] using hδ
        · push Not at hm
          have hj_eq : j = m := min_eq_left hm.le
          have hlo : (m : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ k / (T : ℝ) :=
            Nat.floor_le (by positivity [t.coe_nonneg])
          have hhi : (t : ℝ) * (2 : ℝ) ^ k / (T : ℝ) < (m : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hpos_r : (0 : ℝ) < (T : ℝ) / (2 : ℝ) ^ k := div_pos hT_rpos (by positivity)
          have hs_le_t : (m : ℝ) * (T : ℝ) / (2 : ℝ) ^ k ≤ (t : ℝ) := by
            have := mul_le_mul_of_nonneg_right hlo hpos_r.le
            have h1 : (t : ℝ) * (2 : ℝ) ^ k / (T : ℝ) * ((T : ℝ) / (2 : ℝ) ^ k) = (t : ℝ) := by
              field_simp [hT_rpos.ne']
            have h2 : (m : ℝ) * ((T : ℝ) / (2 : ℝ) ^ k) = (m : ℝ) * (T : ℝ) / (2 : ℝ) ^ k := by
              ring
            linarith
          have ht_lt_s : (t : ℝ) < (m : ℝ) * (T : ℝ) / (2 : ℝ) ^ k + (T : ℝ) / (2 : ℝ) ^ k := by
            have := mul_lt_mul_of_pos_right hhi hpos_r
            have h1 : (t : ℝ) * (2 : ℝ) ^ k / (T : ℝ) * ((T : ℝ) / (2 : ℝ) ^ k) = (t : ℝ) := by
              field_simp [hT_rpos.ne']
            have h2 : ((m : ℝ) + 1) * ((T : ℝ) / (2 : ℝ) ^ k) =
                (m : ℝ) * (T : ℝ) / (2 : ℝ) ^ k + (T : ℝ) / (2 : ℝ) ^ k := by ring
            linarith
          rw [hj_eq, abs_of_nonpos (sub_nonpos.mpr hs_le_t), neg_sub]
          linarith
      have hlt : |f s - f t| < ε := by
        simpa only [Real.dist_eq, show (⟨s_real.1, s_real.2.1⟩ : ℝ≥0) = s by ext; rfl,
          show (⟨t_real.1, t_real.2.1⟩ : ℝ≥0) = t by ext; rfl]
          using hclose (Metric.mem_ball.mpr hdist)
      have hfj : f s ≤
          ⨆ m : ℕ, partialSups (fun i ↦ f (dyadicTimeWiener T m i)) (2 ^ m) := by
        refine le_trans ?_ (le_ciSup hbdd_k k)
        rw [partialSups_apply]
        exact Finset.le_sup' (f := fun i ↦ f (dyadicTimeWiener T k i)) (Finset.mem_Iic.mpr hj_le)
      linarith [(abs_lt.mp hlt).1]
  · refine ciSup_le fun k ↦ ?_
    rw [partialSups_apply]; exact Finset.sup'_le _ _ fun j _ ↦ hle k j

private lemma memLp_and_integral_rpow_sSup_Iic_le_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (T : ℝ≥0) {p : ℝ} (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |M t ω|) '' Set.Iic T)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |M t ω|) '' Set.Iic T)) ^ p ∂P ≤
        (p / (p - 1)) ^ p * ∫ ω, |M T ω| ^ p ∂P := by
  have hp_pos : 0 < p := by linarith
  have h1_le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  let mGrid (k : ℕ) : ℕ := 2 ^ k
  let g (k j : ℕ) (ω : Ω) : ℝ := ‖M (dyadicTimeWiener T k j) ω‖
  let S (k : ℕ) : Ω → ℝ := partialSups (g k) (mGrid k)
  let 𝒢 (k : ℕ) : Filtration ℕ mΩ :=
    ⟨fun j ↦ ℱ (dyadicTimeWiener T k j),
      fun _ _ hij ↦ ℱ.mono (dyadicTimeWiener_mono T k hij), fun _ ↦ ℱ.le _⟩
  have hMk (k : ℕ) : Martingale (fun j ↦ M (dyadicTimeWiener T k j)) (𝒢 k) P :=
    ⟨fun _ ↦ hM.stronglyAdapted _,
      fun _ _ hij ↦ hM.condExp_ae_eq (dyadicTimeWiener_mono T k hij)⟩
  have hSk_eval (k : ℕ) (ω : Ω) : S k ω = partialSups (fun j ↦ g k j ω) (mGrid k) :=
    Pi.partialSups_apply (g k) (mGrid k) ω
  have hSk_nn (k : ℕ) (ω : Ω) : 0 ≤ S k ω := by
    rw [hSk_eval]; exact (norm_nonneg _).trans (le_partialSups (fun j ↦ g k j ω) (mGrid k))
  have hSk_props (k : ℕ) : StronglyMeasurable (S k) ∧ MemLp (S k) (ENNReal.ofReal p) P := by
    dsimp only [S]; rw [partialSups_apply]
    refine ⟨Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦
        ((hM.stronglyAdapted (dyadicTimeWiener T k j)).mono (ℱ.le _)).norm,
      Finset.sup'_induction _ _ (p := fun h ↦ MemLp h (ENNReal.ofReal p) P)
        (fun _ hf _ hg ↦ hf.sup hg) fun j hj ↦
        (hMk k).norm.memLp_of_le (Finset.mem_Iic.mp hj) (.of_forall fun _ ↦ norm_nonneg _)
          h1_le_p (by simpa only [g, mGrid, dyadicTimeWiener_last] using hMT.norm)⟩
  have hSk_bound (k : ℕ) :
      ∫ ω, S k ω ^ p ∂P ≤ (p / (p - 1)) ^ p * ∫ ω, |M T ω| ^ p ∂P := by
    simpa only [S, g, mGrid, dyadicTimeWiener_last, Real.norm_eq_abs] using
      (hMk k).integral_rpow_partialSups_norm_le (mGrid k) hp
        (by simpa only [mGrid, dyadicTimeWiener_last] using hMT)
  have hSk_mono (ω : Ω) : Monotone (fun k ↦ S k ω) := monotone_nat_of_le_succ fun k ↦ by
    rw [hSk_eval k ω, hSk_eval (k + 1) ω, partialSups_apply, partialSups_apply]
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    dsimp only [g]; rw [dyadicTimeWiener_step T k j]
    exact Finset.le_sup' (f := fun i ↦ ‖M (dyadicTimeWiener T (k + 1) i) ω‖)
      (by simp only [Finset.mem_Iic, mGrid, pow_succ'] at hj ⊢; exact Nat.mul_le_mul_left 2 hj)
  let S_lim (ω : Ω) : ℝ := sSup ((fun t : ℝ≥0 ↦ |M t ω|) '' Set.Iic T)
  have hae_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ S k ω) atTop (𝓝 (S_lim ω)) := by
    filter_upwards [hc] with ω hω
    have heq (k : ℕ) : S k ω = partialSups (fun j ↦ |M (dyadicTimeWiener T k j) ω|) (2 ^ k) := by
      simpa only [g, mGrid, Real.norm_eq_abs] using hSk_eval k ω
    have hbdd_k : BddAbove (range fun k ↦ S k ω) := by
      refine ⟨S_lim ω, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only; rw [heq k, partialSups_apply]
      have hIic : IsCompact (Set.Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
      exact Finset.sup'_le _ _ fun j _ ↦ le_csSup (hIic.image hω.abs).bddAbove
        ⟨dyadicTimeWiener T k j, dyadicTimeWiener_le T k j, rfl⟩
    rw [show S_lim ω = ⨆ k : ℕ, S k ω by
      simp_rw [heq]; exact sSup_image_Iic_eq_iSup_partialSups_wiener hω.abs T]
    exact tendsto_atTop_ciSup (hSk_mono ω) hbdd_k
  have hS_aem : AEStronglyMeasurable S_lim P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hSk_props k).1.aestronglyMeasurable)
      hae_tendsto
  have hS_lim_nn (ω : Ω) : 0 ≤ S_lim ω :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (S_lim ω ^ p) ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p * ∫ ω, |M T ω| ^ p ∂P) := by
    have hcont_p : Continuous (fun x : ℝ ↦ ENNReal.ofReal (x ^ p)) :=
      ENNReal.continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le)
    have hae_rpow : (fun ω ↦ ENNReal.ofReal (S_lim ω ^ p)) =ᵐ[P]
        fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal (S k ω ^ p) :=
      hae_tendsto.mono fun ω hω ↦ tendsto_nhds_unique
        (hcont_p.continuousAt.tendsto.comp hω)
        (tendsto_atTop_iSup fun i j hij ↦ ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (hSk_nn i ω) (hSk_mono ω hij) hp_pos.le))
    rw [lintegral_congr_ae hae_rpow, lintegral_iSup
      (fun k ↦ ((hSk_props k).1.measurable.pow_const p).ennreal_ofReal)
      (fun i j hij ω ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (hSk_nn i ω) (hSk_mono ω hij) hp_pos.le))]
    exact iSup_le fun k ↦ by
      have hint_k : Integrable (fun ω ↦ S k ω ^ p) P := by
        have h := (hSk_props k).2.integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
        refine h.congr (Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal hp_pos.le, Real.norm_of_nonneg (hSk_nn k ω)]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k
        (.of_forall fun ω ↦ Real.rpow_nonneg (hSk_nn k ω) _)]
      exact ENNReal.ofReal_le_ofReal (hSk_bound k)
  have hint_p : Integrable (fun ω ↦ S_lim ω ^ p) P := by
    have hcont_rpow : Continuous (fun x : ℝ ↦ x ^ p) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le
    exact ⟨hcont_rpow.comp_aestronglyMeasurable hS_aem,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦
        Real.rpow_nonneg (hS_lim_nn ω) _)).mpr (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hmem_p : MemLp S_lim (ENNReal.ofReal p) P := by
    refine (memLp_norm_rpow_iff hS_aem
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.div_self (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable]
    refine hint_p.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hp_pos.le, Real.norm_of_nonneg (hS_lim_nn ω)]
  refine ⟨hmem_p, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg (by positivity [show 0 < p - 1 by linarith]) _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)),
    ofReal_integral_eq_lintegral_ofReal hint_p
      (.of_forall fun ω ↦ Real.rpow_nonneg (hS_lim_nn ω) _)]

private lemma integral_rpow_sSup_Iic_le_of_hs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (SeqL2 →L[ℝ] ℝ)} {I : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalHSWienerIntegral ℱ P W seqBasis T Φ I)
    {p : ℝ} (hp : 1 < p) (hIT : MemLp (I T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Iic T)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Iic T)) ^ p ∂P ≤
        (p / (p - 1)) ^ p * ∫ ω, |I T ω| ^ p ∂P := by
  have := hW.isProbabilityMeasure
  let M_stop : ℝ≥0 → Ω → ℝ := fun t ω ↦ I (min t T) ω
  have hM_mart : Martingale M_stop ℱ P := hI.martingale_min hW
  have hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M_stop t ω) :=
    Eventually.of_forall fun ω ↦
      (hI.hasContinuousSupMoment.continuousOn_path ω).comp_continuous
        (continuous_id.min continuous_const) fun t ↦ min_le_right t T
  have hMT : MemLp (M_stop T) (ENNReal.ofReal p) P := by
    simpa [M_stop] using hIT
  obtain ⟨hmem, hint_le⟩ :=
    memLp_and_integral_rpow_sSup_Iic_le_of_martingale hM_mart hM_cont T hp hMT
  have hsup_eq (ω : Ω) :
      sSup ((fun t : ℝ≥0 ↦ |M_stop t ω|) '' Iic T) =
        sSup ((fun t : ℝ≥0 ↦ |I t ω|) '' Iic T) := by
    congr 1; ext x
    simp only [mem_image, mem_Iic, M_stop]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by simp [min_eq_left ht]⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by simp [min_eq_left ht]⟩
  simp_rw [hsup_eq] at hmem hint_le
  refine ⟨hmem, hint_le.trans_eq ?_⟩
  simp [M_stop]

/-- Uniform Doob $L^p$ (`1 < p`) maximal bound on `[0, T]` for `wienerInt`, independent of `M`. -/
theorem integral_rpow_sSup_wienerInt_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {p : ℝ} (hp : 1 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ,
      MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |wienerInt ℱ W P T σ M t ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |wienerInt ℱ W P T σ M t ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) ^ p ∂P ≤ B := by
  have hp_pos : 0 < p := by linarith
  let B : ℝ := (p / (p - 1)) ^ p * stdGaussAbsMoment p * ((C₂ * (1 + T)) ^ 2 * T) ^ (p / 2)
  have hB_pos : 0 < B :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity [show 0 < p - 1 by linarith]) p)
      (stdGaussAbsMoment_pos hp_pos.le))
      (Real.rpow_pos_of_pos (by positivity [hσ.pos_C₂, hσ.pos_T]) _)
  refine ⟨B, hB_pos, fun M ↦ ?_⟩
  obtain ⟨hmem_T, hbd_T⟩ :=
    memLp_rpow_wienerInt_sub_aux hW hσ M hp le_rfl hσ.pos_T.le le_rfl
  have hT_eq : (⟨T, hσ.pos_T.le⟩ : ℝ≥0) = T.toNNReal := by ext; simp [hσ.pos_T.le]
  have heq_pt (ω : Ω) :
      wienerInt ℱ W P T σ M T.toNNReal ω - wienerInt ℱ W P T σ M (0 : ℝ).toNNReal ω =
        wienerInt ℱ W P T σ M ⟨T, hσ.pos_T.le⟩ ω := by
    rw [Real.toNNReal_zero, wienerInt_zero, sub_zero, hT_eq]
  simp_rw [heq_pt] at hmem_T hbd_T
  obtain ⟨hmem, hle⟩ := integral_rpow_sSup_Iic_le_of_hs hW
    (isCylindricalHSWienerIntegral_wienerInt hW hσ M) hp hmem_T
  refine ⟨hmem, hle.trans ?_⟩
  rw [sub_zero] at hbd_T
  have hpref_nn : 0 ≤ (p / (p - 1)) ^ p :=
    Real.rpow_nonneg (by positivity [show 0 < p - 1 by linarith]) _
  calc (p / (p - 1)) ^ p * ∫ ω, |wienerInt ℱ W P T σ M ⟨T, hσ.pos_T.le⟩ ω| ^ p ∂P
      ≤ (p / (p - 1)) ^ p * (stdGaussAbsMoment p * ((C₂ * (1 + T)) ^ 2 * T) ^ (p / 2)) :=
        mul_le_mul_of_nonneg_left hbd_T hpref_nn
    _ = B := by dsimp only [B]; ring

/-- Doob $L^p$ (`1 < p`) maximal bound on `[0, T]` for `wienerIntInf`. -/
theorem integral_rpow_sSup_wienerIntInf_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₂ : ℝ} {δ : ℕ → ℝ} {σ : ℝ → SeqL2}
    (hσ : DiffusionHypotheses T C₂ δ σ) {p : ℝ} (hp : 1 < p) :
    ∃ B : ℝ, 0 < B ∧
      MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |wienerIntInf ℱ W P T σ t ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) (ENNReal.ofReal p) P ∧
      ∫ ω, (sSup ((fun t : ℝ≥0 ↦ |wienerIntInf ℱ W P T σ t ω|) ''
        Iic ⟨T, hσ.pos_T.le⟩)) ^ p ∂P ≤ B := by
  have hp_pos : 0 < p := by linarith
  let B : ℝ := (p / (p - 1)) ^ p * stdGaussAbsMoment p * ((C₂ * (1 + T)) ^ 2 * T) ^ (p / 2)
  have hB_pos : 0 < B :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity [show 0 < p - 1 by linarith]) p)
      (stdGaussAbsMoment_pos hp_pos.le))
      (Real.rpow_pos_of_pos (by positivity [hσ.pos_C₂, hσ.pos_T]) _)
  refine ⟨B, hB_pos, ?_⟩
  obtain ⟨hmem_T, hbd_T⟩ :=
    memLp_rpow_wienerIntInf_sub_aux hW hσ hp le_rfl hσ.pos_T.le le_rfl
  have hT_eq : (⟨T, hσ.pos_T.le⟩ : ℝ≥0) = T.toNNReal := by ext; simp [hσ.pos_T.le]
  have heq_pt (ω : Ω) :
      wienerIntInf ℱ W P T σ T.toNNReal ω - wienerIntInf ℱ W P T σ (0 : ℝ).toNNReal ω =
        wienerIntInf ℱ W P T σ ⟨T, hσ.pos_T.le⟩ ω := by
    rw [Real.toNNReal_zero, wienerIntInf_zero, sub_zero, hT_eq]
  simp_rw [heq_pt] at hmem_T hbd_T
  obtain ⟨hmem, hle⟩ := integral_rpow_sSup_Iic_le_of_hs hW
    (isCylindricalHSWienerIntegral_wienerIntInf hW hσ) hp hmem_T
  refine ⟨hmem, hle.trans ?_⟩
  rw [sub_zero] at hbd_T
  have hpref_nn : 0 ≤ (p / (p - 1)) ^ p :=
    Real.rpow_nonneg (by positivity [show 0 < p - 1 by linarith]) _
  calc (p / (p - 1)) ^ p * ∫ ω, |wienerIntInf ℱ W P T σ ⟨T, hσ.pos_T.le⟩ ω| ^ p ∂P
      ≤ (p / (p - 1)) ^ p * (stdGaussAbsMoment p * ((C₂ * (1 + T)) ^ 2 * T) ^ (p / 2)) :=
        mul_le_mul_of_nonneg_left hbd_T hpref_nn
    _ = B := by dsimp only [B]; ring

end LpBounds

end Papers.arxiv_2303_13171
