module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.ScalarALG2
public import Papers.arxiv_2306_06287.ScalarMFC
public import Papers.arxiv_2306_06287.SystemScheme
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Numerical Benchmarks, Fisher-Free Decoupling, and Zero-Reaction Reduction (§4)

Structural properties, variational well-posedness, and model specifications for Section 4
(`ex1`–`ex6`, `SD-scalarh3X`, `SY-scalarh3X`) of `arXiv:2306.06287v1`, verified under standard
Lean axioms:

* **`β = 0` decoupling (`ex1`, `SD-scalarh3X`)**: `scalarDiffOp_zero_beta`, `scalarH_zero_n_le`,
  `scalarH_zero_n_lt`, `scalarAlg1Step_zero_beta_invariant`, and reduced `(ρ, m, s, φ_h)` saddles.
* **Benchmarks `ex1` & `ex2`**: Gaussian initial/terminal densities (reflection symmetry and equal
  box integrals), cosine drift/entropy potentials, `(V2s)` mobilities, and `β`-monotonicity.
* **Benchmarks `ex3`–`ex5`**: two-species log/arithmetic-mean and spatially inhomogeneous
  image-transfer models (`IsProper`, epigraph convexity, LSC).
* **Benchmark `ex6` & `V_{2,p} = 0` decoupling**: 12-species cyclic zodiac network
  (`cycleGraph 12`, mass conservation, `zodiacV2`) and exact `V_{2,p} = 0` splitting into `M`
  scalar OT problems.

## Source correspondence & errata
* `arXiv:2306.06287v1`, Section 4 (`ams.tex:1917-2368`). Source discrepancies: None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_06287

open Filter MeasureTheory TopologicalSpace FiniteElement Quadrature Set TauCeti
open AugmentedLagrangian
open scoped NNReal InnerProductSpace Topology

/-! ### Private Analytical, `EReal`, and Subdifferential Helpers -/

private lemma tendsto_logarithmicMean_nhdsWithin_zero_right {B : ℝ} (hB : 0 < B) :
    Tendsto (fun a : ℝ ↦ Real.logarithmicMean a B) (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
  rw [show Ici (0 : ℝ) = {0} ∪ Ioi 0 from by ext x; simp [le_iff_eq_or_lt, eq_comm],
    nhdsWithin_union, tendsto_sup]
  refine ⟨by rw [nhdsWithin_singleton, tendsto_pure_left]; intro s hs; simpa
      [Real.logarithmicMean_of_nonpos_left le_rfl B] using mem_of_mem_nhds hs, ?_⟩
  have hev : (fun a : ℝ ↦ Real.logarithmicMean a B) =ᶠ[𝓝[>] 0]
      fun a : ℝ ↦ (B - a) * (Real.log B - Real.log a)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT hB] with a ha
    rw [Real.logarithmicMean_of_pos_ne ha.1 hB ha.2.ne, ← neg_sub B a,
      ← neg_sub (Real.log B) (Real.log a), neg_div_neg_eq, div_eq_mul_inv]
  simpa [mul_zero] using (tendsto_congr' hev).mpr
    (((tendsto_const_nhds (x := B)).sub continuous_id.continuousWithinAt).mul
      (Tendsto.inv_tendsto_atTop (tendsto_atTop_add_const_left _ (Real.log B)
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))))

private lemma continuousWithinAt_logarithmicMean_zero_pos {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ContinuousWithinAt (Function.uncurry Real.logarithmicMean)
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (0, b₀) := by
  rw [ContinuousWithinAt, Function.uncurry_apply_pair, Real.logarithmicMean_of_nonpos_left le_rfl]
  have hfst : Tendsto (fun p : ℝ × ℝ ↦ Real.logarithmicMean p.1 (b₀ + 1))
      (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, b₀)) (𝓝 0) :=
    (tendsto_logarithmicMean_nhdsWithin_zero_right (by linarith)).comp
      ((continuous_fst.continuousWithinAt (x := ((0 : ℝ), b₀))).tendsto_nhdsWithin fun _ h ↦ h.1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfst
    (Eventually.of_forall fun p ↦ Real.logarithmicMean_nonneg p.1 p.2) ?_
  filter_upwards [inter_mem_nhdsWithin (Ici 0 ×ˢ Ici 0)
    ((isOpen_univ.prod isOpen_Iio).mem_nhds ⟨mem_univ _, mem_Iio.mpr (lt_add_one b₀)⟩)]
    with p ⟨⟨hp1, hp2⟩, _, hpB⟩
  exact Real.logarithmicMean_mono hp1 hp2 le_rfl hpB.le

/-- Joint continuity of `Function.uncurry Real.logarithmicMean` on `[0, ∞) × [0, ∞)`. -/
theorem continuousOn_logarithmicMean_nonneg :
    ContinuousOn (Function.uncurry Real.logarithmicMean) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
  rintro ⟨a₀, b₀⟩ ⟨ha₀, hb₀⟩; rw [mem_Ici] at ha₀ hb₀
  rcases eq_or_lt_of_le ha₀ with rfl | ha_pos
  · rcases eq_or_lt_of_le hb₀ with rfl | hb_pos
    · rw [ContinuousWithinAt, Function.uncurry_apply_pair, Real.logarithmicMean_self le_rfl]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [ContinuousWithinAt] using ((continuous_fst (X := ℝ) (Y := ℝ)).max
          continuous_snd).continuousWithinAt (s := Ici 0 ×ˢ Ici 0) (x := (0, 0)))
        (Eventually.of_forall fun p ↦ Real.logarithmicMean_nonneg p.1 p.2) ?_
      filter_upwards [self_mem_nhdsWithin] with p hp; exact Real.logarithmicMean_le_max hp.1 hp.2
    · exact continuousWithinAt_logarithmicMean_zero_pos hb_pos
  · rcases eq_or_lt_of_le hb₀ with rfl | hb_pos
    · have hswap : ContinuousWithinAt Prod.swap (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (a₀, 0) :=
        continuous_swap.continuousWithinAt
      have hm := continuousWithinAt_logarithmicMean_zero_pos ha_pos
      change ContinuousWithinAt (Function.uncurry Real.logarithmicMean)
        (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (Prod.swap (a₀, 0)) at hm
      exact (hm.comp hswap fun _ h ↦ ⟨h.2, h.1⟩).congr
        (fun p _ ↦ Real.logarithmicMean_comm p.1 p.2) (Real.logarithmicMean_comm a₀ 0)
    · exact (Real.continuousOn_logarithmicMean.continuousAt
        ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ha_pos, hb_pos⟩)).continuousWithinAt

private lemma concaveOn_neg_mul_log_add_mul {a b : ℝ} (ha : 0 ≤ a) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun ρ : ℝ ↦ -(a * ρ * Real.log ρ + b * ρ)) := by
  have hlin : ConvexOn ℝ (Ici (0 : ℝ)) (fun ρ : ℝ ↦ b * ρ) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [smul_eq_mul]; ring)⟩
  exact (((Real.convexOn_mul_log.smul ha).add hlin).neg).congr fun _ _ ↦ by
    simp [smul_eq_mul]; ring

private lemma continuousOn_neg_mul_log_add_mul (a b : ℝ) :
    ContinuousOn (fun ρ : ℝ ↦ -(a * ρ * Real.log ρ + b * ρ)) (Ici (0 : ℝ)) := by
  rw [show (fun ρ : ℝ ↦ -(a * ρ * Real.log ρ + b * ρ)) =
    fun ρ ↦ -(a * (ρ * Real.log ρ) + b * ρ) from funext fun _ ↦ by ring]
  exact ((continuous_const.mul Real.continuous_mul_log).add
    (continuous_const.mul continuous_id)).neg.continuousOn

private lemma coe_mul_ereal_ne_bot {c : ℝ} (hc : 0 < c) {x : EReal} (hx : x ≠ ⊥) :
    ((c : ℝ) : EReal) * x ≠ ⊥ := by
  induction x using EReal.rec <;> simp_all [EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul]

private lemma coe_mul_vp_ne_bot {E : Type*} [NormedAddCommGroup E] (v : E) (t : ℝ) :
    ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective v t ≠ ⊥ :=
  coe_mul_ereal_ne_bot (by norm_num) (Convex.vectorPerspective_ne_bot v t)

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ :=
  Finset.sum_induction _ (· ≠ ⊥) (fun _ _ h1 h2 ↦ EReal.add_ne_bot_iff.mpr ⟨h1, h2⟩) (by simp) hf

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by classical
  induction s using Finset.induction_on with
  | empty => simp | @insert a t hat ih => simp [hat, EReal.coe_add, ih]

private lemma ereal_coe_pos_mul_sum {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    {f : ι → EReal} (hf : ∀ i ∈ s, f i ≠ ⊥) :
    ((c : ℝ) : EReal) * ∑ i ∈ s, f i = ∑ i ∈ s, ((c : ℝ) : EReal) * f i := by classical
  have hadd : ∀ {a b : EReal}, a ≠ ⊥ → b ≠ ⊥ →
      ((c : ℝ) : EReal) * (a + b) = ((c : ℝ) : EReal) * a + ((c : ℝ) : EReal) * b := by
    intro a b ha hb; induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all
      [EReal.coe_mul_top_of_pos hc, EReal.top_add_of_ne_bot, EReal.add_top_of_ne_bot,
        ← EReal.coe_add, ← EReal.coe_mul, mul_add]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, hadd (hf a (Finset.mem_insert_self a t))
      (ereal_sum_ne_bot t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma mem_subdifferential_weightedSumEReal_iff {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ι → E → EReal} (hφ : ∀ i, IsProper (φ i)) {x xStar : WeightedPiL2 w hw E} :
    xStar ∈ subdifferential (innerₗ (WeightedPiL2 w hw E)) (weightedSumEReal w hw φ) x ↔
      ∀ i : ι, xStar.toFun i ∈ subdifferential (innerₗ E) (φ i) (x.toFun i) := by classical
  constructor
  · intro hsub i; rcases (mem_subdifferential_iff _).mp hsub with ⟨_, hnt, hineq⟩
    have hxj_nt : ∀ j : ι, φ j (x.toFun j) ≠ ⊤ := fun j hj ↦ hnt (by
      rw [weightedSumEReal_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hj,
        EReal.coe_mul_top_of_pos (hw j), EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ fun k _ ↦
          coe_mul_ereal_ne_bot (hw k) ((hφ k).ne_bot _))])
    rw [mem_subdifferential_iff]; refine ⟨(hφ i).ne_bot _, hxj_nt i, fun y ↦ ?_⟩
    by_cases hy : φ i y = ⊤; · rw [hy]; exact le_top
    · have h0 := hineq ⟨Function.update x.toFun i y⟩
      have hinn : (innerₗ (WeightedPiL2 w hw E)) (⟨Function.update x.toFun i y⟩ - x) xStar =
          w i * ⟪y - x.toFun i, xStar.toFun i⟫_ℝ := by
        rw [innerₗ_apply_apply, WeightedPiL2.inner_eq, Finset.sum_eq_single i
          (fun j _ hj ↦ by simp [WeightedPiL2.sub_toFun, Function.update_of_ne hj])
          (fun hi ↦ absurd (Finset.mem_univ i) hi), WeightedPiL2.sub_toFun]; simp
      have hupd : ∀ z, φ i z ≠ ⊤ → weightedSumEReal w hw φ ⟨Function.update x.toFun i z⟩ =
          ((w i * (φ i z).toReal + ∑ j ∈ Finset.univ.erase i, w j * (φ j (x.toFun j)).toReal :
            ℝ) : EReal) := fun z hz ↦ by
        rw [weightedSumEReal_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          EReal.coe_add, ereal_coe_sum]; congr 1
        · change ((w i : ℝ) : EReal) * φ i (Function.update x.toFun i z i) = _
          rw [Function.update_self, EReal.coe_mul, EReal.coe_toReal hz ((hφ i).ne_bot _)]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          change ((w j : ℝ) : EReal) * φ j (Function.update x.toFun i z j) = _
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1, EReal.coe_mul,
            EReal.coe_toReal (hxj_nt j) ((hφ j).ne_bot _)]
      have hL := hupd (x.toFun i) (hxj_nt i)
      rw [show (⟨Function.update x.toFun i (x.toFun i)⟩ : WeightedPiL2 w hw E) = x from
        WeightedPiL2.ext (by simp)] at hL
      rw [hL, hupd y hy, hinn, ← EReal.coe_add, EReal.coe_le_coe_iff] at h0
      rw [← EReal.coe_toReal (hxj_nt i) ((hφ i).ne_bot _),
        ← EReal.coe_toReal hy ((hφ i).ne_bot _), innerₗ_apply_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff]; nlinarith [hw i]
  · intro hpt; have hpt' := fun i ↦ (mem_subdifferential_iff _).mp (hpt i)
    have hxi_nt : ∀ i : ι, φ i (x.toFun i) ≠ ⊤ := fun i ↦ (hpt' i).2.1
    have h1 : ∑ i : ι, ((w i : ℝ) : EReal) * φ i (x.toFun i) =
        ((∑ i : ι, w i * (φ i (x.toFun i)).toReal : ℝ) : EReal) := by
      rw [ereal_coe_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [EReal.coe_mul, EReal.coe_toReal (hxi_nt i) ((hφ i).ne_bot _)]
    rw [mem_subdifferential_iff]; refine ⟨weightedSumEReal_ne_bot (fun i ↦ (hφ i).ne_bot) x,
      by rw [weightedSumEReal_apply, h1]; exact EReal.coe_ne_top _, fun x' ↦ ?_⟩
    have hlhs : weightedSumEReal w hw φ x +
        ((innerₗ (WeightedPiL2 w hw E) (x' - x) xStar : ℝ) : EReal) =
        ∑ i : ι, ((w i : ℝ) : EReal) * (φ i (x.toFun i) +
          ((innerₗ E (x'.toFun i - x.toFun i) (xStar.toFun i) : ℝ) : EReal)) := by
      rw [weightedSumEReal_apply, h1, innerₗ_apply_apply, WeightedPiL2.inner_eq, ← EReal.coe_add,
        ← Finset.sum_add_distrib, ereal_coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_add, EReal.coe_mul, EReal.coe_add,
        EReal.coe_toReal (hxi_nt i) ((hφ i).ne_bot _), innerₗ_apply_apply, WeightedPiL2.sub_toFun]
    rw [hlhs, weightedSumEReal_apply]; exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ((hpt' i).2.2 (x'.toFun i)) (EReal.coe_nonneg.mpr (hw i).le)

/-! ### 1. `β = 0` Fisher-Free Decoupling (`SD-scalarh3X` and Algorithm 1) -/

section ZeroBetaDecoupling

/-- At `β = 0`, `scalarDiffOp` decouples `σ_h` completely from `(∂_t φ_h, ∇φ_h, φ_h)`, placing
`σ_h` solely in the auxiliary `n`-slot. -/
theorem scalarDiffOp_zero_beta {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (φh : SpaceTimeFEMFun d T N_T N_s k) (σh : SpaceTimeNormalZeroFEMFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    scalarDiffOp 0 (φh, σh) p = mkScalarPt (φh.dt p) (φh.gradX p) (φh p) (σh p) := by
  rw [scalarDiffOp_def]; apply ScalarPointSpace.ext <;> simp

/-- Setting `σ_h = 0` at `β = 0` yields `mkScalarPt (φ_h.dt p) (φ_h.gradX p) (φh p) 0`. -/
@[simp, grind =] theorem scalarDiffOp_zero_beta_zero_sigma {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}
    (φh : SpaceTimeFEMFun d T N_T N_s k) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    scalarDiffOp 0 (φh, 0) p = mkScalarPt (φh.dt p) (φh.gradX p) (φh p) 0 := by
  simpa using scalarDiffOp_zero_beta φh 0 p

/-- Pointwise optimality of `n = 0` for `scalarH` whenever `0 ≤ V₃ ρ`. -/
theorem scalarH_zero_n_le {V₁ V₂ V₃ F : ℝ → ℝ} {d : ℕ} {ρ s : ℝ}
    {m n : EuclideanSpace ℝ (Fin d)} (hV₃ : 0 ≤ V₃ ρ) :
    scalarH V₁ V₂ V₃ F (mkScalarPt ρ m s 0) ≤ scalarH V₁ V₂ V₃ F (mkScalarPt ρ m s n) := by
  by_cases hρ : 0 ≤ ρ
  · rw [scalarH_of_nonneg (u := mkScalarPt ρ m s 0) _ _ _ _ hρ,
      scalarH_of_nonneg (u := mkScalarPt ρ m s n) _ _ _ _ hρ]
    simp only [ScalarPointSpace.ρ_mk, ScalarPointSpace.m_mk, ScalarPointSpace.s_mk,
      ScalarPointSpace.n_mk, Convex.vectorPerspective_zero_of_nonneg hV₃, mul_zero, add_zero]
    exact add_le_add (le_add_of_nonneg_right (mul_nonneg (EReal.coe_nonneg.mpr (by norm_num))
      (Convex.vectorPerspective_nonneg n (V₃ ρ)))) le_rfl
  · rw [scalarH_of_neg (u := mkScalarPt ρ m s 0) _ _ _ _ (not_le.mp hρ),
      scalarH_of_neg (u := mkScalarPt ρ m s n) _ _ _ _ (not_le.mp hρ)]

/-- Strict penalty against `n ≠ 0` whenever `0 ≤ ρ`, `0 ≤ V₃ ρ`, and the `n = 0` energy is
finite. -/
theorem scalarH_zero_n_lt {V₁ V₂ V₃ F : ℝ → ℝ} {d : ℕ} {ρ s : ℝ}
    {m n : EuclideanSpace ℝ (Fin d)} (hρ : 0 ≤ ρ) (hV₃ : 0 ≤ V₃ ρ) (hn : n ≠ 0)
    (hfin : scalarH V₁ V₂ V₃ F (mkScalarPt ρ m s 0) ≠ ⊤) :
    scalarH V₁ V₂ V₃ F (mkScalarPt ρ m s 0) < scalarH V₁ V₂ V₃ F (mkScalarPt ρ m s n) := by
  rcases eq_or_lt_of_le hV₃ with hV30 | hV3p
  · rw [scalarH_of_nonneg (u := mkScalarPt ρ m s n) _ _ _ _ hρ]
    simp only [ScalarPointSpace.ρ_mk, ScalarPointSpace.m_mk, ScalarPointSpace.s_mk,
      ScalarPointSpace.n_mk, ← hV30, Convex.vectorPerspective_of_ne_zero_zero hn,
      EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), EReal.add_top_of_ne_bot
        (EReal.add_ne_bot_iff.mpr ⟨coe_mul_vp_ne_bot _ _, coe_mul_vp_ne_bot _ _⟩),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact lt_top_iff_ne_top.mpr hfin
  · have hfin_n : scalarH V₁ V₂ V₃ F (mkScalarPt ρ m s n) ≠ ⊤ := by
      have h0 := hfin; rw [scalarH_of_nonneg (u := mkScalarPt ρ m s 0) _ _ _ _ hρ] at h0
      simp only [ScalarPointSpace.ρ_mk, ScalarPointSpace.m_mk, ScalarPointSpace.s_mk,
        ScalarPointSpace.n_mk, Convex.vectorPerspective_zero_of_nonneg hV₃, mul_zero,
        add_zero] at h0
      rw [scalarH_of_nonneg (u := mkScalarPt ρ m s n) _ _ _ _ hρ]
      simp only [ScalarPointSpace.ρ_mk, ScalarPointSpace.m_mk, ScalarPointSpace.s_mk,
        ScalarPointSpace.n_mk, Convex.vectorPerspective_of_pos n hV3p, ← EReal.coe_mul]
      exact EReal.add_ne_top (EReal.add_ne_top (fun ha ↦ h0 (by rw [ha,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])) (EReal.coe_ne_top _)) (EReal.coe_ne_top _)
    rw [scalarH_eq_coe_scalarHReal hfin, scalarH_eq_coe_scalarHReal hfin_n, EReal.coe_lt_coe_iff]
    simp only [scalarHReal_apply, ScalarPointSpace.ρ_mk, ScalarPointSpace.m_mk,
      ScalarPointSpace.s_mk, ScalarPointSpace.n_mk, norm_zero, zero_pow two_ne_zero, zero_div,
      add_zero]
    linarith [div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (mul_pos two_pos hV3p)]

/-- When `uBar.n = 0`, the Step B1 objective `scalarStepB1Profile` is independent of `V₃`. -/
theorem scalarStepB1Profile_n_zero (V₁ V₂ V₃ F : ℝ → ℝ) (r : ℝ) {d : ℕ}
    {uBar : ScalarPointSpace d} (hn : uBar.n = 0) (ρ : ℝ) :
    scalarStepB1Profile V₁ V₂ V₃ F r uBar ρ =
      r ^ 2 * ‖uBar.m‖ ^ 2 / (r + V₁ ρ) + r ^ 2 * |uBar.s| ^ 2 / (r + V₂ ρ) +
        (ρ - r * uBar.ρ) ^ 2 / r - 2 * F ρ := by
  simp [scalarStepB1Profile_apply, hn]

/-- Moreau–proximal Step B preserves `n = 0` when `uBar.n = 0`. -/
theorem modifiedAlg2StepB_scalarH_n_zero {V₁ V₂ V₃ F : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hV : ∀ ρ ≥ 0, 0 ≤ V₁ ρ ∧ 0 ≤ V₂ ρ ∧ 0 ≤ V₃ ρ)
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F)
    (hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ))) (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ)))
    (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ))) (hF_c : ContinuousOn F (Ici (0 : ℝ)))
    {d : ℕ} {uBar : ScalarPointSpace d} (hn : uBar.n = 0) :
    (modifiedAlg2StepB (scalarH V₁ V₂ V₃ F) r uBar).n = 0 := by
  have heq := (eq_modifiedAlg2StepB_scalarH_iff hr hV hV₁ hV₂ hV₃ hF hV₁_c hV₂_c hV₃_c hF_c uBar
    (modifiedAlg2StepB (scalarH V₁ V₂ V₃ F) r uBar)).mp rfl
  rw [heq.2.2, scalarStepB2Pt_n, hn, smul_zero]

/-- Invariance of the Fisher-free subspace `{u_h.n = 0, σ_h = 0, u_h^*.n = 0}` under a full
Algorithm 1 sweep `scalarAlg1Step` at `β = 0` (`q = k + 1`). -/
theorem scalarAlg1Step_zero_beta_invariant {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    {d N_T N_s k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    {V₁ V₂ V₃ F G : ℝ → ℝ} (hV : ∀ ρ ≥ 0, 0 ≤ V₁ ρ ∧ 0 ≤ V₂ ρ ∧ 0 ≤ V₃ ρ)
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F)
    (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ)))
    (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ))) (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ)))
    (hF_c : ContinuousOn F (Ici (0 : ℝ))) (hG_c : ContinuousOn G (Ici (0 : ℝ)))
    (ρ0 : EuclideanSpace ℝ (Fin d) → ℝ) {s : ScalarAlg2State T d N_T N_s (k + 1) k hT hNT hNs}
    (hun : ∀ idx, ((WithLp.fst s.1).toFun idx).n = 0)
    (huSn : ∀ idx, ((WithLp.fst s.2.2).toFun idx).n = 0) :
    let s' := scalarAlg1Step 0 r T hT hNT hNs (q := k + 1) V₁ V₂ V₃ F G ρ0 s
    (∀ idx, ((WithLp.fst s'.1).toFun idx).n = 0) ∧ s'.2.1.2 = 0 ∧
      (∀ idx, ((WithLp.fst s'.2.2).toFun idx).n = 0) := by
  dsimp only
  let ΦNext := alg2GaussSeidelStepA (scalarOpFstCLM T hT hNT hNs (q := k + 1))
    (scalarOpSndCLM 0 T hT hNT hNs (q := k + 1))
    (scalarInitCLM (q := k + 1) ρ0 T hT hNT hNs) r s.1 s.2.2 s.2.1
  have hΦ2 : ΦNext.2 = 0 := FEMEvalHilbert.ext ((existsUnique_isScalarAlg1StepA2 0 hr hT hNT hNs
      s.1 s.2.2 ΦNext.1.val).unique ((isScalarAlg1StepA2_iff_isAlg2GaussSeidelSnd 0 hr hT hNT hNs
        ρ0 s.1 s.2.2 ΦNext.1 ΦNext.2).mpr (by
      rw [alg2GaussSeidelStepA_snd, isAlg2GaussSeidelSnd_iff,
        ← eq_alg2StepA_iff _ hr (coercive_scalarOpSndCLM 0 hT hNT hNs)])) (by
    rw [isScalarAlg1StepA2_def]; intro τ
    rw [show (0 : ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs).val = 0 from rfl,
      show stepA2Bilin 0 T N_T N_s (k + 1) k 0 τ = 0 by
        rw [stepA2Bilin_def]; simp [spaceTimeGLQuad_apply]]
    exact (Finset.sum_eq_zero fun idx _ ↦ by simp [huSn idx, hun idx]).symm))
  rw [scalarAlg1Step_eq_gaussSeidel_modifiedAlg2 0 hr hT hNT hNs hV hV₁ hV₂ hV₃ hF hG
    hV₁_c hV₂_c hV₃_c hF_c hG_c ρ0 s]
  set uBar := alg2Bar (scalarDiscreteOpCLM 0 T hT hNT hNs (q := k + 1)) r s.1 ΦNext
  set uNext := modifiedAlg2StepB (scalarDiscretePhi T hT hNT hNs (q := k + 1) V₁ V₂ V₃ F G) r uBar
  have huBar_n : ∀ idx, ((WithLp.fst uBar).toFun idx).n = 0 := fun idx ↦ by
    change (scalarDiffOp 0 (ΦNext.1.val, ΦNext.2.val) _).n +
      r⁻¹ • ((WithLp.fst s.1).toFun idx).n = 0
    simp [congrArg FEMEvalHilbert.val hΦ2, hun idx]
  have hnext_n : ∀ idx, ((WithLp.fst uNext).toFun idx).n = 0 := fun idx ↦ by
    obtain ⟨hV₁_0, hV₂_0, hV₃_0⟩ := hV 0 le_rfl; dsimp only [uNext, WithLp.fst]
    rw [modifiedAlg2StepB_scalarDiscretePhi hT hr hNT hNs hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0 hG
      hV₁_c hV₂_c hV₃_c hF_c hG_c]
    exact modifiedAlg2StepB_scalarH_n_zero hr hV hV₁ hV₂ hV₃ hF hV₁_c hV₂_c hV₃_c hF_c
      (huBar_n idx)
  refine ⟨hnext_n, hΦ2, fun idx ↦ ?_⟩
  rw [scalarModifiedAlg2StepC_fst_toFun, ScalarPointSpace.n_sub, ScalarPointSpace.n_smul,
    huBar_n idx, hnext_n idx, smul_zero, sub_zero]

/-- Reduced Euclidean state space `ℝ × ℝ^d × ℝ` for `(ρ, m, s)` when `β = 0`. -/
abbrev ScalarReducedPointSpace (d : ℕ) := WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))

/-- Constructor assembling `(ρ, m, s)` in `ScalarReducedPointSpace d`. -/
def mkScalarReducedPt {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ScalarReducedPointSpace d := WithLp.toLp 2 (ρ, WithLp.toLp 2 (m, s))
/-- Definitional unfolding of `mkScalarReducedPt`. -/
theorem mkScalarReducedPt_def {d : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    mkScalarReducedPt ρ m s = WithLp.toLp 2 (ρ, WithLp.toLp 2 (m, s)) := by rfl

namespace ScalarReducedPointSpace
variable {d : ℕ}
/-- Density component `ρ` of `u : ScalarReducedPointSpace d`. -/
def ρ (u : ScalarReducedPointSpace d) : ℝ := u.ofLp.1
/-- Flux component `m` of `u : ScalarReducedPointSpace d`. -/
def m (u : ScalarReducedPointSpace d) : EuclideanSpace ℝ (Fin d) := u.ofLp.2.ofLp.1
/-- Source component `s` of `u : ScalarReducedPointSpace d`. -/
def s (u : ScalarReducedPointSpace d) : ℝ := u.ofLp.2.ofLp.2

/-- Componentwise extensionality on `ScalarReducedPointSpace d`. -/
@[ext] theorem ext {u v : ScalarReducedPointSpace d} (hρ : u.ρ = v.ρ) (hm : u.m = v.m)
    (hs : u.s = v.s) : u = v :=
  WithLp.ofLp_injective (p := 2) (Prod.ext hρ (WithLp.ofLp_injective (p := 2) (Prod.ext hm hs)))

@[simp, grind =] theorem mk_eta (u : ScalarReducedPointSpace d) :
    mkScalarReducedPt u.ρ u.m u.s = u := by rfl
@[simp, grind =] theorem ρ_mk (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    (mkScalarReducedPt ρ m s).ρ = ρ := by rfl
@[simp, grind =] theorem m_mk (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    (mkScalarReducedPt ρ m s).m = m := by rfl
@[simp, grind =] theorem s_mk (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    (mkScalarReducedPt ρ m s).s = s := by rfl
@[simp, grind =] theorem ρ_zero : (0 : ScalarReducedPointSpace d).ρ = 0 := by rfl
@[simp, grind =] theorem m_zero : (0 : ScalarReducedPointSpace d).m = 0 := by rfl
@[simp, grind =] theorem s_zero : (0 : ScalarReducedPointSpace d).s = 0 := by rfl
@[simp, grind =] theorem ρ_add (u v : ScalarReducedPointSpace d) : (u + v).ρ = u.ρ + v.ρ := by rfl
@[simp, grind =] theorem m_add (u v : ScalarReducedPointSpace d) : (u + v).m = u.m + v.m := by rfl
@[simp, grind =] theorem s_add (u v : ScalarReducedPointSpace d) : (u + v).s = u.s + v.s := by rfl
@[simp, grind =] theorem ρ_sub (u v : ScalarReducedPointSpace d) : (u - v).ρ = u.ρ - v.ρ := by rfl
@[simp, grind =] theorem m_sub (u v : ScalarReducedPointSpace d) : (u - v).m = u.m - v.m := by rfl
@[simp, grind =] theorem s_sub (u v : ScalarReducedPointSpace d) : (u - v).s = u.s - v.s := by rfl
@[simp, grind =] theorem ρ_smul (c : ℝ) (u : ScalarReducedPointSpace d) :
    (c • u).ρ = c * u.ρ := by rfl
@[simp, grind =] theorem m_smul (c : ℝ) (u : ScalarReducedPointSpace d) :
    (c • u).m = c • u.m := by rfl
@[simp, grind =] theorem s_smul (c : ℝ) (u : ScalarReducedPointSpace d) :
    (c • u).s = c * u.s := by rfl

/-- Euclidean inner product on `ScalarReducedPointSpace d`. -/
theorem inner_eq (u v : ScalarReducedPointSpace d) :
    ⟪u, v⟫_ℝ = u.ρ * v.ρ + ⟪u.m, v.m⟫_ℝ + u.s * v.s := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]; dsimp only [ρ, m, s]; ring

end ScalarReducedPointSpace

/-- Reduced pointwise nonlinear energy `ℋ₀(ρ, m, s)` for `β = 0`. -/
def scalarReducedH (V₁ V₂ F : ℝ → ℝ) {d : ℕ} (u : ScalarReducedPointSpace d) : EReal :=
  if 0 ≤ u.ρ then
    ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.m (V₁ u.ρ) +
    ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.s (V₂ u.ρ) + ((-F u.ρ : ℝ) : EReal) else ⊤
/-- Definitional unfolding of `scalarReducedH`. -/
theorem scalarReducedH_def (V₁ V₂ F : ℝ → ℝ) {d : ℕ} (u : ScalarReducedPointSpace d) :
    scalarReducedH V₁ V₂ F u = if 0 ≤ u.ρ then
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.m (V₁ u.ρ) +
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.s (V₂ u.ρ) + ((-F u.ρ : ℝ) : EReal)
    else ⊤ := by rfl

@[simp, grind =] theorem scalarReducedH_of_nonneg (V₁ V₂ F : ℝ → ℝ) {d : ℕ}
    {u : ScalarReducedPointSpace d} (hρ : 0 ≤ u.ρ) : scalarReducedH V₁ V₂ F u =
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.m (V₁ u.ρ) +
      ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective u.s (V₂ u.ρ) + ((-F u.ρ : ℝ) : EReal) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hρ h

@[simp, grind =] theorem scalarReducedH_of_neg (V₁ V₂ F : ℝ → ℝ) {d : ℕ}
    {u : ScalarReducedPointSpace d} (hρ : u.ρ < 0) : scalarReducedH V₁ V₂ F u = ⊤ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hρ)

/-- `scalarReducedH` never takes the value `⊥`. -/
theorem scalarReducedH_ne_bot (V₁ V₂ F : ℝ → ℝ) {d : ℕ} (u : ScalarReducedPointSpace d) :
    scalarReducedH V₁ V₂ F u ≠ ⊥ := by
  rw [scalarReducedH_def]; split_ifs <;> simp [coe_mul_vp_ne_bot]

/-- Reduced quadrature-weighted space-time nodal space for `β = 0` planning. -/
abbrev ScalarReducedPlanningDual (T : ℝ) (d N_T N_s q : ℕ) (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) := WeightedPiL2 (spaceTimeGLWeight (d := d) T N_T N_s q)
  (spaceTimeGLWeight_pos (d := d) hT hNT hNs q) (ScalarReducedPointSpace d)

/-- Reduced discrete convex objective `Φ_{red}(u_h)` for `β = 0` planning. -/
def scalarReducedPlanningPhi (T : ℝ) {d N_T N_s q : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (V₁ V₂ F : ℝ → ℝ)
    (u : ScalarReducedPlanningDual T d N_T N_s q hT hNT hNs) : EReal :=
  weightedSumEReal _ _ (fun _ ↦ scalarReducedH V₁ V₂ F) u
/-- Definitional unfolding of `scalarReducedPlanningPhi`. -/
theorem scalarReducedPlanningPhi_def (T : ℝ) {d N_T N_s q : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (V₁ V₂ F : ℝ → ℝ) :
    scalarReducedPlanningPhi T hT hNT hNs (d := d) (q := q) V₁ V₂ F =
      fun u ↦ weightedSumEReal _ _ (fun _ ↦ scalarReducedH V₁ V₂ F) u := by rfl
@[simp, grind =] theorem scalarReducedPlanningPhi_apply (T : ℝ) {d N_T N_s q : ℕ} (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (V₁ V₂ F : ℝ → ℝ)
    (u : ScalarReducedPlanningDual T d N_T N_s q hT hNT hNs) :
    scalarReducedPlanningPhi T hT hNT hNs V₁ V₂ F u =
      weightedSumEReal _ _ (fun _ ↦ scalarReducedH V₁ V₂ F) u := by rfl

/-- Reduced nodal differential linear map `φ_h ↦ (∂_t φ_h, ∇φ_h, φ_h)` for `β = 0`. -/
def scalarReducedPlanningOpLinear (T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) : ScalarFEMHilbert T d N_T N_s k hT hNT hNs →ₗ[ℝ]
      ScalarReducedPlanningDual T d N_T N_s q hT hNT hNs where
  toFun φ := ⟨fun idx ↦ mkScalarReducedPt (φ.val.dt (spaceTimeGLNode T N_T N_s q idx))
    (φ.val.gradX (spaceTimeGLNode T N_T N_s q idx)) (φ.val (spaceTimeGLNode T N_T N_s q idx))⟩
  map_add' φ ψ := WeightedPiL2.ext fun idx ↦ by
    have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
    apply ScalarReducedPointSpace.ext <;> simp [SpaceTimeFEMFun.dt_add_of_mem_cell _ _ idx.1.1
      idx.2.1 hp, SpaceTimeFEMFun.gradX_add_of_mem_cell _ _ idx.1.1 idx.2.1 hp]
  map_smul' c φ := WeightedPiL2.ext fun idx ↦ by
    have hp := spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2
    apply ScalarReducedPointSpace.ext <;> simp [SpaceTimeFEMFun.dt_smul_of_mem_cell c _ idx.1.1
      idx.2.1 hp, SpaceTimeFEMFun.gradX_smul_of_mem_cell c _ idx.1.1 idx.2.1 hp]

/-- Continuous linear map form of `scalarReducedPlanningOpLinear`. -/
def scalarReducedPlanningOpCLM (T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) : ScalarFEMHilbert T d N_T N_s k hT hNT hNs →L[ℝ]
      ScalarReducedPlanningDual T d N_T N_s q hT hNT hNs :=
  (scalarReducedPlanningOpLinear T hT hNT hNs).toContinuousLinearMap
/-- Definitional unfolding of `scalarReducedPlanningOpCLM`. -/
theorem scalarReducedPlanningOpCLM_def (T : ℝ) {d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) : scalarReducedPlanningOpCLM (d := d) (q := q) (k := k) T hT hNT hNs =
      (scalarReducedPlanningOpLinear T hT hNT hNs).toContinuousLinearMap := by rfl
@[simp, grind =] theorem scalarReducedPlanningOpCLM_toFun (T : ℝ) {d N_T N_s q k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (φ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs) (idx : STNodeIdx d N_T N_s q) :
    (scalarReducedPlanningOpCLM T hT hNT hNs φ).toFun idx = mkScalarReducedPt
      (φ.val.dt (spaceTimeGLNode T N_T N_s q idx))
      (φ.val.gradX (spaceTimeGLNode T N_T N_s q idx))
      (φ.val (spaceTimeGLNode T N_T N_s q idx)) := by rfl

/-- Reduced initial-terminal functional on `ScalarFEMHilbert` for `β = 0` planning. -/
def scalarReducedPlanningInitCLM {d N_T N_s q k : ℕ}
    (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    StrongDual ℝ (ScalarFEMHilbert T d N_T N_s k hT hNT hNs) :=
  (scalarPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs).comp (ContinuousLinearMap.inl ℝ _ _)
/-- Definitional unfolding of `scalarReducedPlanningInitCLM`. -/
theorem scalarReducedPlanningInitCLM_def {d N_T N_s q k : ℕ}
    (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    scalarReducedPlanningInitCLM (q := q) (k := k) ρ0 ρ1 T hT hNT hNs =
      (scalarPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs).comp
        (ContinuousLinearMap.inl ℝ _ _) := by rfl
@[simp, grind =] theorem scalarReducedPlanningInitCLM_apply {d N_T N_s q k : ℕ}
    (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (φ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs) :
    scalarReducedPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs φ = spatialGLQuad N_s q (fun x ↦
      ρ1 x * φ.val (spaceTimePair T x) - ρ0 x * φ.val (spaceTimePair 0 x)) := by rfl

/-- Zero-`n` embedding of `ScalarReducedPlanningDual` into `ScalarPlanningDual`. -/
def liftScalarReducedDual {T : ℝ} {d N_T N_s q : ℕ} {hT : 0 < T} {hNT : 1 ≤ N_T} {hNs : 1 ≤ N_s}
    (u : ScalarReducedPlanningDual T d N_T N_s q hT hNT hNs) :
    ScalarPlanningDual T d N_T N_s q hT hNT hNs :=
  ⟨fun idx ↦ mkScalarPt ((u.toFun idx).ρ) ((u.toFun idx).m) ((u.toFun idx).s) 0⟩
/-- Definitional unfolding of `liftScalarReducedDual`. -/
theorem liftScalarReducedDual_def {T : ℝ} {d N_T N_s q : ℕ} {hT : 0 < T} {hNT : 1 ≤ N_T}
    {hNs : 1 ≤ N_s} (u : ScalarReducedPlanningDual T d N_T N_s q hT hNT hNs) :
    liftScalarReducedDual u =
      ⟨fun idx ↦ mkScalarPt ((u.toFun idx).ρ) ((u.toFun idx).m) ((u.toFun idx).s) 0⟩ := by rfl
@[simp, grind =] theorem liftScalarReducedDual_toFun {T : ℝ} {d N_T N_s q : ℕ} {hT : 0 < T}
    {hNT : 1 ≤ N_T} {hNs : 1 ≤ N_s} (u : ScalarReducedPlanningDual T d N_T N_s q hT hNT hNs)
    (idx : STNodeIdx d N_T N_s q) : (liftScalarReducedDual u).toFun idx =
      mkScalarPt ((u.toFun idx).ρ) ((u.toFun idx).m) ((u.toFun idx).s) 0 := by rfl

/-- Coordinate projection from `ScalarPlanningDual` onto `ScalarReducedPlanningDual`. -/
def projScalarReducedDual {T : ℝ} {d N_T N_s q : ℕ} {hT : 0 < T} {hNT : 1 ≤ N_T} {hNs : 1 ≤ N_s}
    (u : ScalarPlanningDual T d N_T N_s q hT hNT hNs) :
    ScalarReducedPlanningDual T d N_T N_s q hT hNT hNs :=
  ⟨fun idx ↦ mkScalarReducedPt ((u.toFun idx).ρ) ((u.toFun idx).m) ((u.toFun idx).s)⟩
/-- Definitional unfolding of `projScalarReducedDual`. -/
theorem projScalarReducedDual_def {T : ℝ} {d N_T N_s q : ℕ} {hT : 0 < T} {hNT : 1 ≤ N_T}
    {hNs : 1 ≤ N_s} (u : ScalarPlanningDual T d N_T N_s q hT hNT hNs) :
    projScalarReducedDual u = ⟨fun idx ↦
      mkScalarReducedPt ((u.toFun idx).ρ) ((u.toFun idx).m) ((u.toFun idx).s)⟩ := by rfl
@[simp, grind =] theorem projScalarReducedDual_toFun {T : ℝ} {d N_T N_s q : ℕ} {hT : 0 < T}
    {hNT : 1 ≤ N_T} {hNs : 1 ≤ N_s} (u : ScalarPlanningDual T d N_T N_s q hT hNT hNs)
    (idx : STNodeIdx d N_T N_s q) : (projScalarReducedDual u).toFun idx =
      mkScalarReducedPt ((u.toFun idx).ρ) ((u.toFun idx).m) ((u.toFun idx).s) := by rfl

private lemma scalarH_lift_eq_scalarReducedH {V₁ V₂ V₃ F : ℝ → ℝ} {d : ℕ}
    (hV₃ : ∀ ρ ≥ 0, 0 ≤ V₃ ρ) (u : ScalarReducedPointSpace d) :
    scalarH V₁ V₂ V₃ F (mkScalarPt u.ρ u.m u.s 0) = scalarReducedH V₁ V₂ F u := by
  by_cases hρ : 0 ≤ u.ρ
  · rw [scalarH_of_nonneg (u := mkScalarPt u.ρ u.m u.s 0) _ _ _ _ (by simpa using hρ),
      scalarReducedH_of_nonneg _ _ _ hρ]
    simp [Convex.vectorPerspective_zero_of_nonneg (hV₃ u.ρ hρ)]
  · rw [scalarH_of_neg (u := mkScalarPt u.ρ u.m u.s 0) _ _ _ _ (by simpa using not_le.mp hρ),
      scalarReducedH_of_neg _ _ _ (not_le.mp hρ)]

private lemma scalarReducedH_le_scalarH {V₁ V₂ V₃ F : ℝ → ℝ} {d : ℕ} (u : ScalarPointSpace d) :
    scalarReducedH V₁ V₂ F (mkScalarReducedPt u.ρ u.m u.s) ≤ scalarH V₁ V₂ V₃ F u := by
  by_cases hρ : 0 ≤ u.ρ
  · rw [scalarReducedH_of_nonneg (u := mkScalarReducedPt u.ρ u.m u.s) _ _ _ (by simpa using hρ),
      scalarH_of_nonneg _ _ _ _ hρ]
    exact add_le_add (le_add_of_nonneg_right (mul_nonneg (EReal.coe_nonneg.mpr (by norm_num))
      (Convex.vectorPerspective_nonneg _ _))) le_rfl
  · rw [scalarReducedH_of_neg (u := mkScalarReducedPt u.ρ u.m u.s) _ _ _
      (by simpa using not_le.mp hρ), scalarH_of_neg _ _ _ _ (not_le.mp hρ)]

private lemma scalarH_subdiff_n_zero_of_uStar_n_zero {V₁ V₂ V₃ F : ℝ → ℝ} {d : ℕ}
    (hV₃ : ∀ ρ ≥ 0, 0 ≤ V₃ ρ) {u uStar : ScalarPointSpace d}
    (hsub : uStar ∈ subdifferential (innerₗ (ScalarPointSpace d)) (scalarH V₁ V₂ V₃ F) u)
    (hsn : uStar.n = 0) : u.n = 0 := by
  rcases (mem_subdifferential_iff _).mp hsub with ⟨_, hu_nt, hineq⟩
  have hρ : 0 ≤ u.ρ := by_contra fun h ↦ hu_nt (scalarH_of_neg _ _ _ _ (not_le.mp h))
  have h0 := hineq (mkScalarPt u.ρ u.m u.s 0)
  rw [show (innerₗ (ScalarPointSpace d)) (mkScalarPt u.ρ u.m u.s 0 - u) uStar = 0 by
      rw [innerₗ_apply_apply, ScalarPointSpace.inner_eq]; simp [hsn],
    EReal.coe_zero, add_zero] at h0
  by_contra hne
  have hle := scalarH_zero_n_le (V₁ := V₁) (V₂ := V₂) (F := F) (m := u.m) (s := u.s) (n := u.n)
    (hV₃ u.ρ hρ)
  rw [ScalarPointSpace.mk_eta] at hle
  exact not_lt_of_ge h0 (scalarH_zero_n_lt hρ (hV₃ u.ρ hρ) hne (ne_top_of_le_ne_top hu_nt hle))

/-- At `β = 0` with `σ_h = 0`, any primal saddle point of `(SD-scalarh3X)` automatically has
`u_h.n = 0` at every quadrature node whenever `0 ≤ V₃ ρ` on `[0, ∞)`. -/
theorem isPrimalSaddle_scalarPlanning_zero_beta_n_eq_zero {T : ℝ} (hT : 0 < T)
    {d N_T N_s q k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    {V₁ V₂ V₃ F : ℝ → ℝ} (hV₁ : 0 ≤ V₁ 0) (hV₂ : 0 ≤ V₂ 0) (hV₃_0 : 0 ≤ V₃ 0)
    (hV₃ : ∀ ρ ≥ 0, 0 ≤ V₃ ρ) (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ)
    {u : ScalarPlanningDual T d N_T N_s q hT hNT hNs}
    {φ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs}
    (hsad : IsPrimalSaddle (scalarPlanningPhi T hT hNT hNs V₁ V₂ V₃ F)
      (scalarPlanningOpCLM 0 T hT hNT hNs)
      (scalarPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) u (φ, 0)) :
    ∀ idx : STNodeIdx d N_T N_s q, (u.toFun idx).n = 0 := fun idx ↦
  scalarH_subdiff_n_zero_of_uStar_n_zero hV₃
    ((mem_subdifferential_weightedSumEReal_iff (spaceTimeGLWeight_pos hT hNT hNs q)
      (fun _ ↦ isProper_scalarH F d hV₁ hV₂ hV₃_0)).mp (isPrimalSaddle_iff_kkt.mp hsad).1 idx)
    (by change (scalarDiffOp 0 (φ.val, (0 : SpaceTimeNormalZeroFEMFun d T N_T N_s k)) _).n = 0
        simp [scalarDiffOp_zero_beta_zero_sigma])

private lemma scalarPlanning_zero_beta_lift_subdiff_iff {V₁ V₂ V₃ F : ℝ → ℝ} {d : ℕ}
    (hV₃ : ∀ ρ ≥ 0, 0 ≤ V₃ ρ) (u uStar : ScalarReducedPointSpace d) :
    mkScalarPt uStar.ρ uStar.m uStar.s 0 ∈
        subdifferential (innerₗ (ScalarPointSpace d)) (scalarH V₁ V₂ V₃ F)
          (mkScalarPt u.ρ u.m u.s 0) ↔
      uStar ∈ subdifferential (innerₗ (ScalarReducedPointSpace d))
        (scalarReducedH V₁ V₂ F) u := by
  have hinn : ∀ x : ScalarPointSpace d,
      (innerₗ (ScalarPointSpace d)) (x - mkScalarPt u.ρ u.m u.s 0)
        (mkScalarPt uStar.ρ uStar.m uStar.s 0) =
      (innerₗ (ScalarReducedPointSpace d)) (mkScalarReducedPt x.ρ x.m x.s - u) uStar := fun x ↦ by
    rw [innerₗ_apply_apply, innerₗ_apply_apply, ScalarPointSpace.inner_eq,
      ScalarReducedPointSpace.inner_eq]; simp
  rw [mem_subdifferential_iff, mem_subdifferential_iff]; constructor
  · rintro ⟨_, hnt, hineq⟩; rw [scalarH_lift_eq_scalarReducedH hV₃] at hnt
    refine ⟨scalarReducedH_ne_bot _ _ _ _, hnt, fun y ↦ ?_⟩
    have h1 := hineq (mkScalarPt y.ρ y.m y.s 0)
    rw [hinn, scalarH_lift_eq_scalarReducedH hV₃, scalarH_lift_eq_scalarReducedH hV₃] at h1
    simpa only [ScalarPointSpace.ρ_mk, ScalarPointSpace.m_mk, ScalarPointSpace.s_mk,
      ScalarReducedPointSpace.mk_eta] using h1
  · rintro ⟨_, hnt, hineq⟩
    refine ⟨scalarH_ne_bot _ _ _ _ _, by rwa [scalarH_lift_eq_scalarReducedH hV₃], fun x ↦ ?_⟩
    rw [hinn, scalarH_lift_eq_scalarReducedH hV₃]
    exact (hineq (mkScalarReducedPt x.ρ x.m x.s)).trans (scalarReducedH_le_scalarH x)

/-- Exact equivalence between full primal saddle points of `(SD-scalarh3X)` at `β = 0` with
`σ_h = 0` and primal saddle points of the reduced `(ρ, m, s, φ_h)` planning problem. -/
theorem isPrimalSaddle_scalarPlanning_zero_beta_iff_reduced {T : ℝ} (hT : 0 < T)
    {d N_T N_s q k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    {V₁ V₂ V₃ F : ℝ → ℝ} (hV₁ : 0 ≤ V₁ 0) (hV₂ : 0 ≤ V₂ 0) (hV₃_0 : 0 ≤ V₃ 0)
    (hV₃ : ∀ ρ ≥ 0, 0 ≤ V₃ ρ) (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ScalarPlanningDual T d N_T N_s q hT hNT hNs)
    (φ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs) :
    IsPrimalSaddle (scalarPlanningPhi T hT hNT hNs V₁ V₂ V₃ F)
      (scalarPlanningOpCLM 0 T hT hNT hNs)
      (scalarPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) u (φ, 0) ↔
      (∀ idx : STNodeIdx d N_T N_s q, (u.toFun idx).n = 0) ∧
      IsPrimalSaddle (scalarReducedPlanningPhi T hT hNT hNs V₁ V₂ F)
        (scalarReducedPlanningOpCLM T hT hNT hNs)
        (scalarReducedPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs)
        (projScalarReducedDual u) φ := by
  have hprop_red : IsProper (scalarReducedH V₁ V₂ F (d := d)) := isProper_iff.mpr
    ⟨scalarReducedH_ne_bot V₁ V₂ F, 0, by
      rw [scalarReducedH_of_nonneg (u := 0) _ _ _ (by simp)]
      simp [Convex.vectorPerspective_zero_of_nonneg hV₁,
        Convex.vectorPerspective_zero_of_nonneg hV₂]⟩
  have hlin_eq : ∀ (ψ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs)
      (σ : ScalarNormalZeroFEMHilbert T d N_T N_s k hT hNT hNs),
      ((∀ idx, (u.toFun idx).n = 0) ∨ σ = 0) →
      ⟪u, scalarPlanningOpCLM 0 T hT hNT hNs (q := q) (ψ, σ)⟫_ℝ =
        ⟪projScalarReducedDual u, scalarReducedPlanningOpCLM T hT hNT hNs (q := q) ψ⟫_ℝ :=
    fun ψ σ hσ ↦ by
      simp only [WeightedPiL2.inner_eq]; refine Finset.sum_congr rfl fun idx _ ↦ congrArg _ ?_
      change ⟪u.toFun idx, scalarDiffOp 0 (ψ.val, σ.val) _⟫_ℝ = _
      rw [ScalarPointSpace.inner_eq, ScalarReducedPointSpace.inner_eq, scalarDiffOp_zero_beta]
      rcases hσ with hun | rfl <;> [simp [hun idx]; simp]
  have hop_eq : ∀ idx, (scalarPlanningOpCLM 0 T hT hNT hNs (q := q) (φ, 0)).toFun idx =
      let v := (scalarReducedPlanningOpCLM T hT hNT hNs (q := q) φ).toFun idx
      mkScalarPt v.ρ v.m v.s 0 := fun idx ↦
    scalarDiffOp_zero_beta_zero_sigma φ.val (spaceTimeGLNode T N_T N_s q idx)
  have hwt := spaceTimeGLWeight_pos (d := d) hT hNT hNs q
  have hprop_full : ∀ _ : STNodeIdx d N_T N_s q, IsProper (scalarH V₁ V₂ V₃ F (d := d)) :=
    fun _ ↦ isProper_scalarH F d hV₁ hV₂ hV₃_0
  constructor
  · intro hsad
    have hun := isPrimalSaddle_scalarPlanning_zero_beta_n_eq_zero hT hNT hNs hV₁ hV₂ hV₃_0 hV₃
      ρ0 ρ1 hsad
    obtain ⟨hsub, hkkt⟩ := isPrimalSaddle_iff_kkt.mp hsad
    refine ⟨hun, isPrimalSaddle_iff_kkt.mpr ⟨?_, fun ψ ↦ ?_⟩⟩
    · rw [scalarReducedPlanningPhi_def,
        mem_subdifferential_weightedSumEReal_iff hwt fun _ ↦ hprop_red]
      intro idx; have hpt := (mem_subdifferential_weightedSumEReal_iff hwt hprop_full).mp hsub idx
      rw [hop_eq idx, ScalarPointSpace.ext (u := u.toFun idx) (v := mkScalarPt
        (u.toFun idx).ρ (u.toFun idx).m (u.toFun idx).s 0) rfl rfl rfl (hun idx)] at hpt
      exact (scalarPlanning_zero_beta_lift_subdiff_iff hV₃ _ _).mp hpt
    · simpa only [← hlin_eq ψ 0 (Or.inr rfl), scalarReducedPlanningInitCLM_apply,
        scalarPlanningInitCLM_apply] using hkkt (ψ, 0)
  · rintro ⟨hun, hsad_red⟩
    obtain ⟨hsub_red, hlin_red⟩ := isPrimalSaddle_iff_kkt.mp hsad_red
    refine isPrimalSaddle_iff_kkt.mpr ⟨?_, fun ⟨ψ, σ⟩ ↦ ?_⟩
    · rw [show scalarPlanningPhi T hT hNT hNs (q := q) V₁ V₂ V₃ F =
        weightedSumEReal _ _ (fun _ ↦ scalarH V₁ V₂ V₃ F) from rfl,
        mem_subdifferential_weightedSumEReal_iff hwt hprop_full]
      intro idx; rw [hop_eq idx, ScalarPointSpace.ext (u := u.toFun idx) (v := mkScalarPt
        (u.toFun idx).ρ (u.toFun idx).m (u.toFun idx).s 0) rfl rfl rfl (hun idx)]
      exact (scalarPlanning_zero_beta_lift_subdiff_iff hV₃ _ _).mpr
        ((mem_subdifferential_weightedSumEReal_iff hwt fun _ ↦ hprop_red).mp hsub_red idx)
    · rw [hlin_eq ψ σ (Or.inl hun)]; exact hlin_red ψ

/-- At `β = 0`, any augmented Lagrangian saddle point of `(SD-scalarh3X)` with `σ_h = 0` forces
`u_h.n = 0` and `u_h^*.n = 0` at every quadrature node. -/
theorem isAugSplitSaddle_scalarPlanning_zero_beta_n_eq_zero {r T : ℝ} (hr : 0 ≤ r) (hT : 0 < T)
    {d N_T N_s q k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₂ V₃ F : ℝ → ℝ}
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F)
    (hV₁_0 : 0 ≤ V₁ 0) (hV₂_0 : 0 ≤ V₂ 0) (hV₃_0 : 0 ≤ V₃ 0) (hV₃_nn : ∀ ρ ≥ 0, 0 ≤ V₃ ρ)
    (hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ))) (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ)))
    (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ))) (hF_c : ContinuousOn F (Ici (0 : ℝ)))
    (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ) {u uStar : ScalarPlanningDual T d N_T N_s q hT hNT hNs}
    {φ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs}
    (hsad : IsAugSplitSaddle (scalarPlanningPhi T hT hNT hNs V₁ V₂ V₃ F)
      (scalarPlanningOpCLM 0 T hT hNT hNs)
      (scalarPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) r u (φ, 0) uStar) :
    (∀ idx, (u.toFun idx).n = 0) ∧ (∀ idx, (uStar.toFun idx).n = 0) := by
  obtain ⟨hp, heq⟩ := (scalarPlanningSaddle_iff 0 hr hT hNT hNs hV₁ hV₂ hV₃ hF hV₁_0 hV₂_0 hV₃_0
    hV₁_c hV₂_c hV₃_c hF_c ρ0 ρ1 u (φ, 0) uStar).mpr hsad
  exact ⟨isPrimalSaddle_scalarPlanning_zero_beta_n_eq_zero hT hNT hNs hV₁_0 hV₂_0 hV₃_0 hV₃_nn
    ρ0 ρ1 hp, fun idx ↦ by
    rw [heq]; exact congrArg ScalarPointSpace.n (scalarDiffOp_zero_beta_zero_sigma φ.val _)⟩

/-- Lifting any reduced `(ρ, m, s, φ_h)` planning saddle point via `(n = 0, σ_h = 0, n^* = 0)`
produces a full `IsAugSplitSaddle` solution of `(SD-scalarh3X)` at `β = 0`. -/
theorem isAugSplitSaddle_scalarPlanning_zero_beta_lift {r T : ℝ} (hr : 0 ≤ r) (hT : 0 < T)
    {d N_T N_s q k : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₂ V₃ F : ℝ → ℝ}
    (hV₁ : ConcaveOn ℝ (Ici (0 : ℝ)) V₁) (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂)
    (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃) (hF : ConcaveOn ℝ (Ici (0 : ℝ)) F)
    (hV₁_0 : 0 ≤ V₁ 0) (hV₂_0 : 0 ≤ V₂ 0) (hV₃_0 : 0 ≤ V₃ 0) (hV₃_nn : ∀ ρ ≥ 0, 0 ≤ V₃ ρ)
    (hV₁_c : ContinuousOn V₁ (Ici (0 : ℝ))) (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ)))
    (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ))) (hF_c : ContinuousOn F (Ici (0 : ℝ)))
    (ρ0 ρ1 : EuclideanSpace ℝ (Fin d) → ℝ)
    {uRed : ScalarReducedPlanningDual T d N_T N_s q hT hNT hNs}
    {φ : ScalarFEMHilbert T d N_T N_s k hT hNT hNs}
    (hsad : IsPrimalSaddle (scalarReducedPlanningPhi T hT hNT hNs V₁ V₂ F)
      (scalarReducedPlanningOpCLM T hT hNT hNs)
      (scalarReducedPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) uRed φ) :
    let u := liftScalarReducedDual uRed
    let Φ : ScalarDiscreteH1 T d N_T N_s k hT hNT hNs := (φ, 0)
    let uStar := liftScalarReducedDual (scalarReducedPlanningOpCLM T hT hNT hNs (q := q) φ)
    (∀ idx, (u.toFun idx).n = 0) ∧ Φ.2 = 0 ∧ (∀ idx, (uStar.toFun idx).n = 0) ∧
      IsAugSplitSaddle (scalarPlanningPhi T hT hNT hNs V₁ V₂ V₃ F)
        (scalarPlanningOpCLM 0 T hT hNT hNs)
        (scalarPlanningInitCLM (q := q) ρ0 ρ1 T hT hNT hNs) r u Φ uStar := by
  dsimp only
  have hproj : projScalarReducedDual (liftScalarReducedDual uRed) = uRed :=
    WeightedPiL2.ext fun _ ↦ ScalarReducedPointSpace.ext rfl rfl rfl
  have hfull := (isPrimalSaddle_scalarPlanning_zero_beta_iff_reduced hT hNT hNs hV₁_0 hV₂_0
    hV₃_0 hV₃_nn ρ0 ρ1 (liftScalarReducedDual uRed) φ).mpr ⟨fun _ ↦ rfl, by rwa [hproj]⟩
  have huStar_eq : liftScalarReducedDual (scalarReducedPlanningOpCLM T hT hNT hNs (q := q) φ) =
      scalarPlanningOpCLM 0 T hT hNT hNs (q := q) (φ, 0) := WeightedPiL2.ext fun idx ↦ by
    change mkScalarPt (φ.val.dt _) (φ.val.gradX _) (φ.val _) 0 =
      scalarDiffOp 0 (φ.val, (0 : SpaceTimeNormalZeroFEMFun d T N_T N_s k)) _
    rw [scalarDiffOp_zero_beta_zero_sigma]
  refine ⟨fun _ ↦ rfl, rfl, fun _ ↦ rfl, (scalarPlanningSaddle_iff 0 hr hT hNT hNs hV₁ hV₂ hV₃
    hF hV₁_0 hV₂_0 hV₃_0 hV₁_c hV₂_c hV₃_c hF_c ρ0 ρ1 _ (φ, 0) _).mp ⟨hfull, huStar_eq⟩⟩

end ZeroBetaDecoupling

/-! ### 2. Scalar Reaction-Diffusion Benchmarks (`ex1` and `ex2`) -/

section Ex1AndEx2

/-- Center `x_A = (0.25, ..., 0.25) ∈ ℝ^d` in the unit-cube benchmarks. -/
def exCenterA (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ (0.25 : ℝ)
/-- Definitional unfolding of `exCenterA`. -/
theorem exCenterA_def (d : ℕ) : exCenterA d = WithLp.toLp 2 fun _ ↦ (0.25 : ℝ) := by rfl
@[simp, grind =] theorem exCenterA_apply (d : ℕ) (i : Fin d) : exCenterA d i = 0.25 := by rfl

/-- Center `x_B = (0.75, ..., 0.75) ∈ ℝ^d` in the unit-cube benchmarks. -/
def exCenterB (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ (0.75 : ℝ)
/-- Definitional unfolding of `exCenterB`. -/
theorem exCenterB_def (d : ℕ) : exCenterB d = WithLp.toLp 2 fun _ ↦ (0.75 : ℝ) := by rfl
@[simp, grind =] theorem exCenterB_apply (d : ℕ) (i : Fin d) : exCenterB d i = 0.75 := by rfl

/-- Gaussian density profile `exp(-50 ‖x - c‖²)`. -/
def exGaussianDensity {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-50 * ‖x - c‖ ^ 2)
/-- Definitional unfolding of `exGaussianDensity`. -/
theorem exGaussianDensity_def {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    exGaussianDensity c x = Real.exp (-50 * ‖x - c‖ ^ 2) := by rfl
@[simp, grind =] theorem exGaussianDensity_apply {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    exGaussianDensity c x = Real.exp (-50 * ‖x - c‖ ^ 2) := by rfl

/-- Unit-cube coordinate reflection `x ↦ 1 - x` on `ℝ^d`. -/
def unitCubeReflect {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ 1 - x i
/-- Definitional unfolding of `unitCubeReflect`. -/
theorem unitCubeReflect_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    unitCubeReflect x = WithLp.toLp 2 fun i ↦ 1 - x i := by rfl
@[simp, grind =] theorem unitCubeReflect_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : unitCubeReflect x i = 1 - x i := by rfl

/-- Strict positivity of `exGaussianDensity c x`. -/
theorem exGaussianDensity_pos {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    0 < exGaussianDensity c x := Real.exp_pos _

/-- Smoothness (`C^∞`) of `exGaussianDensity c`. -/
theorem contDiff_exGaussianDensity {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (exGaussianDensity c) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ 2) := by
    rw [show (fun x ↦ ‖x - c‖ ^ 2) = fun x ↦ ⟪x - c, x - c⟫_ℝ from
      funext fun x ↦ (real_inner_self_eq_norm_sq _).symm]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  exact (contDiff_const.mul hsq).exp

/-- Unit-cube reflection swaps the Gaussian centered at `x_B` to `x_A`. -/
theorem exGaussianDensity_reflect {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    exGaussianDensity (exCenterB d) (unitCubeReflect x) = exGaussianDensity (exCenterA d) x := by
  simp only [exGaussianDensity_apply]; congr 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [PiLp.sub_apply, unitCubeReflect_apply, exCenterB_apply, exCenterA_apply]; ring

/-- General integral equality over `(0, 1)^d` for any observable `e` composed with `x_A` and
`x_B` Gaussians. -/
theorem setIntegral_openBox_comp_exGaussianDensity_eq (d : ℕ) (e : ℝ → ℝ) :
    ∫ x in (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))),
      e (exGaussianDensity (exCenterA d) x) =
    ∫ x in (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))),
      e (exGaussianDensity (exCenterB d) x) := by
  have hcont : Continuous (unitCubeReflect (d := d)) := by
    rw [show unitCubeReflect (d := d) = fun x ↦ WithLp.toLp 2 fun i ↦ 1 - x i from rfl]; fun_prop
  let R : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := unitCubeReflect, invFun := unitCubeReflect, left_inv := fun x ↦ by ext i; simp
      right_inv := fun x ↦ by ext i; simp, continuous_toFun := hcont, continuous_invFun := hcont }
  have hT_vol : MeasurePreserving (unitCubeReflect (d := d)) volume volume := by
    rw [show unitCubeReflect (d := d) = (fun x : EuclideanSpace ℝ (Fin d) ↦
        x + WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) ∘ Neg.neg from
      funext fun x ↦ by ext i; simp [add_comm, sub_eq_add_neg]]
    exact (measurePreserving_add_right volume _).comp (Measure.measurePreserving_neg volume)
  have hpre : unitCubeReflect ⁻¹' (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))) =
      (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x; simp only [mem_preimage, SetLike.mem_coe, mem_openBox_iff, Pi.zero_apply, Pi.one_apply,
      unitCubeReflect_apply]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hsymm := hT_vol.setIntegral_preimage_emb R.measurableEmbedding
    (fun y ↦ e (exGaussianDensity (exCenterB d) y))
    (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d)))
  rw [hpre] at hsymm; rw [← hsymm]
  exact setIntegral_congr_fun (openBox (0 : Fin d → ℝ) 1).isOpen.measurableSet
    fun x _ ↦ by rw [exGaussianDensity_reflect]

/-- Equal total mass over `(0, 1)^d` for the initial and terminal Gaussians
`exGaussianDensity`. -/
theorem setIntegral_openBox_exGaussianDensity_eq (d : ℕ) :
    ∫ x in (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))),
      exGaussianDensity (exCenterA d) x =
    ∫ x in (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))),
      exGaussianDensity (exCenterB d) x := setIntegral_openBox_comp_exGaussianDensity_eq d id

/-- Space-time cosine drift `cos(4π t) ∏_i cos(4π x_i)`. -/
def exCosDrift (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.cos (4 * Real.pi * t) * ∏ i : Fin d, Real.cos (4 * Real.pi * x i)
/-- Definitional unfolding of `exCosDrift`. -/
theorem exCosDrift_def (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : exCosDrift d t x =
    Real.cos (4 * Real.pi * t) * ∏ i : Fin d, Real.cos (4 * Real.pi * x i) := by rfl
@[simp, grind =] theorem exCosDrift_apply (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    exCosDrift d t x = Real.cos (4 * Real.pi * t) * ∏ i : Fin d, Real.cos (4 * Real.pi * x i) :=
  by rfl

/-- Potential density `F(t, x, ρ) = -(0.01 ρ log ρ + 0.4 ρ cos(4π t) ∏ cos(4π x_i))`. -/
def ex1Potential (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : ℝ :=
  -(0.01 * ρ * Real.log ρ + 0.4 * ρ * exCosDrift d t x)
/-- Definitional unfolding of `ex1Potential`. -/
theorem ex1Potential_def (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ex1Potential d t x = fun ρ ↦ -(0.01 * ρ * Real.log ρ + 0.4 * ρ * exCosDrift d t x) := by rfl
@[simp, grind =] theorem ex1Potential_apply (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) : ex1Potential d t x ρ = -(0.01 * ρ * Real.log ρ + 0.4 * ρ * exCosDrift d t x) :=
  by rfl

/-- Concavity of `ex1Potential d t x` on `[0, ∞)`. -/
theorem concaveOn_ex1Potential (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (ex1Potential d t x) :=
  (concaveOn_neg_mul_log_add_mul (a := 0.01) (b := 0.4 * exCosDrift d t x) (by norm_num)).congr
    fun _ _ ↦ by simp [ex1Potential_apply]; ring

/-- Continuity of `ex1Potential d t x` on `[0, ∞)`. -/
theorem continuousOn_ex1Potential (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (ex1Potential d t x) (Ici (0 : ℝ)) :=
  (continuousOn_neg_mul_log_add_mul 0.01 (0.4 * exCosDrift d t x)).congr
    fun _ _ ↦ by simp [ex1Potential_apply]; ring

/-- Potential density `F(t, x, ρ) = -(0.005 ρ log ρ + 0.4 ρ cos(4π t) ∏ cos(4π x_i))`. -/
def ex2Potential (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : ℝ :=
  -(0.005 * ρ * Real.log ρ + 0.4 * ρ * exCosDrift d t x)
/-- Definitional unfolding of `ex2Potential`. -/
theorem ex2Potential_def (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ex2Potential d t x = fun ρ ↦ -(0.005 * ρ * Real.log ρ + 0.4 * ρ * exCosDrift d t x) := by rfl
@[simp, grind =] theorem ex2Potential_apply (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) : ex2Potential d t x ρ = -(0.005 * ρ * Real.log ρ + 0.4 * ρ * exCosDrift d t x) :=
  by rfl

/-- Concavity of `ex2Potential d t x` on `[0, ∞)`. -/
theorem concaveOn_ex2Potential (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (ex2Potential d t x) :=
  (concaveOn_neg_mul_log_add_mul (a := 0.005) (b := 0.4 * exCosDrift d t x) (by norm_num)).congr
    fun _ _ ↦ by simp [ex2Potential_apply]; ring

/-- Continuity of `ex2Potential d t x` on `[0, ∞)`. -/
theorem continuousOn_ex2Potential (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (ex2Potential d t x) (Ici (0 : ℝ)) :=
  (continuousOn_neg_mul_log_add_mul 0.005 (0.4 * exCosDrift d t x)).congr
    fun _ _ ↦ by simp [ex2Potential_apply]; ring

/-- Reaction mobility Case 1: `V₂(ρ) = 0` (zero-reaction optimal transport limit). -/
def ex1V2Case1 (_ : ℝ) : ℝ := 0
/-- Definitional unfolding of `ex1V2Case1`. -/
theorem ex1V2Case1_def : ex1V2Case1 = fun _ ↦ (0 : ℝ) := by rfl
@[simp, grind =] theorem ex1V2Case1_apply (ρ : ℝ) : ex1V2Case1 ρ = 0 := by rfl

/-- Reaction mobility Case 2: constant `V₂(ρ) = 20`. -/
def ex1V2Case2 (_ : ℝ) : ℝ := 20
/-- Definitional unfolding of `ex1V2Case2`. -/
theorem ex1V2Case2_def : ex1V2Case2 = fun _ ↦ (20 : ℝ) := by rfl
@[simp, grind =] theorem ex1V2Case2_apply (ρ : ℝ) : ex1V2Case2 ρ = 20 := by rfl

/-- Reaction mobility Case 3: linear `V₂(ρ) = 20 ρ`. -/
def ex1V2Case3 (ρ : ℝ) : ℝ := 20 * ρ
/-- Definitional unfolding of `ex1V2Case3`. -/
theorem ex1V2Case3_def : ex1V2Case3 = fun ρ ↦ 20 * ρ := by rfl
@[simp, grind =] theorem ex1V2Case3_apply (ρ : ℝ) : ex1V2Case3 ρ = 20 * ρ := by rfl

/-- Reaction mobility Case 4: logarithmic mean `V₂(ρ) = 20 θ(ρ, 1)`. -/
def ex1V2Case4 (ρ : ℝ) : ℝ := 20 * Real.logarithmicMean ρ 1
/-- Definitional unfolding of `ex1V2Case4`. -/
theorem ex1V2Case4_def : ex1V2Case4 = fun ρ ↦ 20 * Real.logarithmicMean ρ 1 := by rfl
@[simp, grind =] theorem ex1V2Case4_apply (ρ : ℝ) :
    ex1V2Case4 ρ = 20 * Real.logarithmicMean ρ 1 := by rfl

/-- Off-diagonal quotient formula `ex1V2Case4 ρ = 20 * (ρ - 1) / Real.log ρ` for `0 < ρ`,
`ρ ≠ 1`. -/
theorem ex1V2Case4_of_pos_ne {ρ : ℝ} (hρ : 0 < ρ) (hne : ρ ≠ 1) :
    ex1V2Case4 ρ = 20 * (ρ - 1) / Real.log ρ := by
  rw [ex1V2Case4_apply, Convex.logarithmicMean_one_of_pos_ne hρ hne, mul_div_assoc]

/-- Nonnegativity of all four reaction mobilities on `[0, ∞)`. -/
theorem ex1V2_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ ex1V2Case1 ρ ∧ 0 ≤ ex1V2Case2 ρ ∧ 0 ≤ ex1V2Case3 ρ ∧ 0 ≤ ex1V2Case4 ρ :=
  ⟨le_rfl, by norm_num, mul_nonneg (by norm_num) hρ,
    mul_nonneg (by norm_num) (Real.logarithmicMean_nonneg ρ 1)⟩

/-- Concavity of all four reaction mobilities on `[0, ∞)`. -/
theorem concaveOn_ex1V2 :
    ConcaveOn ℝ (Ici (0 : ℝ)) ex1V2Case1 ∧ ConcaveOn ℝ (Ici (0 : ℝ)) ex1V2Case2 ∧
    ConcaveOn ℝ (Ici (0 : ℝ)) ex1V2Case3 ∧ ConcaveOn ℝ (Ici (0 : ℝ)) ex1V2Case4 :=
  ⟨concaveOn_const 0 (convex_Ici 0), concaveOn_const 20 (convex_Ici 0),
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [smul_eq_mul]; ring)⟩,
    concaveOn_logarithmicMean_one (α := 20) (by norm_num)⟩

/-- Continuity of all four reaction mobilities on `[0, ∞)`. -/
theorem continuousOn_ex1V2 :
    ContinuousOn ex1V2Case1 (Ici (0 : ℝ)) ∧ ContinuousOn ex1V2Case2 (Ici (0 : ℝ)) ∧
    ContinuousOn ex1V2Case3 (Ici (0 : ℝ)) ∧ ContinuousOn ex1V2Case4 (Ici (0 : ℝ)) :=
  ⟨continuousOn_const, continuousOn_const, (continuous_const.mul continuous_id).continuousOn,
    continuousOn_const.mul (continuousOn_logarithmicMean_nonneg.comp (continuous_id.prodMk
      continuous_const).continuousOn fun _ hρ ↦ ⟨hρ, zero_le_one⟩)⟩

/-- In Case 1 (`V₂ = 0`), finite pointwise `scalarH` energy forces zero source `u.s = 0`. -/
theorem scalarH_ex1V2Case1_ne_top_imp_s_eq_zero {V₁ V₃ F : ℝ → ℝ} {d : ℕ}
    {u : ScalarPointSpace d} (hfin : scalarH V₁ ex1V2Case1 V₃ F u ≠ ⊤) : u.s = 0 := by
  have hρ : 0 ≤ u.ρ := by_contra fun h ↦ hfin (scalarH_of_neg _ _ _ _ (not_le.mp h))
  rw [scalarH_of_nonneg _ _ _ _ hρ] at hfin; by_contra hs
  exact hfin (by rw [ex1V2Case1_apply, Convex.vectorPerspective_of_ne_zero_zero hs,
    EReal.coe_mul_top_of_pos (by norm_num), EReal.add_top_of_ne_bot (coe_mul_vp_ne_bot _ _),
    EReal.top_add_of_ne_bot (coe_mul_vp_ne_bot _ _),
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])

/-- Properness, epigraph convexity, and lower semicontinuity of `scalarH` for the scalar
logarithmic-entropy drift model across any nonnegative concave continuous `V₂, V₃`. -/
theorem scalarH_ex1_facts {V₂ V₃ : ℝ → ℝ} (hV₂_0 : 0 ≤ V₂ 0) (hV₃_0 : 0 ≤ V₃ 0)
    (hV₂ : ConcaveOn ℝ (Ici (0 : ℝ)) V₂) (hV₃ : ConcaveOn ℝ (Ici (0 : ℝ)) V₃)
    (hV₂_c : ContinuousOn V₂ (Ici (0 : ℝ))) (hV₃_c : ContinuousOn V₃ (Ici (0 : ℝ)))
    (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let H := scalarH (fun r ↦ r) V₂ V₃ (ex1Potential d t x) (d := d)
    IsProper H ∧ Convex ℝ {q : ScalarPointSpace d × ℝ | H q.1 ≤ q.2} ∧ LowerSemicontinuous H :=
  ⟨isProper_scalarH _ d le_rfl hV₂_0 hV₃_0,
   convex_epigraph_scalarH (concaveOn_id (convex_Ici 0)) hV₂ hV₃ (concaveOn_ex1Potential d t x),
   lowerSemicontinuous_scalarH continuousOn_id hV₂_c hV₃_c (continuousOn_ex1Potential d t x)⟩

/-- Properness, epigraph convexity, and lower semicontinuity of `scalarH` for the Fisher
regularization benchmark with `V₁(ρ) = ρ`, `V₂(ρ) = 20`, `V₃(ρ) = ρ`, and `ex2Potential`. -/
theorem scalarH_ex2_facts (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let H := scalarH (fun r ↦ r) ex1V2Case2 (fun r ↦ r) (ex2Potential d t x) (d := d)
    IsProper H ∧ Convex ℝ {q : ScalarPointSpace d × ℝ | H q.1 ≤ q.2} ∧ LowerSemicontinuous H :=
  ⟨isProper_scalarH _ d le_rfl (by norm_num) le_rfl,
   convex_epigraph_scalarH (concaveOn_id (convex_Ici 0)) concaveOn_ex1V2.2.1
     (concaveOn_id (convex_Ici 0)) (concaveOn_ex2Potential d t x),
   lowerSemicontinuous_scalarH continuousOn_id continuousOn_ex1V2.2.1 continuousOn_id
     (continuousOn_ex2Potential d t x)⟩

private lemma continuous_space_gradient_ex {d : ℕ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (ρ p.1) p.2) := by
  let J : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  let R : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) _ ℝ).flip J)
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (ρ p.1) p.2) =
      fun p ↦ R (fderiv ℝ (Function.uncurry ρ) p) from funext fun ⟨t, x⟩ ↦ by
    dsimp only
    have hcomp : HasFDerivAt (ρ t) ((fderiv ℝ (Function.uncurry ρ) (t, x)).comp J) x :=
      (((hρ.of_le one_le_two).differentiable one_ne_zero (t, x)).hasFDerivAt).comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    rw [(hasFDerivAt_iff_hasGradientAt.mp hcomp).gradient]; rfl]
  exact R.continuous.comp (hρ.continuous_fderiv (by decide))

private lemma continuousOn_slice_snd_ex {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {a b : ℝ} {S : Set E} {H : ℝ → E → F}
    (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ S)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousOn (H t) S :=
  hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht, hx⟩

private lemma finiteMeasure_restrict_ex {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hΩb.isCompact_closure.measure_lt_top⟩

private lemma integrableOn_closure_ex {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω volume := by
  have := finiteMeasure_restrict_ex hΩb
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hf
  exact Integrable.mono' (integrable_const C) ((hf.aestronglyMeasurable
    isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono subset_closure le_rfl))
    (by filter_upwards [ae_restrict_mem hΩm] with x hx using hC x (subset_closure hx))

private lemma intervalIntegrable_setIntegral_ex {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 ≤ T)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ closure Ω)) :
    IntervalIntegrable (fun t ↦ ∫ x in Ω, H t x) volume 0 T := by
  have := finiteMeasure_restrict_ex hΩb
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hΩb.isCompact_closure).exists_bound_of_continuousOn hH
  refine (MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C)
    (fun t ht ↦ ((continuousOn_slice_snd_ex hH ht).aestronglyMeasurable
      isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono subset_closure le_rfl))
    (fun t ht ↦ ?_) (integrable_const C) ?_).intervalIntegrable_of_Icc hT
  · filter_upwards [ae_restrict_mem hΩm] with x hx using hC (t, x) ⟨ht, subset_closure hx⟩
  · filter_upwards [ae_restrict_mem hΩm] with x hx
    exact hH.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, subset_closure hx⟩

private def smfcBetaIntegrand {d : ℕ} (V₁ V₂ V₃ : ℝ → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
    β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) +
    (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x)

private lemma continuousOn_momentumIntegrand_ex {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V₁ V₂ V₃ : ℝ → ℝ} (hV₁ : ContinuousOn V₁ (Ici 0)) (hV₂ : ContinuousOn V₂ (Ici 0))
    (hV₃ : ContinuousOn V₃ (Ici 0))
    {varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} (β : ℝ) {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 2 (Function.uncurry ρ))
    (hm : ContDiff ℝ 1 (Function.uncurry m)) (hs : ContDiff ℝ 1 (Function.uncurry s))
    (hvarE : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ varE (ρ p.1) p.2)
      (Icc 0 T ×ˢ closure Ω))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      0 ≤ ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x) ∧ 0 < V₃ (ρ t x)) :
    ContinuousOn (Function.uncurry (smfcBetaIntegrand V₁ V₂ V₃ varE ρ m s β))
      (Icc 0 T ×ˢ closure Ω) := by
  have hmaps : MapsTo (Function.uncurry ρ) (Icc 0 T ×ˢ closure Ω) (Ici 0) :=
    fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos t ht x hx).1
  have hV₂_c := hV₂.comp hρ.continuous.continuousOn hmaps
  have h1 := (hm.continuous.norm.pow 2).continuousOn.div
    (continuousOn_const.mul (hV₁.comp hρ.continuous.continuousOn hmaps))
    fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos t ht x hx).2.1).ne'
  have h2 := ((continuous_abs.comp hs.continuous).pow 2).continuousOn.div
    (continuousOn_const.mul hV₂_c)
    fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos t ht x hx).2.2.1).ne'
  have h3 := (continuous_const (y := β ^ 2).mul
    ((continuous_space_gradient_ex hρ).norm.pow 2)).continuousOn.div
    (continuousOn_const.mul (hV₃.comp hρ.continuous.continuousOn hmaps))
    fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos t ht x hx).2.2.2).ne'
  exact ((h1.add h2).add h3).add
    ((continuousOn_const (c := β ^ 2 / 2).mul (hvarE.pow 2)).mul hV₂_c)

/-- Monotonicity of the continuous momentum objective `scalarMFCMomentumObj` in `β ≥ 0`
whenever `E_ener ρ₀ ≤ E_ener (ρ T)`. -/
theorem scalarMFCMomentumObj_mono_beta {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {V₁ V₂ V₃ : ℝ → ℝ}
    (hV₁ : ContinuousOn V₁ (Ici 0)) (hV₂ : ContinuousOn V₂ (Ici 0))
    (hV₃ : ContinuousOn V₃ (Ici 0)) {E_ener F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {T β₁ β₂ : ℝ} (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ 2 (Function.uncurry ρ))
    (hm : ContDiff ℝ 1 (Function.uncurry m)) (hs : ContDiff ℝ 1 (Function.uncurry s))
    (hvarE : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ varE (ρ p.1) p.2)
      (Icc 0 T ×ˢ closure Ω))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      0 ≤ ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x) ∧ 0 < V₃ (ρ t x))
    (hE : E_ener ρ₀ ≤ E_ener (ρ T)) :
    scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β₁ ρ₀ ρ m s ≤
      scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β₂ ρ₀ ρ m s := by
  have hc := fun β ↦ continuousOn_momentumIntegrand_ex hV₁ hV₂ hV₃ β hρ hm hs hvarE hpos
  have hβsq : β₁ ^ 2 ≤ β₂ ^ 2 := sq_le_sq' (by linarith) hβ
  have hint_mono : (∫ t in (0 : ℝ)..T, ∫ x in Ω, smfcBetaIntegrand V₁ V₂ V₃ varE ρ m s β₁ t x) ≤
      ∫ t in (0 : ℝ)..T, ∫ x in Ω, smfcBetaIntegrand V₁ V₂ V₃ varE ρ m s β₂ t x := by
    refine intervalIntegral.integral_mono_on hT
      (intervalIntegrable_setIntegral_ex hΩm hΩb hT (hc β₁))
      (intervalIntegrable_setIntegral_ex hΩm hΩb hT (hc β₂)) fun t ht ↦
      setIntegral_mono_on (integrableOn_closure_ex hΩm hΩb (continuousOn_slice_snd_ex (hc β₁) ht))
        (integrableOn_closure_ex hΩm hΩb (continuousOn_slice_snd_ex (hc β₂) ht)) hΩm fun x hx ↦ ?_
    obtain ⟨_, _, h2p, h3p⟩ := hpos t ht x (subset_closure hx); dsimp only [smfcBetaIntegrand]
    exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hβsq (sq_nonneg _)) (mul_pos two_pos h3p).le))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hβsq two_pos.le) (sq_nonneg _)) h2p.le)
  rw [scalarMFCMomentumObj_apply, scalarMFCMomentumObj_apply]
  dsimp only [smfcBetaIntegrand] at hint_mono
  exact add_le_add (add_le_add (sub_le_sub_right hint_mono _) le_rfl)
    (mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr hE))

/-- Monotonicity in `β` (`0 ≤ β₁ ≤ β₂`) for the convex momentum infimum
`scalarMFCMomentumInf` when `E_ener = 0` and `varE = 0`. -/
theorem scalarMFCMomentumInf_mono_beta {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    {V₁ V₂ V₃ : ℝ → ℝ} (hV₁ : ContinuousOn V₁ (Ici 0)) (hV₂ : ContinuousOn V₂ (Ici 0))
    (hV₃ : ContinuousOn V₃ (Ici 0)) (F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (T : ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarMFCMomentumInf Ω D V₁ V₂ V₃ (fun _ ↦ 0) F_pot G_term (fun _ _ ↦ 0) T β₁ ρ₀ ≤
      scalarMFCMomentumInf Ω D V₁ V₂ V₃ (fun _ ↦ 0) F_pot G_term (fun _ _ ↦ 0) T β₂ ρ₀ := by
  classical
  rcases eq_or_lt_of_le (hβ₁.trans hβ) with hβ20 | hβ₂
  · exact (show β₁ = β₂ from by linarith) ▸ le_rfl
  rw [scalarMFCMomentumInf_apply, scalarMFCMomentumInf_apply]
  refine le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun s ↦ ?_
  by_cases hadm2 : IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β₂ ρ₀ ρ m s
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm2)]
    rcases isScalarMFCMomentumAdmissible_iff.mp hadm2
      with ⟨hT, _, hD, hρ, hm, hs, hpos, hp, hb, hi⟩
    have hpos' : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
        0 ≤ ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x) ∧ 0 < V₃ (ρ t x) := fun t ht x hx ↦
      ⟨(hpos t ht x hx).1, (hpos t ht x hx).2.1, (hpos t ht x hx).2.2.1,
        (hpos t ht x hx).2.2.2.resolve_left hβ₂.ne'⟩
    have hadm1 := isScalarMFCMomentumAdmissible_iff.mpr ⟨hT, hβ₁, hD, hρ, hm, hs,
      fun t ht x hx ↦ ⟨(hpos' t ht x hx).1, (hpos' t ht x hx).2.1, (hpos' t ht x hx).2.2.1,
        Or.inr (hpos' t ht x hx).2.2.2⟩, hp, hb, hi⟩
    refine le_trans (iInf_le_of_le ρ (iInf_le_of_le m (iInf_le _ s))) ?_
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm1), EReal.coe_le_coe_iff]
    exact scalarMFCMomentumObj_mono_beta hΩm hΩb hV₁ hV₂ hV₃ hT.le hβ₁ hβ hρ hm hs
      continuousOn_const hpos' le_rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadm2 h)]; exact le_top

end Ex1AndEx2

/-! ### 3. Multi-Species and Image-Transfer Benchmarks (`ex3`, `ex4`, `ex5`) -/

section Ex3Ex4Ex5

/-- Reaction mobility `V_{2,1}(ρ) = 20 θ(ρ₁, ρ₂)` for the two-species logarithmic-mean model. -/
def ex3V2 (_ : Fin 1) (ρ : Fin 2 → ℝ) : ℝ := 20 * Real.logarithmicMean (ρ 0) (ρ 1)
/-- Definitional unfolding of `ex3V2`. -/
theorem ex3V2_def (p : Fin 1) : ex3V2 p = fun ρ ↦ 20 * Real.logarithmicMean (ρ 0) (ρ 1) := by rfl
@[simp, grind =] theorem ex3V2_apply (p : Fin 1) (ρ : Fin 2 → ℝ) :
    ex3V2 p ρ = 20 * Real.logarithmicMean (ρ 0) (ρ 1) := by rfl

/-- Off-diagonal quotient formula for `ex3V2` on `(0, ∞)²`. -/
theorem ex3V2_of_pos_ne (p : Fin 1) {ρ : Fin 2 → ℝ} (h0 : 0 < ρ 0) (h1 : 0 < ρ 1)
    (hne : ρ 0 ≠ ρ 1) : ex3V2 p ρ = 20 * (ρ 0 - ρ 1) / (Real.log (ρ 0) - Real.log (ρ 1)) := by
  rw [ex3V2_apply, Real.logarithmicMean_of_pos_ne h0 h1 hne, mul_div_assoc]

/-- Nonnegativity of `ex3V2` everywhere. -/
theorem ex3V2_nonneg (p : Fin 1) (ρ : Fin 2 → ℝ) : 0 ≤ ex3V2 p ρ :=
  mul_nonneg (by norm_num) (Real.logarithmicMean_nonneg _ _)

/-- Concavity of `ex3V2 p` on `ℝ₊²`. -/
theorem concaveOn_ex3V2 (p : Fin 1) :
    ConcaveOn ℝ (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) (ex3V2 p) :=
  concaveOn_pairwiseLogMobility (M := 2) 0 1 (by norm_num)

/-- Joint continuity of `ex3V2 p` on `ℝ₊²`. -/
theorem continuousOn_ex3V2 (p : Fin 1) :
    ContinuousOn (ex3V2 p) (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) :=
  continuousOn_const.mul (continuousOn_logarithmicMean_nonneg.comp ((continuous_apply 0).prodMk
    (continuous_apply 1)).continuousOn (s := Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ))
    fun _ hρ ↦ ⟨hρ 0 (mem_univ _), hρ 1 (mem_univ _)⟩)

/-- Stoichiometry matrix `Γ = pairwiseReactionMatrix ![0] ![1]` for two-species one-reaction
systems. -/
def ex3Matrix : Matrix (Fin 2) (Fin 1) ℝ := pairwiseReactionMatrix ![0] ![1]
/-- Definitional unfolding of `ex3Matrix`. -/
theorem ex3Matrix_def : ex3Matrix = pairwiseReactionMatrix ![0] ![1] := by rfl

/-- Mass conservation of `ex3Matrix`. -/
theorem isMassConservingMatrix_ex3Matrix : IsMassConservingMatrix ex3Matrix :=
  isMassConservingMatrix_pairwiseReactionMatrix ![0] ![1]

/-- Two-species potential `F(t, x, ρ)` with drift on species 1 and entropy on both species. -/
def ex3Potential (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ρ : Fin 2 → ℝ) : ℝ :=
  -(0.01 * ρ 0 * Real.log (ρ 0) + 0.4 * ρ 0 * exCosDrift d t x + 0.005 * ρ 1 * Real.log (ρ 1))
/-- Definitional unfolding of `ex3Potential`. -/
theorem ex3Potential_def (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ex3Potential d t x = fun ρ ↦ -(0.01 * ρ 0 * Real.log (ρ 0) +
      0.4 * ρ 0 * exCosDrift d t x + 0.005 * ρ 1 * Real.log (ρ 1)) := by rfl
@[simp, grind =] theorem ex3Potential_apply (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ρ : Fin 2 → ℝ) : ex3Potential d t x ρ = -(0.01 * ρ 0 * Real.log (ρ 0) +
      0.4 * ρ 0 * exCosDrift d t x + 0.005 * ρ 1 * Real.log (ρ 1)) := by rfl

/-- Concavity of `ex3Potential d t x` on `ℝ₊²`. -/
theorem concaveOn_ex3Potential (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ConcaveOn ℝ (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) (ex3Potential d t x) := by
  have hS : Convex ℝ (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) := convex_pi fun _ _ ↦ convex_Ici 0
  have h0 := ((concaveOn_neg_mul_log_add_mul (a := 0.01) (b := 0.4 * exCosDrift d t x)
    (by norm_num)).comp_linearMap (LinearMap.proj 0)).subset
    (fun _ (hρ : _ ∈ Set.pi univ _) ↦ hρ 0 (mem_univ _)) hS
  have h1 := ((concaveOn_neg_mul_log_add_mul (a := 0.005) (b := 0) (by norm_num)).comp_linearMap
    (LinearMap.proj 1)).subset (fun _ (hρ : _ ∈ Set.pi univ _) ↦ hρ 1 (mem_univ _)) hS
  exact (h0.add h1).congr fun _ _ ↦ by simp [ex3Potential_apply]; ring

/-- Continuity of `ex3Potential d t x` on `ℝ₊²`. -/
theorem continuousOn_ex3Potential (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (ex3Potential d t x) (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) :=
  (((continuousOn_neg_mul_log_add_mul 0.01 (0.4 * exCosDrift d t x)).comp
      (continuous_apply 0).continuousOn (s := Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ))
      fun _ hρ ↦ hρ 0 (mem_univ _)).add
    ((continuousOn_neg_mul_log_add_mul 0.005 0).comp (continuous_apply 1).continuousOn
      (s := Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ))
      fun _ hρ ↦ hρ 1 (mem_univ _))).congr fun _ _ ↦ by simp [ex3Potential_apply]; ring

/-- Properness, epigraph convexity, and lower semicontinuity of `systemH` for the two-species
logarithmic-mean model. -/
theorem ex3_systemH_facts (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let H := systemH (fun _ r ↦ r) (fun _ r ↦ r) ex3V2 (ex3Potential d t x) (d := d)
    IsProper H ∧ Convex ℝ {q : SystemPointSpace 2 1 d × ℝ | H q.1 ≤ q.2} ∧
      LowerSemicontinuous H :=
  ⟨isProper_systemH _ d (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun p ↦ ex3V2_nonneg p 0),
   convex_epigraph_systemH (fun _ ↦ concaveOn_id (convex_Ici 0))
     (fun _ ↦ concaveOn_id (convex_Ici 0)) concaveOn_ex3V2 (concaveOn_ex3Potential d t x),
   lowerSemicontinuous_systemH (fun _ ↦ continuousOn_id) (fun _ ↦ continuousOn_id)
     continuousOn_ex3V2 (continuousOn_ex3Potential d t x)⟩

/-- Equal total initial and terminal Gaussian mass in the two-species model. -/
theorem ex3_total_mass_conservation (d : ℕ) :
    ∫ x in (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))),
      (exGaussianDensity (exCenterA d) x + exGaussianDensity (exCenterB d) x) =
    ∫ x in (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))),
      (exGaussianDensity (exCenterB d) x + exGaussianDensity (exCenterA d) x) :=
  setIntegral_congr_fun (openBox (0 : Fin d → ℝ) 1).isOpen.measurableSet fun _ _ ↦ add_comm _ _

/-- Spatially inhomogeneous reaction mobility `V₂(x, ρ) = 20 ρ²(x) ρ`. -/
def ex4V2 (img2 : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℝ :=
  20 * img2 x * ρ
/-- Definitional unfolding of `ex4V2`. -/
theorem ex4V2_def (img2 : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex4V2 img2 x = fun ρ ↦ 20 * img2 x * ρ := by rfl
@[simp, grind =] theorem ex4V2_apply (img2 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ex4V2 img2 x ρ = 20 * img2 x * ρ := by rfl

/-- Spatially inhomogeneous potential `F(x, ρ) = -0.001 ρ³(x) ρ`. -/
def ex4Potential (img3 : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (ρ : ℝ) : ℝ := -0.001 * img3 x * ρ
/-- Definitional unfolding of `ex4Potential`. -/
theorem ex4Potential_def (img3 : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex4Potential img3 x = fun ρ ↦ -0.001 * img3 x * ρ := by rfl
@[simp, grind =] theorem ex4Potential_apply (img3 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ex4Potential img3 x ρ = -0.001 * img3 x * ρ := by rfl

/-- Nonnegativity of `ex4V2 img2 x ρ` for `0 ≤ img2 x` and `0 ≤ ρ`. -/
theorem ex4V2_nonneg {img2 : EuclideanSpace ℝ (Fin 2) → ℝ} (h2 : ∀ x, 0 ≤ img2 x)
    (x : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ ex4V2 img2 x ρ := by
  rw [ex4V2_apply]; exact mul_nonneg (mul_nonneg (by norm_num) (h2 x)) hρ

/-- Pointwise properness, epigraph convexity, and lower semicontinuity of `scalarH` at every
spatial point `x` for the spatially inhomogeneous image-transfer model. -/
theorem ex4_scalarH_facts {img2 : EuclideanSpace ℝ (Fin 2) → ℝ} (h2 : ∀ x, 0 ≤ img2 x)
    (img3 : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let H := scalarH (fun r ↦ r) (ex4V2 img2 x) (fun r ↦ r) (ex4Potential img3 x) (d := 2)
    0 ≤ ex4V2 img2 x 0 ∧ ConcaveOn ℝ (Ici (0 : ℝ)) (ex4V2 img2 x) ∧
      ConcaveOn ℝ (Ici (0 : ℝ)) (ex4Potential img3 x) ∧ IsProper H ∧
      Convex ℝ {q : ScalarPointSpace 2 × ℝ | H q.1 ≤ q.2} ∧ LowerSemicontinuous H :=
  have hc2 : ConcaveOn ℝ (Ici (0 : ℝ)) (ex4V2 img2 x) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [smul_eq_mul]; ring)⟩
  have hc3 : ConcaveOn ℝ (Ici (0 : ℝ)) (ex4Potential img3 x) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [smul_eq_mul]; ring)⟩
  ⟨ex4V2_nonneg h2 x le_rfl, hc2, hc3, isProper_scalarH _ 2 le_rfl (by simp) le_rfl,
   convex_epigraph_scalarH (concaveOn_id (convex_Ici 0)) hc2 (concaveOn_id (convex_Ici 0)) hc3,
   lowerSemicontinuous_scalarH continuousOn_id (continuous_const.mul continuous_id).continuousOn
     continuousOn_id (continuous_const.mul continuous_id).continuousOn⟩

/-- Arithmetic-mean reaction mobility `V_{2,1}(ρ) = 20 (ρ₁ + ρ₂) / 2`. -/
def ex5V2 (_ : Fin 1) (ρ : Fin 2 → ℝ) : ℝ := 20 * ((ρ 0 + ρ 1) / 2)
/-- Definitional unfolding of `ex5V2`. -/
theorem ex5V2_def (p : Fin 1) : ex5V2 p = fun ρ ↦ 20 * ((ρ 0 + ρ 1) / 2) := by rfl
@[simp, grind =] theorem ex5V2_apply (p : Fin 1) (ρ : Fin 2 → ℝ) :
    ex5V2 p ρ = 20 * ((ρ 0 + ρ 1) / 2) := by rfl

/-- Nonnegativity of `ex5V2 p ρ` on `ℝ₊²`. -/
theorem ex5V2_nonneg (p : Fin 1) {ρ : Fin 2 → ℝ} (h0 : 0 ≤ ρ 0) (h1 : 0 ≤ ρ 1) :
    0 ≤ ex5V2 p ρ := by rw [ex5V2_apply]; linarith

/-- Concavity of `ex5V2 p` on `ℝ₊²`. -/
theorem concaveOn_ex5V2 (p : Fin 1) :
    ConcaveOn ℝ (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) (ex5V2 p) :=
  concaveOn_pairwiseArithMobility (M := 2) 0 1 20

/-- Continuity of `ex5V2 p` on `ℝ₊²`. -/
theorem continuousOn_ex5V2 (p : Fin 1) :
    ContinuousOn (ex5V2 p) (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) := (continuous_const.mul
  (((continuous_apply 0).add (continuous_apply 1)).div_const 2)).continuousOn

/-- Properness, epigraph convexity, and lower semicontinuity of `systemH` for the two-species
arithmetic-mean model (`F = 0`, `β = 0`). -/
theorem ex5_systemH_facts :
    let H := systemH (fun _ r ↦ r) (fun _ r ↦ r) ex5V2 (fun _ ↦ 0) (d := 2)
    IsProper H ∧ Convex ℝ {q : SystemPointSpace 2 1 2 × ℝ | H q.1 ≤ q.2} ∧
      LowerSemicontinuous H := ⟨isProper_systemH _ 2 (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  (fun p ↦ by simp [ex5V2]), convex_epigraph_systemH (fun _ ↦ concaveOn_id (convex_Ici 0))
    (fun _ ↦ concaveOn_id (convex_Ici 0)) concaveOn_ex5V2
    (concaveOn_const 0 (convex_pi fun _ _ ↦ convex_Ici 0)), lowerSemicontinuous_systemH
    (fun _ ↦ continuousOn_id) (fun _ ↦ continuousOn_id) continuousOn_ex5V2 continuousOn_const⟩

end Ex3Ex4Ex5

/-! ### 4. Cyclic 12-Species Zodiac Model (`ex6`) and `V_{2,p} = 0` Optimal Transport Decoupling
-/

section Ex6AndZeroReactionDecoupling

/-- Cyclic successor `(p + 1) mod 12` on `Fin 12` encoding `ρ_{13} = ρ_1`. -/
def zodiacNext (p : Fin 12) : Fin 12 := ⟨(p.val + 1) % 12, Nat.mod_lt _ (by decide)⟩
/-- Definitional unfolding of `zodiacNext`. -/
theorem zodiacNext_def (p : Fin 12) :
    zodiacNext p = ⟨(p.val + 1) % 12, Nat.mod_lt _ (by decide)⟩ := by rfl
/-- Identification `zodiacNext p = p + 1` in `Fin 12`. -/
@[simp, grind =] theorem zodiacNext_eq_add_one (p : Fin 12) : zodiacNext p = p + 1 := Fin.ext rfl
/-- Explicit wrap-around identity `zodiacNext 11 = 0` (`ρ_{13} = ρ_1`). -/
theorem zodiacNext_eleven : zodiacNext ⟨11, by decide⟩ = ⟨0, by decide⟩ := by decide

/-- Cyclic 12-species stoichiometry matrix. -/
def zodiacMatrix : Matrix (Fin 12) (Fin 12) ℝ := pairwiseReactionMatrix id zodiacNext
/-- Definitional unfolding of `zodiacMatrix`. -/
theorem zodiacMatrix_def : zodiacMatrix = pairwiseReactionMatrix id zodiacNext := by rfl

/-- Cyclic 12-species undirected reaction graph. -/
def zodiacGraph : SimpleGraph (Fin 12) := pairwiseReactionGraph id zodiacNext
/-- Definitional unfolding of `zodiacGraph`. -/
theorem zodiacGraph_def : zodiacGraph = pairwiseReactionGraph id zodiacNext := by rfl

/-- Cyclic logarithmic-mean reaction mobility `V_{2,p}(ρ) = 20 θ(ρ_p, ρ_{p+1})`. -/
def zodiacV2 (p : Fin 12) (ρ : Fin 12 → ℝ) : ℝ :=
  20 * Real.logarithmicMean (ρ p) (ρ (zodiacNext p))
/-- Definitional unfolding of `zodiacV2`. -/
theorem zodiacV2_def (p : Fin 12) :
    zodiacV2 p = fun ρ ↦ 20 * Real.logarithmicMean (ρ p) (ρ (zodiacNext p)) := by rfl
@[simp, grind =] theorem zodiacV2_apply (p : Fin 12) (ρ : Fin 12 → ℝ) :
    zodiacV2 p ρ = 20 * Real.logarithmicMean (ρ p) (ρ (zodiacNext p)) := by rfl

/-- Periodic wrap-around mobility `zodiacV2 11 ρ = 20 θ(ρ_{11}, ρ_0)`. -/
theorem zodiacV2_eleven (ρ : Fin 12 → ℝ) : zodiacV2 ⟨11, by decide⟩ ρ =
    20 * Real.logarithmicMean (ρ ⟨11, by decide⟩) (ρ ⟨0, by decide⟩) := by
  rw [zodiacV2_apply, zodiacNext_eleven]

/-- Mass conservation of the cyclic 12-species stoichiometry matrix `zodiacMatrix`. -/
theorem isMassConservingMatrix_zodiacMatrix : IsMassConservingMatrix zodiacMatrix :=
  isMassConservingMatrix_pairwiseReactionMatrix id zodiacNext

/-- Exact identification of `zodiacGraph` with `SimpleGraph.cycleGraph 12`. -/
theorem zodiacGraph_eq_cycleGraph : zodiacGraph = SimpleGraph.cycleGraph 12 := by
  ext u v; rw [zodiacGraph_def, pairwiseReactionGraph_adj_iff,
    show (SimpleGraph.cycleGraph 12).Adj u v ↔ u - v = 1 ∨ v - u = 1 from by
      simpa using @SimpleGraph.cycleGraph_adj 10 u v]
  simp only [id_eq, zodiacNext_eq_add_one, Sym2.eq_iff]; constructor
  · rintro ⟨⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, _⟩
    exacts [Or.inr (add_sub_cancel_left _ 1), Or.inl (add_sub_cancel_left _ 1)]
  · rintro (h | h)
    · exact ⟨⟨v, Or.inr ⟨rfl, add_comm 1 v ▸ (eq_add_of_sub_eq h).symm⟩⟩,
        fun heq ↦ by subst heq; simp at h⟩
    · exact ⟨⟨u, Or.inl ⟨rfl, add_comm 1 u ▸ (eq_add_of_sub_eq h).symm⟩⟩,
        fun heq ↦ by subst heq; simp at h⟩

/-- Nonnegativity of `zodiacV2 p ρ` everywhere. -/
theorem zodiacV2_nonneg (p : Fin 12) (ρ : Fin 12 → ℝ) : 0 ≤ zodiacV2 p ρ :=
  mul_nonneg (by norm_num) (Real.logarithmicMean_nonneg _ _)

/-- Concavity of `zodiacV2 p` on `ℝ₊^{12}`. -/
theorem concaveOn_zodiacV2 (p : Fin 12) :
    ConcaveOn ℝ (Set.pi univ fun _ : Fin 12 ↦ Ici (0 : ℝ)) (zodiacV2 p) :=
  concaveOn_pairwiseLogMobility (M := 12) p (zodiacNext p) (by norm_num)

/-- Continuity of `zodiacV2 p` on `ℝ₊^{12}`. -/
theorem continuousOn_zodiacV2 (p : Fin 12) :
    ContinuousOn (zodiacV2 p) (Set.pi univ fun _ : Fin 12 ↦ Ici (0 : ℝ)) :=
  continuousOn_const.mul (continuousOn_logarithmicMean_nonneg.comp ((continuous_apply p).prodMk
    (continuous_apply (zodiacNext p))).continuousOn
    (s := Set.pi univ fun _ : Fin 12 ↦ Ici (0 : ℝ))
    fun _ hρ ↦ ⟨hρ p (mem_univ _), hρ (zodiacNext p) (mem_univ _)⟩)

/-- Properness, epigraph convexity, and lower semicontinuity of `systemH` for the 12-species
cyclic model. -/
theorem ex6_systemH_facts :
    let H := systemH (fun _ r ↦ r) (fun _ r ↦ r) zodiacV2 (fun _ ↦ 0) (d := 2)
    IsProper H ∧ Convex ℝ {q : SystemPointSpace 12 12 2 × ℝ | H q.1 ≤ q.2} ∧
      LowerSemicontinuous H := ⟨isProper_systemH _ 2 (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  (fun p ↦ zodiacV2_nonneg p 0), convex_epigraph_systemH (fun _ ↦ concaveOn_id (convex_Ici 0))
    (fun _ ↦ concaveOn_id (convex_Ici 0)) concaveOn_zodiacV2
    (concaveOn_const 0 (convex_pi fun _ _ ↦ convex_Ici 0)), lowerSemicontinuous_systemH
    (fun _ ↦ continuousOn_id) (fun _ ↦ continuousOn_id) continuousOn_zodiacV2 continuousOn_const⟩

/-- For arbitrary `M, R, d`, when all reaction mobilities vanish (`V₂ = 0`), finite `systemH`
energy forces zero reaction source `u.s p = 0` for every reaction `p : Fin R`. -/
theorem systemH_zero_V2_ne_top_imp_s_eq_zero {M R d : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ)
    (F : (Fin M → ℝ) → ℝ) {u : SystemPointSpace M R d}
    (hfin : systemH V₁ V₃ (fun _ _ ↦ 0) F u ≠ ⊤) (p : Fin R) : u.s p = 0 := by
  have hρ : ∀ i : Fin M, 0 ≤ u.ρ i := by_contra fun h ↦ hfin (systemH_of_not_nonneg _ _ _ _ h)
  rw [systemH_of_nonneg _ _ _ _ hρ] at hfin; by_contra hp
  exact hfin (by rw [← Finset.add_sum_erase Finset.univ (fun q : Fin R ↦ ((2⁻¹ : ℝ) : EReal) *
      Convex.vectorPerspective (u.s q) 0) (Finset.mem_univ p),
    Convex.vectorPerspective_of_ne_zero_zero hp, EReal.coe_mul_top_of_pos (by norm_num),
    EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ fun _ _ ↦ coe_mul_vp_ne_bot _ _),
    EReal.add_top_of_ne_bot (ereal_sum_ne_bot Finset.univ fun _ _ ↦
      EReal.add_ne_bot_iff.mpr ⟨coe_mul_vp_ne_bot _ _, coe_mul_vp_ne_bot _ _⟩),
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])

/-- Exact `V_{2,p} = 0` decoupling of `systemH` with separable potential `F ρ = ∑ i, F_i i (ρ i)`
and `u.s = 0` into the sum of `M` independent scalar optimal transport energies. -/
theorem systemH_zero_V2_eq_sum_scalarH {M R d : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ)
    (F_i : Fin M → ℝ → ℝ) {u : SystemPointSpace M R d} (hs : u.s = 0) :
    systemH V₁ V₃ (fun _ _ ↦ 0) (fun ρ ↦ ∑ i : Fin M, F_i i (ρ i)) u =
      ∑ i : Fin M, scalarH (V₁ i) (fun _ ↦ 0) (V₃ i) (F_i i)
        (mkScalarPt (u.ρ i) (u.m i) 0 (u.n i)) := by
  by_cases hρ : ∀ i : Fin M, 0 ≤ u.ρ i
  · have hs0 : (∑ p : Fin R, ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (u.s p) 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp [hs, Convex.vectorPerspective_zero_of_nonneg le_rfl]
    rw [systemH_of_nonneg _ _ _ _ hρ, hs0, add_zero, ← Finset.sum_neg_distrib, ereal_coe_sum,
      ← Finset.sum_add_distrib]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
    rw [scalarH_of_nonneg (u := mkScalarPt (u.ρ i) (u.m i) 0 (u.n i)) _ _ _ _
      (by simpa using hρ i)]; simp [Convex.vectorPerspective_zero_of_nonneg le_rfl]
  · push Not at hρ; rcases hρ with ⟨i₀, hi₀⟩
    rw [systemH_of_not_nonneg _ _ _ _ (fun h ↦ absurd (h i₀) (not_le.mpr hi₀)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      scalarH_of_neg (u := mkScalarPt (u.ρ i₀) (u.m i₀) 0 (u.n i₀)) _ _ _ _ (by simpa using hi₀),
      EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ fun _ _ ↦ scalarH_ne_bot _ _ _ _ _)]

/-- Global discrete planning `V_{2,p} = 0` decoupling: finite `systemPlanningPhi` forces zero
reaction source at every quadrature node and splits into `M` independent scalar optimal transport
objectives. -/
theorem systemPlanningPhi_zero_V2_eq_sum_scalarPlanningPhi {T : ℝ} (hT : 0 < T)
    {M R d N_T N_s q : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (V₁ V₃ : Fin M → ℝ → ℝ) (F_i : Fin M → ℝ → ℝ)
    {u : SystemPlanningDual T M R d N_T N_s q hT hNT hNs}
    (hfin : systemPlanningPhi T hT hNT hNs V₁ V₃ (fun _ _ ↦ 0)
      (fun ρ ↦ ∑ i : Fin M, F_i i (ρ i)) u ≠ ⊤) :
    (∀ idx : STNodeIdx d N_T N_s q, (u.toFun idx).s = 0) ∧
    systemPlanningPhi T hT hNT hNs V₁ V₃ (fun _ _ ↦ 0) (fun ρ ↦ ∑ i : Fin M, F_i i (ρ i)) u =
      ∑ i : Fin M, scalarPlanningPhi T hT hNT hNs (V₁ i) (fun _ ↦ 0) (V₃ i) (F_i i)
        ⟨fun idx ↦ mkScalarPt ((u.toFun idx).ρ i) ((u.toFun idx).m i) 0 ((u.toFun idx).n i)⟩ := by
  have hs : ∀ idx : STNodeIdx d N_T N_s q, (u.toFun idx).s = 0 := fun idx ↦ by
    ext p; refine systemH_zero_V2_ne_top_imp_s_eq_zero V₁ V₃
      (fun ρ ↦ ∑ i : Fin M, F_i i (ρ i)) (fun htop ↦ hfin ?_) p
    rw [systemPlanningPhi_apply, weightedSumEReal_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx), htop,
      EReal.coe_mul_top_of_pos (spaceTimeGLWeight_pos hT hNT hNs q idx),
      EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ fun j _ ↦ coe_mul_ereal_ne_bot
        (spaceTimeGLWeight_pos hT hNT hNs q j) (systemH_ne_bot _ _ _ _ _))]
  refine ⟨hs, ?_⟩; simp only [systemPlanningPhi_apply, show ∀ i : Fin M,
    scalarPlanningPhi T hT hNT hNs (d := d) (q := q) (V₁ i) (fun _ ↦ 0) (V₃ i) (F_i i) =
      weightedSumEReal _ _ (fun _ ↦ scalarH (V₁ i) (fun _ ↦ 0) (V₃ i) (F_i i)) from fun _ ↦ rfl,
    weightedSumEReal_apply]
  calc ∑ idx, ((spaceTimeGLWeight T N_T N_s q idx : ℝ) : EReal) *
        systemH V₁ V₃ (fun _ _ ↦ 0) (fun ρ ↦ ∑ i : Fin M, F_i i (ρ i)) (u.toFun idx)
      = ∑ idx, ∑ i : Fin M, ((spaceTimeGLWeight T N_T N_s q idx : ℝ) : EReal) *
          scalarH (V₁ i) (fun _ ↦ 0) (V₃ i) (F_i i)
            (mkScalarPt ((u.toFun idx).ρ i) ((u.toFun idx).m i) 0 ((u.toFun idx).n i)) :=
        Finset.sum_congr rfl fun idx _ ↦ by
          rw [systemH_zero_V2_eq_sum_scalarH _ _ _ (hs idx)]
          exact ereal_coe_pos_mul_sum Finset.univ (spaceTimeGLWeight_pos hT hNT hNs q idx)
            fun _ _ ↦ scalarH_ne_bot _ _ _ _ _
    _ = _ := Finset.sum_comm

end Ex6AndZeroReactionDecoupling

end Papers.arxiv_2306_06287
end
end
