module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2301_10113.ClusterCounting

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Original-Scale Cluster Convergence (Sections 4 and 6, Theorem 3)

Formalizes Theorem 3 of Mads Stehr and Anders Rønn-Nielsen,
*Extremes of regularly varying stochastic volatility fields* (`arXiv:2301.10113v1`), under standard
Lean axioms: for pairwise disjoint subsets `B_n^{(1)}, …, B_n^{(G)} ⊆ D_n` satisfying Assumption 3
(`IsClusterBoxGeometry`) with asymptotic volume fractions `b_1, …, b_G ≥ 0`, the joint vector of
original-scale box-cluster counts `(L_n(B_n^{(1)}), …, L_n(B_n^{(G)}))` and proximity-cluster counts
`(\tilde L_n(B_n^{(1)}), …, \tilde L_n(B_n^{(G)}))` converge conditionally (for `fieldLaw P Y`-a.e.
`y`) and unconditionally (when `Y` is ergodic) to independent Poisson random variables with
parameters `b_g · x^(-α) · η(y)` (respectively `b_g · x^(-α) · η`).

## Main declarations
* `thm_originalScale_box`: Conditional joint Poisson limit for original-scale box-cluster counts.
* `thm_originalScale_prox`: Conditional joint Poisson limit for original-scale proximity-cluster
  counts.
* `thm_originalScale_box_ergodic`: Unconditional ergodic specialization for box-cluster counts.
* `thm_originalScale_prox_ergodic`: Unconditional ergodic specialization for proximity-cluster
  counts.
-/

public section
noncomputable section

open Filter Function MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2301_10113

/-! ### 1. Poisson Product Total-Variation Bound and Continuous Extension on `ℕ^G` -/

section PoissonAndExtension

lemma abs_integral_poissonMeasure_sub_le {r₁ r₂ : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    {h : ℕ → ℝ} (hh : ∀ n, |h n| ≤ M) :
    |∫ n, h n ∂poissonMeasure r₁ - ∫ n, h n ∂poissonMeasure r₂| ≤
      2 * M * |(r₁ : ℝ) - (r₂ : ℝ)| := by
  suffices hle : ∀ a b : ℝ≥0, a ≤ b →
      |∫ n, h n ∂poissonMeasure a - ∫ n, h n ∂poissonMeasure b| ≤ 2 * M * ((b : ℝ) - (a : ℝ)) by
    rcases le_total r₁ r₂ with h12 | h21
    · rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h12)), neg_sub]; exact hle r₁ r₂ h12
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h21))]
      exact hle r₂ r₁ h21
  intro a b hab; let δ : ℝ≥0 := b - a; have hδ : a + δ = b := add_tsub_cancel_of_le hab
  have hδr : (δ : ℝ) = (b : ℝ) - (a : ℝ) := by
    have := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hδ; push_cast at this; linarith
  rw [← hδr, ← hδ, ← poissonMeasure_conv_poissonMeasure a δ]
  let μ : Measure (ℕ × ℕ) := (poissonMeasure a).prod (poissonMeasure δ)
  have hint (F : ℕ × ℕ → ℝ) (hF : ∀ p, |F p| ≤ M) : Integrable F μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable M
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hF p)
  have h1 : ∫ n, h n ∂(poissonMeasure a ∗ poissonMeasure δ) = ∫ p, h (p.1 + p.2) ∂μ := by
    change ∫ n, h n ∂(μ.map (fun p : ℕ × ℕ ↦ p.1 + p.2)) = _
    exact integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable
  have h2 : ∫ n, h n ∂poissonMeasure a = ∫ p, h p.1 ∂μ := by
    rw [integral_prod _ (hint _ fun p ↦ hh p.1)]; simp [integral_const, probReal_univ]
  rw [h1, h2, ← integral_sub (hint _ fun p ↦ hh p.1) (hint _ fun p ↦ hh (p.1 + p.2))]
  let g : ℕ × ℕ → ℝ := fun p ↦ if p.2 = 0 then 0 else 2 * M
  have hg_int : Integrable g μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (2 * M)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp [g]; split_ifs <;> simp [abs_of_nonneg, hM])
  have hg_eq : ∫ p, g p ∂μ = 2 * M * (1 - Real.exp (-(δ : ℝ))) := by
    rw [integral_prod _ hg_int]
    have hinner : ∫ m, (if m = 0 then (0 : ℝ) else 2 * M) ∂poissonMeasure δ =
        2 * M * (1 - Real.exp (-(δ : ℝ))) := by
      rw [show (fun m : ℕ ↦ if m = 0 then (0 : ℝ) else 2 * M) =
            Set.indicator ({(0 : ℕ)}ᶜ) (fun _ ↦ 2 * M) by
          ext m; by_cases hm : m = 0 <;> simp [hm],
        integral_indicator_const _ (measurableSet_singleton (0 : ℕ)).compl, smul_eq_mul, mul_comm,
        probReal_compl_eq_one_sub (measurableSet_singleton (0 : ℕ)),
        poissonMeasure_real_singleton]; simp
    simp only [g, hinner, integral_const, probReal_univ, one_smul]
  refine (abs_integral_le_integral_abs.trans (integral_mono
    ((hint _ fun p ↦ hh p.1).sub (hint _ fun p ↦ hh (p.1 + p.2))).abs hg_int fun p ↦ by
      dsimp [g]; split_ifs with h0
      · simp [h0]
      · linarith [abs_sub (h p.1) (h (p.1 + p.2)), hh p.1, hh (p.1 + p.2)])).trans ?_
  rw [hg_eq]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(δ : ℝ))]) (by linarith)

lemma abs_integral_pi_poissonMeasure_sub_le :
    ∀ {G : ℕ} (r r' : Fin G → ℝ≥0) {M : ℝ} (_hM : 0 ≤ M) {h : (Fin G → ℕ) → ℝ}
      (_hh : ∀ m, |h m| ≤ M),
      |∫ m, h m ∂(Measure.pi fun g ↦ poissonMeasure (r g)) -
        ∫ m, h m ∂(Measure.pi fun g ↦ poissonMeasure (r' g))| ≤
        2 * M * ∑ g : Fin G, |(r g : ℝ) - (r' g : ℝ)|
  | 0, r, r', _, _, _, _ => by
    have heq : (Measure.pi fun g : Fin 0 ↦ poissonMeasure (r g)) =
        (Measure.pi fun g : Fin 0 ↦ poissonMeasure (r' g)) := by
      congr 1; funext g; exact Fin.elim0 g
    rw [heq, sub_self, abs_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
  | G + 1, r, r', M, hM, h, hh => by
    have hsplit (s : Fin (G + 1) → ℝ≥0) :
        ∫ m, h m ∂(Measure.pi fun g ↦ poissonMeasure (s g)) =
          ∫ k, (∫ m', h (Fin.cons k m') ∂(Measure.pi fun g : Fin G ↦ poissonMeasure (s g.succ)))
            ∂poissonMeasure (s 0) := by
      let mp := measurePreserving_piFinSuccAbove (fun g : Fin (G + 1) ↦ poissonMeasure (s g)) 0
      have hsucc : (Measure.pi fun j : Fin G ↦ poissonMeasure (s (Fin.succAbove 0 j))) =
          (Measure.pi fun g : Fin G ↦ poissonMeasure (s g.succ)) := by
        congr 1
      have h1 : ∫ m, h m ∂(Measure.pi fun g ↦ poissonMeasure (s g)) =
          ∫ p : ℕ × (Fin G → ℕ), h (Fin.cons p.1 p.2)
            ∂((poissonMeasure (s 0)).prod (Measure.pi fun g : Fin G ↦ poissonMeasure (s g.succ)))
              := by
        rw [← hsucc, ← mp.integral_comp' (g := fun p : ℕ × (Fin G → ℕ) ↦ h (Fin.cons p.1 p.2))]
        refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
        change h m = h (Fin.cons (m 0) (Fin.removeNth 0 m))
        rw [Fin.removeNth_zero, Fin.cons_self_tail]
      have hint : Integrable (fun p : ℕ × (Fin G → ℕ) ↦ h (Fin.cons p.1 p.2))
          ((poissonMeasure (s 0)).prod (Measure.pi fun g : Fin G ↦ poissonMeasure (s g.succ))) :=
        Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable M
          (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hh _)
      rw [h1, integral_prod _ hint]
    rw [hsplit r, hsplit r']
    let F (k : ℕ) : ℝ :=
      ∫ m', h (Fin.cons k m') ∂(Measure.pi fun g : Fin G ↦ poissonMeasure (r g.succ))
    let F' (k : ℕ) : ℝ :=
      ∫ m', h (Fin.cons k m') ∂(Measure.pi fun g : Fin G ↦ poissonMeasure (r' g.succ))
    have hbd (s : Fin G → ℝ≥0) (k : ℕ) :
        |∫ m', h (Fin.cons k m') ∂(Measure.pi fun g : Fin G ↦ poissonMeasure (s g))| ≤ M :=
      abs_integral_le_integral_abs.trans <|
        (integral_mono (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable M
          (ae_of_all _ fun m' ↦ by simpa [Real.norm_eq_abs] using hh _)) (integrable_const M)
          fun m' ↦ hh _).trans_eq (by simp [integral_const, probReal_univ])
    have h1 : |∫ k, F k ∂poissonMeasure (r 0) - ∫ k, F k ∂poissonMeasure (r' 0)| ≤
        2 * M * |(r 0 : ℝ) - (r' 0 : ℝ)| :=
      abs_integral_poissonMeasure_sub_le hM (fun k ↦ hbd (r ∘ Fin.succ) k)
    have hF_int : Integrable F (poissonMeasure (r' 0)) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable M
        (ae_of_all _ fun k ↦ by simpa [Real.norm_eq_abs] using hbd (r ∘ Fin.succ) k)
    have hF'_int : Integrable F' (poissonMeasure (r' 0)) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable M
        (ae_of_all _ fun k ↦ by simpa [Real.norm_eq_abs] using hbd (r' ∘ Fin.succ) k)
    have h2 : |∫ k, F k ∂poissonMeasure (r' 0) - ∫ k, F' k ∂poissonMeasure (r' 0)| ≤
        2 * M * ∑ g : Fin G, |(r g.succ : ℝ) - (r' g.succ : ℝ)| := by
      rw [← integral_sub hF_int hF'_int]
      exact abs_integral_le_integral_abs.trans <|
        (integral_mono (hF_int.sub hF'_int).abs (integrable_const _) fun k ↦
          abs_integral_pi_poissonMeasure_sub_le (r ∘ Fin.succ) (r' ∘ Fin.succ) hM
            (h := fun m' ↦ h (Fin.cons k m')) fun m' ↦ hh _).trans_eq
          (by simp [integral_const, probReal_univ])
    rw [Fin.sum_univ_succ, mul_add]
    exact (abs_sub_le (∫ k, F k ∂poissonMeasure (r 0)) (∫ k, F k ∂poissonMeasure (r' 0))
      (∫ k, F' k ∂poissonMeasure (r' 0))).trans (add_le_add h1 h2)

/-- Piecewise-linear unit tent function supported on `(n - 1/4, n + 1/4)` near integer `n`. -/
def natTent (r : ℝ) : ℝ :=
  max 0 (1 - 4 * |r - (Nat.floor (r + 1 / 2) : ℝ)|)

lemma natTent_natCast (n : ℕ) : natTent (n : ℝ) = 1 := by
  have hfl : Nat.floor ((n : ℝ) + 1 / 2) = n :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  rw [natTent, hfl]; simp

lemma natTent_eq_zero_of_Ioo {n : ℕ} {r : ℝ} (hlo : (n : ℝ) + 1 / 4 < r)
    (hhi : r < (n : ℝ) + 3 / 4) : natTent r = 0 := by
  refine max_eq_left ?_
  by_cases hmid : r < (n : ℝ) + 1 / 2
  · have hfl : Nat.floor (r + 1 / 2) = n :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
    rw [hfl, abs_of_nonneg (by linarith)]; linarith
  · push Not at hmid
    have hfl : Nat.floor (r + 1 / 2) = n + 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl, Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith)]; linarith

lemma abs_natExtend_le {G : ℕ} (f : (Fin G → ℕ) →ᵇ ℝ) (v : Fin G → ℝ) :
    ‖f (fun g ↦ Nat.floor (v g + 1 / 2)) * ∏ g : Fin G, natTent (v g)‖ ≤ ‖f‖ := by
  rw [Real.norm_eq_abs, abs_mul]
  have hprod_le : |∏ g : Fin G, natTent (v g)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun g _ ↦ le_max_left _ _)]
    exact Finset.prod_le_one₀ (fun g _ ↦ le_max_left _ _)
      (fun g _ ↦ max_le zero_le_one (by linarith [abs_nonneg (v g - (Nat.floor (v g +
        1 / 2) : ℝ))]))
  have hf_le : |f (fun g ↦ Nat.floor (v g + 1 / 2))| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
  exact (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)).trans (by linarith)

/-- Bounded continuous extension of a bounded continuous function on `Fin G → ℕ` to `Fin G → ℝ`. -/
def natExtend {G : ℕ} (f : (Fin G → ℕ) →ᵇ ℝ) : (Fin G → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun v ↦ f (fun g ↦ Nat.floor (v g + 1 / 2)) * ∏ g : Fin G, natTent (v g), by
      rw [continuous_iff_continuousAt]; intro v₀
      by_cases hhalf : ∃ g₀ : Fin G, ∃ n : ℕ, v₀ g₀ = (n : ℝ) + 1 / 2
      · rcases hhalf with ⟨g₀, n, hg₀⟩
        let U : Set (Fin G → ℝ) := {v | (n : ℝ) + 1 / 4 < v g₀ ∧ v g₀ < (n : ℝ) + 3 / 4}
        have hU : IsOpen U := (isOpen_lt continuous_const (continuous_apply g₀)).inter
          (isOpen_lt (continuous_apply g₀) continuous_const)
        exact (continuousAt_const (y := (0 : ℝ))).congr
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds ⟨by linarith, by linarith⟩,
            fun v hv ↦ by
              dsimp only
              rw [Finset.prod_eq_zero (Finset.mem_univ g₀) (natTent_eq_zero_of_Ioo hv.1 hv.2),
                mul_zero]⟩)
      · push Not at hhalf
        let m : Fin G → ℕ := fun g ↦ Nat.floor (v₀ g + 1 / 2)
        have hloc (g : Fin G) : ∀ᶠ v in 𝓝 v₀, Nat.floor (v g + 1 / 2) = m g := by
          by_cases hm : m g = 0
          · have hlt : v₀ g + 1 / 2 < 1 := by
              by_contra hge; push Not at hge
              have hpos : 0 < m g := Nat.floor_pos.mpr hge; omega
            refine Filter.mem_of_superset ((isOpen_lt (continuous_apply g)
              continuous_const).mem_nhds (show v₀ g < 1 / 2 by linarith)) fun v hv ↦ ?_
            change v g < 1 / 2 at hv; rw [hm]; exact Nat.floor_eq_zero.mpr (by linarith)
          · have hm_pos : 0 < m g := Nat.pos_of_ne_zero hm
            have hnn : 0 ≤ v₀ g + 1 / 2 := by
              by_contra hneg; push Not at hneg
              have hz : m g = 0 := Nat.floor_eq_zero.mpr (by linarith); exact hm hz
            have hge : (m g : ℝ) ≤ v₀ g + 1 / 2 := Nat.floor_le hnn
            have hlt : v₀ g + 1 / 2 < (m g : ℝ) + 1 := Nat.lt_floor_add_one _
            have hne : v₀ g + 1 / 2 ≠ (m g : ℝ) := fun heq ↦ hhalf g (m g - 1) (by
              have : ((m g - 1 : ℕ) : ℝ) = (m g : ℝ) - 1 := by
                rw [Nat.cast_sub hm_pos, Nat.cast_one]
              linarith)
            refine Filter.mem_of_superset (((isOpen_lt continuous_const ((continuous_apply g).add
              continuous_const)).inter (isOpen_lt ((continuous_apply g).add continuous_const)
              continuous_const)).mem_nhds ⟨lt_of_le_of_ne hge hne.symm, hlt⟩) fun v hv ↦ ?_
            rcases hv with ⟨hv1, hv2⟩
            change (m g : ℝ) < v g + 1 / 2 at hv1
            change v g + 1 / 2 < (m g : ℝ) + 1 at hv2
            have hmg : (0 : ℝ) ≤ (m g : ℝ) := Nat.cast_nonneg (m g)
            exact (Nat.floor_eq_iff (by linarith)).mpr ⟨hv1.le, hv2⟩
        have hcont : ContinuousAt (fun v : Fin G → ℝ ↦
            f m * ∏ g : Fin G, max 0 (1 - 4 * |v g - (m g : ℝ)|)) v₀ :=
          continuousAt_const.mul (continuous_finsetProd Finset.univ fun g _ ↦
            continuous_const.max (continuous_const.sub (continuous_const.mul
              ((continuous_apply g).sub continuous_const).abs))).continuousAt
        exact hcont.congr ((Filter.eventually_all.mpr hloc).mono fun v hv ↦ by
          have hfun : (fun g ↦ Nat.floor (v g + 1 / 2)) = m := funext hv
          dsimp only [natTent]; rw [hfun]; congr 1
          exact Finset.prod_congr rfl fun g _ ↦ by rw [hv g])⟩
    (2 * ‖f‖) (fun x y ↦ (dist_le_norm_add_norm _ _).trans
      ((add_le_add (abs_natExtend_le f x) (abs_natExtend_le f y)).trans_eq (two_mul ‖f‖).symm))

lemma natExtend_natCast {G : ℕ} (f : (Fin G → ℕ) →ᵇ ℝ) (m : Fin G → ℕ) :
    natExtend f (fun g ↦ (m g : ℝ)) = f m := by
  have hfl : (fun g ↦ Nat.floor ((m g : ℝ) + 1 / 2)) = m := funext fun g ↦
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  change f (fun g ↦ Nat.floor ((m g : ℝ) + 1 / 2)) * ∏ g : Fin G, natTent (m g) = f m
  rw [hfl]; simp [natTent_natCast]

lemma norm_natExtend_le {G : ℕ} (f : (Fin G → ℕ) →ᵇ ℝ) : ‖natExtend f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (abs_natExtend_le f)

end PoissonAndExtension

/-! ### 2. Cluster Unit Boxes, Scaled Lattice Identity, and Small-Density Tail Bound -/

section ClusterUnitBoxAndTail

variable {d : ℕ}

lemma eventually_add_atTop_nat_iff {P : ℕ → Prop} (N : ℕ) :
    (∀ᶠ n in atTop, P (n + N)) ↔ (∀ᶠ n in atTop, P n) := by
  constructor
  · intro h; obtain ⟨M, hM⟩ := eventually_atTop.mp h
    exact eventually_atTop.mpr ⟨M + N, fun n hn ↦ by
      simpa only [Nat.sub_add_cancel (by omega : N ≤ n)] using hM (n - N) (by omega)⟩
  · exact fun h ↦ (tendsto_add_atTop_nat N).eventually h

/-- Rescaled unit box `∏ l, [z_l / m^(1/d), (z_l + 1) / m^(1/d))` on `Fin d → ℝ`. -/
def clusterUnitBox (m : ℕ) (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun l ↦ Set.Ico ((z l : ℝ) / (m : ℝ) ^ ((d : ℝ)⁻¹))
    (((z l : ℝ) + 1) / (m : ℝ) ^ ((d : ℝ)⁻¹))

lemma mem_clusterUnitBox_iff {m : ℕ} {z : Fin d → ℤ} {u : Fin d → ℝ} :
    u ∈ clusterUnitBox m z ↔
      ∀ l, (z l : ℝ) / (m : ℝ) ^ ((d : ℝ)⁻¹) ≤ u l ∧
        u l < ((z l : ℝ) + 1) / (m : ℝ) ^ ((d : ℝ)⁻¹) := by
  simp [clusterUnitBox, Set.mem_pi, Set.mem_Ico]

lemma measurableSet_clusterUnitBox (m : ℕ) (z : Fin d → ℤ) :
    MeasurableSet (clusterUnitBox (d := d) m z) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

lemma isCompact_closure_clusterUnitBox (m : ℕ) (z : Fin d → ℤ) :
    IsCompact (closure (clusterUnitBox (d := d) m z)) := by
  have hK : IsCompact (Set.univ.pi fun l ↦ Set.Icc ((z l : ℝ) / (m : ℝ) ^ ((d : ℝ)⁻¹))
      (((z l : ℝ) + 1) / (m : ℝ) ^ ((d : ℝ)⁻¹))) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hK.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self) hK.isClosed)

lemma isBounded_clusterUnitBox (m : ℕ) (z : Fin d → ℤ) :
    Bornology.IsBounded (clusterUnitBox (d := d) m z) :=
  (isCompact_closure_clusterUnitBox m z).isBounded.subset subset_closure

lemma interior_clusterUnitBox_nonempty {m : ℕ} (hm : 0 < m) (z : Fin d → ℤ) :
    (interior (clusterUnitBox (d := d) m z)).Nonempty := by
  have hmpos : (0 : ℝ) < (m : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  refine ⟨fun l ↦ ((z l : ℝ) + 1 / 2) / (m : ℝ) ^ ((d : ℝ)⁻¹),
    interior_maximal (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Ico_self)
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo) ?_⟩
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo]
  intro l; exact ⟨div_lt_div_of_pos_right (by linarith) hmpos,
    div_lt_div_of_pos_right (by linarith) hmpos⟩

lemma volume_clusterUnitBox [NeZero d] {m : ℕ} (hm : 0 < m) (z : Fin d → ℤ) :
    volume (clusterUnitBox (d := d) m z) = ENNReal.ofReal (1 / (m : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  rw [clusterUnitBox, Real.volume_pi_Ico]
  have hdiff (l : Fin d) : ((z l : ℝ) + 1) / (m : ℝ) ^ ((d : ℝ)⁻¹) -
      (z l : ℝ) / (m : ℝ) ^ ((d : ℝ)⁻¹) = ((m : ℝ) ^ ((d : ℝ)⁻¹))⁻¹ := by
    rw [← sub_div, add_sub_cancel_left, one_div]
  simp_rw [hdiff]
  rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (inv_nonneg.mpr hmpos.le),
    inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
    inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne d)), Real.rpow_one, one_div]

lemma volume_real_clusterUnitBox [NeZero d] {m : ℕ} (hm : 0 < m) (z : Fin d → ℤ) :
    volume.real (clusterUnitBox (d := d) m z) = 1 / (m : ℝ) := by
  rw [Measure.real, volume_clusterUnitBox hm z, ENNReal.toReal_ofReal (by positivity)]

lemma volume_frontier_clusterUnitBox {m : ℕ} (z : Fin d → ℤ) :
    volume (frontier (clusterUnitBox (d := d) m z)) = 0 := by
  let a : Fin d → ℝ := fun l ↦ (z l : ℝ) / (m : ℝ) ^ ((d : ℝ)⁻¹)
  let b : Fin d → ℝ := fun l ↦ ((z l : ℝ) + 1) / (m : ℝ) ^ ((d : ℝ)⁻¹)
  have hsub : frontier (clusterUnitBox (d := d) m z) ⊆
      (Set.univ.pi fun l ↦ Set.Icc (a l) (b l)) \ (Set.univ.pi fun l ↦ Set.Ioo (a l) (b l)) :=
    Set.sdiff_subset_sdiff
      (closure_minimal (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)
        (isClosed_set_pi fun _ _ ↦ isClosed_Icc))
      (interior_maximal (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Ico_self)
        (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo))
  refine measure_mono_null hsub ?_
  have hvol_eq : volume (Set.univ.pi fun l ↦ Set.Icc (a l) (b l)) =
      volume (Set.univ.pi fun l ↦ Set.Ioo (a l) (b l)) := by
    rw [volume_pi_pi, volume_pi_pi]
    exact Finset.prod_congr rfl fun l _ ↦ by rw [Real.volume_Icc, Real.volume_Ioo]
  have hfin : volume (Set.univ.pi fun l ↦ Set.Ioo (a l) (b l)) ≠ ∞ := by
    rw [volume_pi_pi]
    exact (ENNReal.prod_lt_top fun l _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top).ne
  rw [measure_sdiff (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet hfin, hvol_eq, tsub_self]

lemma pairwise_disjoint_clusterUnitBox {m : ℕ} (hm : 0 < m) :
    Pairwise (Disjoint on clusterUnitBox (d := d) m) := by
  have hmpos : (0 : ℝ) < (m : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  intro z₁ z₂ hne; rw [Function.onFun, Set.disjoint_left]; intro u hu₁ hu₂; apply hne; ext l
  have h1 := mem_clusterUnitBox_iff.mp hu₁ l; have h2 := mem_clusterUnitBox_iff.mp hu₂ l
  have hz1 : z₁ l < z₂ l + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hmpos).mp (h1.1.trans_lt h2.2)
  have hz2 : z₂ l < z₁ l + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hmpos).mp (h2.1.trans_lt h1.2)
  omega

lemma scaledLatticeFinset_clusterUnitBox {c : Fin d → ℝ} (hc : ∀ l, 0 < c l)
    {m : ℕ} (hm : 0 < m) (z : Fin d → ℤ) :
    scaledLatticeFinset c (clusterUnitBox m z) = clusterBox c m z := by
  have hmpos : (0 : ℝ) < (m : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  ext u
  rw [mem_scaledLatticeFinset_iff_rescaledPoint (fun l ↦ (hc l).ne') (isBounded_clusterUnitBox m z),
    mem_clusterUnitBox_iff, mem_clusterBox_iff]
  refine forall_congr' fun l ↦ ?_
  rw [clusterSideLength_def, rescaledPoint_apply, div_le_div_iff₀ hmpos (hc l),
    div_lt_div_iff₀ (hc l) hmpos, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hmpos,
    lt_div_iff₀ hmpos]
  exact and_congr (by rw [mul_comm (z l : ℝ), mul_comm (u l : ℝ)]) (by rw [mul_comm (c l)])

lemma eventually_not_clusterBox_subset_of_volume_inter_lt [NeZero d]
    {C : Set (Fin d → ℝ)} (hCb : Bornology.IsBounded C) (hCfr : volume (frontier C) = 0)
    {c : ℕ → Fin d → ℝ} (hc_top : TendstoCoordAtTop c) {m : ℕ} (hm : 0 < m) (z : Fin d → ℤ)
    (hlt : volume.real (clusterUnitBox m z ∩ C) < 1 / (m : ℝ)) :
    ∀ᶠ n in atTop, ¬ (clusterBox (c n) m z ⊆ scaledLatticeFinset (c n) C) := by
  have hU_ne : (interior (clusterUnitBox m z) \ closure C).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hsub₁ : clusterUnitBox m z ∩ closure C ⊆ (clusterUnitBox m z ∩ C) ∪ frontier C := by
      intro x ⟨hxz, hxcl⟩; by_cases hxC : x ∈ C
      · exact Or.inl ⟨hxz, hxC⟩
      · exact Or.inr ⟨hxcl, fun hxi ↦ hxC (interior_subset hxi)⟩
    have hsub₂ : clusterUnitBox m z ⊆
        interior (clusterUnitBox m z) ∪ frontier (clusterUnitBox m z) := fun x hx ↦ by
      by_cases hi : x ∈ interior (clusterUnitBox m z)
      · exact Or.inl hi
      · exact Or.inr ⟨subset_closure hx, hi⟩
    have hsub₃ : interior (clusterUnitBox m z) ⊆ clusterUnitBox m z ∩ closure C :=
      fun x hx ↦ ⟨interior_subset hx, hemp hx⟩
    have hle : volume (clusterUnitBox m z) ≤ volume (clusterUnitBox m z ∩ C) :=
      ((measure_mono hsub₂).trans ((measure_union_le _ _).trans
        (by rw [volume_frontier_clusterUnitBox z, add_zero]))).trans
        ((measure_mono hsub₃).trans ((measure_mono hsub₁).trans
          ((measure_union_le _ _).trans (by rw [hCfr, add_zero]))))
    have hle_r := ENNReal.toReal_mono ((measure_mono Set.inter_subset_left).trans_lt
      (by rw [volume_clusterUnitBox hm z]; exact ENNReal.ofReal_lt_top)).ne hle
    rw [← Measure.real, ← Measure.real, volume_real_clusterUnitBox hm z] at hle_r; linarith
  obtain ⟨p₀, hp₀⟩ := hU_ne
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.sdiff isClosed_closure) p₀ hp₀
  have hc_ev : ∀ᶠ n in atTop, ∀ l, 0 < c n l ∧ 1 / c n l < r := eventually_all.mpr fun l ↦
    ((tendstoCoordAtTop_iff.mp hc_top l).eventually_gt_atTop 0).and
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendstoCoordAtTop_iff.mp hc_top l)).eventually (gt_mem_nhds hr_pos))
  filter_upwards [hc_ev] with n hn hsub
  let u : Fin d → ℤ := fun l ↦ ⌊p₀ l * c n l⌋
  have hu_ball : rescaledPoint (c n) u ∈ Metric.ball p₀ r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]; intro l
    have hcp := (hn l).1; rw [Real.dist_eq, rescaledPoint_apply]
    have hle : (u l : ℝ) / c n l ≤ p₀ l := (div_le_iff₀ hcp).mpr (Int.floor_le _)
    have hgt : p₀ l - 1 / c n l < (u l : ℝ) / c n l := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hcp]
      linarith [Int.lt_floor_add_one (p₀ l * c n l)]
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; linarith [(hn l).2]
  have hu_mem := hball hu_ball
  have hu_box : u ∈ clusterBox (c n) m z := by
    rw [← scaledLatticeFinset_clusterUnitBox (fun l ↦ (hn l).1) hm z,
      mem_scaledLatticeFinset_iff_rescaledPoint (fun l ↦ (hn l).1.ne')
        (isBounded_clusterUnitBox m z)]
    exact interior_subset hu_mem.1
  exact hu_mem.2 (subset_closure ((mem_scaledLatticeFinset_iff_rescaledPoint
    (fun l ↦ (hn l).1.ne') hCb).mp (hsub hu_box)))

lemma exists_shift_boxApprox' [NeZero d] {C : Set (Fin d → ℝ)}
    {c k x_seq : ℕ → Fin d → ℝ}
    (hCb : Bornology.IsBounded C) (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ)) :
    ∃ N : ℕ, (∀ n l, 0 < c (n + N) l) ∧
      IsBoxApproxGeometry (fun n ↦ scaledLatticeFinset (c (n + N)) C)
        (fun n l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (fun n ↦ x_seq (n + N)) := by
  have hc_ev := eventually_all.mpr fun l ↦ (tendstoCoordAtTop_iff.mp hc_top l).eventually_gt_atTop 0
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hc_ev.and hx_seq)
  obtain ⟨N₂, hN₂⟩ := exists_shift_isBoxApproxGeometry_scaledLatticeFinset hCb hCint hCfr
    (c := fun n ↦ c (n + N₁)) (k := fun n ↦ k (n + N₁))
    (fun l m₁ m₂ hm ↦ hc_mono l (Nat.add_le_add_right hm N₁))
    (tendstoCoordAtTop_iff.mpr fun l ↦
      (tendstoCoordAtTop_iff.mp hc_top l).comp (tendsto_add_atTop_nat N₁))
    (tendstoCoordAtTop_iff.mpr fun l ↦
      (tendstoCoordAtTop_iff.mp hk_top l).comp (tendsto_add_atTop_nat N₁))
    (isLittleOCoord_iff.mpr fun l ↦
      (isLittleOCoord_iff.mp hk_o l).comp (tendsto_add_atTop_nat N₁))
  refine ⟨N₂ + N₁, fun n l ↦ (hN₁ (n + (N₂ + N₁)) (by omega)).1 l, ?_⟩
  simpa only [Nat.add_assoc] using
    hN₂ (fun n ↦ x_seq (n + N₂ + N₁)) fun n l ↦ (hN₁ (n + N₂ + N₁) (by omega)).2 l

lemma ae_smallDensity_exceedance_bound {Ω : Type*} [MeasurableSpace Ω] [NeZero d]
    {P : Measure Ω} [IsProbabilityMeasure P] {C : Set (Fin d → ℝ)}
    {c k x_seq : ℕ → Fin d → ℝ} {lo : LinearOrder (Fin d → ℤ)}
    {Y Z : (Fin d → ℤ) → Ω → ℝ} {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ}
    {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)} {Cplus Cminus a : ℕ → ℝ}
    (hCb : Bornology.IsBounded C) (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1)) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, ∀ ε > 0, ∃ δ > 0,
      ∀ E : ℕ → Finset (Fin d → ℤ), (∀ n, E n ⊆ scaledLatticeFinset (c n) C) →
        (∀ᶠ n in atTop, ((E n).card : ℝ) / ((scaledLatticeFinset (c n) C).card : ℝ) < δ) →
        ∀ᶠ n in atTop, P.real {ω | (exceedanceSet (scaledLatticeFinset (c n) C)
          (fun v ↦ y v * Z v ω) (a n * x) ∩ E n).Nonempty} < ε := by
  let _ := h.stationary_Y.isProbabilityMeasure_fieldLaw
  obtain ⟨N, _, hgeomC⟩ := exists_shift_boxApprox' hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq
  obtain ⟨γ, hαγ, hYγ⟩ := h.exists_moment_Y
  have hγ_pos : 0 < γ := h.pos_alpha.trans hαγ
  obtain ⟨c₀, hc₀, x₀, _, hratio⟩ := lem_ratioBound_Z h hαγ
  obtain ⟨ha_top, ha_x⟩ := (h.shift N).tendsto_normingSeq hgeomC (ha.comp (tendsto_add_atTop_nat N))
  have h0m : Measurable (fun y : (Fin d → ℤ) → ℝ ↦ |y 0|) :=
    continuous_abs.measurable.comp (measurable_pi_apply 0)
  let g : ℕ → ((Fin d → ℤ) → ℝ) → ℝ := fun M y ↦ if (M : ℝ) < |y 0| then |y 0| ^ γ + 1 else 0
  have hg_meas (M : ℕ) : Measurable (g M) :=
    Measurable.ite (measurableSet_lt measurable_const h0m)
      ((h0m.pow_const γ).add measurable_const) measurable_const
  have hg_nn (M : ℕ) (y : (Fin d → ℤ) → ℝ) : 0 ≤ g M y := by dsimp [g]; split_ifs <;> positivity
  have hg_intP (M : ℕ) : Integrable (fun ω ↦ g M (fieldMap Y ω)) P :=
    Integrable.mono' (hYγ.add (integrable_const (1 : ℝ)))
      ((hg_meas M).comp_aemeasurable h.stationary_Y.aemeasurable_fieldMap).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hg_nn M _)]
        change g M (fieldMap Y ω) ≤ |Y 0 ω| ^ γ + 1
        have hpow : 0 ≤ |Y 0 ω| ^ γ := Real.rpow_nonneg (abs_nonneg _) _
        simp only [g, fieldMap_apply]; split_ifs <;> linarith)
  have hg_intY (M : ℕ) : Integrable (g M) (fieldLaw P Y) := by
    rw [fieldLaw_def]
    exact (integrable_map_measure (hg_meas M).aestronglyMeasurable
      h.stationary_Y.aemeasurable_fieldMap).mpr (hg_intP M)
  have herg := ae_all_iff.mpr fun M ↦
    lem_ergodicTheorem hgeomC h.stationary_Y (hg_meas M) (hg_intP M)
  have hce0 := ae_tendsto_condExp_zero_of_antitone (strictFieldInvariantSigma_le d) hg_intY
    (fun M ↦ ae_of_all _ fun y ↦ hg_nn M y)
    (fun M ↦ ae_of_all _ fun y ↦ by
      dsimp [g]; split_ifs with h1 h2
      · exact le_rfl
      · push_cast at h1; linarith
      · positivity
      · exact le_rfl)
    (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' <| by
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge |y 0|
      exact eventually_atTop.mpr ⟨M₀, fun M hM ↦ by
        have : ¬ ((M : ℝ) < |y 0|) := not_lt.mpr (hM₀.trans (Nat.cast_le.mpr hM))
        simp [g, this]⟩)
  filter_upwards [herg, hce0] with y hy_erg hy_ce0 x hx ε hε
  let K : ℝ := c₀ * (x ^ (-α) + 1); have hK : 0 < K := mul_pos hc₀ (by positivity)
  obtain ⟨M, hM⟩ := (hy_ce0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (4 * K)))).exists
  let δ : ℝ := ε / (4 * K * ((M : ℝ) ^ γ + 1))
  refine ⟨δ, by positivity, fun E hE_sub hE_dens ↦ (eventually_add_atTop_nat_iff N).mp ?_⟩
  have hcard_pos := hgeomC.tendsto_card_atTop.eventually_gt_atTop 0
  have htail_pos : ∀ᶠ n in atTop, 0 < P.real {ω | a (n + N) * x < Z 0 ω} := by
    filter_upwards [(ha_x x hx).eventually (lt_mem_nhds (Real.rpow_pos_of_pos hx _)), hcard_pos]
      with n hp hc; exact pos_of_mul_pos_right hp hc.le
  filter_upwards [hcard_pos, (ha_top.atTop_mul_const hx).eventually_ge_atTop x₀,
    (ha_x x hx).eventually (gt_mem_nhds (lt_add_one _)), htail_pos,
    (hy_erg M).eventually (gt_mem_nhds hM),
    (eventually_add_atTop_nat_iff N).mpr hE_dens]
    with n hDn hax hprod hZp herg_n hEn
  let Dn := scaledLatticeFinset (c (n + N)) C
  have hunion_le : P.real {ω | (exceedanceSet Dn (fun v ↦ y v * Z v ω) (a (n + N) * x) ∩
      E (n + N)).Nonempty} ≤ ∑ v ∈ E (n + N), P.real {ω | a (n + N) * x < y v * Z v ω} :=
    (measureReal_mono (fun ω hω ↦ let ⟨v, hv⟩ := Set.mem_ofPred.mp hω
      Set.mem_iUnion₂.mpr ⟨v, (Finset.mem_inter.mp hv).2,
      (mem_exceedanceSet_iff.mp (Finset.mem_inter.mp hv).1).2⟩) (measure_ne_top P _)).trans <|
      (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top P _).ne
        (measure_biUnion_finset_le _ _)).trans_eq (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _)
  have hterm (v : Fin d → ℤ) : P.real {ω | a (n + N) * x < y v * Z v ω} ≤
      c₀ * P.real {ω | a (n + N) * x < Z 0 ω} * (|y v| ^ γ + 1) := by
    rw [h.stationary_Z.measureReal_mul_gt_eq v (y v) (a (n + N) * x)]
    have hrat := (div_le_iff₀ hZp).mp (hratio (a (n + N) * x) hax (y v))
    have hite : (if |y v| ≤ 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    nlinarith [mul_pos hc₀ hZp]
  have hsum_split : ∑ v ∈ E (n + N), (|y v| ^ γ + 1) ≤
      ((E (n + N)).card : ℝ) * ((M : ℝ) ^ γ + 1) + ∑ v ∈ Dn, g M (fieldShift d v y) := by
    have h1 : ∑ v ∈ E (n + N), (|y v| ^ γ + 1) ≤
        ∑ v ∈ E (n + N), (((M : ℝ) ^ γ + 1) + g M (fieldShift d v y)) :=
      Finset.sum_le_sum fun v _ ↦ by
        have hsh : fieldShift d v y 0 = y v := by simp [fieldShift_apply]
        dsimp only [g]; rw [hsh]; split_ifs with hgt
        · linarith [Real.rpow_nonneg (Nat.cast_nonneg M) γ]
        · push Not at hgt; linarith [Real.rpow_le_rpow (abs_nonneg (y v)) hgt hγ_pos.le]
    refine h1.trans ?_; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (hE_sub (n + N))
      fun _ _ _ ↦ hg_nn M _)
  have hK_fac : c₀ * P.real {ω | a (n + N) * x < Z 0 ω} * (Dn.card : ℝ) < K := by
    rw [show c₀ * P.real {ω | a (n + N) * x < Z 0 ω} * (Dn.card : ℝ) =
      c₀ * ((Dn.card : ℝ) * P.real {ω | a (n + N) * x < Z 0 ω}) by ring]
    exact mul_lt_mul_of_pos_left hprod hc₀
  have hinner_nn : 0 ≤ ((E (n + N)).card : ℝ) / (Dn.card : ℝ) * ((M : ℝ) ^ γ + 1) +
      (Dn.card : ℝ)⁻¹ * ∑ v ∈ Dn, g M (fieldShift d v y) :=
    add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hDn.le) (by positivity))
      (mul_nonneg (inv_nonneg.mpr hDn.le) (Finset.sum_nonneg fun _ _ ↦ hg_nn M _))
  have hterm1 : ((E (n + N)).card : ℝ) / (Dn.card : ℝ) * ((M : ℝ) ^ γ + 1) < ε / (4 * K) :=
    (mul_lt_mul_of_pos_right hEn (by positivity)).trans_eq (by dsimp [δ]; field_simp)
  have hterm2 : (Dn.card : ℝ)⁻¹ * ∑ v ∈ Dn, g M (fieldShift d v y) < ε / (4 * K) := herg_n
  calc P.real {ω | (exceedanceSet Dn (fun v ↦ y v * Z v ω) (a (n + N) * x) ∩ E (n + N)).Nonempty}
      ≤ ∑ v ∈ E (n + N), (c₀ * P.real {ω | a (n + N) * x < Z 0 ω} * (|y v| ^ γ + 1)) :=
        hunion_le.trans (Finset.sum_le_sum fun v _ ↦ hterm v)
    _ = c₀ * P.real {ω | a (n + N) * x < Z 0 ω} * ∑ v ∈ E (n + N), (|y v| ^ γ + 1) :=
        (Finset.mul_sum ..).symm
    _ ≤ c₀ * P.real {ω | a (n + N) * x < Z 0 ω} *
          (((E (n + N)).card : ℝ) * ((M : ℝ) ^ γ + 1) + ∑ v ∈ Dn, g M (fieldShift d v y)) :=
        mul_le_mul_of_nonneg_left hsum_split (mul_nonneg hc₀.le measureReal_nonneg)
    _ = (c₀ * P.real {ω | a (n + N) * x < Z 0 ω} * (Dn.card : ℝ)) *
          (((E (n + N)).card : ℝ) / (Dn.card : ℝ) * ((M : ℝ) ^ γ + 1) +
            (Dn.card : ℝ)⁻¹ * ∑ v ∈ Dn, g M (fieldShift d v y)) := by
          field_simp [hDn.ne']; exact (mul_div_cancel_right₀ _ hDn.ne').symm
    _ ≤ K * (((E (n + N)).card : ℝ) / (Dn.card : ℝ) * ((M : ℝ) ^ γ + 1) +
          (Dn.card : ℝ)⁻¹ * ∑ v ∈ Dn, g M (fieldShift d v y)) :=
        mul_le_mul_of_nonneg_right hK_fac.le hinner_nn
    _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left
        (by linarith [show ε / (4 * K) + ε / (4 * K) = ε / (2 * K) by ring_nf]) hK
    _ < ε := by rw [show K * (ε / (2 * K)) = ε / 2 by field_simp [hK.ne']]; linarith

end ClusterUnitBoxAndTail

/-! ### 3. Deterministic Coupling & Fixed-Resolution Poisson Limit Helpers -/

section FixedResolution

variable {d : ℕ}

lemma boxClusterCount_biUnion_clusterBox_eq_sum {t : Fin d → ℕ} (ht : ∀ l, 0 < t l)
    (x : Fin d → ℝ) {D Φ : Finset (Fin d → ℤ)} (hΦD : Φ ⊆ D) {c : Fin d → ℝ}
    (hc : ∀ l, 0 < c l) {m : ℕ} (hm : 0 < m) (S : Finset (Fin d → ℤ))
    (hbdry : ∀ z ∈ S, ¬ (Φ ∩ (D ∩ (outerApprox t x (clusterBox c m z) \
      innerApprox t x (clusterBox c m z)))).Nonempty) :
    (boxClusterCount t x Φ (S.biUnion (clusterBox c m)) : ℝ) =
      ∑ z ∈ S, (boxClusterMeasure t x Φ c : Measure (Fin d → ℝ)).real (clusterUnitBox m z) := by
  classical
  have hno_bdry (z : Fin d → ℤ) (hz : z ∈ S) :
      ∀ w ∈ outerBoxIndices t x (clusterBox c m z) \ innerBoxIndices t x (clusterBox c m z),
        ¬ (gridBox t x w ∩ Φ).Nonempty := by
    intro w hw ⟨v, hv⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hwQ, hwP⟩
    rcases Finset.mem_inter.mp hv with ⟨hvJ, hvΦ⟩
    apply hbdry z hz
    refine ⟨v, Finset.mem_inter.mpr ⟨hvΦ, Finset.mem_inter.mpr ⟨hΦD hvΦ,
      Finset.mem_sdiff.mpr ⟨mem_outerApprox_iff.mpr ⟨w, hwQ, hvJ⟩, fun hvin ↦ ?_⟩⟩⟩⟩
    rcases mem_innerApprox_iff.mp hvin with ⟨w', hw'P, hvJ'⟩
    have heq : w = w' := by
      by_contra hne; exact (pairwise_disjoint_gridBox t x hne).notMem_of_mem_left_finset hvJ hvJ'
    exact hwP (heq ▸ hw'P)
  have hbiUnion_eq : outerBoxIndices t x (Φ ∩ S.biUnion (clusterBox c m)) =
      S.biUnion fun z ↦ outerBoxIndices t x (Φ ∩ clusterBox c m z) := by
    ext w
    simp only [mem_outerBoxIndices_iff, Finset.mem_biUnion, Finset.Nonempty, Finset.mem_inter]
    exact ⟨fun ⟨v, hvJ, hvΦ, z, hzS, hvz⟩ ↦ ⟨z, hzS, v, hvJ, hvΦ, hvz⟩,
      fun ⟨z, hzS, v, hvJ, hvΦ, hvz⟩ ↦ ⟨v, hvJ, hvΦ, z, hzS, hvz⟩⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin d → ℤ))
      (fun z ↦ outerBoxIndices t x (Φ ∩ clusterBox c m z)) := by
    intro z₁ hz₁ z₂ hz₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro w hw₁ hw₂
    rcases mem_outerBoxIndices_iff.mp hw₁ with ⟨v₁, hv₁⟩
    rcases Finset.mem_inter.mp hv₁ with ⟨hv₁J, hv₁Φz⟩
    rcases Finset.mem_inter.mp hv₁Φz with ⟨hv₁Φ, hv₁z₁⟩
    rcases mem_outerBoxIndices_iff.mp hw₂ with ⟨v₂, hv₂⟩
    rcases Finset.mem_inter.mp hv₂ with ⟨hv₂J, hv₂Φz⟩
    have hwP₁ : w ∈ innerBoxIndices t x (clusterBox c m z₁) := by
      by_contra hnotP
      exact hno_bdry z₁ hz₁ w (Finset.mem_sdiff.mpr
        ⟨mem_outerBoxIndices_iff.mpr ⟨v₁, Finset.mem_inter.mpr ⟨hv₁J, hv₁z₁⟩⟩, hnotP⟩)
        ⟨v₁, Finset.mem_inter.mpr ⟨hv₁J, hv₁Φ⟩⟩
    exact (pairwise_disjoint_clusterBox c m hne).notMem_of_mem_left_finset
      ((mem_innerBoxIndices_iff ht).mp hwP₁ hv₂J) (Finset.mem_inter.mp hv₂Φz).2
  rw [boxClusterCount_eq_card_outerBoxIndices_inter, hbiUnion_eq, Finset.card_biUnion hdisj,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [← boxClusterCount_eq_card_outerBoxIndices_inter, ← scaledLatticeFinset_clusterUnitBox hc hm z,
    ← boxClusterSetCount_eq_boxClusterCount t x Φ c (isBounded_clusterUnitBox m z)]
  refine (boxClusterMeasure_eq_boxClusterSetCount_of_no_boundary ht x Φ
    (fun l ↦ (hc l).ne') (isBounded_clusterUnitBox m z) ?_).symm
  rw [scaledLatticeFinset_clusterUnitBox hc hm z]; exact hno_bdry z hz

lemma integral_natExtend_poissonLocallyFiniteLaw [NeZero d]
    {C : Set (Fin d → ℝ)} {rate : ℝ} {m : ℕ} (hm : 0 < m)
    {G : ℕ} {Z_m : Finset (Fin d → ℤ)} {S : Fin G → Finset Z_m}
    (hS_disj : Pairwise fun g₁ g₂ ↦ Disjoint (S g₁) (S g₂))
    (hS_full : ∀ g, ∀ z ∈ S g, volume.real (clusterUnitBox (d := d) m z.1 ∩ C) = 1 / (m : ℝ))
    (f : (Fin G → ℕ) →ᵇ ℝ) :
    let Λ : Measure (Fin d → ℝ) := Real.toNNReal rate • (volume : Measure (Fin d → ℝ)).restrict C
    ∫ μ : LocallyFiniteMeasure (Fin d → ℝ),
        natExtend f (fun g ↦ ∑ z ∈ S g, (μ : Measure (Fin d → ℝ)).real (clusterUnitBox m z.1))
        ∂(Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure (Fin d → ℝ))) =
      ∫ n, f n ∂(Measure.pi fun g ↦ poissonMeasure
        (Real.toNNReal (((S g).card : ℝ) / (m : ℝ) * rate))) := by
  intro Λ; let μP : Measure (LocallyFiniteMeasure (Fin d → ℝ)) := Λ.poissonLocallyFiniteLaw
  have hPRM := Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw Λ
  let A : Fin G → Set (Fin d → ℝ) := fun g ↦ ⋃ z ∈ S g, clusterUnitBox m z.1
  have hA_meas (g : Fin G) : MeasurableSet (A g) :=
    Finset.measurableSet_biUnion (S g) fun z _ ↦ measurableSet_clusterUnitBox m z.1
  have hA_disj : Pairwise (Disjoint on A) := fun g₁ g₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro u hu₁ hu₂
    rcases Set.mem_iUnion₂.mp hu₁ with ⟨z₁, hz₁, huz₁⟩
    rcases Set.mem_iUnion₂.mp hu₂ with ⟨z₂, hz₂, huz₂⟩
    have hz_ne : z₁.1 ≠ z₂.1 := fun heq ↦
      Finset.disjoint_left.mp (hS_disj hne) hz₁ (Subtype.ext heq ▸ hz₂)
    exact Set.disjoint_left.mp (pairwise_disjoint_clusterUnitBox hm hz_ne) huz₁ huz₂
  have hΛ_A (g : Fin G) : Λ (A g) = ENNReal.ofReal (((S g).card : ℝ) / (m : ℝ) * rate) := by
    have hdisj_z : Set.PairwiseDisjoint (S g : Set Z_m) (fun z : Z_m ↦ clusterUnitBox m z.1) :=
      fun z₁ _ z₂ _ hne ↦ pairwise_disjoint_clusterUnitBox hm (Subtype.val_injective.ne hne)
    rw [measure_biUnion_finset hdisj_z (fun (z : Z_m) _ ↦ measurableSet_clusterUnitBox m z.1)]
    have hbox (z : Z_m) (hz : z ∈ S g) :
        Λ (clusterUnitBox m z.1) = ENNReal.ofReal (1 / (m : ℝ) * rate) := by
      have hfin : volume (clusterUnitBox (d := d) m z.1 ∩ C) ≠ ∞ :=
        ((measure_mono Set.inter_subset_left).trans_lt
          (by rw [volume_clusterUnitBox hm z.1]; exact ENNReal.ofReal_lt_top)).ne
      rw [Measure.coe_nnreal_smul_apply,
        Measure.restrict_apply (measurableSet_clusterUnitBox m z.1),
        show (Real.toNNReal rate : ℝ≥0∞) = ENNReal.ofReal rate from rfl, mul_comm,
        ← ofReal_measureReal hfin, hS_full g z hz, ENNReal.ofReal_mul (by positivity)]
    rw [Finset.sum_congr rfl hbox, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
  have hA_fin (g : Fin G) : Λ (A g) < ∞ := by rw [hΛ_A g]; exact ENNReal.ofReal_lt_top
  let N_vec (μ : LocallyFiniteMeasure (Fin d → ℝ)) (g : Fin G) : ℕ :=
    ⌊(μ.toMeasure (A g)).toNNReal⌋₊
  have hN_meas (g : Fin G) : Measurable (fun μ ↦ N_vec μ g) :=
    (Nat.measurable_floor.comp ENNReal.measurable_toNNReal).comp
      ((Measure.measurable_coe (hA_meas g)).comp LocallyFiniteMeasure.measurable_toMeasure)
  have hN_indep : iIndepFun (fun g μ ↦ N_vec μ g) μP :=
    (hPRM.iIndepFun hA_meas hA_fin hA_disj).comp
      (fun _ r ↦ ⌊r.toNNReal⌋₊) (fun _ ↦ Nat.measurable_floor.comp ENNReal.measurable_toNNReal)
  have hmap_eq : μP.map (fun μ g ↦ N_vec μ g) =
      Measure.pi fun g ↦ poissonMeasure (Real.toNNReal (((S g).card : ℝ) / (m : ℝ) * rate)) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun g ↦ (hN_meas g).aemeasurable)).mp hN_indep]
    congr 1; funext g
    have hl := hPRM.hasLaw_natFloor (hA_meas g) (hA_fin g)
    rw [hΛ_A g, ENNReal.ofReal, ENNReal.toNNReal_coe] at hl; exact hl.map_eq
  have hae_eq : ∀ᵐ (μ : LocallyFiniteMeasure (Fin d → ℝ)) ∂μP,
      natExtend f (fun g ↦ ∑ z ∈ S g, μ.toMeasure.real (clusterUnitBox m z.1)) = f (N_vec μ) := by
    filter_upwards [ae_all_iff.mpr fun g ↦ hPRM.ae_natCast_natFloor_eq (hA_meas g) (hA_fin g)]
      with μ hμ
    have hvec : (fun g ↦ ∑ z ∈ S g, μ.toMeasure.real (clusterUnitBox m z.1)) =
        fun g ↦ (N_vec μ g : ℝ) := funext fun g ↦ by
      have hdisj_z : Set.PairwiseDisjoint (S g : Set Z_m) (fun z : Z_m ↦ clusterUnitBox m z.1) :=
        fun z₁ _ z₂ _ hne ↦ pairwise_disjoint_clusterUnitBox hm (Subtype.val_injective.ne hne)
      rw [← measureReal_biUnion_finset hdisj_z
        (fun (z : Z_m) _ ↦ measurableSet_clusterUnitBox m z.1)
        (fun (z : Z_m) _ ↦ ((measure_mono subset_closure).trans_lt
          (isCompact_closure_clusterUnitBox m z.1).measure_lt_top).ne)]
      change μ.toMeasure.real (A g) = (N_vec μ g : ℝ)
      rw [Measure.real, ← hμ g, ENNReal.toReal_natCast]
    rw [hvec, natExtend_natCast]
  rw [integral_congr_ae hae_eq, ← hmap_eq,
    integral_map (Measurable.of_eval hN_meas).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]

lemma ae_continuousAt_eval_clusterUnitBox
    {C : Set (Fin d → ℝ)} {rate : ℝ} {m : ℕ} (Z_m : Finset (Fin d → ℤ)) :
    let Λ : Measure (Fin d → ℝ) := Real.toNNReal rate • (volume : Measure (Fin d → ℝ)).restrict C
    ∀ᵐ μ ∂(Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure (Fin d → ℝ))),
      ContinuousAt (fun (ν : LocallyFiniteMeasure (Fin d → ℝ)) (z : Z_m) ↦
        (ν : Measure (Fin d → ℝ)).real (clusterUnitBox m z.1)) μ := by
  intro Λ; let μP : Measure (LocallyFiniteMeasure (Fin d → ℝ)) := Λ.poissonLocallyFiniteLaw
  have hPRM := Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw Λ
  have hcoord (z : Z_m) : ∀ᵐ (μ : LocallyFiniteMeasure (Fin d → ℝ)) ∂μP,
      μ.toMeasure (frontier (clusterUnitBox m z.1)) = 0 := by
    have hΛfr : Λ (frontier (clusterUnitBox m z.1)) = 0 := by
      rw [Measure.coe_nnreal_smul_apply, Measure.restrict_apply isClosed_frontier.measurableSet,
        measure_mono_null Set.inter_subset_left (volume_frontier_clusterUnitBox z.1), mul_zero]
    have hlaw := hPRM.hasLaw isClosed_frontier.measurableSet
      (by rw [hΛfr]; exact ENNReal.zero_lt_top)
    rw [hΛfr, ENNReal.toNNReal_zero] at hlaw
    refine ae_iff.mpr ?_
    change μP ((fun μ : LocallyFiniteMeasure (Fin d → ℝ) ↦
      μ.toMeasure (frontier (clusterUnitBox m z.1))) ⁻¹' ({(0 : ℝ≥0∞)}ᶜ)) = 0
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
        (measurableSet_singleton (0 : ℝ≥0∞)).compl,
      hlaw.map_eq, Measure.map_apply measurable_from_top
        (measurableSet_singleton (0 : ℝ≥0∞)).compl,
      show ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)}ᶜ) = {(0 : ℕ)}ᶜ by ext k; simp,
      prob_compl_eq_one_sub (measurableSet_singleton (0 : ℕ)), poissonMeasure_singleton]
    simp
  filter_upwards [ae_all_iff.mpr hcoord] with μ hμ
  rw [continuousAt_pi]; intro z
  exact LocallyFiniteMeasure.tendsto_measureReal_of_null_frontier tendsto_id
    (measurableSet_clusterUnitBox m z.1) (isCompact_closure_clusterUnitBox m z.1) (hμ z)

lemma clusterBox_card_lower {c : Fin d → ℝ} {m : ℕ}
    (h1 : ∀ l, 1 ≤ clusterSideLength c m l) (z : Fin d → ℤ) :
    ∏ l : Fin d, (clusterSideLength c m l - 1) ≤ ((clusterBox c m z).card : ℝ) := by
  rw [clusterBox_def, Pi.card_Icc, Nat.cast_prod]
  refine Finset.prod_le_prod₀ (fun l _ ↦ sub_nonneg.mpr (h1 l)) fun l _ ↦ ?_
  rw [Int.card_Icc]
  have hpos : 0 ≤ ⌈clusterSideLength c m l * ((z l : ℝ) + 1)⌉ - 1 + 1 -
      ⌈clusterSideLength c m l * (z l : ℝ)⌉ := by
    have := Int.ceil_mono (show clusterSideLength c m l * (z l : ℝ) ≤
      clusterSideLength c m l * ((z l : ℝ) + 1) by linarith [h1 l]); omega
  have hcast : (((⌈clusterSideLength c m l * ((z l : ℝ) + 1)⌉ - 1 + 1 -
      ⌈clusterSideLength c m l * (z l : ℝ)⌉).toNat : ℕ) : ℝ) =
      (⌈clusterSideLength c m l * ((z l : ℝ) + 1)⌉ : ℝ) -
        (⌈clusterSideLength c m l * (z l : ℝ)⌉ : ℝ) := by
    have : ((⌈clusterSideLength c m l * ((z l : ℝ) + 1)⌉ - 1 + 1 -
        ⌈clusterSideLength c m l * (z l : ℝ)⌉).toNat : ℤ) =
        ⌈clusterSideLength c m l * ((z l : ℝ) + 1)⌉ - ⌈clusterSideLength c m l * (z l : ℝ)⌉ := by
      rw [Int.toNat_of_nonneg hpos]; omega
    exact_mod_cast this
  rw [hcast]
  linarith [Int.le_ceil (clusterSideLength c m l * ((z l : ℝ) + 1)),
    Int.ceil_lt_add_one (clusterSideLength c m l * (z l : ℝ))]

lemma eventually_clusterBox_rem_density_lt [NeZero d] {C : Set (Fin d → ℝ)}
    (hCb : Bornology.IsBounded C) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    {c : ℕ → Fin d → ℝ} (hc_top : TendstoCoordAtTop c)
    {B : ℕ → Finset (Fin d → ℤ)} {b : ℝ}
    (hB : IsClusterBoxGeometry c (fun n ↦ scaledLatticeFinset (c n) C) B b)
    {m : ℕ} (hm : 0 < m) {η δ : ℝ} (hη : 0 < η) (hη_half : η ≤ 1 / 2)
    (hδ : 0 < δ) (h3η : (2 * b + 1) * η < δ)
    (hcard_ev : ∀ᶠ n in atTop, 0 < b →
      (1 - η) * (b * (m : ℝ)) < ((clusterInnerBoxes (c n) m (B n)).card : ℝ)) :
    ∀ᶠ n in atTop,
      ((B n \ (if b = 0 then ∅ else clusterInnerBoxes (c n) m (B n)).biUnion
          (clusterBox (c n) m)).card : ℝ) / ((scaledLatticeFinset (c n) C).card : ℝ) < δ := by
  have hBg := isClusterBoxGeometry_iff.mp hB
  by_cases hb0 : b = 0
  · have hdens := hBg.2.2.1; rw [hb0] at hdens
    exact (hdens.eventually (gt_mem_nhds hδ)).mono fun n hn ↦ by
      simpa only [hb0, ↓reduceIte, Finset.biUnion_empty, Finset.sdiff_empty] using hn
  · have hb : 0 < b := lt_of_le_of_ne hBg.2.1 (Ne.symm hb0)
    have hmpos : (0 : ℝ) < (m : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
    have hc_pos_ev := eventually_all.mpr fun l ↦
      (tendstoCoordAtTop_iff.mp hc_top l).eventually_gt_atTop 0
    have hD_card := tendsto_card_scaledLatticeFinset_div hCb hCfr hc_top; rw [hCvol] at hD_card
    have hc1_ev : ∀ᶠ n in atTop, ∀ l, 1 ≤ clusterSideLength (c n) m l := eventually_all.mpr fun l ↦
      ((tendstoCoordAtTop_iff.mp hc_top l).eventually_ge_atTop ((m : ℝ) ^ ((d : ℝ)⁻¹))).mono
        fun n hn ↦ by rw [clusterSideLength_def, one_le_div hmpos]; exact hn
    have hbox_ratio : Tendsto (fun n ↦ (∏ l : Fin d, (clusterSideLength (c n) m l - 1)) /
        ((scaledLatticeFinset (c n) C).card : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
      have hcoord (l : Fin d) : Tendsto (fun n ↦ (clusterSideLength (c n) m l - 1) / c n l)
          atTop (𝓝 (((m : ℝ) ^ ((d : ℝ)⁻¹))⁻¹)) := by
        have h1 : Tendsto (fun n ↦ ((m : ℝ) ^ ((d : ℝ)⁻¹))⁻¹ - 1 / c n l) atTop
            (𝓝 (((m : ℝ) ^ ((d : ℝ)⁻¹))⁻¹)) := by
          simpa using (tendsto_const_nhds (x := ((m : ℝ) ^ ((d : ℝ)⁻¹))⁻¹)).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendstoCoordAtTop_iff.mp hc_top l))
        exact h1.congr' (hc_pos_ev.mono fun n hcn ↦ by
          dsimp only; rw [clusterSideLength_def]; field_simp [(hcn l).ne', hmpos.ne'])
      have hnum := tendsto_finsetProd Finset.univ (fun l _ ↦ hcoord l)
      rw [Finset.prod_const, Finset.card_fin, inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg m),
        inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne d)), Real.rpow_one, ← one_div]
        at hnum
      have hdiv := (hnum.congr fun n ↦ by
          dsimp only).div
        hD_card one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr' (hc_pos_ev.mono fun n hcn ↦ by
        dsimp [Pi.div_apply]
        rw [coordProd_def, Finset.prod_div_distrib,
          div_div_div_cancel_right₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hcn i).ne')])
    have hD_pos : ∀ᶠ n in atTop, (0 : ℝ) < ((scaledLatticeFinset (c n) C).card : ℝ) := by
      filter_upwards [hD_card.eventually (lt_mem_nhds zero_lt_one), hc_pos_ev] with n hd hcn
      exact (div_pos_iff_of_pos_right (coordProd_pos hcn)).mp hd
    filter_upwards [hc1_ev, hcard_ev,
      hbox_ratio.eventually (lt_mem_nhds (div_lt_div_of_pos_right (show (1 - η) < 1 by linarith)
        (Nat.cast_pos.mpr hm))),
      hBg.2.2.1.eventually (gt_mem_nhds (by linarith : b < b + η)), hD_pos]
      with n hc1 hcb hbr hBhi hDn
    simp only [hb0, ↓reduceIte]
    have hU_sub : (clusterInnerBoxes (c n) m (B n)).biUnion (clusterBox (c n) m) ⊆ B n :=
      Finset.biUnion_subset.mpr fun z hz ↦ (mem_clusterInnerBoxes_iff hc1).mp hz
    have hU_card : ((1 - η) * (b * (m : ℝ))) * (∏ l : Fin d, (clusterSideLength (c n) m l - 1)) ≤
        (((clusterInnerBoxes (c n) m (B n)).biUnion (clusterBox (c n) m)).card : ℝ) := by
      rw [Finset.card_biUnion (fun z₁ _ z₂ _ hne ↦ pairwise_disjoint_clusterBox (c n) m hne),
        Nat.cast_sum]
      calc ((1 - η) * (b * (m : ℝ))) * (∏ l : Fin d, (clusterSideLength (c n) m l - 1))
          ≤ ((clusterInnerBoxes (c n) m (B n)).card : ℝ) *
              (∏ l : Fin d, (clusterSideLength (c n) m l - 1)) :=
            mul_le_mul_of_nonneg_right (hcb hb).le
              (Finset.prod_nonneg fun l _ ↦ sub_nonneg.mpr (hc1 l))
        _ = ∑ _z ∈ clusterInnerBoxes (c n) m (B n),
              ∏ l : Fin d, (clusterSideLength (c n) m l - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ clusterInnerBoxes (c n) m (B n), ((clusterBox (c n) m z).card : ℝ) :=
            Finset.sum_le_sum fun z _ ↦ clusterBox_card_lower hc1 z
    have hU_div : (1 - η) ^ 2 * b <
        (((clusterInnerBoxes (c n) m (B n)).biUnion (clusterBox (c n) m)).card : ℝ) /
          ((scaledLatticeFinset (c n) C).card : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hbr
        (mul_pos (show (0 : ℝ) < 1 - η by linarith) (mul_pos hb (Nat.cast_pos.mpr hm)))
      rw [show (1 - η) * (b * (m : ℝ)) * ((1 - η) / (m : ℝ)) = (1 - η) ^ 2 * b by
        field_simp [(Nat.cast_pos.mpr hm).ne'], ← mul_div_assoc] at hmul
      exact hmul.trans_le (div_le_div_of_nonneg_right hU_card hDn.le)
    rw [Finset.card_sdiff_of_subset hU_sub, Nat.cast_sub (Finset.card_le_card hU_sub), sub_div]
    nlinarith [sq_nonneg η]

lemma eventually_clusterBox_bdry_density_lt [NeZero d] {C : Set (Fin d → ℝ)}
    (hCb : Bornology.IsBounded C) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    {c k x_seq : ℕ → Fin d → ℝ} (hc_top : TendstoCoordAtTop c) (hk_top : TendstoCoordAtTop k)
    {N : ℕ} (ht_posN : ∀ n l, 0 < Nat.floor (c (n + N) l / k (n + N) l))
    {m : ℕ} (hm : 0 < m) (Z_m : Finset (Fin d → ℤ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      (((Z_m.biUnion fun z ↦ scaledLatticeFinset (c n) C ∩
          (outerApprox (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n) (clusterBox (c n) m z) \
           innerApprox (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
            (clusterBox (c n) m z))).card : ℝ) / ((scaledLatticeFinset (c n) C).card : ℝ)) < δ := by
  have hc_pos_ev := eventually_all.mpr fun l ↦
    (tendstoCoordAtTop_iff.mp hc_top l).eventually_gt_atTop 0
  have hD_card := tendsto_card_scaledLatticeFinset_div hCb hCfr hc_top; rw [hCvol] at hD_card
  have ht_o : IsLittleOCoord (fun n l ↦ (Nat.floor (c n l / k n l) : ℝ)) c :=
    isLittleOCoord_iff.mpr fun l ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendstoCoordAtTop_iff.mp hk_top l))
      (hc_pos_ev.mono fun n hn ↦ div_nonneg (Nat.cast_nonneg _) (hn l).le)
      (by
        filter_upwards [hc_pos_ev,
          eventually_all.mpr fun j ↦ (tendstoCoordAtTop_iff.mp hk_top j).eventually_gt_atTop 0]
          with n hcn hkn
        exact (div_le_div_of_nonneg_right (Nat.floor_le (div_nonneg (hcn l).le (hkn l).le))
          (hcn l).le).trans_eq (div_div_cancel_left₀ (hcn l).ne'))
  have hz_zero (z : Fin d → ℤ) : Tendsto (fun n ↦
      ((scaledLatticeFinset (c n) C ∩
        (outerApprox (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n) (clusterBox (c n) m z) \
         innerApprox (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n) (clusterBox (c n) m z))).card :
          ℝ) / ((scaledLatticeFinset (c n) C).card : ℝ)) atTop (𝓝 0) := by
    have hbd := tendsto_boxApproxDiff_scaledLatticeFinset (isBounded_clusterUnitBox m z)
      (interior_clusterUnitBox_nonempty hm z) (volume_frontier_clusterUnitBox z)
      (c := fun n ↦ c (n + N))
      (tendstoCoordAtTop_iff.mpr fun l ↦
        (tendstoCoordAtTop_iff.mp hc_top l).comp (tendsto_add_atTop_nat N))
      (t := fun n l ↦ Nat.floor (c (n + N) l / k (n + N) l)) ht_posN
      (isLittleOCoord_iff.mpr fun l ↦ (isLittleOCoord_iff.mp ht_o l).comp (tendsto_add_atTop_nat N))
      (fun n ↦ x_seq (n + N))
    have hvol_z := tendsto_card_scaledLatticeFinset_div (isBounded_clusterUnitBox m z)
      (volume_frontier_clusterUnitBox z) hc_top; rw [volume_real_clusterUnitBox hm z] at hvol_z
    have hrat_z : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) (clusterUnitBox m z)).card : ℝ) /
        ((scaledLatticeFinset (c n) C).card : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
      have hd := hvol_z.div hD_card one_ne_zero; rw [div_one] at hd
      exact hd.congr' (hc_pos_ev.mono fun n hcn ↦ by
        dsimp [Pi.div_apply]
        rw [coordProd_def,
          div_div_div_cancel_right₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hcn i).ne')])
    have hprod0 : Tendsto (fun n ↦
        ((((outerApprox (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
            (scaledLatticeFinset (c (n + N)) (clusterUnitBox m z))).card : ℝ) -
          ((innerApprox (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
            (scaledLatticeFinset (c (n + N)) (clusterUnitBox m z))).card : ℝ)) /
          ((scaledLatticeFinset (c (n + N)) (clusterUnitBox m z)).card : ℝ)) *
        (((scaledLatticeFinset (c (n + N)) (clusterUnitBox m z)).card : ℝ) /
          ((scaledLatticeFinset (c (n + N)) C).card : ℝ))) atTop (𝓝 0) := by
      simpa using hbd.mul (hrat_z.comp (tendsto_add_atTop_nat N))
    have hD_pos : ∀ᶠ n in atTop, (0 : ℝ) < ((scaledLatticeFinset (c (n + N)) C).card : ℝ) := by
      filter_upwards [(hD_card.comp (tendsto_add_atTop_nat N)).eventually (lt_mem_nhds zero_lt_one),
        (eventually_add_atTop_nat_iff N).mpr hc_pos_ev] with n hd hcn
      exact (div_pos_iff_of_pos_right (coordProd_pos hcn)).mp hd
    refine (tendsto_add_atTop_iff_nat N).mp (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hprod0
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_)
    filter_upwards [(eventually_add_atTop_nat_iff N).mpr hc_pos_ev, hD_pos,
      (hrat_z.comp (tendsto_add_atTop_nat N)).eventually
        (lt_mem_nhds (by positivity : (0 : ℝ) < 1 / (m : ℝ)))] with n hcn hDn hq
    have hcz : (0 : ℝ) < ((scaledLatticeFinset (c (n + N)) (clusterUnitBox m z)).card : ℝ) :=
      (div_pos_iff_of_pos_right hDn).mp hq
    rw [div_mul_div_cancel₀ hcz.ne', scaledLatticeFinset_clusterUnitBox hcn hm z]
    refine div_le_div_of_nonneg_right ?_ hDn.le
    have hsub_io := (innerApprox_subset (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l))
      (x_seq (n + N)) (clusterBox (c (n + N)) m z)).trans
      (subset_outerApprox (ht_posN n) (x_seq (n + N)) _)
    have hle_c : (scaledLatticeFinset (c (n + N)) C ∩
        (outerApprox (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
          (clusterBox (c (n + N)) m z) \
         innerApprox (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
          (clusterBox (c (n + N)) m z))).card ≤
        (outerApprox (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
          (clusterBox (c (n + N)) m z)).card -
        (innerApprox (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
          (clusterBox (c (n + N)) m z)).card :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq
        (Finset.card_sdiff_of_subset hsub_io)
    have hle_r : ((scaledLatticeFinset (c (n + N)) C ∩
        (outerApprox (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
          (clusterBox (c (n + N)) m z) \
         innerApprox (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
          (clusterBox (c (n + N)) m z))).card : ℝ) ≤
        (((outerApprox (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
          (clusterBox (c (n + N)) m z)).card -
        (innerApprox (fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (x_seq (n + N))
          (clusterBox (c (n + N)) m z)).card : ℕ) : ℝ) := Nat.cast_le.mpr hle_c
    rwa [Nat.cast_sub (Finset.card_le_card hsub_io)] at hle_r
  have hsum0 : Tendsto (fun n ↦ ∑ z ∈ Z_m,
      ((scaledLatticeFinset (c n) C ∩
        (outerApprox (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n) (clusterBox (c n) m z) \
         innerApprox (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n) (clusterBox (c n) m z))).card :
          ℝ) / ((scaledLatticeFinset (c n) C).card : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Z_m fun z _ ↦ hz_zero z
  filter_upwards [hsum0.eventually (gt_mem_nhds hδ)] with n hn
  rw [← Finset.sum_div] at hn
  exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le)
    (Nat.cast_nonneg _)).trans_lt hn

end FixedResolution


end Papers.arxiv_2301_10113
