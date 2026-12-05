module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lachlan C. Astfalck, Adam M. Sykulski,
   Edward J. Cripps, "Debiasing Welch's Method for Spectral Density Estimation",
   arXiv:2312.13643 (v1), https://arxiv.org/abs/2312.13643. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13643.BiasedBases
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Midpoint Riemann Quadrature Error Bounds: Lipschitz, $C^{1,1}$, and Bounded Variation

Uniform midpoint Riemann approximation bounds on general and even `FreqPartition` partitions,
together with second-order $C^{1,1}$ and Chui (1971) bounded-variation derivative quadrature
error bounds used in Remark 2 and Section 3.3 of `arXiv:2312.13643v1`, proved under standard Lean
axioms.
-/

public section

open Filter Finset MeasureTheory

namespace Papers.arxiv_2312_13643

/-! ### Riemann midpoint error bounds: Lipschitz, $C^{1,1}$, and bounded variation (Chui) -/
section QuadratureErrorBounds

/-- **First-order midpoint error bound on a single bin** for an $M_1$-Lipschitz function on
$[a, b]$. -/
theorem abs_sub_center_le_of_lipschitz {a b M₁ : ℝ} (hab : a ≤ b) (hM₁ : 0 ≤ M₁) {f : ℝ → ℝ}
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ M₁ * |x - y|)
    {ω : ℝ} (hω : ω ∈ Set.Icc a b) :
    |f ω - f ((a + b) / 2)| ≤ M₁ * (b - a) / 2 := by
  have hc : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hdist : |ω - (a + b) / 2| ≤ (b - a) / 2 :=
    abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
  calc |f ω - f ((a + b) / 2)| ≤ M₁ * |ω - (a + b) / 2| := hlip ω hω ((a + b) / 2) hc
    _ ≤ M₁ * ((b - a) / 2) := mul_le_mul_of_nonneg_left hdist hM₁
    _ = M₁ * (b - a) / 2 := by ring

private lemma abs_sub_center_le_half_width_of_symrect_ne_zero {Δ : ℝ} {K : ℕ}
    (P : FreqPartition Δ K) (k : Fin K) {ω : ℝ} (hω0 : 0 ≤ ω)
    (hsym : symrect ω (P.center k) (P.width k) ≠ 0) :
    |ω - P.center k| ≤ P.width k / 2 := by
  have hδ := P.width_pos k
  by_cases h1 : rectFun ((ω - P.center k) / P.width k) = 0
  · have hle : |(ω + P.center k) / P.width k| ≤ 1 / 2 := by_contra fun hgt ↦
      hsym (by rw [symrect_apply, h1, rectFun_of_gt (not_le.mp hgt), add_zero])
    rw [abs_div, abs_of_pos hδ, div_le_div_iff₀ hδ (by norm_num),
      abs_of_nonneg (by linarith [P.half_width_le_center k])] at hle
    rw [show ω = 0 by linarith [P.half_width_le_center k], zero_sub, abs_neg]
    linarith [abs_of_nonneg (show 0 ≤ P.center k by linarith [P.half_width_le_center k]),
      P.half_width_le_center k]
  · have hle : |(ω - P.center k) / P.width k| ≤ 1 / 2 :=
      by_contra fun hgt ↦ h1 (rectFun_of_gt (not_le.mp hgt))
    rw [abs_div, abs_of_pos hδ, div_le_div_iff₀ hδ (by norm_num)] at hle; linarith

/-- **Uniform $O(\delta_{\max})$ midpoint Riemann approximation error bound** on $(-\pi/\Delta,
\pi/\Delta)$ for an even function that is $M_1$-Lipschitz on $[0, \pi / \Delta]$. -/
theorem abs_sub_midpointRiemannApprox_le_of_lipschitz {Δ M₁ : ℝ} (hΔ : 0 < Δ) (hM₁ : 0 ≤ M₁)
    {K : ℕ} (hK : 0 < K) (part : FreqPartition Δ K) {f : ℝ → ℝ}
    (hf_even : ∀ ω : ℝ, f (-ω) = f ω)
    (hlip : ∀ x ∈ Set.Icc 0 (Real.pi / Δ), ∀ y ∈ Set.Icc 0 (Real.pi / Δ),
      |f x - f y| ≤ M₁ * |x - y|)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (-Real.pi / Δ) (Real.pi / Δ)) :
    |midpointRiemannApprox part f ω - f ω| ≤ M₁ * part.partitionMesh / 2 := by
  have hpi : 0 < Real.pi / Δ := div_pos Real.pi_pos hΔ
  have hneg_pi : -Real.pi / Δ = -(Real.pi / Δ) := neg_div _ _
  have hnonneg : ∀ x : ℝ, 0 ≤ x → x < Real.pi / Δ →
      |midpointRiemannApprox part f x - f x| ≤ M₁ * part.partitionMesh / 2 := by
    intro x hx0 hx_lt
    have hone := midpointRiemannApprox_one hΔ hK part ⟨by linarith, hx_lt⟩
    have hdiff : midpointRiemannApprox part f x - f x = ∑ j : Fin K,
        (f (part.center j) - f x) * symrect x (part.center j) (part.width j) := by
      symm; simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hone, mul_one,
        midpointRiemannApprox_apply]
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, hone, mul_one]))
    rw [abs_mul, abs_of_nonneg (symrect_nonneg _ _ _)]
    by_cases hs : symrect x (part.center j) (part.width j) = 0
    · rw [hs, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (symrect_nonneg _ _ _)
      have hc_mem : part.center j ∈ Set.Icc 0 (Real.pi / Δ) :=
        ⟨by linarith [part.half_width_le_center j, part.width_pos j],
         by linarith [part.center_add_half_width_le j, part.width_pos j]⟩
      have hdist : |part.center j - x| ≤ part.partitionMesh / 2 := by
        rw [abs_sub_comm]
        exact (abs_sub_center_le_half_width_of_symrect_ne_zero part j hx0 hs).trans
          (div_le_div_of_nonneg_right (part.width_le_partitionMesh j) (by norm_num))
      calc |f (part.center j) - f x| ≤ M₁ * |part.center j - x| :=
            hlip (part.center j) hc_mem x ⟨hx0, hx_lt.le⟩
        _ ≤ M₁ * (part.partitionMesh / 2) := mul_le_mul_of_nonneg_left hdist hM₁
        _ = M₁ * part.partitionMesh / 2 := by ring
  rcases le_total 0 ω with h0 | h0
  · exact hnonneg ω h0 hω.2
  · rw [← midpointRiemannApprox_neg, ← hf_even ω]
    exact hnonneg (-ω) (neg_nonneg.mpr h0) (by linarith [hω.1])

/-- **First-order $O(K^{-1})$ midpoint Riemann approximation error rate** on
`evenFreqPartition`. -/
theorem abs_sub_midpointRiemannApprox_evenFreqPartition_le {Δ M₁ : ℝ} (hΔ : 0 < Δ) (hM₁ : 0 ≤ M₁)
    {K : ℕ} (hK : 0 < K) {f : ℝ → ℝ}
    (hlip : ∀ x ∈ Set.Icc 0 (Real.pi / Δ), ∀ y ∈ Set.Icc 0 (Real.pi / Δ),
      |f x - f y| ≤ M₁ * |x - y|)
    (k : Fin K) {ω : ℝ}
    (hω : ω ∈ Set.Ioo ((evenFreqPartition hΔ hK).grid k.castSucc)
      ((evenFreqPartition hΔ hK).grid k.succ)) :
    |f ω - midpointRiemannApprox (evenFreqPartition hΔ hK) f ω| ≤
      M₁ * Real.pi / (2 * Δ * (K : ℝ)) := by
  let P := evenFreqPartition hΔ hK
  rw [midpointRiemannApprox_eq_on_bin P f k hω, P.center_eq_midpoint]
  have h_sub : Set.Icc (P.grid k.castSucc) (P.grid k.succ) ⊆ Set.Icc 0 (Real.pi / Δ) :=
    fun _ hx ↦ ⟨(P.grid_nonneg k.castSucc).trans hx.1, hx.2.trans (P.grid_le_nyquist k.succ)⟩
  have hbound := abs_sub_center_le_of_lipschitz
    (sub_nonneg.mp (P.width_apply k ▸ (P.width_pos k).le)) hM₁
    (fun x hx y hy ↦ hlip x (h_sub hx) y (h_sub hy)) ⟨hω.1.le, hω.2.le⟩
  rw [← P.width_apply k, evenFreqPartition_width hΔ hK k] at hbound
  exact hbound.trans_eq (by ring)

private lemma continuousOn_of_lipschitzOn_Icc {a b M : ℝ} (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x - g y| ≤ M * |x - y|) :
    ContinuousOn g (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |g y - g x| ≤ M * |y - x| := hlip y hy x hx
    _ ≤ (M + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- **Linear Taylor remainder bound around the midpoint** when $f'$ is $M_2$-Lipschitz on
$[a, b]$. -/
theorem abs_sub_linear_taylor_midpoint_le {a b M₂ : ℝ} (hab : a ≤ b) (hM₂ : 0 ≤ M₂)
    {f f' : ℝ → ℝ} (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f' x - f' y| ≤ M₂ * |x - y|)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |f x - f ((a + b) / 2) - (x - (a + b) / 2) * f' ((a + b) / 2)| ≤
      M₂ * (x - (a + b) / 2) ^ 2 / 2 := by
  let c := (a + b) / 2
  have hc : c ∈ Set.Icc a b := ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
  have hf'_cont : ContinuousOn f' (Set.Icc a b) := continuousOn_of_lipschitzOn_Icc hM₂ hlip
  let φ : ℝ → ℝ := fun u ↦ f u - f c - (u - c) * f' c
  have hφ_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt φ (f' u - f' c) u := fun u hu ↦
    ((hderiv u hu).sub_const (f c)).sub
      (by simpa using ((hasDerivAt_id u).sub_const c).mul_const (f' c))
  have huIcc_sub : Set.uIcc c x ⊆ Set.Icc a b := Set.uIcc_subset_Icc hc hx
  have hint_φ' : IntervalIntegrable (fun u : ℝ ↦ f' u - f' c) volume c x :=
    ((hf'_cont.sub continuousOn_const).mono huIcc_sub).intervalIntegrable
  have hφ_eq : φ x = ∫ u in c..x, (f' u - f' c) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hφ_deriv u (huIcc_sub hu)) hint_φ'
    have hφc : φ c = 0 := by dsimp only [φ]; ring
    linarith
  change |φ x| ≤ M₂ * (x - c) ^ 2 / 2; rw [hφ_eq]
  rcases le_total c x with hcx | hxc
  · have h_mono : (∫ u in c..x, |f' u - f' c|) ≤ ∫ u in c..x, M₂ * (u - c) := by
      refine intervalIntegral.integral_mono_on hcx hint_φ'.abs
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ ?_
      calc |f' u - f' c| ≤ M₂ * |u - c| := hlip u ⟨hc.1.trans hu.1, hu.2.trans hx.2⟩ c hc
        _ = M₂ * (u - c) := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    have h_eval : (∫ u in c..x, M₂ * (u - c)) = M₂ * (x - c) ^ 2 / 2 := by
      have hB : ∀ u ∈ Set.uIcc c x, HasDerivAt (fun u ↦ M₂ * ((u - c) * (u - c)) / 2)
          (M₂ * (u - c)) u := fun u _ ↦ by
        have hlin : HasDerivAt (fun v : ℝ ↦ v - c) 1 u := (hasDerivAt_id u).sub_const c
        convert ((hlin.mul hlin).const_mul M₂).div_const 2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB
        (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
    exact ((intervalIntegral.abs_integral_le_integral_abs hcx).trans h_mono).trans_eq h_eval
  · rw [intervalIntegral.integral_symm x c, abs_neg]
    have h_mono : (∫ u in x..c, |f' u - f' c|) ≤ ∫ u in x..c, M₂ * (c - u) := by
      refine intervalIntegral.integral_mono_on hxc hint_φ'.symm.abs
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ ?_
      calc |f' u - f' c| ≤ M₂ * |u - c| := hlip u ⟨hx.1.trans hu.1, hu.2.trans hc.2⟩ c hc
        _ = M₂ * (c - u) := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    have h_eval : (∫ u in x..c, M₂ * (c - u)) = M₂ * (x - c) ^ 2 / 2 := by
      have hB : ∀ u ∈ Set.uIcc x c, HasDerivAt (fun u ↦ -M₂ * ((c - u) * (c - u)) / 2)
          (M₂ * (c - u)) u := fun u _ ↦ by
        have hlin : HasDerivAt (fun v : ℝ ↦ c - v) (-1) u := (hasDerivAt_id u).const_sub c
        convert ((hlin.mul hlin).const_mul (-M₂)).div_const 2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB
        (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
    exact ((intervalIntegral.abs_integral_le_integral_abs hxc).trans h_mono).trans_eq h_eval

/-- **Second-order single-bin midpoint quadrature bound** for functions with Lipschitz
derivative. -/
theorem abs_integral_sub_midpoint_le_of_deriv_lipschitz {a b M₂ : ℝ} (hab : a ≤ b)
    (hM₂ : 0 ≤ M₂) {f f' : ℝ → ℝ} (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f' x - f' y| ≤ M₂ * |x - y|) :
    |(∫ ω in a..b, f ω) - (b - a) * f ((a + b) / 2)| ≤ M₂ * (b - a) ^ 3 / 24 := by
  let c := (a + b) / 2
  let L : ℝ → ℝ := fun ω ↦ f c + (ω - c) * f' c
  let φ : ℝ → ℝ := fun ω ↦ f ω - f c - (ω - c) * f' c
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := (hf_cont.sub continuousOn_const).sub
    ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hint_f : IntervalIntegrable f volume a b := (huIcc ▸ hf_cont).intervalIntegrable
  have hint_L : IntervalIntegrable L volume a b :=
    Continuous.intervalIntegrable (by dsimp only [L]; fun_prop) a b
  have hint_φ : IntervalIntegrable φ volume a b := (huIcc ▸ hφ_cont).intervalIntegrable
  have h_int_L : (∫ ω in a..b, L ω) = (b - a) * f c := by
    let F₀ : ℝ → ℝ := fun ω ↦ (ω - c) * f c + ((ω - c) * (ω - c)) / 2 * f' c
    have hF₀ : ∀ ω ∈ Set.uIcc a b, HasDerivAt F₀ (L ω) ω := fun ω _ ↦ by
      have hlin : HasDerivAt (fun v : ℝ ↦ v - c) 1 ω := (hasDerivAt_id ω).sub_const c
      have h1 : HasDerivAt (fun v : ℝ ↦ (v - c) * f c) (f c) ω := by
        simpa using hlin.mul_const (f c)
      have h2 : HasDerivAt (fun v : ℝ ↦ ((v - c) * (v - c)) / 2 * f' c) ((ω - c) * f' c) ω := by
        convert ((hlin.mul hlin).div_const 2).mul_const (f' c) using 1; ring
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₀ hint_L]; dsimp only [F₀, c]; ring
  have h_decomp : (∫ ω in a..b, f ω) - (b - a) * f c = ∫ ω in a..b, φ ω := by
    rw [← h_int_L, ← intervalIntegral.integral_sub hint_f hint_L]
    exact intervalIntegral.integral_congr fun ω _ ↦ by dsimp only [L, φ]; ring
  change |(∫ ω in a..b, f ω) - (b - a) * f c| ≤ M₂ * (b - a) ^ 3 / 24; rw [h_decomp]
  have h_mono : (∫ ω in a..b, |φ ω|) ≤ ∫ ω in a..b, M₂ * (ω - c) ^ 2 / 2 :=
    intervalIntegral.integral_mono_on hab hint_φ.abs
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun ω hω ↦ abs_sub_linear_taylor_midpoint_le hab hM₂ hderiv hlip hω
  have h_quad : (∫ ω in a..b, M₂ * (ω - c) ^ 2 / 2) = M₂ * (b - a) ^ 3 / 24 := by
    let Q : ℝ → ℝ := fun ω ↦ M₂ * (((ω - c) * (ω - c)) * (ω - c)) / 6
    have hQ : ∀ ω ∈ Set.uIcc a b, HasDerivAt Q (M₂ * (ω - c) ^ 2 / 2) ω := fun ω _ ↦ by
      have hlin : HasDerivAt (fun v : ℝ ↦ v - c) 1 ω := (hasDerivAt_id ω).sub_const c
      have hsq : HasDerivAt (fun v : ℝ ↦ (v - c) * (v - c)) (1 * (ω - c) + (ω - c) * 1) ω :=
        hlin.mul hlin
      convert ((hsq.mul hlin).const_mul M₂).div_const 6 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ
      (Continuous.intervalIntegrable (by fun_prop) _ _)]; dsimp only [Q, c]; ring
  exact ((intervalIntegral.abs_integral_le_integral_abs hab).trans h_mono).trans_eq h_quad

private lemma abs_integral_sub_midpoint_le_of_boundedVariationOn {a b : ℝ} (hab : a ≤ b)
    {f f' : ℝ → ℝ} (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : BoundedVariationOn f' (Set.Icc a b)) :
    |(∫ ω in a..b, f ω) - (b - a) * f ((a + b) / 2)| ≤
      (eVariationOn f' (Set.Icc a b)).toReal * (b - a) ^ 2 / 8 := by
  let c : ℝ := (a + b) / 2; let h : ℝ := (b - a) / 2
  have hh_nn : 0 ≤ h := by dsimp [h]; linarith
  let V : ℝ := (eVariationOn f' (Set.Icc a b)).toReal
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hc_mem : c ∈ Set.Icc a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hint_ac : IntervalIntegrable f volume a c := ContinuousOn.intervalIntegrable
    (by rw [Set.uIcc_of_le hc_mem.1]; exact hf_cont.mono (Set.Icc_subset_Icc_right hc_mem.2))
  have hint_cb : IntervalIntegrable f volume c b := ContinuousOn.intervalIntegrable
    (by rw [Set.uIcc_of_le hc_mem.2]; exact hf_cont.mono (Set.Icc_subset_Icc_left hc_mem.1))
  have h_left : (∫ ω in a..c, f ω) = ∫ t in (0 : ℝ)..h, f (c - t) := by
    rw [intervalIntegral.integral_comp_sub_left f c, show c - h = a by dsimp [c, h]; ring,
      sub_zero]
  have h_right : (∫ ω in c..b, f ω) = ∫ t in (0 : ℝ)..h, f (c + t) := by
    simp_rw [add_comm c]
    rw [intervalIntegral.integral_comp_add_right f c, zero_add, show h + c = b by
      dsimp [c, h]; ring]
  let φ : ℝ → ℝ := fun t ↦ f (c + t) + f (c - t) - 2 * f c
  have hp_cont : ContinuousOn (fun t ↦ f (c + t)) (Set.Icc 0 h) :=
    hf_cont.comp (continuous_const.add continuous_id).continuousOn fun t ht ↦
      ⟨by dsimp [c]; linarith [ht.1], by dsimp [c, h] at ht ⊢; linarith [ht.2]⟩
  have hm_cont : ContinuousOn (fun t ↦ f (c - t)) (Set.Icc 0 h) :=
    hf_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦
      ⟨by dsimp [c, h] at ht ⊢; linarith [ht.2], by dsimp [c]; linarith [ht.1]⟩
  have hint_p : IntervalIntegrable (fun t ↦ f (c + t)) volume 0 h :=
    (Set.uIcc_of_le hh_nn ▸ hp_cont).intervalIntegrable
  have hint_m : IntervalIntegrable (fun t ↦ f (c - t)) volume 0 h :=
    (Set.uIcc_of_le hh_nn ▸ hm_cont).intervalIntegrable
  have hint_φ : IntervalIntegrable φ volume 0 h :=
    (hint_p.add hint_m).sub intervalIntegrable_const
  have h_decomp : (∫ ω in a..b, f ω) - (b - a) * f c = ∫ t in (0 : ℝ)..h, φ t := by
    have hconst : (b - a) * f c = ∫ _ in (0 : ℝ)..h, 2 * f c := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; dsimp [h]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cb, h_left, h_right,
      add_comm (∫ t in (0 : ℝ)..h, f (c - t)), hconst, ← intervalIntegral.integral_add hint_p
        hint_m, ← intervalIntegral.integral_sub (hint_p.add hint_m) intervalIntegrable_const]
  have hφ_deriv : ∀ t ∈ Set.Icc 0 h, HasDerivAt φ (f' (c + t) - f' (c - t)) t := fun t ht ↦ by
    have hct : c + t ∈ Set.Icc a b :=
      ⟨by dsimp [c]; linarith [ht.1], by dsimp [c, h] at ht ⊢; linarith [ht.2]⟩
    have hcmt : c - t ∈ Set.Icc a b :=
      ⟨by dsimp [c, h] at ht ⊢; linarith [ht.2], by dsimp [c]; linarith [ht.1]⟩
    have hl1 : HasDerivAt (fun u : ℝ ↦ c + u) 1 t := by simpa using (hasDerivAt_id t).const_add c
    have hl2 : HasDerivAt (fun u : ℝ ↦ c - u) (-1) t := (hasDerivAt_id t).const_sub c
    have hp : HasDerivAt (fun u : ℝ ↦ f (c + u)) (f' (c + t)) t := by
      convert (hderiv (c + t) hct).comp t hl1 using 1 <;> [rfl; ring]
    have hm : HasDerivAt (fun u : ℝ ↦ f (c - u)) (-f' (c - t)) t := by
      convert (hderiv (c - t) hcmt).comp t hl2 using 1 <;> [rfl; ring]
    exact (hp.add hm).sub_const (2 * f c)
  have hφ_bound : ∀ t ∈ Set.Icc 0 h, |φ t| ≤ V * t := fun t ht ↦ by
    have hbound := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (a := 0) (b := h)
      (f' := fun u ↦ f' (c + u) - f' (c - u)) (C := V)
      (fun u hu ↦ (hφ_deriv u hu).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact hf'.dist_le
          ⟨by dsimp [c]; linarith [hu.1], by dsimp [c, h] at hu ⊢; linarith [hu.2.le]⟩
          ⟨by dsimp [c, h] at hu ⊢; linarith [hu.2.le], by dsimp [c]; linarith [hu.1]⟩) t ht
    have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [add_zero, sub_zero, two_mul, sub_self]
    simpa only [hφ0, sub_zero, Real.norm_eq_abs] using hbound
  have h_mono : (∫ t in (0 : ℝ)..h, |φ t|) ≤ ∫ t in (0 : ℝ)..h, V * t :=
    intervalIntegral.integral_mono_on hh_nn hint_φ.abs
      (Continuous.intervalIntegrable (by fun_prop) _ _) hφ_bound
  have h_eval : (∫ t in (0 : ℝ)..h, V * t) = V * (b - a) ^ 2 / 8 := by
    have hB : ∀ t ∈ Set.uIcc 0 h, HasDerivAt (fun u : ℝ ↦ V * (u * u) / 2) (V * t) t :=
      fun t _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
        convert ((hlin.mul hlin).const_mul V).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB
      (Continuous.intervalIntegrable (by fun_prop) _ _)]; dsimp [h]; ring
  change |(∫ ω in a..b, f ω) - (b - a) * f c| ≤ V * (b - a) ^ 2 / 8; rw [h_decomp]
  exact ((intervalIntegral.abs_integral_le_integral_abs hh_nn).trans h_mono).trans_eq h_eval

/-- **Chui bounded-variation midpoint quadrature bound.** If $f$ is differentiable on
$[0, \pi / \Delta]$ and $f'$ has bounded variation on $[0, \pi / \Delta]$, then the composite
midpoint quadrature error on any `FreqPartition Δ K` is bounded by $\frac{1}{8}
\mathrm{TV}_{[0, \pi / \Delta]}(f') \, \delta_{\max}^2$. -/
theorem abs_integral_sub_midpoint_sum_le_of_boundedVariationOn {Δ : ℝ} (hΔ : 0 < Δ)
    {K : ℕ} (P : FreqPartition Δ K) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc 0 (Real.pi / Δ), HasDerivAt f (f' x) x)
    (hf' : BoundedVariationOn f' (Set.Icc 0 (Real.pi / Δ))) :
    |(∫ ω in (0 : ℝ)..(Real.pi / Δ), f ω) - ∑ k : Fin K, P.width k * f (P.center k)| ≤
      (eVariationOn f' (Set.Icc 0 (Real.pi / Δ))).toReal * P.partitionMesh ^ 2 / 8 := by
  let I : ℕ → ℝ := fun i ↦ if hi : i ≤ K then P.grid ⟨i, Nat.lt_succ_of_le hi⟩ else Real.pi / Δ
  have hI0 : I 0 = 0 := by simp [I, P.grid_zero]
  have hIK : I K = Real.pi / Δ := by
    dsimp only [I]; split_ifs <;> first | exact P.grid_last | rfl
  have hI_val {i : ℕ} (hi : i ≤ K) : I i = P.grid ⟨i, Nat.lt_succ_of_le hi⟩ := by
    dsimp only [I]; split_ifs; rfl
  have hI_mem (i : ℕ) : I i ∈ Set.Icc 0 (Real.pi / Δ) := by
    by_cases hi : i ≤ K
    · rw [hI_val hi]; exact ⟨P.grid_nonneg _, P.grid_le_nyquist _⟩
    · dsimp only [I]; split_ifs; exact ⟨(div_pos Real.pi_pos hΔ).le, le_rfl⟩
  have hI_mono : Monotone I := fun i j hij ↦ by
    by_cases hj : j ≤ K
    · rw [hI_val (hij.trans hj), hI_val hj]; exact P.strictMono.monotone (Fin.mk_le_mk.mpr hij)
    · have hIj : I j = Real.pi / Δ := by dsimp only [I]; split_ifs; rfl
      rw [hIj]; exact (hI_mem i).2
  have hf_cont : ContinuousOn f (Set.Icc 0 (Real.pi / Δ)) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hsplit : (∫ ω in (0 : ℝ)..(Real.pi / Δ), f ω) =
      ∑ i ∈ Finset.range K, ∫ ω in (I i)..(I (i + 1)), f ω := by
    rw [← hI0, ← hIK]
    refine (intervalIntegral.sum_integral_adjacent_intervals fun i _ ↦ ?_).symm
    exact ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (hI_mono (Nat.le_succ i))]
      exact hf_cont.mono fun _ hx ↦ ⟨(hI_mem i).1.trans hx.1, hx.2.trans (hI_mem (i + 1)).2⟩)
  have hsum_eq : (∑ k : Fin K, P.width k * f (P.center k)) =
      ∑ i ∈ Finset.range K, (I (i + 1) - I i) * f ((I i + I (i + 1)) / 2) :=
    Finset.sum_bij (fun k _ ↦ (k : ℕ)) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _,
        rfl⟩)
      (fun k _ ↦ by
        rw [hI_val k.isLt.le, hI_val k.isLt, P.width_apply, P.center_eq_midpoint]; rfl)
  have hvar_sum : ∑ i ∈ Finset.range K, eVariationOn f' (Set.Icc (I i) (I (i + 1))) =
      eVariationOn f' (Set.Icc 0 (Real.pi / Δ)) := by
    rw [← hI0, ← hIK]; exact eVariationOn.sum' f' hI_mono
  have hvar_ne_top (i : ℕ) (_ : i < K) : eVariationOn f' (Set.Icc (I i) (I (i + 1))) ≠ ⊤ :=
    ne_top_of_le_ne_top hf' (eVariationOn.mono f' fun _ hx ↦
      ⟨(hI_mem i).1.trans hx.1, hx.2.trans (hI_mem (i + 1)).2⟩)
  have hbin (i : ℕ) (hi : i ∈ Finset.range K) :
      |(∫ ω in (I i)..(I (i + 1)), f ω) - (I (i + 1) - I i) * f ((I i + I (i + 1)) / 2)| ≤
        (eVariationOn f' (Set.Icc (I i) (I (i + 1)))).toReal * P.partitionMesh ^ 2 / 8 := by
    have hiK : i < K := Finset.mem_range.mp hi
    have hsub : Set.Icc (I i) (I (i + 1)) ⊆ Set.Icc 0 (Real.pi / Δ) :=
      fun _ hx ↦ ⟨(hI_mem i).1.trans hx.1, hx.2.trans (hI_mem (i + 1)).2⟩
    have h1 := abs_integral_sub_midpoint_le_of_boundedVariationOn (hI_mono (Nat.le_succ i))
      (fun x hx ↦ hderiv x (hsub hx)) (hf'.mono hsub)
    have hwidth : I (i + 1) - I i = P.width ⟨i, hiK⟩ := by
      rw [hI_val hiK.le, hI_val hiK, P.width_apply]; rfl
    have hsq : (I (i + 1) - I i) ^ 2 ≤ P.partitionMesh ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (hI_mono (Nat.le_succ i)))
        (hwidth ▸ P.width_le_partitionMesh ⟨i, hiK⟩) 2
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg) (by norm_num))
  rw [hsplit, hsum_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbin).trans_eq ?_)
  simp_rw [← Finset.sum_div, ← Finset.sum_mul]
  rw [← ENNReal.toReal_sum fun i hi ↦ hvar_ne_top i (Finset.mem_range.mp hi), hvar_sum]

/-- **Chui $O(K^{-2})$ midpoint quadrature bound on `evenFreqPartition`.** For a differentiable
function on $[0, \pi / \Delta]$ whose derivative has bounded variation, the regular midpoint
quadrature error decays at rate $O(K^{-2})$. -/
theorem abs_integral_sub_evenMidpoint_sum_le_of_boundedVariationOn {Δ : ℝ} (hΔ : 0 < Δ)
    {K : ℕ} (hK : 0 < K) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Icc 0 (Real.pi / Δ), HasDerivAt f (f' x) x)
    (hf' : BoundedVariationOn f' (Set.Icc 0 (Real.pi / Δ))) :
    |(∫ ω in (0 : ℝ)..(Real.pi / Δ), f ω) -
        ∑ k : Fin K, (Real.pi / (Δ * (K : ℝ))) * f ((evenFreqPartition hΔ hK).center k)| ≤
      (eVariationOn f' (Set.Icc 0 (Real.pi / Δ))).toReal * (Real.pi / (Δ * (K : ℝ))) ^ 2 / 8 := by
  have h := abs_integral_sub_midpoint_sum_le_of_boundedVariationOn hΔ
    (evenFreqPartition hΔ hK) hderiv hf'
  simp_rw [evenFreqPartition_width hΔ hK, partitionMesh_evenFreqPartition hΔ hK] at h; exact h

end QuadratureErrorBounds

end Papers.arxiv_2312_13643
