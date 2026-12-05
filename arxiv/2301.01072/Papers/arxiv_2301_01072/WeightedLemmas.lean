module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.Caccioppoli

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Fractional Power Domination, Integration by Parts, and Weighted Young Bounds

Section 4 (`Lemma 4.2`) of Bildhauer & Fuchs (`arXiv:2301.01072v1`):
fractional power domination under polynomial growth, together with $W^{1,2}_0(V)$ integration by
parts, polynomial-to-$\Gamma^{s/2}$ domination, weighted Young absorption, and the pointwise
absorbed integrand bound for Proposition 4.1 (`starting_inequality_pointwise`).

## Main declarations

* `Papers.arxiv_2301_01072.poly_weight_rpow_bound`: Lemma 4.2.
* `Papers.arxiv_2301_01072.poly_weight_rpow_bound_real`: one-dimensional Lemma 4.2.
* `Papers.arxiv_2301_01072.setIntegral_gradient_mul_eq_neg_of_mem_w1p0`: $W^{1,2}_0(V)$
  integration by parts.
* `Papers.arxiv_2301_01072.exists_le_mul_gammaWeight_rpow_of_poly`: polynomial growth domination
  by $C \Gamma^{s/2}(|t|)$.
* `Papers.arxiv_2301_01072.weighted_young_rpow`: weighted Young inequality with exponent
  $\rho > 1$.
* `Papers.arxiv_2301_01072.starting_inequality_pointwise`: pointwise absorbed bound for
  Proposition 4.1.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 4 (`Lemma \label{proof lem 2}`, `(\ref{proof 2})`–`(\ref{proof 6})`):
    `poly_weight_rpow_bound`, `poly_weight_rpow_bound_real`, `starting_inequality_pointwise`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

/-! ### Lemma 4.2: Fractional power bound under polynomial growth -/

section Lemma42

/-- **Lemma 4.2: Fractional power domination under polynomial growth.**
For functions $\varphi : W \to \mathbb{R}$ and $\psi : W \to [0, \infty)$ on a seminormed group $W$
satisfying $\psi(X) \le c_1 \Gamma^\tau(\|X\|)$ for some $c_1 > 0, \tau > 0$ and
$\varphi(X) \le c_2 \Gamma^{-\varepsilon}(\|X\|)\psi(X)$ for some $c_2 > 0, \varepsilon > 0$,
there exist $\rho > 1$ and $C > 0$ such that
$$\varphi(X) \le [\psi(X)]^{1/\rho} + C \qquad \text{for all } X \in W.$$ -/
theorem poly_weight_rpow_bound {W : Type*} [SeminormedAddCommGroup W]
    {φ ψ : W → ℝ} (hψ0 : ∀ X, 0 ≤ ψ X)
    {c1 τ : ℝ} (hc1 : 0 < c1) (hτ : 0 < τ)
    (hψ_poly : ∀ X, ψ X ≤ c1 * gammaWeight ‖X‖ ^ τ)
    {c2 ε : ℝ} (hc2 : 0 < c2) (hε : 0 < ε)
    (hφ_bound : ∀ X, φ X ≤ c2 * gammaWeight ‖X‖ ^ (-ε) * ψ X) :
    ∃ ρ > (1 : ℝ), ∃ C > (0 : ℝ), ∀ X, φ X ≤ ψ X ^ (1 / ρ) + C := by
  let ε0 : ℝ := min ε (τ / 2)
  have hε0_pos : 0 < ε0 := lt_min hε (half_pos hτ)
  have hε0_le_ε : ε0 ≤ ε := min_le_left _ _
  have hε0_lt_τ : ε0 < τ := (min_le_right _ _).trans_lt (half_lt_self hτ)
  let δ : ℝ := ε0 / τ
  have hδ_pos : 0 < δ := div_pos hε0_pos hτ
  have hδ_lt1 : δ < 1 := (div_lt_one hτ).mpr hε0_lt_τ
  let ρ : ℝ := 2 / (2 - δ)
  have h2mδ : 1 < 2 - δ := by linarith
  have hρ_gt1 : 1 < ρ := (one_lt_div (by linarith)).mpr (by linarith)
  have hinv_ρ : 1 / ρ = 1 - δ / 2 := by
    dsimp [ρ]
    field_simp [show 2 - δ ≠ 0 by linarith]
  let C0 : ℝ := max (c2 * (1 + c1 ^ δ)) 1
  have hC0_ge1 : 1 ≤ C0 := le_max_right _ _
  have hC0_pos : 0 < C0 := zero_lt_one.trans_le hC0_ge1
  let expC : ℝ := (2 - δ) / δ
  have hexpC_gt1 : 1 < expC := (one_lt_div hδ_pos).mpr (by linarith)
  let C : ℝ := C0 ^ expC
  have hC_ge_C0 : C0 ≤ C := by
    conv_lhs => rw [← Real.rpow_one C0]
    exact Real.rpow_le_rpow_of_exponent_le hC0_ge1 hexpC_gt1.le
  have hC_pos : 0 < C := lt_of_lt_of_le hC0_pos hC_ge_C0
  refine ⟨ρ, hρ_gt1, C, hC_pos, fun X ↦ ?_⟩
  have hψX0 : 0 ≤ ψ X := hψ0 X
  have hgam_ge1 : 1 ≤ gammaWeight ‖X‖ := one_le_gammaWeight ‖X‖
  have hgam_pos : 0 < gammaWeight ‖X‖ := gammaWeight_pos ‖X‖
  have hgam_ε0_ge1 : 1 ≤ gammaWeight ‖X‖ ^ ε0 := one_le_gammaWeight_rpow hε0_pos.le ‖X‖
  have hψδ_le : ψ X ^ δ ≤ c1 ^ δ * gammaWeight ‖X‖ ^ ε0 := by
    calc
      ψ X ^ δ ≤ (c1 * gammaWeight ‖X‖ ^ τ) ^ δ :=
          Real.rpow_le_rpow hψX0 (hψ_poly X) hδ_pos.le
      _ = c1 ^ δ * (gammaWeight ‖X‖ ^ τ) ^ δ :=
          Real.mul_rpow hc1.le (gammaWeight_rpow_pos τ ‖X‖).le
      _ = c1 ^ δ * gammaWeight ‖X‖ ^ ε0 := by
          rw [← Real.rpow_mul hgam_pos.le]
          congr 2
          dsimp [δ]
          field_simp [hτ.ne']
  have h1pψ : 1 + ψ X ^ δ ≤ (1 + c1 ^ δ) * gammaWeight ‖X‖ ^ ε0 := by
    calc
      1 + ψ X ^ δ ≤ gammaWeight ‖X‖ ^ ε0 + c1 ^ δ * gammaWeight ‖X‖ ^ ε0 :=
          add_le_add hgam_ε0_ge1 hψδ_le
      _ = (1 + c1 ^ δ) * gammaWeight ‖X‖ ^ ε0 := by ring
  have h1pψ_pos : 0 < 1 + ψ X ^ δ := by
    linarith [Real.rpow_nonneg hψX0 δ]
  have hgam_neg_le : gammaWeight ‖X‖ ^ (-ε) ≤ (1 + c1 ^ δ) * (1 + ψ X ^ δ)⁻¹ := by
    have h1 : gammaWeight ‖X‖ ^ (-ε) ≤ gammaWeight ‖X‖ ^ (-ε0) :=
      gammaWeight_rpow_le_gammaWeight_rpow (neg_le_neg hε0_le_ε) ‖X‖
    have h2 : gammaWeight ‖X‖ ^ (-ε0) = (gammaWeight ‖X‖ ^ ε0)⁻¹ :=
      Real.rpow_neg hgam_pos.le ε0
    have h3 : (gammaWeight ‖X‖ ^ ε0)⁻¹ ≤ (1 + c1 ^ δ) * (1 + ψ X ^ δ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (gammaWeight_rpow_pos ε0 ‖X‖)]
      have hmul : (1 + c1 ^ δ) * (1 + ψ X ^ δ)⁻¹ * gammaWeight ‖X‖ ^ ε0 =
          ((1 + c1 ^ δ) * gammaWeight ‖X‖ ^ ε0) * (1 + ψ X ^ δ)⁻¹ := by ring
      rw [hmul, ← div_eq_mul_inv, one_le_div h1pψ_pos]
      exact h1pψ
    exact h1.trans (h2.symm ▸ h3)
  have hφ_C0 : φ X ≤ C0 * (1 + ψ X ^ δ)⁻¹ * ψ X := by
    calc
      φ X ≤ c2 * gammaWeight ‖X‖ ^ (-ε) * ψ X := hφ_bound X
      _ ≤ c2 * ((1 + c1 ^ δ) * (1 + ψ X ^ δ)⁻¹) * ψ X :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgam_neg_le hc2.le) hψX0
      _ = (c2 * (1 + c1 ^ δ)) * (1 + ψ X ^ δ)⁻¹ * ψ X := by ring
      _ ≤ C0 * (1 + ψ X ^ δ)⁻¹ * ψ X :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr h1pψ_pos.le)) hψX0
  by_cases hψ1 : ψ X ≤ 1
  · have hinv_le1 : (1 + ψ X ^ δ)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ h1pψ_pos]
      linarith [Real.rpow_nonneg hψX0 δ]
    have hφ_le_C0 : φ X ≤ C0 := by
      calc
        φ X ≤ C0 * (1 + ψ X ^ δ)⁻¹ * ψ X := hφ_C0
        _ ≤ C0 * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv_le1 hC0_pos.le)
              hψ1 hψX0 (by positivity)
        _ = C0 := by ring
    exact hφ_le_C0.trans (hC_ge_C0.trans (le_add_of_nonneg_left (Real.rpow_nonneg hψX0 _)))
  · push Not at hψ1
    have hψ_pos : 0 < ψ X := zero_lt_one.trans hψ1
    have hinv_le_ψ : (1 + ψ X ^ δ)⁻¹ ≤ ψ X ^ (-δ) := by
      rw [Real.rpow_neg hψX0, inv_le_inv₀ h1pψ_pos (Real.rpow_pos_of_pos hψ_pos δ)]
      linarith
    have hφ_le_rpow : φ X ≤ C0 * ψ X ^ (1 - δ) := by
      calc
        φ X ≤ C0 * (1 + ψ X ^ δ)⁻¹ * ψ X := hφ_C0
        _ ≤ C0 * ψ X ^ (-δ) * ψ X :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_le_ψ hC0_pos.le) hψX0
        _ = C0 * (ψ X ^ (-δ) * ψ X ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = C0 * ψ X ^ (1 - δ) := by
            rw [← Real.rpow_add hψ_pos]
            congr 2; ring
    by_cases hbranch : C0 ≤ ψ X ^ (δ / 2)
    · have hmain : C0 * ψ X ^ (1 - δ) ≤ ψ X ^ (1 / ρ) := by
        calc
          C0 * ψ X ^ (1 - δ) ≤ ψ X ^ (δ / 2) * ψ X ^ (1 - δ) :=
              mul_le_mul_of_nonneg_right hbranch (Real.rpow_nonneg hψX0 _)
          _ = ψ X ^ (δ / 2 + (1 - δ)) := (Real.rpow_add hψ_pos _ _).symm
          _ = ψ X ^ (1 / ρ) := by rw [hinv_ρ]; congr 1; ring
      exact hφ_le_rpow.trans (hmain.trans (le_add_of_nonneg_right hC_pos.le))
    · push Not at hbranch
      have hψ_rpow_le : ψ X ^ (1 - δ) ≤ C0 ^ (2 * (1 - δ) / δ) := by
        have h1 : ψ X ^ (1 - δ) = (ψ X ^ (δ / 2)) ^ (2 * (1 - δ) / δ) := by
          rw [← Real.rpow_mul hψX0]
          congr 1
          field_simp [hδ_pos.ne']
        rw [h1]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hψX0 _) hbranch.le
          (div_nonneg (mul_nonneg zero_le_two (by linarith)) hδ_pos.le)
      have hmain : C0 * ψ X ^ (1 - δ) ≤ C := by
        calc
          C0 * ψ X ^ (1 - δ) ≤ C0 * C0 ^ (2 * (1 - δ) / δ) :=
              mul_le_mul_of_nonneg_left hψ_rpow_le hC0_pos.le
          _ = C0 ^ (1 : ℝ) * C0 ^ (2 * (1 - δ) / δ) := by rw [Real.rpow_one]
          _ = C0 ^ (1 + 2 * (1 - δ) / δ) := (Real.rpow_add hC0_pos _ _).symm
          _ = C := by
              dsimp [C, expC]
              congr 1
              field_simp [hδ_pos.ne']
              ring
      exact hφ_le_rpow.trans (hmain.trans (le_add_of_nonneg_left (Real.rpow_nonneg hψX0 _)))

/-- One-dimensional specialization of `poly_weight_rpow_bound` on `ℝ` (where `‖t‖ = |t|`). -/
theorem poly_weight_rpow_bound_real {φ ψ : ℝ → ℝ} (hψ0 : ∀ t, 0 ≤ ψ t)
    {c1 τ : ℝ} (hc1 : 0 < c1) (hτ : 0 < τ)
    (hψ_poly : ∀ t, ψ t ≤ c1 * gammaWeight |t| ^ τ)
    {c2 ε : ℝ} (hc2 : 0 < c2) (hε : 0 < ε)
    (hφ_bound : ∀ t, φ t ≤ c2 * gammaWeight |t| ^ (-ε) * ψ t) :
    ∃ ρ > (1 : ℝ), ∃ C > (0 : ℝ), ∀ t, φ t ≤ ψ t ^ (1 / ρ) + C := by
  simpa only [Real.norm_eq_abs] using
    poly_weight_rpow_bound hψ0 hc1 hτ (fun t ↦ by simpa [Real.norm_eq_abs] using hψ_poly t)
      hc2 hε (fun t ↦ by simpa [Real.norm_eq_abs] using hφ_bound t)

end Lemma42

/-! ### Auxiliary helpers for integration by parts and Young absorption -/

section Helpers

private lemma continuous_piLp_apply {n : ℕ} (j : Fin n) :
    Continuous (fun Z : EuclideanSpace ℝ (Fin n) ↦ Z j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).continuous

private lemma abs_le_norm_piLp {n : ℕ} (Z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |Z j| ≤ ‖Z‖ := by
  have h : ‖Z j‖ ≤ ‖Z‖ := PiLp.norm_apply_le Z j
  rwa [Real.norm_eq_abs] at h

private lemma setIntegral_finset_sum_helper {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} (u : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ u, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ u, f i x) s μ ∧
      (∫ x in s, ∑ i ∈ u, f i x ∂μ) = ∑ i ∈ u, ∫ x in s, f i x ∂μ := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp⟩
    simp
  | @insert a s' ha ih =>
    obtain ⟨hint_s', hsum_s'⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s')
    refine ⟨?_, ?_⟩
    · have hadd : (fun x ↦ ∑ i ∈ insert a s', f i x) = f a + fun x ↦ ∑ i ∈ s', f i x := by
        ext x; simp [Finset.sum_insert ha]
      rw [hadd]
      exact ha_int.add hint_s'
    · simp only [Finset.sum_insert ha]
      rw [integral_add ha_int hint_s', hsum_s']

private lemma memLp_two_integrable_norm_mul {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : α → E} {g : α → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := by
  refine (hf.norm.integrable_sq.add hg.norm.integrable_sq).mono'
    (hf.norm.aestronglyMeasurable.mul hg.norm.aestronglyMeasurable) ?_
  filter_upwards with x
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private lemma lp_two_integral_norm_mul_le {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (f : Lp E 2 μ) (g : Lp F 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖f‖ * ‖g‖ := by
  let f' : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x ↦ ‖f x‖)
  let g' : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have hf'_norm : ‖f'‖ = ‖f‖ := by
    rw [Lp.norm_toLp (fun x ↦ ‖f x‖) (Lp.memLp f).norm,
      eLpNorm_norm (f : α → E) (Lp.aestronglyMeasurable f), ← Lp.norm_def]
  have hg'_norm : ‖g'‖ = ‖g‖ := by
    rw [Lp.norm_toLp (fun x ↦ ‖g x‖) (Lp.memLp g).norm,
      eLpNorm_norm (g : α → F) (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  have hint_eq : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) = ⟪f', g'⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint_eq, ← hf'_norm, ← hg'_norm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm f' g')

private lemma exists_contDiff_with_bounded_deriv_eq_on_Icc {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ G' : ℝ → ℝ, ∃ N : ℝ≥0, ContDiff ℝ 1 G' ∧ (∀ t, ‖deriv G' t‖₊ ≤ N) ∧
      (∀ t ∈ Icc (-M) M, G' t = G t) ∧ (∀ t ∈ Icc (-M) M, deriv G' t = deriv G t) := by
  obtain ⟨k, hk, hk_id, hk_supp, _⟩ :=
    TauCeti.exists_contDiff_cutoff_id (r := M + 1) (R := M + 2) (by linarith) (by linarith)
  let G' : ℝ → ℝ := G ∘ k
  have hG'_c2 : ContDiff ℝ 2 G' := hG.comp (hk.of_le (by simp))
  have hG'_c1 : ContDiff ℝ 1 G' := hG'_c2.of_le (by simp)
  have hderiv_cont : Continuous (deriv G') := hG'_c1.continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(M + 2)) (b := M + 2)).exists_bound_of_continuousOn
    hderiv_cont.continuousOn
  let N : ℝ := max B 0
  have hN0 : 0 ≤ N := le_max_right _ _
  refine ⟨G', ⟨N, hN0⟩, hG'_c1, fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · change ‖deriv G' t‖ ≤ N
    by_cases htI : t ∈ Icc (-(M + 2)) (M + 2)
    · exact (hB t htI).trans (le_max_left _ _)
    · rw [mem_Icc, not_and_or, not_le, not_le] at htI
      have hlt : M + 2 < |t| := by
        rcases htI with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : G' =ᶠ[𝓝 t] fun _ ↦ G 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hlt] with s hs
        simp [G', hk_supp s hs.le]
      simp [hev.deriv_eq, hN0]
  · have habs : |t| ≤ M + 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    simp [G', hk_id t habs]
  · have hev : G' =ᶠ[𝓝 t] G := by
      filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -(M + 1) < t)
        (by linarith [ht.2] : t < M + 1)] with s hs
      have habs : |s| ≤ M + 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      simp [G', hk_id s habs]
    exact hev.deriv_eq

/-- Integration by parts $\int_V \partial_i u_2 \, \psi\,dx = -\int_V u_2 \, \partial_i \psi\,dx$
for $u_2 \in W^{1,2}(V)$ and $\psi \in W^{1,2}_0(V)$. -/
theorem setIntegral_gradient_mul_eq_neg_of_mem_w1p0 {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin n))} (u2 : W1p volume V 2) (i : Fin n)
    {ψ : W1p volume V 2} (hψ : ψ ∈ w1p0Submodule volume V 2) :
    (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))), W1p.gradient u2 x i * W1p.value ψ x) =
      -(∫ x in (V : Set (EuclideanSpace ℝ (Fin n))), W1p.value u2 x * W1p.gradient ψ x i) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  have hint1 : ∀ w : W1p volume V 2,
      IntegrableOn (fun x ↦ W1p.gradient u2 x i * W1p.value w x) Vs volume := fun w ↦ by
    refine (memLp_two_integrable_norm_mul (Lp.memLp (W1p.gradient u2))
      (Lp.memLp (W1p.value w))).mono'
      (((continuous_piLp_apply i).measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (W1p.gradient u2)).aemeasurable).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (W1p.value w))) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le_norm_piLp (W1p.gradient u2 x) i) (abs_nonneg _)
  have hint2 : ∀ w : W1p volume V 2,
      IntegrableOn (fun x ↦ W1p.value u2 x * W1p.gradient w x i) Vs volume := fun w ↦ by
    refine (memLp_two_integrable_norm_mul (Lp.memLp (W1p.value u2))
      (Lp.memLp (W1p.gradient w))).mono'
      ((Lp.aestronglyMeasurable (W1p.value u2)).mul
        ((continuous_piLp_apply i).measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (W1p.gradient w)).aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_le_norm_piLp (W1p.gradient w x) i) (abs_nonneg _)
  let L1_add : W1p volume V 2 →+ ℝ :=
    { toFun := fun w ↦ ∫ x in Vs, W1p.gradient u2 x i * W1p.value w x
      map_zero' := by
        have h0 : W1p.value (0 : W1p volume V 2) = 0 := by simp only [← W1p.valueL_apply, map_zero]
        have hae : (fun x ↦ W1p.gradient u2 x i * W1p.value (0 : W1p volume V 2) x) =ᵐ[
            volume.restrict Vs] fun _ ↦ (0 : ℝ) := by
          rw [h0]
          filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Vs)] with x hx
          rw [hx, Pi.zero_apply, mul_zero]
        rw [integral_congr_ae hae, integral_zero]
      map_add' := fun w₁ w₂ ↦ by
        have hlin : W1p.value (w₁ + w₂) = W1p.value w₁ + W1p.value w₂ := by
          simp only [← W1p.valueL_apply, map_add]
        have hae : (fun x ↦ W1p.gradient u2 x i * W1p.value (w₁ + w₂) x) =ᵐ[volume.restrict Vs]
            fun x ↦ W1p.gradient u2 x i * W1p.value w₁ x +
              W1p.gradient u2 x i * W1p.value w₂ x := by
          rw [hlin]
          filter_upwards [Lp.coeFn_add (μ := volume.restrict Vs)
            (W1p.value w₁) (W1p.value w₂)] with x hx
          rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (hint1 w₁) (hint1 w₂)] }
  let L1 : W1p volume V 2 →L[ℝ] ℝ :=
    { toAddHom := L1_add.toAddHom
      map_smul' := fun c w ↦ by
        change (∫ x in Vs, W1p.gradient u2 x i * W1p.value (c • w) x) =
          (RingHom.id ℝ) c • ∫ x in Vs, W1p.gradient u2 x i * W1p.value w x
        have hlin : W1p.value (c • w) = c • W1p.value w := by
          simp only [← W1p.valueL_apply, map_smul]
        have hae : (fun x ↦ W1p.gradient u2 x i * W1p.value (c • w) x) =ᵐ[volume.restrict Vs]
            fun x ↦ c • (W1p.gradient u2 x i * W1p.value w x) := by
          rw [hlin]
          filter_upwards [Lp.coeFn_smul (μ := volume.restrict Vs) c (W1p.value w)] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_smul, RingHom.id_apply]
      cont := by
        refine AddMonoidHomClass.continuous_of_bound L1_add ‖W1p.gradient u2‖ fun w ↦ ?_
        change ‖∫ x in Vs, W1p.gradient u2 x i * W1p.value w x‖ ≤ ‖W1p.gradient u2‖ * ‖w‖
        calc
          ‖∫ x in Vs, W1p.gradient u2 x i * W1p.value w x‖
            ≤ ∫ x in Vs, ‖W1p.gradient u2 x i * W1p.value w x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x in Vs, ‖W1p.gradient u2 x‖ * ‖W1p.value w x‖ := by
                refine integral_mono_ae (hint1 w).norm
                  (memLp_two_integrable_norm_mul (Lp.memLp (W1p.gradient u2))
                    (Lp.memLp (W1p.value w))) ?_
                filter_upwards with x
                rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (abs_le_norm_piLp (W1p.gradient u2 x) i)
                  (abs_nonneg _)
          _ ≤ ‖W1p.gradient u2‖ * ‖W1p.value w‖ :=
                lp_two_integral_norm_mul_le (W1p.gradient u2) (W1p.value w)
          _ ≤ ‖W1p.gradient u2‖ * ‖w‖ :=
                mul_le_mul_of_nonneg_left (W1p.norm_value_le w) (norm_nonneg _) }
  let L2_add : W1p volume V 2 →+ ℝ :=
    { toFun := fun w ↦ ∫ x in Vs, W1p.value u2 x * W1p.gradient w x i
      map_zero' := by
        have h0 : W1p.gradient (0 : W1p volume V 2) = 0 := by
          simp only [← W1p.gradientL_apply, map_zero]
        have hae : (fun x ↦ W1p.value u2 x * W1p.gradient (0 : W1p volume V 2) x i) =ᵐ[
            volume.restrict Vs] fun _ ↦ (0 : ℝ) := by
          rw [h0]
          filter_upwards [Lp.coeFn_zero E 2 (volume.restrict Vs)] with x hx
          rw [hx, Pi.zero_apply, PiLp.zero_apply, mul_zero]
        rw [integral_congr_ae hae, integral_zero]
      map_add' := fun w₁ w₂ ↦ by
        have hlin : W1p.gradient (w₁ + w₂) = W1p.gradient w₁ + W1p.gradient w₂ := by
          simp only [← W1p.gradientL_apply, map_add]
        have hae : (fun x ↦ W1p.value u2 x * W1p.gradient (w₁ + w₂) x i) =ᵐ[volume.restrict Vs]
            fun x ↦ W1p.value u2 x * W1p.gradient w₁ x i +
              W1p.value u2 x * W1p.gradient w₂ x i := by
          rw [hlin]
          filter_upwards [Lp.coeFn_add (μ := volume.restrict Vs)
            (W1p.gradient w₁) (W1p.gradient w₂)] with x hx
          rw [hx, Pi.add_apply, PiLp.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (hint2 w₁) (hint2 w₂)] }
  let L2 : W1p volume V 2 →L[ℝ] ℝ :=
    { toAddHom := L2_add.toAddHom
      map_smul' := fun c w ↦ by
        change (∫ x in Vs, W1p.value u2 x * W1p.gradient (c • w) x i) =
          (RingHom.id ℝ) c • ∫ x in Vs, W1p.value u2 x * W1p.gradient w x i
        have hlin : W1p.gradient (c • w) = c • W1p.gradient w := by
          simp only [← W1p.gradientL_apply, map_smul]
        have hae : (fun x ↦ W1p.value u2 x * W1p.gradient (c • w) x i) =ᵐ[volume.restrict Vs]
            fun x ↦ c • (W1p.value u2 x * W1p.gradient w x i) := by
          rw [hlin]
          filter_upwards [Lp.coeFn_smul (μ := volume.restrict Vs) c (W1p.gradient w)] with x hx
          rw [hx, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_smul, RingHom.id_apply]
      cont := by
        refine AddMonoidHomClass.continuous_of_bound L2_add ‖W1p.value u2‖ fun w ↦ ?_
        change ‖∫ x in Vs, W1p.value u2 x * W1p.gradient w x i‖ ≤ ‖W1p.value u2‖ * ‖w‖
        calc
          ‖∫ x in Vs, W1p.value u2 x * W1p.gradient w x i‖
            ≤ ∫ x in Vs, ‖W1p.value u2 x * W1p.gradient w x i‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x in Vs, ‖W1p.value u2 x‖ * ‖W1p.gradient w x‖ := by
                refine integral_mono_ae (hint2 w).norm
                  (memLp_two_integrable_norm_mul (Lp.memLp (W1p.value u2))
                    (Lp.memLp (W1p.gradient w))) ?_
                filter_upwards with x
                rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (abs_le_norm_piLp (W1p.gradient w x) i)
                  (abs_nonneg _)
          _ ≤ ‖W1p.value u2‖ * ‖W1p.gradient w‖ :=
                lp_two_integral_norm_mul_le (W1p.value u2) (W1p.gradient w)
          _ ≤ ‖W1p.value u2‖ * ‖w‖ :=
                mul_le_mul_of_nonneg_left (W1p.norm_gradient_le w) (norm_nonneg _) }
  have hclosed : IsClosed {w : W1p volume V 2 | L1 w = -L2 w} :=
    isClosed_eq L1.continuous L2.continuous.neg
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hψ
  change L1 (W1p.ofTestFunctionₗ volume V 2 φ) = -L2 (W1p.ofTestFunctionₗ volume V 2 φ)
  let ei : E := EuclideanSpace.single i 1
  have hweak : HasWeakLineDerivOn volume V (W1p.value u2)
      (fun x ↦ innerSL ℝ (W1p.gradient u2 x) ei) ei :=
    (W1p.hasWeakFDerivOn u2).hasWeakLineDerivOn ei
  have hl1 : L1 (W1p.ofTestFunctionₗ volume V 2 φ) =
      ∫ x in Vs, (φ : E → ℝ) x * innerSL ℝ (W1p.gradient u2 x) ei := by
    change (∫ x in Vs, W1p.gradient u2 x i * W1p.value (W1p.ofTestFunctionₗ volume V 2 φ) x) = _
    rw [W1p.value_ofTestFunctionₗ]
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [hx, innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp [mul_comm]
  have hl2 : L2 (W1p.ofTestFunctionₗ volume V 2 φ) =
      ∫ x in Vs, lineDeriv ℝ (φ : E → ℝ) x ei * W1p.value u2 x := by
    change (∫ x in Vs, W1p.value u2 x * W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x i) = _
    rw [W1p.gradient_ofTestFunctionₗ]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [hx, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp [mul_comm]
  have h_compl1 : ∀ x ∉ Vs, φ x * (innerSL ℝ (W1p.gradient u2 x)) ei = 0 := fun x hx ↦ by
    have h0 : (φ : E → ℝ) x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hx (φ.tsupport_subset hmem)).self_of_nhds
    simp [h0]
  have h_compl2 : ∀ x ∉ Vs, lineDeriv ℝ (φ : E → ℝ) x ei * W1p.value u2 x = 0 := fun x hx ↦ by
    have hev : (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hx (φ.tsupport_subset hmem)
    have hld : lineDeriv ℝ (φ : E → ℝ) x ei = 0 := by
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, hev.fderiv_eq]
      simp
    simp [hld]
  have hweak_φ := (hasWeakLineDerivOn_iff_testFunction.mp hweak).2.2.2 φ
  simp only [smul_eq_mul] at hweak_φ
  rw [hl1, hl2, setIntegral_eq_integral_of_forall_compl_eq_zero h_compl1,
    setIntegral_eq_integral_of_forall_compl_eq_zero h_compl2, hweak_φ, neg_neg]

/-- Global polynomial bound `f t ≤ C * gammaWeight |t| ^ (s / 2)` for a nonnegative continuous
function with polynomial growth for `|t| ≥ T`. -/
theorem exists_le_mul_gammaWeight_rpow_of_poly {f : ℝ → ℝ}
    (hf0 : ∀ t, 0 ≤ f t) (hf_cont : Continuous f)
    {s c T : ℝ} (hs : 0 < s) (hc : 0 < c) (hT : 0 < T)
    (hpoly : ∀ t, T ≤ |t| → f t ≤ c * |t| ^ s) :
    ∃ C > (0 : ℝ), ∀ t, f t ≤ C * gammaWeight |t| ^ (s / 2) := by
  let _ := hc
  let _ := hT
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  let C : ℝ := max (max M0 c) 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C, hC, fun t ↦ ?_⟩
  by_cases ht : |t| < T
  · have ht_mem : t ∈ Icc (-T) T := abs_le.mp ht.le
    have h1 : f t ≤ M0 := by
      have := hM0 t ht_mem
      rwa [Real.norm_of_nonneg (hf0 t)] at this
    calc
      f t ≤ M0 := h1
      _ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * gammaWeight |t| ^ (s / 2) :=
          mul_le_mul_of_nonneg_left
            (one_le_gammaWeight_rpow (div_nonneg hs.le zero_le_two) |t|) hC.le
  · push Not at ht
    have hrpow : |t| ^ s ≤ gammaWeight |t| ^ (s / 2) := by
      have h1 : (|t| ^ 2) ^ (s / 2) = |t| ^ s := by
        rw [← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
        congr 1; ring
      rw [← h1]
      refine Real.rpow_le_rpow (sq_nonneg _) ?_ (div_nonneg hs.le zero_le_two)
      rw [gammaWeight_abs, sq_abs]
      exact sq_le_gammaWeight t
    calc
      f t ≤ c * |t| ^ s := hpoly t ht
      _ ≤ C * gammaWeight |t| ^ (s / 2) :=
          mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
            hrpow (Real.rpow_nonneg (abs_nonneg t) _) hC.le

/-- Young's inequality with $\varepsilon$-weight for exponents $\rho > 1$ and
$\rho^* = \rho / (\rho - 1)$: for $A \ge 0$, $B \ge 0$, and $\varepsilon > 0$,
$$A^{1/\rho} B \le \varepsilon A + \varepsilon^{-1/(\rho - 1)} B^{\rho / (\rho - 1)}.$$ -/
theorem weighted_young_rpow {ρ A B ε : ℝ} (hρ : 1 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hε : 0 < ε) :
    A ^ (1 / ρ) * B ≤ ε * A + ε ^ (-(1 / (ρ - 1))) * B ^ (ρ / (ρ - 1)) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρm1 : 0 < ρ - 1 := sub_pos.mpr hρ
  let ρs : ℝ := ρ / (ρ - 1)
  have hρs_pos : 0 < ρs := div_pos hρ_pos hρm1
  let w1 : ℝ := 1 / ρ
  let w2 : ℝ := 1 / ρs
  have hw1 : 0 ≤ w1 := div_nonneg zero_le_one hρ_pos.le
  have hw2 : 0 ≤ w2 := div_nonneg zero_le_one hρs_pos.le
  have hw12 : w1 + w2 = 1 := by
    dsimp [w1, w2, ρs]
    field_simp [hρ_pos.ne', hρm1.ne']
    ring
  let X : ℝ := ε * A
  let Y : ℝ := ε ^ (-(1 / (ρ - 1))) * B ^ ρs
  have hX : 0 ≤ X := mul_nonneg hε.le hA
  have hY : 0 ≤ Y := mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hB _)
  have hgeom := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hX hY hw12
  have hprod : X ^ w1 * Y ^ w2 = A ^ (1 / ρ) * B := by
    dsimp [X, Y, w1, w2]
    rw [Real.mul_rpow hε.le hA, Real.mul_rpow (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hB _),
      ← Real.rpow_mul hε.le, ← Real.rpow_mul hB]
    have he1 : -(1 / (ρ - 1)) * (1 / ρs) = -(1 / ρ) := by
      dsimp [ρs]
      field_simp [hρ_pos.ne', hρm1.ne']
    have he2 : ρs * (1 / ρs) = 1 := mul_one_div_cancel hρs_pos.ne'
    rw [he1, he2, Real.rpow_one]
    have hε_cancel : ε ^ (1 / ρ) * ε ^ (-(1 / ρ)) = 1 := by
      rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
    calc
      ε ^ (1 / ρ) * A ^ (1 / ρ) * (ε ^ (-(1 / ρ)) * B)
        = (ε ^ (1 / ρ) * ε ^ (-(1 / ρ))) * (A ^ (1 / ρ) * B) := by ring
      _ = A ^ (1 / ρ) * B := by rw [hε_cancel, one_mul]
  rw [hprod] at hgeom
  calc
    A ^ (1 / ρ) * B ≤ w1 * X + w2 * Y := hgeom
    _ ≤ 1 * X + 1 * Y := by
          gcongr
          · exact (div_le_one hρ_pos).mpr hρ.le
          · dsimp [w2, ρs]
            rw [one_div_div]
            exact (div_le_one hρ_pos).mpr (by linarith)
    _ = ε * A + ε ^ (-(1 / (ρ - 1))) * B ^ ρs := by ring

end Helpers

/-! ### Proposition 4.1: Starting inequality via integration by parts -/

section Proposition41

/-- Pointwise absorbed bound for the integration-by-parts integrand in Proposition 4.1. -/
theorem starting_inequality_pointwise
    {fi : ℝ → ℝ} (hfi0 : ∀ s, 0 ≤ fi s)
    {γ ρ C42 Mu0 cη r : ℝ} (hρ : 1 < ρ) (hC42 : 0 ≤ C42)
    (hMu0 : 0 ≤ Mu0) (hcη : 0 ≤ cη) (hr : 0 < r)
    {k : ℕ} (hk2 : 2 ≤ k) (hk_rho : ρ / (ρ - 1) ≤ (k : ℝ) - 1)
    (hlem42 : ∀ s, fi s * gammaWeight |s| ^ γ ≤
      (fi s * gammaWeight |s| ^ (1 + γ)) ^ (1 / ρ) + C42)
    (hH_deriv_bound : ∀ s,
      |deriv (fun z ↦ z * fi z * gammaWeight z ^ γ) s| ≤
        (1 + 2 * |γ|) * fi s * gammaWeight |s| ^ γ +
          |deriv fi s| * gammaWeight |s| ^ ((1 : ℝ) / 2 + γ))
    {t u_x di_x η_x gη_x : ℝ}
    (hu_le : |u_x| ≤ Mu0) (hη0 : 0 ≤ η_x) (hη1 : η_x ≤ 1) (hgη_le : |gη_x| ≤ cη / r) :
    let H : ℝ → ℝ := fun z ↦ z * fi z * gammaWeight z ^ γ
    let B : ℝ := Mu0 * (2 * (k : ℝ)) * (cη / r)
    let K : ℝ := B ^ 2 + 1
    let ρs : ℝ := ρ / (ρ - 1)
    let C_const : ℝ := (1 / 4 : ℝ) ^ (-(1 / (ρ - 1))) * K ^ ρs + K * C42
    |u_x * (η_x ^ (2 * k) * deriv H t * di_x +
      H t * (2 * (k : ℝ) * η_x ^ (2 * k - 1) * gη_x))| +
    fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k) ≤
      (1 / 2 : ℝ) * (fi t * gammaWeight |t| ^ (1 + γ) * η_x ^ (2 * k)) +
      (Mu0 * (1 + 2 * |γ|)) * (|di_x| * gammaWeight |t| ^ γ * fi t * η_x ^ (2 * k)) +
      Mu0 * (|di_x| * |deriv fi t| * gammaWeight |t| ^ ((1 : ℝ) / 2 + γ) * η_x ^ (2 * k)) +
      C_const := by
  intro H B K ρs C_const
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρm1 : 0 < ρ - 1 := sub_pos.mpr hρ
  have hρs_pos : 0 < ρs := div_pos hρ_pos hρm1
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [sq_nonneg B]
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hC_const_nn : 0 ≤ C_const := by dsimp [C_const]; positivity
  let ψ : ℝ → ℝ := fun s ↦ fi s * gammaWeight |s| ^ (1 + γ)
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s ↦ mul_nonneg (hfi0 s) (gammaWeight_rpow_pos _ _).le
  have hH_abs : |H t| = |t| * fi t * gammaWeight |t| ^ γ := by
    dsimp [H]
    rw [abs_mul, abs_mul, abs_of_nonneg (hfi0 t),
      abs_of_nonneg (gammaWeight_rpow_pos γ t).le, gammaWeight_abs]
  have h1 : |u_x * (η_x ^ (2 * k) * deriv H t * di_x +
        H t * (2 * (k : ℝ) * η_x ^ (2 * k - 1) * gη_x))| ≤
      |u_x| * (η_x ^ (2 * k) * |deriv H t| * |di_x| +
        |H t| * (2 * (k : ℝ) * η_x ^ (2 * k - 1) * |gη_x|)) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      |η_x ^ (2 * k) * deriv H t * di_x +
          H t * (2 * (k : ℝ) * η_x ^ (2 * k - 1) * gη_x)|
        ≤ |η_x ^ (2 * k) * deriv H t * di_x| +
            |H t * (2 * (k : ℝ) * η_x ^ (2 * k - 1) * gη_x)| := abs_add_le _ _
      _ = η_x ^ (2 * k) * |deriv H t| * |di_x| +
            |H t| * (2 * (k : ℝ) * η_x ^ (2 * k - 1) * |gη_x|) := by
          simp only [abs_mul, abs_of_nonneg (pow_nonneg hη0 _),
            abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ))]
  have htermA : |u_x| * (η_x ^ (2 * k) * |deriv H t| * |di_x|) ≤
      Mu0 * (1 + 2 * |γ|) * (|di_x| * gammaWeight |t| ^ γ * fi t * η_x ^ (2 * k)) +
      Mu0 * (|di_x| * |deriv fi t| * gammaWeight |t| ^ ((1 : ℝ) / 2 + γ) * η_x ^ (2 * k)) := by
    calc
      |u_x| * (η_x ^ (2 * k) * |deriv H t| * |di_x|)
        ≤ Mu0 * (η_x ^ (2 * k) *
            ((1 + 2 * |γ|) * fi t * gammaWeight |t| ^ γ +
              |deriv fi t| * gammaWeight |t| ^ ((1 : ℝ) / 2 + γ)) * |di_x|) :=
          mul_le_mul hu_le
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hH_deriv_bound t) (pow_nonneg hη0 _))
              (abs_nonneg _))
            (mul_nonneg (mul_nonneg (pow_nonneg hη0 _) (abs_nonneg _)) (abs_nonneg _)) hMu0
      _ = Mu0 * (1 + 2 * |γ|) * (|di_x| * gammaWeight |t| ^ γ * fi t * η_x ^ (2 * k)) +
          Mu0 * (|di_x| * |deriv fi t| * gammaWeight |t| ^ ((1 : ℝ) / 2 + γ) * η_x ^ (2 * k)) := by
          ring
  have htermB : |u_x| * (|H t| * (2 * (k : ℝ) * η_x ^ (2 * k - 1) * |gη_x|)) ≤
      B * |t| * fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k - 1) := by
    rw [hH_abs]
    have h1nn : 0 ≤ 2 * (k : ℝ) * η_x ^ (2 * k - 1) := by positivity
    have h2nn : 0 ≤ |t| * fi t * gammaWeight |t| ^ γ :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (hfi0 t)) (gammaWeight_rpow_pos γ |t|).le
    calc
      |u_x| * (|t| * fi t * gammaWeight |t| ^ γ *
          (2 * (k : ℝ) * η_x ^ (2 * k - 1) * |gη_x|))
        ≤ Mu0 * (|t| * fi t * gammaWeight |t| ^ γ *
            (2 * (k : ℝ) * η_x ^ (2 * k - 1) * (cη / r))) :=
          mul_le_mul hu_le
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgη_le h1nn) h2nn)
            (mul_nonneg h2nn (mul_nonneg h1nn (abs_nonneg _))) hMu0
      _ = B * |t| * fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k - 1) := by dsimp [B]; ring
  have hη_split : η_x ^ (2 * k - 1) = η_x ^ k * η_x ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  have hη_sq1 : (η_x ^ k) ^ 2 = η_x ^ (2 * k) := by
    rw [← pow_mul]; congr 1; omega
  have hη_sq2 : (η_x ^ (k - 1)) ^ 2 = η_x ^ (2 * k - 2) := by
    rw [← pow_mul]; congr 1; omega
  have hamgm : B * |t| * η_x ^ (2 * k - 1) ≤
      (1 / 4 : ℝ) * gammaWeight |t| * η_x ^ (2 * k) + B ^ 2 * η_x ^ (2 * k - 2) := by
    have hsq : 0 ≤ ((1 / 2 : ℝ) * (|t| * η_x ^ k) - B * η_x ^ (k - 1)) ^ 2 := sq_nonneg _
    have hexp_sq : ((1 / 2 : ℝ) * (|t| * η_x ^ k) - B * η_x ^ (k - 1)) ^ 2 =
        (1 / 4 : ℝ) * t ^ 2 * η_x ^ (2 * k) + B ^ 2 * η_x ^ (2 * k - 2) -
          B * |t| * η_x ^ (2 * k - 1) := by
      rw [hη_split, ← hη_sq1, ← hη_sq2, ← sq_abs t]; ring
    have h2 : t ^ 2 ≤ gammaWeight |t| := by rw [gammaWeight_abs]; exact sq_le_gammaWeight t
    have h3 : (1 / 4 : ℝ) * t ^ 2 * η_x ^ (2 * k) ≤
        (1 / 4 : ℝ) * gammaWeight |t| * η_x ^ (2 * k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (pow_nonneg hη0 _)
    linarith
  have hη_pow_le : η_x ^ (2 * k) ≤ η_x ^ (2 * k - 2) :=
    pow_le_pow_of_le_one hη0 hη1 (by omega)
  have hI34 : B * |t| * fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k - 1) +
      fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k) ≤
      (1 / 4 : ℝ) * (fi t * gammaWeight |t| ^ (1 + γ) * η_x ^ (2 * k)) +
      K * (fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k - 2)) := by
    have hgam1 : gammaWeight |t| * gammaWeight |t| ^ γ = gammaWeight |t| ^ (1 + γ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (gammaWeight |t|)]
      rw [← Real.rpow_add (gammaWeight_pos |t|)]
    calc
      B * |t| * fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k - 1) +
          fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k)
        = (B * |t| * η_x ^ (2 * k - 1)) * (fi t * gammaWeight |t| ^ γ) +
            (fi t * gammaWeight |t| ^ γ) * η_x ^ (2 * k) := by ring
      _ ≤ ((1 / 4 : ℝ) * gammaWeight |t| * η_x ^ (2 * k) + B ^ 2 * η_x ^ (2 * k - 2)) *
            (fi t * gammaWeight |t| ^ γ) +
            (fi t * gammaWeight |t| ^ γ) * η_x ^ (2 * k - 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hamgm
              (mul_nonneg (hfi0 t) (gammaWeight_rpow_pos γ |t|).le))
            (mul_le_mul_of_nonneg_left hη_pow_le
              (mul_nonneg (hfi0 t) (gammaWeight_rpow_pos γ |t|).le))
      _ = (1 / 4 : ℝ) * (fi t * (gammaWeight |t| * gammaWeight |t| ^ γ) * η_x ^ (2 * k)) +
            K * (fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k - 2)) := by dsimp [K]; ring
      _ = (1 / 4 : ℝ) * (fi t * gammaWeight |t| ^ (1 + γ) * η_x ^ (2 * k)) +
            K * (fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k - 2)) := by rw [hgam1]
  have hpos_exp : 0 ≤ (2 : ℝ) * ((k : ℝ) - ρs) / ρs := by
    have : 0 ≤ (k : ℝ) - ρs := by linarith
    positivity
  have hη_rpow : η_x ^ (2 * k - 2) =
      (η_x ^ (2 * k)) ^ (1 / ρ) * η_x ^ ((2 : ℝ) * ((k : ℝ) - ρs) / ρs) := by
    rw [← Real.rpow_natCast η_x (2 * k - 2), ← Real.rpow_natCast η_x (2 * k),
      ← Real.rpow_mul hη0, ← Real.rpow_add_of_nonneg hη0
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one hρ_pos.le)) hpos_exp]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    have hinv_sum : 1 / ρ + 1 / ρs = 1 := by
      dsimp [ρs]; field_simp [hρ_pos.ne', hρm1.ne']; ring
    have h2k_eq : (2 : ℝ) * (k : ℝ) * (1 / ρ) + (2 : ℝ) * (k : ℝ) * (1 / ρs) =
        (2 : ℝ) * (k : ℝ) := by
      calc
        (2 : ℝ) * (k : ℝ) * (1 / ρ) + (2 : ℝ) * (k : ℝ) * (1 / ρs)
          = (2 : ℝ) * (k : ℝ) * (1 / ρ + 1 / ρs) := by ring
        _ = (2 : ℝ) * (k : ℝ) * 1 := by rw [hinv_sum]
        _ = (2 : ℝ) * (k : ℝ) := mul_one _
    calc
      (2 : ℝ) * (k : ℝ) - 2
        = ((2 : ℝ) * (k : ℝ) * (1 / ρ) + (2 : ℝ) * (k : ℝ) * (1 / ρs)) - 2 := by rw [h2k_eq]
      _ = (2 : ℝ) * (k : ℝ) * (1 / ρ) + (2 : ℝ) * ((k : ℝ) - ρs) / ρs := by
            field_simp [hρs_pos.ne']; ring
  have hη_rem_le1 : η_x ^ ((2 : ℝ) * ((k : ℝ) - ρs) / ρs) ≤ 1 :=
    Real.rpow_le_one hη0 hη1 hpos_exp
  have hprod_le : ψ t ^ (1 / ρ) * η_x ^ (2 * k - 2) ≤ (ψ t * η_x ^ (2 * k)) ^ (1 / ρ) := by
    rw [hη_rpow, ← mul_assoc, ← Real.mul_rpow (hψ0 t) (pow_nonneg hη0 _)]
    exact mul_le_of_le_one_right
      (Real.rpow_nonneg (mul_nonneg (hψ0 t) (pow_nonneg hη0 _)) _) hη_rem_le1
  have hyoung := weighted_young_rpow hρ
    (mul_nonneg (hψ0 t) (pow_nonneg hη0 (2 * k))) hK_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hη_le1 : η_x ^ (2 * k - 2) ≤ 1 := pow_le_one₀ hη0 hη1
  have h42_term : K * (fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k - 2)) ≤
      (1 / 4 : ℝ) * (fi t * gammaWeight |t| ^ (1 + γ) * η_x ^ (2 * k)) + C_const := by
    have hstep1 : K * (fi t * gammaWeight |t| ^ γ * η_x ^ (2 * k - 2)) ≤
        K * (ψ t ^ (1 / ρ) * η_x ^ (2 * k - 2)) + K * C42 * η_x ^ (2 * k - 2) := by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hlem42 t) (pow_nonneg hη0 (2 * k - 2))) hK_pos.le
      linarith [show K * ((ψ t ^ (1 / ρ) + C42) * η_x ^ (2 * k - 2)) =
        K * (ψ t ^ (1 / ρ) * η_x ^ (2 * k - 2)) + K * C42 * η_x ^ (2 * k - 2) by ring]
    have hstep2 : K * (ψ t ^ (1 / ρ) * η_x ^ (2 * k - 2)) + K * C42 * η_x ^ (2 * k - 2) ≤
        (ψ t * η_x ^ (2 * k)) ^ (1 / ρ) * K + K * C42 := by
      have ha := mul_le_mul_of_nonneg_left hprod_le hK_pos.le
      have hb := mul_le_mul_of_nonneg_left hη_le1 (mul_nonneg hK_pos.le hC42)
      linarith
    have hstep3 : (ψ t * η_x ^ (2 * k)) ^ (1 / ρ) * K + K * C42 ≤
        (1 / 4 : ℝ) * (fi t * gammaWeight |t| ^ (1 + γ) * η_x ^ (2 * k)) + C_const := by
      dsimp [ψ, ρs, C_const] at hyoung ⊢
      linarith
    linarith
  linarith

end Proposition41

end Papers.arxiv_2301_01072
