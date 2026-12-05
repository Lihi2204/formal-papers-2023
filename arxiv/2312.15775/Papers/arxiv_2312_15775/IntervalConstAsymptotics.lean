module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15775.IntervalConstPotential
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Asymptotics and Branch Structure of Eigenvalues for $A(V, 0, \pi)$

Formalization of Section 6 (`paper_DN_en_05.tex` lines 1430–1465 and Figure 1 `wykres.png`) of
`arXiv:2312.15775v1`: monotonicity and branch bijections for `tan t / t`, full positive and
negative eigenvalue classification across all `S(V)` regimes, sharp `O(1 / n^3)` asymptotics,
and Erratum E8 counterexamples for the printed `2 / (...)` coefficient and negative-sign typo.

## Source correspondence
* `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, L1430–1465, Fig. 1).
* Erratum E8 (`L1438, L1442, L1446`): the sharp first-order coefficient is `4` rather than `2`,
  and for `S⁻¹(V) < 0` the correction is `+ 4 / ((2n - 1)π |S⁻¹(V)|)` rather than `- 2 / (...)`.
-/

public section
namespace Papers.arxiv_2312_15775
noncomputable section

open Complex Filter Set
open scoped Topology

/-! ### Monotonicity and branch bijections of `t ↦ tan t / t` (`lines 1450–1465`, Fig. 1) -/

private lemma cos_ne_zero_Ioo_zero_pi_div_two {t : ℝ} (ht : t ∈ Ioo 0 (Real.pi / 2)) :
    Real.cos t ≠ 0 :=
  ne_of_gt <| Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
private lemma cos_add_nat_mul_pi (u : ℝ) (n : ℕ) :
    Real.cos (u + (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.cos u := by
  simpa using Real.cos_add_int_mul_pi u (n : ℤ)
private lemma tan_add_nat_mul_pi (u : ℝ) (n : ℕ) :
    Real.tan (u + (n : ℝ) * Real.pi) = Real.tan u := by
  simpa using Real.tan_add_int_mul_pi u (n : ℤ)
private lemma cos_ne_zero_branch {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioo ((n : ℝ) * Real.pi - Real.pi / 2) ((n : ℝ) * Real.pi + Real.pi / 2)) :
    Real.cos t ≠ 0 := by
  have hu : t - (n : ℝ) * Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [show t = (t - (n : ℝ) * Real.pi) + (n : ℝ) * Real.pi by ring, cos_add_nat_mul_pi]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) (Real.cos_pos_of_mem_Ioo hu).ne'
private lemma cos_nat_mul_pi_ne_zero (n : ℕ) : Real.cos ((n : ℝ) * Real.pi) ≠ 0 := by
  have hc : Real.cos ((n : ℝ) * Real.pi) = (-1 : ℝ) ^ n := by simpa using cos_add_nat_mul_pi 0 n
  rw [hc]; exact pow_ne_zero n (by norm_num)
private lemma tan_nat_mul_pi (n : ℕ) : Real.tan ((n : ℝ) * Real.pi) = 0 := by
  simpa using tan_add_nat_mul_pi 0 n
private lemma hasDerivAt_tan_div {t : ℝ} (ht : t ≠ 0) (hcos : Real.cos t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.tan x / x)
      ((t - Real.sin t * Real.cos t) / (t ^ 2 * Real.cos t ^ 2)) t := by
  refine ((Real.hasDerivAt_tan hcos).div (hasDerivAt_id t) ht).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, id_eq]; field_simp [ht, hcos]
private lemma deriv_tan_div_pos {t : ℝ} (ht0 : 0 < t) (hcos : Real.cos t ≠ 0) :
    0 < deriv (fun x : ℝ ↦ Real.tan x / x) t := by
  rw [(hasDerivAt_tan_div ht0.ne' hcos).deriv]
  have hs : Real.sin (2 * t) < 2 * t := Real.sin_lt (by linarith)
  rw [Real.sin_two_mul] at hs
  exact div_pos (by linarith) (mul_pos (sq_pos_of_pos ht0) (sq_pos_iff.2 hcos))
private lemma continuousOn_tan_div_Ioo {a b : ℝ} (ha : 0 ≤ a)
    (hcos : ∀ t ∈ Ioo a b, Real.cos t ≠ 0) :
    ContinuousOn (fun t : ℝ ↦ Real.tan t / t) (Ioo a b) :=
  fun t ht ↦ ((Real.hasDerivAt_tan (hcos t ht)).continuousAt.div continuousAt_id
    (lt_of_le_of_lt ha ht.1).ne').continuousWithinAt
private lemma strictMonoOn_tan_div_Ioo {a b : ℝ} (ha : 0 ≤ a)
    (hcos : ∀ t ∈ Ioo a b, Real.cos t ≠ 0) :
    StrictMonoOn (fun t : ℝ ↦ Real.tan t / t) (Ioo a b) :=
  strictMonoOn_of_deriv_pos (convex_Ioo a b) (continuousOn_tan_div_Ioo ha hcos) fun t ht ↦ by
    rw [interior_Ioo] at ht; exact deriv_tan_div_pos (lt_of_le_of_lt ha ht.1) (hcos t ht)
private lemma one_lt_tan_div_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (Real.pi / 2)) :
    1 < Real.tan t / t := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.tan x - x) (Icc 0 t) := fun x hx ↦
    ((Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos],
      by linarith [hx.2, ht.2]⟩).ne').continuousAt.sub continuousAt_id).continuousWithinAt
  have hmono : StrictMonoOn (fun x : ℝ ↦ Real.tan x - x) (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hc : Real.cos x ≠ 0 := cos_ne_zero_Ioo_zero_pi_div_two ⟨hx.1, hx.2.trans ht.2⟩
    have hd : HasDerivAt (fun i : ℝ ↦ Real.tan i - i) (1 / Real.cos x ^ 2 - 1) x :=
      (Real.hasDerivAt_tan hc).fun_sub (hasDerivAt_id x)
    rw [hd.deriv]
    have hs : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, ht.2, Real.pi_pos])
    have hc2 : Real.cos x ^ 2 < 1 := by linarith [Real.sin_sq_add_cos_sq x, sq_pos_of_pos hs]
    linarith [(one_lt_div (sq_pos_iff.2 hc)).2 hc2]
  have hlt := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
  simp only [Real.tan_zero, sub_zero] at hlt; exact (lt_div_iff₀ ht.1).2 (by linarith)
private lemma tan_div_lt_zero_of_lower {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Ioo ((n : ℝ) * Real.pi - Real.pi / 2) ((n : ℝ) * Real.pi)) :
    Real.tan t / t < 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : 0 < t := by nlinarith [ht.1, Real.pi_pos]
  have htan : Real.tan t < 0 := by
    rw [show t = (t - (n : ℝ) * Real.pi) + (n : ℝ) * Real.pi by ring, tan_add_nat_mul_pi]
    exact Real.tan_neg_of_neg_of_pi_div_two_lt (by linarith [ht.2]) (by linarith [ht.1])
  exact div_neg_of_neg_of_pos htan ht0
private lemma tan_div_pos_of_upper {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Ioo ((n : ℝ) * Real.pi) ((n : ℝ) * Real.pi + Real.pi / 2)) :
    0 < Real.tan t / t := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : 0 < t := by nlinarith [ht.1, Real.pi_pos]
  have htan : 0 < Real.tan t := by
    rw [show t = (t - (n : ℝ) * Real.pi) + (n : ℝ) * Real.pi by ring, tan_add_nat_mul_pi]
    exact Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [ht.1]) (by linarith [ht.2])
  exact div_pos htan ht0
private lemma existsUnique_tan_div_zero_pi_div_two {c : ℝ} (hc : 1 < c) :
    ∃! t ∈ Ioo 0 (Real.pi / 2), Real.tan t / t = c := by
  have hc0 : 0 < c := by linarith
  have h0a : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have h0b : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < Real.pi / 2 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds (half_pos Real.pi_pos))
  have h0c : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.tan t / t < c :=
    (Real.tendsto_tan_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).eventually (eventually_lt_nhds hc)
  obtain ⟨t₁, ⟨ht₁0, ht₁p⟩, htc₁⟩ := ((h0a.and h0b).and h0c).exists
  have hpa : ∀ᶠ t in 𝓝[<] (Real.pi / 2), t₁ < t :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (eventually_gt_nhds ht₁p)
  have hpb : ∀ᶠ t in 𝓝[<] (Real.pi / 2), t < Real.pi / 2 := self_mem_nhdsWithin
  have hpc : ∀ᶠ t in 𝓝[<] (Real.pi / 2), c * (Real.pi / 2) < Real.tan t :=
    Real.tendsto_tan_pi_div_two.eventually (eventually_gt_atTop (c * (Real.pi / 2)))
  obtain ⟨t₂, ⟨ht₁₂, ht₂p⟩, htan₂⟩ := ((hpa.and hpb).and hpc).exists
  have htc₂ : c < Real.tan t₂ / t₂ := (lt_div_iff₀ (ht₁0.trans ht₁₂)).2 <| by nlinarith [htan₂]
  have hsub : Icc t₁ t₂ ⊆ Ioo 0 (Real.pi / 2) := Icc_subset_Ioo ht₁0 ht₂p
  obtain ⟨t, ht, heq⟩ := intermediate_value_Ioo ht₁₂.le
    ((continuousOn_tan_div_Ioo le_rfl fun _ hz ↦ cos_ne_zero_Ioo_zero_pi_div_two hz).mono hsub)
    ⟨htc₁, htc₂⟩
  refine ⟨t, ⟨hsub (Ioo_subset_Icc_self ht), heq⟩, fun s ⟨hs, hseq⟩ ↦
    (strictMonoOn_tan_div_Ioo le_rfl fun _ hz ↦ cos_ne_zero_Ioo_zero_pi_div_two hz).injOn
      hs (hsub (Ioo_subset_Icc_self ht)) (hseq.trans heq.symm)⟩
private lemma existsUnique_tan_div_upper {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∃! t ∈ Ioo ((n : ℝ) * Real.pi) ((n : ℝ) * Real.pi + Real.pi / 2), Real.tan t / t = c := by
  set a : ℝ := (n : ℝ) * Real.pi; set b : ℝ := (n : ℝ) * Real.pi + Real.pi / 2
  have ha0 : 0 < a := mul_pos (by exact_mod_cast hn) Real.pi_pos
  have hca : ContinuousAt (fun t : ℝ ↦ Real.tan t / t) a :=
    (Real.hasDerivAt_tan (cos_nat_mul_pi_ne_zero n)).continuousAt.div continuousAt_id ha0.ne'
  have hva : Real.tan a / a = 0 := by rw [tan_nat_mul_pi, zero_div]
  have h0a : ∀ᶠ t in 𝓝[>] a, a < t := self_mem_nhdsWithin
  have h0b : ∀ᶠ t in 𝓝[>] a, t < b := (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
    (eventually_lt_nhds (by dsimp [b]; linarith [Real.pi_pos]))
  have h0c : ∀ᶠ t in 𝓝[>] a, Real.tan t / t < c :=
    (hca.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds (by linarith [hva]))
  obtain ⟨t₁, ⟨hat₁, ht₁b⟩, htc₁⟩ := ((h0a.and h0b).and h0c).exists
  have hpa : ∀ᶠ u in 𝓝[<] (Real.pi / 2), t₁ - a < u := (tendsto_id.mono_left
    nhdsWithin_le_nhds).eventually (eventually_gt_nhds (by dsimp [b] at ht₁b; linarith))
  have hpb : ∀ᶠ u in 𝓝[<] (Real.pi / 2), u < Real.pi / 2 := self_mem_nhdsWithin
  have hpc : ∀ᶠ u in 𝓝[<] (Real.pi / 2), c * b < Real.tan u :=
    Real.tendsto_tan_pi_div_two.eventually (eventually_gt_atTop (c * b))
  obtain ⟨u, ⟨hu1, hu2⟩, htanu⟩ := ((hpa.and hpb).and hpc).exists
  set t₂ : ℝ := a + u; have ht₁₂ : t₁ < t₂ := by dsimp [t₂]; linarith
  have ht₂b : t₂ < b := by dsimp [t₂, b]; linarith
  have htc₂ : c < Real.tan t₂ / t₂ := by
    rw [lt_div_iff₀ (ha0.trans (hat₁.trans ht₁₂))]; dsimp [t₂]
    rw [add_comm a u, tan_add_nat_mul_pi]; nlinarith [ht₂b, hc]
  have hsub : Icc t₁ t₂ ⊆ Ioo a b := Icc_subset_Ioo hat₁ ht₂b
  have hbr : Ioo a b ⊆ Ioo (a - Real.pi / 2) b := Ioo_subset_Ioo_left (by linarith [Real.pi_pos])
  obtain ⟨t, ht, heq⟩ := intermediate_value_Ioo ht₁₂.le
    ((continuousOn_tan_div_Ioo ha0.le fun _ hz ↦ cos_ne_zero_branch (hbr hz)).mono hsub)
    ⟨htc₁, htc₂⟩
  refine ⟨t, ⟨hsub (Ioo_subset_Icc_self ht), heq⟩, fun s ⟨hs, hseq⟩ ↦
    (strictMonoOn_tan_div_Ioo ha0.le fun _ hz ↦ cos_ne_zero_branch (hbr hz)).injOn
      hs (hsub (Ioo_subset_Icc_self ht)) (hseq.trans heq.symm)⟩
private lemma existsUnique_tan_div_lower {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c < 0) :
    ∃! t ∈ Ioo ((n : ℝ) * Real.pi - Real.pi / 2) ((n : ℝ) * Real.pi), Real.tan t / t = c := by
  set l : ℝ := (n : ℝ) * Real.pi - Real.pi / 2; set a : ℝ := (n : ℝ) * Real.pi
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 < l := by dsimp [l]; nlinarith [Real.pi_pos]
  have ha0 : 0 < a := mul_pos (by exact_mod_cast hn) Real.pi_pos
  have hca : ContinuousAt (fun t : ℝ ↦ Real.tan t / t) a :=
    (Real.hasDerivAt_tan (cos_nat_mul_pi_ne_zero n)).continuousAt.div continuousAt_id ha0.ne'
  have hva : Real.tan a / a = 0 := by rw [tan_nat_mul_pi, zero_div]
  have h0a : ∀ᶠ t in 𝓝[<] a, l < t := (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
    (eventually_gt_nhds (by dsimp [l, a]; linarith [Real.pi_pos]))
  have h0b : ∀ᶠ t in 𝓝[<] a, t < a := self_mem_nhdsWithin
  have h0c : ∀ᶠ t in 𝓝[<] a, c < Real.tan t / t :=
    (hca.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_gt_nhds (by linarith [hva]))
  obtain ⟨t₂, ⟨hlt₂, ht₂a⟩, htc₂⟩ := ((h0a.and h0b).and h0c).exists
  have hpa : ∀ᶠ u in 𝓝[>] (-(Real.pi / 2)), -(Real.pi / 2) < u := self_mem_nhdsWithin
  have hpb : ∀ᶠ u in 𝓝[>] (-(Real.pi / 2)), u < t₂ - a := (tendsto_id.mono_left
    nhdsWithin_le_nhds).eventually (eventually_lt_nhds (by dsimp [l] at hlt₂; linarith))
  have hpc : ∀ᶠ u in 𝓝[>] (-(Real.pi / 2)), Real.tan u < c * a :=
    Real.tendsto_tan_neg_pi_div_two.eventually (eventually_lt_atBot (c * a))
  obtain ⟨u, ⟨hu1, hu2⟩, htanu⟩ := ((hpa.and hpb).and hpc).exists
  set t₁ : ℝ := a + u; have hl₁ : l < t₁ := by dsimp [l, a, t₁]; linarith
  have ht₁₂ : t₁ < t₂ := by dsimp [t₁]; linarith
  have htc₁ : Real.tan t₁ / t₁ < c := by
    rw [div_lt_iff₀ (hl0.trans hl₁)]; dsimp [t₁]
    rw [add_comm a u, tan_add_nat_mul_pi]; nlinarith [ht₁₂, ht₂a, hc]
  have hsub : Icc t₁ t₂ ⊆ Ioo l a := Icc_subset_Ioo hl₁ ht₂a
  have hbr : Ioo l a ⊆ Ioo l (a + Real.pi / 2) := Ioo_subset_Ioo_right (by linarith [Real.pi_pos])
  obtain ⟨t, ht, heq⟩ := intermediate_value_Ioo ht₁₂.le
    ((continuousOn_tan_div_Ioo hl0.le fun _ hz ↦ cos_ne_zero_branch (hbr hz)).mono hsub)
    ⟨htc₁, htc₂⟩
  refine ⟨t, ⟨hsub (Ioo_subset_Icc_self ht), heq⟩, fun s ⟨hs, hseq⟩ ↦
    (strictMonoOn_tan_div_Ioo hl0.le fun _ hz ↦ cos_ne_zero_branch (hbr hz)).injOn
      hs (hsub (Ioo_subset_Icc_self ht)) (hseq.trans heq.symm)⟩

/-! ### Branch existence/uniqueness for `σ_p(A(V, 0, π))` and eigenvalue sequences -/

private lemma existsUnique_eigval_zero_pi {V : ℂ} (hS0 : 0 < spectralChar V)
    (hS1 : spectralChar V < 1) :
    ∃! lam ∈ Ioo 0 Real.pi, (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum := by
  obtain ⟨t, ⟨ht, heq⟩, hun⟩ := existsUnique_tan_div_zero_pi_div_two ((one_lt_inv₀ hS0).2 hS1)
  refine ⟨2 * t, ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩, fun lam ⟨hlam, hm⟩ ↦ ?_⟩
  · rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS0.ne' (by linarith [ht.1])]
    exact ⟨by simpa [mul_div_cancel_left₀ _ two_ne_zero] using cos_ne_zero_Ioo_zero_pi_div_two ht,
      by simpa [mul_div_cancel_left₀ _ two_ne_zero] using heq⟩
  · rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS0.ne' hlam.1.ne'] at hm
    linarith [hun (lam / 2) ⟨⟨by linarith [hlam.1], by linarith [hlam.2]⟩, hm.2⟩]
private lemma existsUnique_eigval_upper {V : ℂ} (hS0 : 0 < spectralChar V) {n : ℕ}
    (hn : 1 ≤ n) : ∃! lam ∈ Ioo ((2 * n : ℝ) * Real.pi) ((2 * n + 1 : ℝ) * Real.pi),
      (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum := by
  obtain ⟨t, ⟨ht, heq⟩, hun⟩ := existsUnique_tan_div_upper hn (inv_pos.2 hS0)
  have hsub : Ioo ((n : ℝ) * Real.pi) ((n : ℝ) * Real.pi + Real.pi / 2) ⊆
      Ioo ((n : ℝ) * Real.pi - Real.pi / 2) ((n : ℝ) * Real.pi + Real.pi / 2) :=
    Ioo_subset_Ioo_left (by linarith [Real.pi_pos])
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : ∀ {x : ℝ}, ((2 * n : ℝ) * Real.pi) < x → x ≠ 0 :=
    fun hx ↦ by nlinarith [Real.pi_pos]
  refine ⟨2 * t, ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩, fun lam ⟨hlam, hm⟩ ↦ ?_⟩
  · rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS0.ne' (hpos (by linarith [ht.1]))]
    exact ⟨by simpa [mul_div_cancel_left₀ _ two_ne_zero] using cos_ne_zero_branch (hsub ht),
      by simpa [mul_div_cancel_left₀ _ two_ne_zero] using heq⟩
  · rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS0.ne' (hpos hlam.1)] at hm
    linarith [hun (lam / 2) ⟨⟨by linarith [hlam.1], by linarith [hlam.2]⟩, hm.2⟩]
private lemma existsUnique_eigval_lower {V : ℂ} (hS0 : spectralChar V < 0) {n : ℕ}
    (hn : 1 ≤ n) : ∃! lam ∈ Ioo ((2 * n - 1 : ℝ) * Real.pi) ((2 * n : ℝ) * Real.pi),
      (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum := by
  obtain ⟨t, ⟨ht, heq⟩, hun⟩ := existsUnique_tan_div_lower hn (inv_lt_zero.2 hS0)
  have hsub : Ioo ((n : ℝ) * Real.pi - Real.pi / 2) ((n : ℝ) * Real.pi) ⊆
      Ioo ((n : ℝ) * Real.pi - Real.pi / 2) ((n : ℝ) * Real.pi + Real.pi / 2) :=
    Ioo_subset_Ioo_right (by linarith [Real.pi_pos])
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : ∀ {x : ℝ}, ((2 * n - 1 : ℝ) * Real.pi) < x → x ≠ 0 := fun hx ↦ by
    nlinarith [Real.pi_pos]
  refine ⟨2 * t, ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩, fun lam ⟨hlam, hm⟩ ↦ ?_⟩
  · rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS0.ne (hpos (by linarith [ht.1]))]
    exact ⟨by simpa [mul_div_cancel_left₀ _ two_ne_zero] using cos_ne_zero_branch (hsub ht),
      by simpa [mul_div_cancel_left₀ _ two_ne_zero] using heq⟩
  · rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS0.ne (hpos hlam.1)] at hm
    linarith [hun (lam / 2) ⟨⟨by linarith [hlam.1], by linarith [hlam.2]⟩, hm.2⟩]

/-- Ordered eigenvalue branch in `(0, π)` (for `n = 0`, `0 < S(V) < 1`; or `0` for `V = 2i`)
and `(2nπ, (2n + 1)π)` (for `n ≥ 1`) when `0 < S(V)`. -/
def constPiPosEigvalUpper (V : ℂ) (hS : 0 < spectralChar V) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then (existsUnique_eigval_upper hS hn).choose
  else if hS1 : spectralChar V < 1 then (existsUnique_eigval_zero_pi hS hS1).choose
  else 0
/-- Ordered positive eigenvalue branch in `((2n - 1)π, 2nπ)` for `n ≥ 1` when `S(V) < 0`. -/
def constPiPosEigvalLower (V : ℂ) (hS : spectralChar V < 0) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then (existsUnique_eigval_lower hS hn).choose else 0
/-- Every value of `constPiPosEigvalUpper` is an eigenvalue of `unitConstPiOp V`. -/
theorem constPiPosEigvalUpper_mem_pointSpectrum {V : ℂ} (hS : 0 < spectralChar V) (n : ℕ) :
    (constPiPosEigvalUpper V hS n : ℂ) ∈ (unitConstPiOp V).pointSpectrum := by
  dsimp only [constPiPosEigvalUpper]; split_ifs with hn hS1
  · exact (existsUnique_eigval_upper hS hn).choose_spec.1.2
  · exact (existsUnique_eigval_zero_pi hS hS1).choose_spec.1.2
  · have hV : V = 2 * I := (spectralChar_eq_one_iff V).1 (le_antisymm (spectralChar_le_one V)
      (le_of_not_gt hS1))
    rw [Complex.ofReal_zero]; exact (zero_mem_pointSpectrum_unitConstPiOp_iff V).2 hV
/-- At `V = 2i`, `constPiPosEigvalUpper (2i) _ 0 = 0`. -/
theorem constPiPosEigvalUpper_resonant_zero :
    constPiPosEigvalUpper (2 * I) (by simp) 0 = 0 := by simp [constPiPosEigvalUpper]
/-- For `0 < S(V) < 1`, `constPiPosEigvalUpper V _ 0 ∈ (0, π)`. -/
theorem constPiPosEigvalUpper_zero_mem_Ioo {V : ℂ} (hS0 : 0 < spectralChar V)
    (hS1 : spectralChar V < 1) : constPiPosEigvalUpper V hS0 0 ∈ Ioo 0 Real.pi := by
  simp only [constPiPosEigvalUpper, ↓reduceDIte, hS1]
  exact (existsUnique_eigval_zero_pi hS0 hS1).choose_spec.1.1
/-- For `0 < S(V)` and `n ≥ 1`, `constPiPosEigvalUpper V _ n ∈ (2nπ, (2n + 1)π)`. -/
theorem constPiPosEigvalUpper_mem_Ioo {V : ℂ} (hS : 0 < spectralChar V) {n : ℕ} (hn : 1 ≤ n) :
    constPiPosEigvalUpper V hS n ∈ Ioo ((2 * n : ℝ) * Real.pi) ((2 * n + 1 : ℝ) * Real.pi) := by
  simp only [constPiPosEigvalUpper, hn, ↓reduceDIte]
  exact (existsUnique_eigval_upper hS hn).choose_spec.1.1
/-- Every `constPiPosEigvalLower V _ n` (`n ≥ 1`) lies in `((2n - 1)π, 2nπ)`. -/
theorem constPiPosEigvalLower_mem_Ioo {V : ℂ} (hS : spectralChar V < 0) {n : ℕ} (hn : 1 ≤ n) :
    constPiPosEigvalLower V hS n ∈ Ioo ((2 * n - 1 : ℝ) * Real.pi) ((2 * n : ℝ) * Real.pi) := by
  simp only [constPiPosEigvalLower, hn, ↓reduceDIte]
  exact (existsUnique_eigval_lower hS hn).choose_spec.1.1
/-- Every `constPiPosEigvalLower V _ n` (`n ≥ 1`) is an eigenvalue of `unitConstPiOp V`. -/
theorem constPiPosEigvalLower_mem_pointSpectrum {V : ℂ} (hS : spectralChar V < 0) {n : ℕ}
    (hn : 1 ≤ n) : (constPiPosEigvalLower V hS n : ℂ) ∈ (unitConstPiOp V).pointSpectrum := by
  simp only [constPiPosEigvalLower, hn, ↓reduceDIte]
  exact (existsUnique_eigval_lower hS hn).choose_spec.1.2
/-- Strict monotonicity of `constPiPosEigvalUpper V hS`. -/
theorem constPiPosEigvalUpper_strictMono {V : ℂ} (hS : 0 < spectralChar V) :
    StrictMono (constPiPosEigvalUpper V hS) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hsucc := constPiPosEigvalUpper_mem_Ioo hS (Nat.succ_pos n)
  by_cases hn0 : n = 0
  · subst hn0; have hsucc1 : 2 * Real.pi < constPiPosEigvalUpper V hS 1 := by simpa using hsucc.1
    by_cases hS1 : spectralChar V < 1
    · linarith [(constPiPosEigvalUpper_zero_mem_Ioo hS hS1).2, hsucc1, Real.pi_pos]
    · have h0 : constPiPosEigvalUpper V hS 0 = 0 := by simp [constPiPosEigvalUpper, hS1]
      rw [h0]; linarith [hsucc1, Real.pi_pos]
  · have hcur := constPiPosEigvalUpper_mem_Ioo hS (Nat.pos_of_ne_zero hn0)
    push_cast at hcur hsucc; linarith [hcur.2, hsucc.1, Real.pi_pos]
/-- Strict monotonicity of `constPiPosEigvalLower V hS` on `n ≥ 1`. -/
theorem constPiPosEigvalLower_strictMonoOn {V : ℂ} (hS : spectralChar V < 0) :
    StrictMonoOn (constPiPosEigvalLower V hS) {n : ℕ | 1 ≤ n} := by
  intro m hm n hn hmn; have hcm := constPiPosEigvalLower_mem_Ioo hS hm
  have hcn := constPiPosEigvalLower_mem_Ioo hS hn
  have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  nlinarith [hcm.2, hcn.1, Real.pi_pos]

/-! ### Complete positive & negative spectrum classification (`Theorem lines 1430–1449`) -/

/-- Regime conversion `1 < S(V)⁻¹ ↔ 0 < S(V) ∧ S(V) < 1`. -/
theorem one_lt_inv_spectralChar_iff (V : ℂ) :
    1 < (spectralChar V)⁻¹ ↔ 0 < spectralChar V ∧ spectralChar V < 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ (one_lt_inv₀ h0).2 h1⟩
  have hs0 : 0 < spectralChar V := inv_pos.1 (by linarith); exact ⟨hs0, (one_lt_inv₀ hs0).1 h⟩
/-- Regime conversion `S(V)⁻¹ < 0 ↔ S(V) < 0`. -/
theorem inv_spectralChar_lt_zero_iff (V : ℂ) :
    (spectralChar V)⁻¹ < 0 ↔ spectralChar V < 0 := inv_lt_zero
private lemma pos_real_partition {lam : ℝ} (hlam : 0 < lam) :
    lam ∈ Ioo 0 Real.pi ∨ ∃ n : ℕ, 1 ≤ n ∧
      (lam = (2 * n - 1 : ℝ) * Real.pi ∨
        lam ∈ Ioo ((2 * n - 1 : ℝ) * Real.pi) ((2 * n : ℝ) * Real.pi) ∨
        lam = (2 * n : ℝ) * Real.pi ∨
        lam ∈ Ioo ((2 * n : ℝ) * Real.pi) ((2 * n + 1 : ℝ) * Real.pi)) := by
  by_cases hlt : lam < Real.pi; · exact Or.inl ⟨hlam, hlt⟩
  · push Not at hlt; set n : ℕ := Nat.floor ((lam / 2 + Real.pi / 2) / Real.pi)
    have hnon : 0 ≤ (lam / 2 + Real.pi / 2) / Real.pi := by positivity
    have hn1 : 1 ≤ n := Nat.le_floor <| by
      simpa using (one_le_div Real.pi_pos).2 (show Real.pi ≤ lam / 2 + Real.pi / 2 by linarith)
    have hlo : (2 * n - 1 : ℝ) * Real.pi ≤ lam := by
      have h1 := (le_div_iff₀ Real.pi_pos).1 (Nat.floor_le hnon); linarith
    have hhi : lam < (2 * n + 1 : ℝ) * Real.pi := by
      have h2 := (div_lt_iff₀ Real.pi_pos).1 (Nat.lt_floor_add_one ((lam / 2 + Real.pi / 2) /
        Real.pi))
      linarith
    refine Or.inr ⟨n, hn1, ?_⟩
    rcases lt_or_eq_of_le hlo with hlo' | hlo_eq
    · rcases lt_trichotomy lam ((2 * n : ℝ) * Real.pi) with h1 | hlam_eq | h2
      · exact Or.inr (Or.inl ⟨hlo', h1⟩)
      · exact Or.inr (Or.inr (Or.inl hlam_eq))
      · exact Or.inr (Or.inr (Or.inr ⟨h2, hhi⟩))
    · exact Or.inl hlo_eq.symm
private lemma not_mem_pointSpectrum_cos_eq_zero {V : ℂ} (hS : spectralChar V ≠ 0) {n : ℕ} :
    (((2 * n - 1 : ℝ) * Real.pi : ℝ) : ℂ) ∉ (unitConstPiOp V).pointSpectrum := by
  have hne : (2 * n - 1 : ℝ) * Real.pi ≠ 0 := by
    refine mul_ne_zero ?_ Real.pi_ne_zero
    rcases n with _ | k; · norm_num
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith
  intro hm; rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS hne] at hm
  have hc : Real.cos (((2 * n - 1 : ℝ) * Real.pi) / 2) = 0 := by
    rw [show ((2 * n - 1 : ℝ) * Real.pi) / 2 = -(Real.pi / 2) + (n : ℝ) * Real.pi by ring,
      cos_add_nat_mul_pi, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  exact hm.1 hc
private lemma not_mem_pointSpectrum_even_pi {V : ℂ} (hS : spectralChar V ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) : (((2 * n : ℝ) * Real.pi : ℝ) : ℂ) ∉ (unitConstPiOp V).pointSpectrum := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  intro hm; rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS
    (mul_ne_zero (mul_ne_zero two_ne_zero hn_ne) Real.pi_ne_zero)] at hm
  have ht : Real.tan (((2 * n : ℝ) * Real.pi) / 2) = 0 := by
    rw [show ((2 * n : ℝ) * Real.pi) / 2 = (n : ℝ) * Real.pi by ring, tan_nat_mul_pi]
  rw [ht, zero_div] at hm; exact inv_ne_zero hS hm.2.symm

/-- Positive spectrum for the resonant potential `V = 2i` (`Theorem lines 1435–1439`). -/
theorem pos_pointSpectrum_unitConstPiOp_resonant :
    {lam : ℝ | 0 < lam ∧ (lam : ℂ) ∈ (unitConstPiOp (2 * I)).pointSpectrum} =
      Set.range fun n : ℕ ↦ constPiPosEigvalUpper (2 * I) (by simp) (n + 1) := by
  have hS0 : 0 < spectralChar (2 * I) := by simp
  ext lam; refine ⟨fun ⟨hpos, hm⟩ ↦ ?_, ?_⟩
  · rcases pos_real_partition hpos with h0pi | ⟨n, hn1, hcase⟩
    · exfalso; rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS0.ne' hpos.ne'] at hm
      have hgt := one_lt_tan_div_of_mem_Ioo (t := lam / 2)
        ⟨by linarith [h0pi.1], by linarith [h0pi.2]⟩
      rw [hm.2, spectralChar_two_mul_I, inv_one] at hgt; linarith
    · rcases hcase with rfl | hlow | rfl | hup
      · exact False.elim (not_mem_pointSpectrum_cos_eq_zero hS0.ne' hm)
      · exfalso; rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS0.ne' hpos.ne'] at hm
        have hlt := tan_div_lt_zero_of_lower hn1 (t := lam / 2)
          ⟨by linarith [hlow.1], by linarith [hlow.2]⟩
        rw [hm.2, spectralChar_two_mul_I, inv_one] at hlt; linarith
      · exact False.elim (not_mem_pointSpectrum_even_pi hS0.ne' hn1 hm)
      · refine ⟨n - 1, ?_⟩; dsimp only; rw [Nat.sub_add_cancel hn1]
        exact (existsUnique_eigval_upper hS0 hn1).unique
          ⟨constPiPosEigvalUpper_mem_Ioo hS0 hn1, constPiPosEigvalUpper_mem_pointSpectrum hS0 n⟩
          ⟨hup, hm⟩
  · rintro ⟨n, rfl⟩
    have hmem := constPiPosEigvalUpper_mem_Ioo hS0 (Nat.succ_pos n)
    refine ⟨?_, constPiPosEigvalUpper_mem_pointSpectrum hS0 (n + 1)⟩
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith [hmem.1, Real.pi_pos]

/-- Positive spectrum when `1 < S(V)⁻¹` (i.e. `0 < S(V) < 1`; `Theorem lines 1440–1443`). -/
theorem pos_pointSpectrum_unitConstPiOp_of_one_lt_inv {V : ℂ} (hS0 : 0 < spectralChar V)
    (hS1 : spectralChar V < 1) :
    {lam : ℝ | 0 < lam ∧ (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum} =
      Set.range (constPiPosEigvalUpper V hS0) := by
  ext lam; refine ⟨fun ⟨hpos, hm⟩ ↦ ?_, ?_⟩
  · rcases pos_real_partition hpos with h0pi | ⟨n, hn1, hcase⟩
    · exact ⟨0, (existsUnique_eigval_zero_pi hS0 hS1).unique ⟨constPiPosEigvalUpper_zero_mem_Ioo
        hS0 hS1, constPiPosEigvalUpper_mem_pointSpectrum hS0 0⟩ ⟨h0pi, hm⟩⟩
    · rcases hcase with rfl | hlow | rfl | hup
      · exact False.elim (not_mem_pointSpectrum_cos_eq_zero hS0.ne' hm)
      · exfalso; rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS0.ne' hpos.ne'] at hm
        have hlt := tan_div_lt_zero_of_lower hn1 (t := lam / 2)
          ⟨by linarith [hlow.1], by linarith [hlow.2]⟩
        linarith [hm.2, inv_pos.2 hS0]
      · exact False.elim (not_mem_pointSpectrum_even_pi hS0.ne' hn1 hm)
      · exact ⟨n, (existsUnique_eigval_upper hS0 hn1).unique ⟨constPiPosEigvalUpper_mem_Ioo hS0
          hn1, constPiPosEigvalUpper_mem_pointSpectrum hS0 n⟩ ⟨hup, hm⟩⟩
  · rintro ⟨n, rfl⟩; refine ⟨?_, constPiPosEigvalUpper_mem_pointSpectrum hS0 n⟩
    by_cases hn : n = 0
    · subst hn; exact (constPiPosEigvalUpper_zero_mem_Ioo hS0 hS1).1
    · have hn1 := Nat.pos_of_ne_zero hn; have hmem := constPiPosEigvalUpper_mem_Ioo hS0 hn1
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith [hmem.1, Real.pi_pos]
/-- Positive spectrum when `S(V)⁻¹ < 0` (i.e. `S(V) < 0`; `Theorem lines 1444–1447`). -/
theorem pos_pointSpectrum_unitConstPiOp_of_inv_lt_zero {V : ℂ} (hS : spectralChar V < 0) :
    {lam : ℝ | 0 < lam ∧ (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum} =
      Set.range fun n : ℕ ↦ constPiPosEigvalLower V hS (n + 1) := by
  ext lam; refine ⟨fun ⟨hpos, hm⟩ ↦ ?_, ?_⟩
  · rcases pos_real_partition hpos with h0pi | ⟨n, hn1, hcase⟩
    · exfalso; rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS.ne hpos.ne'] at hm
      have hgt := one_lt_tan_div_of_mem_Ioo (t := lam / 2)
        ⟨by linarith [h0pi.1], by linarith [h0pi.2]⟩
      linarith [hm.2, inv_lt_zero.2 hS]
    · rcases hcase with rfl | hlow | rfl | hup
      · exact False.elim (not_mem_pointSpectrum_cos_eq_zero hS.ne hm)
      · refine ⟨n - 1, ?_⟩; dsimp only; rw [Nat.sub_add_cancel hn1]
        exact (existsUnique_eigval_lower hS hn1).unique ⟨constPiPosEigvalLower_mem_Ioo hS hn1,
          constPiPosEigvalLower_mem_pointSpectrum hS hn1⟩ ⟨hlow, hm⟩
      · exact False.elim (not_mem_pointSpectrum_even_pi hS.ne hn1 hm)
      · exfalso; rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS.ne hpos.ne'] at hm
        have hgt := tan_div_pos_of_upper hn1 (t := lam / 2)
          ⟨by linarith [hup.1], by linarith [hup.2]⟩
        linarith [hm.2, inv_lt_zero.2 hS]
  · rintro ⟨n, rfl⟩; have hmem := constPiPosEigvalLower_mem_Ioo hS (Nat.succ_pos n)
    refine ⟨?_, constPiPosEigvalLower_mem_pointSpectrum hS (Nat.succ_pos n)⟩
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith [hmem.1, Real.pi_pos]
/-- Symmetry of negative and positive eigenvalues (`line 1448`). -/
theorem neg_pointSpectrum_unitConstPiOp_eq (V : ℂ) :
    {lam : ℝ | lam < 0 ∧ (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum} =
      Neg.neg '' {lam : ℝ | 0 < lam ∧ (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum} := by
  ext lam; refine ⟨fun ⟨hneg, hm⟩ ↦ ⟨-lam, ⟨neg_pos.2 hneg, ?_⟩, neg_neg lam⟩, ?_⟩
  · simpa using (neg_mem_pointSpectrum_unitConstPiOp_iff V lam).2 hm
  · rintro ⟨μ, ⟨hpos, hm⟩, rfl⟩
    exact ⟨neg_lt_zero.2 hpos, by simpa using (neg_mem_pointSpectrum_unitConstPiOp_iff V μ).2 hm⟩

/-! ### Sharp `O(1 / n³)` asymptotics (`Theorem lines 1430–1449`, Erratum E8) -/

private lemma arctan_sub_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.arctan u ∧ u - Real.arctan u ≤ u ^ 3 / 3 := by
  let f₁ : ℝ → ℝ := fun x ↦ x - Real.arctan x
  let f₂ : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - (x - Real.arctan x)
  have hf₁ : ∀ x : ℝ, HasDerivAt f₁ (x ^ 2 / (1 + x ^ 2)) x := fun x ↦
    ((hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)).congr_deriv
      (by have : (1 : ℝ) + x ^ 2 ≠ 0 := (by positivity); field_simp [this]; ring)
  have hf₂ : ∀ x : ℝ, HasDerivAt f₂ (x ^ 4 / (1 + x ^ 2)) x := fun x ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
      simpa using ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    exact (hp.sub (hf₁ x)).congr_deriv
      (by have : (1 : ℝ) + x ^ 2 ≠ 0 := (by positivity); field_simp [this]; ring)
  have h1 := (monotone_of_deriv_nonneg (fun x ↦ (hf₁ x).differentiableAt)
    fun x ↦ by rw [(hf₁ x).deriv]; positivity) hu
  have h2 := (monotone_of_deriv_nonneg (fun x ↦ (hf₂ x).differentiableAt)
    fun x ↦ by rw [(hf₂ x).deriv]; positivity) hu
  dsimp [f₁, f₂] at h1 h2; simp only [Real.arctan_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h1 h2
  exact ⟨h1, by linarith⟩
private lemma isBigO_inv_cube_of_bound {f : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n : ℕ, 1 ≤ n → |f n| ≤ C / (n : ℝ) ^ 3) :
    f =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨C, eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  have hnn : 0 ≤ (1 : ℝ) / (n : ℝ) ^ 3 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  simpa [div_eq_mul_inv] using hb n hn

/-- Explicit `O(1 / n³)` bound for `0 < S(V) ≤ 1` (`lines 1438, 1442` repaired). -/
theorem constPiPosEigvalUpper_asymptotic_bound {V : ℂ} (hS : 0 < spectralChar V) :
    ∀ n : ℕ, 1 ≤ n →
      |constPiPosEigvalUpper V hS n - ((2 * n + 1 : ℝ) * Real.pi -
        4 / ((2 * n + 1 : ℝ) * Real.pi * (spectralChar V)⁻¹))| ≤ 2 / (n : ℝ) ^ 3 := by
  intro n hn; set lam : ℝ := constPiPosEigvalUpper V hS n; set c : ℝ := (spectralChar V)⁻¹
  have hc : 1 ≤ c := (one_le_inv₀ hS).2 (spectralChar_le_one V); have hc0 : 0 < c := by linarith
  have hmem := constPiPosEigvalUpper_mem_Ioo hS hn; set δ : ℝ := (2 * n + 1 : ℝ) * Real.pi - lam
  have hδ : δ ∈ Ioo 0 Real.pi := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam_ge : 2 * ((n : ℝ) * Real.pi) ≤ lam := by linarith [hmem.1]
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have heig := constPiPosEigvalUpper_mem_pointSpectrum hS n
  rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS.ne' hlam0.ne'] at heig
  have htan : Real.tan (lam / 2) = (Real.tan (δ / 2))⁻¹ := by
    rw [show lam / 2 = (Real.pi / 2 - δ / 2) + (n : ℝ) * Real.pi by dsimp [δ]; ring,
      tan_add_nat_mul_pi, Real.tan_pi_div_two_sub]
  have htan_d_pos : 0 < Real.tan (δ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hδ.1]) (by linarith [hδ.2])
  set u : ℝ := 2 / (c * lam)
  have htan_eq : Real.tan (δ / 2) = u := by
    have heq := heig.2; rw [htan] at heq; have hne : Real.tan (δ / 2) ≠ 0 := htan_d_pos.ne'
    dsimp [u, c]; field_simp [hne, hc0.ne', hlam0.ne'] at heq ⊢; linarith
  have hδ_eq : δ = 2 * Real.arctan u := by
    have harct := Real.arctan_tan (x := δ / 2)
      (by linarith [hδ.1, Real.pi_pos]) (by linarith [hδ.2])
    rw [htan_eq] at harct; linarith
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu_le : u ≤ 1 / ((n : ℝ) * Real.pi) := by
    dsimp [u]; have hden : 2 * ((n : ℝ) * Real.pi) ≤ c * lam := by nlinarith
    rw [div_le_div_iff₀ (mul_pos hc0 hlam0) (mul_pos hn_pos Real.pi_pos)]; linarith
  have har := arctan_sub_bounds hu0
  have hδ_le : δ ≤ 2 / ((n : ℝ) * Real.pi) := by
    have h21 : 2 * (1 / ((n : ℝ) * Real.pi)) = 2 / ((n : ℝ) * Real.pi) := by ring
    linarith [har.1, hu_le, hδ_eq, h21]
  have h2n1 : 2 * ((n : ℝ) * Real.pi) ≤ (2 * n + 1 : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
  have hδ_sub : 2 * (u - Real.arctan u) = 4 / (c * lam) - δ := by rw [hδ_eq]; dsimp [u]; ring
  have hsplit : lam - ((2 * n + 1 : ℝ) * Real.pi - 4 / ((2 * n + 1 : ℝ) * Real.pi * c)) =
      -(4 * δ / ((2 * n + 1 : ℝ) * Real.pi * c * lam)) + 2 * (u - Real.arctan u) := by
    have h2n10 : (2 * n + 1 : ℝ) * Real.pi ≠ 0 := by positivity
    rw [hδ_sub]; dsimp [δ]; field_simp [h2n10, hc0.ne', hlam0.ne']; ring
  rw [hsplit]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hb1 : 4 * δ / ((2 * n + 1 : ℝ) * Real.pi * c * lam) ≤ 1 / (n : ℝ) ^ 3 := by
    have h42 : 4 * (2 / ((n : ℝ) * Real.pi)) = 8 / ((n : ℝ) * Real.pi) := by ring
    have hnum : 4 * δ ≤ 8 / ((n : ℝ) * Real.pi) := by linarith [hδ_le, h42]
    have h1 : 4 * ((n : ℝ) ^ 2 * Real.pi ^ 2) ≤ (2 * n + 1 : ℝ) * Real.pi * lam := by
      have hsq : 4 * ((n : ℝ) ^ 2 * Real.pi ^ 2) =
          (2 * ((n : ℝ) * Real.pi)) * (2 * ((n : ℝ) * Real.pi)) := by ring
      rw [hsq]; exact mul_le_mul h2n1 hlam_ge (by positivity) (by positivity)
    have hden : 4 * ((n : ℝ) ^ 2 * Real.pi ^ 2) ≤ (2 * n + 1 : ℝ) * Real.pi * c * lam := by
      have hm := mul_le_mul_of_nonneg_left hc
        (by positivity : 0 ≤ (2 * n + 1 : ℝ) * Real.pi * lam)
      linarith [show (2 * n + 1 : ℝ) * Real.pi * 1 * lam = (2 * n + 1 : ℝ) * Real.pi * lam by
        ring, show (2 * n + 1 : ℝ) * Real.pi * lam * c = (2 * n + 1 : ℝ) * Real.pi * c * lam by
        ring]
    have hq := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hpi3c : (8 : ℝ) ≤ 4 * Real.pi ^ 3 := by nlinarith [sq_nonneg Real.pi]
    have h8 : (8 / ((n : ℝ) * Real.pi)) / (4 * ((n : ℝ) ^ 2 * Real.pi ^ 2)) =
        8 / (4 * Real.pi ^ 3 * (n : ℝ) ^ 3) := by ring
    have hdiv := div_le_div_of_nonneg_right hpi3c
      (by positivity : 0 ≤ 4 * Real.pi ^ 3 * (n : ℝ) ^ 3)
    have hr : (4 * Real.pi ^ 3) / (4 * Real.pi ^ 3 * (n : ℝ) ^ 3) = 1 / (n : ℝ) ^ 3 := by
      field_simp [Real.pi_ne_zero, hn_pos.ne']
    linarith
  have hb2 : 2 * (u - Real.arctan u) ≤ 1 / (n : ℝ) ^ 3 := by
    have hu3 : u ^ 3 ≤ 1 / ((n : ℝ) ^ 3 * Real.pi ^ 3) := by
      simpa [div_pow, mul_pow] using pow_le_pow_left₀ hu0 hu_le 3
    have hpi3c : (2 : ℝ) ≤ 3 * Real.pi ^ 3 := by nlinarith [sq_nonneg Real.pi]
    have hdiv := div_le_div_of_nonneg_right hpi3c
      (by positivity : 0 ≤ 3 * Real.pi ^ 3 * (n : ℝ) ^ 3)
    have h2 : 2 * ((1 / ((n : ℝ) ^ 3 * Real.pi ^ 3)) / 3) =
        2 / (3 * Real.pi ^ 3 * (n : ℝ) ^ 3) := by ring
    have hr : (3 * Real.pi ^ 3) / (3 * Real.pi ^ 3 * (n : ℝ) ^ 3) = 1 / (n : ℝ) ^ 3 := by
      field_simp [Real.pi_ne_zero, hn_pos.ne']
    linarith [har.2]
  have habs := abs_add_le (-(4 * δ / ((2 * n + 1 : ℝ) * Real.pi * c * lam)))
    (2 * (u - Real.arctan u))
  have ha1 : 0 ≤ 4 * δ / ((2 * n + 1 : ℝ) * Real.pi * c * lam) :=
    div_nonneg (by linarith [hδ.1]) (by positivity)
  have ha2 : 0 ≤ 2 * (u - Real.arctan u) := by linarith [har.1]
  rw [abs_neg, abs_of_nonneg ha1, abs_of_nonneg ha2] at habs
  have h12 : (1 : ℝ) / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3 = 2 / (n : ℝ) ^ 3 := by ring
  linarith [habs, hb1, hb2, h12]

/-- Sharp `O(1 / n³)` asymptotics for `V = 2i` (`line 1438` repaired). -/
theorem resonant_posEigval_isBigO :
    (fun n : ℕ ↦ constPiPosEigvalUpper (2 * I) (by simp) n -
      ((2 * n + 1 : ℝ) * Real.pi - 4 / ((2 * n + 1 : ℝ) * Real.pi))) =O[atTop]
      fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3 :=
  isBigO_inv_cube_of_bound fun n hn ↦ by
    simpa [spectralChar_two_mul_I] using
      constPiPosEigvalUpper_asymptotic_bound (V := 2 * I) (by simp) n hn

/-- Sharp `O(1 / n³)` asymptotics for `1 < S(V)⁻¹` (`line 1442` repaired). -/
theorem one_lt_inv_posEigval_isBigO {V : ℂ} (hS : 0 < spectralChar V) :
    (fun n : ℕ ↦ constPiPosEigvalUpper V hS n - ((2 * n + 1 : ℝ) * Real.pi -
      4 / ((2 * n + 1 : ℝ) * Real.pi * (spectralChar V)⁻¹))) =O[atTop]
      fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3 :=
  isBigO_inv_cube_of_bound (constPiPosEigvalUpper_asymptotic_bound hS)

/-- Explicit `O(1 / n³)` bound for `S(V)⁻¹ < 0` (`line 1446` repaired). -/
theorem constPiPosEigvalLower_asymptotic_bound {V : ℂ} (hS : spectralChar V < 0) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |constPiPosEigvalLower V hS n - ((2 * n - 1 : ℝ) * Real.pi +
        4 / ((2 * n - 1 : ℝ) * Real.pi * |(spectralChar V)⁻¹|))| ≤ C / (n : ℝ) ^ 3 := by
  set ac : ℝ := |(spectralChar V)⁻¹|; have hinv_neg : (spectralChar V)⁻¹ < 0 := inv_lt_zero.2 hS
  have hac : 0 < ac := abs_pos.2 hinv_neg.ne
  have hS_eq : spectralChar V = -(ac⁻¹) := by
    rw [show ac = -(spectralChar V)⁻¹ from abs_of_neg hinv_neg, inv_neg, inv_inv, neg_neg]
  refine ⟨16 / (ac ^ 2 * Real.pi ^ 3) + 16 / (3 * ac ^ 3 * Real.pi ^ 3), by positivity,
    fun n hn ↦ ?_⟩
  set lam : ℝ := constPiPosEigvalLower V hS n
  have hmem := constPiPosEigvalLower_mem_Ioo hS hn; set δ : ℝ := lam - (2 * n - 1 : ℝ) * Real.pi
  have hδ : δ ∈ Ioo 0 Real.pi := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2nm1_pi : (n : ℝ) * Real.pi ≤ (2 * n - 1 : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
  have h2nm1_pos : 0 < (2 * n - 1 : ℝ) * Real.pi :=
    lt_of_lt_of_le (mul_pos hn_pos Real.pi_pos) h2nm1_pi
  have hlam_ge : (n : ℝ) * Real.pi ≤ lam := h2nm1_pi.trans hmem.1.le
  have hlam0 : 0 < lam := lt_of_lt_of_le (mul_pos hn_pos Real.pi_pos) hlam_ge
  have heig := constPiPosEigvalLower_mem_pointSpectrum hS hn
  rw [mem_pointSpectrum_unitConstPiOp_iff_tan_div hS.ne hlam0.ne'] at heig
  have htan : Real.tan (lam / 2) = -(Real.tan (δ / 2))⁻¹ := by
    rw [show lam / 2 = -(Real.pi / 2 - δ / 2) + (n : ℝ) * Real.pi by dsimp [δ]; ring,
      tan_add_nat_mul_pi, Real.tan_neg, Real.tan_pi_div_two_sub]
  have htan_d_pos : 0 < Real.tan (δ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hδ.1]) (by linarith [hδ.2])
  set u : ℝ := 2 / (ac * lam)
  have htan_eq : Real.tan (δ / 2) = u := by
    have heq := heig.2; rw [htan, hS_eq] at heq; have hne : Real.tan (δ / 2) ≠ 0 := htan_d_pos.ne'
    dsimp [u]; field_simp [hne, hac.ne', hlam0.ne'] at heq ⊢; linarith
  have hδ_eq : δ = 2 * Real.arctan u := by
    have harct := Real.arctan_tan (x := δ / 2)
      (by linarith [hδ.1, Real.pi_pos]) (by linarith [hδ.2])
    rw [htan_eq] at harct; linarith
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu_le : u ≤ 2 / (ac * ((n : ℝ) * Real.pi)) := by
    dsimp [u]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hlam_ge hac.le)
  have har := arctan_sub_bounds hu0
  have hδ_le : δ ≤ 4 / (ac * ((n : ℝ) * Real.pi)) := by
    have h22 : 2 * (2 / (ac * ((n : ℝ) * Real.pi))) = 4 / (ac * ((n : ℝ) * Real.pi)) := by ring
    linarith [har.1, hu_le, hδ_eq, h22]
  have hδ_sub : 2 * (u - Real.arctan u) = 4 / (ac * lam) - δ := by rw [hδ_eq]; dsimp [u]; ring
  have hsplit : lam - ((2 * n - 1 : ℝ) * Real.pi + 4 / ((2 * n - 1 : ℝ) * Real.pi * ac)) =
      -(4 * δ / (ac * lam * ((2 * n - 1 : ℝ) * Real.pi)) + 2 * (u - Real.arctan u)) := by
    rw [hδ_sub]; dsimp [δ]; field_simp [show (2 * (n : ℝ) - 1) ≠ 0 by linarith,
      Real.pi_ne_zero, hac.ne', hlam0.ne']; ring
  rw [hsplit, abs_neg, abs_of_nonneg (add_nonneg (div_nonneg (by linarith [hδ.1]) (by positivity))
    (by linarith [har.1]))]
  have hb1 : 4 * δ / (ac * lam * ((2 * n - 1 : ℝ) * Real.pi)) ≤
      (16 / (ac ^ 2 * Real.pi ^ 3)) / (n : ℝ) ^ 3 := by
    have h44 : 4 * (4 / (ac * ((n : ℝ) * Real.pi))) = 16 / (ac * ((n : ℝ) * Real.pi)) := by ring
    have hnum : 4 * δ ≤ 16 / (ac * ((n : ℝ) * Real.pi)) := by linarith [hδ_le, h44]
    have hden : ac * ((n : ℝ) * Real.pi) * ((n : ℝ) * Real.pi) ≤
        ac * lam * ((2 * n - 1 : ℝ) * Real.pi) := mul_le_mul
      (mul_le_mul_of_nonneg_left hlam_ge hac.le) h2nm1_pi (by positivity) (by positivity)
    have hq := div_le_div₀ (by positivity) hnum (by positivity) hden
    have heq : (16 / (ac * ((n : ℝ) * Real.pi))) /
        (ac * ((n : ℝ) * Real.pi) * ((n : ℝ) * Real.pi)) =
        (16 / (ac ^ 2 * Real.pi ^ 3)) / (n : ℝ) ^ 3 := by ring
    linarith
  have hb2 : 2 * (u - Real.arctan u) ≤ (16 / (3 * ac ^ 3 * Real.pi ^ 3)) / (n : ℝ) ^ 3 := by
    have hu3 : u ^ 3 ≤ (2 / (ac * ((n : ℝ) * Real.pi))) ^ 3 := pow_le_pow_left₀ hu0 hu_le 3
    have heq : 2 * ((2 / (ac * ((n : ℝ) * Real.pi))) ^ 3 / 3) =
        (16 / (3 * ac ^ 3 * Real.pi ^ 3)) / (n : ℝ) ^ 3 := by ring
    linarith [har.2]
  have hr : (16 / (ac ^ 2 * Real.pi ^ 3)) / (n : ℝ) ^ 3 +
      (16 / (3 * ac ^ 3 * Real.pi ^ 3)) / (n : ℝ) ^ 3 =
      (16 / (ac ^ 2 * Real.pi ^ 3) + 16 / (3 * ac ^ 3 * Real.pi ^ 3)) / (n : ℝ) ^ 3 := by ring
  linarith

/-- Sharp `O(1 / n³)` asymptotics for `S(V)⁻¹ < 0` (`line 1446` repaired). -/
theorem inv_lt_zero_posEigval_isBigO {V : ℂ} (hS : spectralChar V < 0) :
    (fun n : ℕ ↦ constPiPosEigvalLower V hS n - ((2 * n - 1 : ℝ) * Real.pi +
      4 / ((2 * n - 1 : ℝ) * Real.pi * |(spectralChar V)⁻¹|))) =O[atTop]
      fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3 := by
  obtain ⟨_, _, hb⟩ := constPiPosEigvalLower_asymptotic_bound hS
  exact isBigO_inv_cube_of_bound hb

/-! ### Erratum E8 counterexamples (`lines 1438, 1442, 1446`) -/

private lemma not_isBigO_inv_lin_inv_cube {a : ℝ} (ha : 0 < a) {d : ℤ} :
    ¬ ((fun n : ℕ ↦ a / ((2 * n + d : ℝ) * Real.pi)) =O[atTop]
      fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) := by
  intro hbig; rw [Asymptotics.isBigO_iff] at hbig; obtain ⟨C, hC⟩ := hbig
  rw [eventually_atTop] at hC; obtain ⟨N, hN⟩ := hC
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max (1 : ℝ) (Int.natAbs d : ℝ)) (4 * C * Real.pi / a))
  have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hM.le
  have hMd : |(d : ℝ)| ≤ M := by
    have h1 : ((Int.natAbs d : ℕ) : ℝ) < M :=
      (le_max_right _ _ |>.trans (le_max_left _ _)).trans_lt hM
    simpa [Int.cast_abs] using h1.le
  set n : ℕ := max N M; have hnN : N ≤ n := le_max_left N M
  have hnM : (M : ℝ) ≤ n := by exact_mod_cast le_max_right N M
  have hn1 : (1 : ℝ) ≤ n := hM1.trans hnM
  have hdn : (2 * n + d : ℝ) ≤ 3 * n := by linarith [(le_abs_self (d : ℝ)).trans (hMd.trans hnM)]
  have h2nd_pos : 0 < (2 * n + d : ℝ) := by linarith [neg_le_of_abs_le (hMd.trans hnM)]
  have hb := hN n hnN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
    abs_of_pos (by positivity)] at hb
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left (le_trans (by positivity) hb) (by positivity)
  have hlow : a / (3 * n * Real.pi) ≤ a / ((2 * n + d : ℝ) * Real.pi) :=
    div_le_div_of_nonneg_left ha.le (mul_pos h2nd_pos Real.pi_pos)
      (mul_le_mul_of_nonneg_right hdn Real.pi_pos.le)
  have hC_lt : C * (1 / (n : ℝ) ^ 3) < a / (3 * n * Real.pi) := by
    have hn_gt : 4 * C * Real.pi / a < n := (le_max_right _ _).trans_lt hM |>.trans_le hnM
    have h1 : 4 * C * Real.pi < a * n := by linarith [(div_lt_iff₀ ha).1 hn_gt]
    have h1' : a * (n : ℝ) ≤ a * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [hn1]) ha.le
    have h2 : 3 * C * Real.pi < a * (n : ℝ) ^ 2 := by linarith [mul_nonneg hC0 Real.pi_pos.le]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
  linarith

/-- **Erratum E8 (`line 1438`)**: for `V = 2i`, replacing coefficient `4` with printed `2` fails
to yield an `O(1 / n³)` remainder. -/
theorem resonant_printed_coeff2_not_isBigO_inv_cube :
    ¬ ((fun n : ℕ ↦ constPiPosEigvalUpper (2 * I) (by simp) n -
        ((2 * n + 1 : ℝ) * Real.pi - 2 / ((2 * n + 1 : ℝ) * Real.pi))) =O[atTop]
      fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) := by
  intro hprint
  have hdiff : (fun n : ℕ ↦ (2 : ℝ) / ((2 * n + (1 : ℤ) : ℝ) * Real.pi)) =O[atTop]
      fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3 :=
    (resonant_posEigval_isBigO.sub hprint).congr'
      (Eventually.of_forall fun n ↦ by push_cast; ring) EventuallyEq.rfl
  exact not_isBigO_inv_lin_inv_cube (by norm_num) (d := 1) hdiff

/-- **Erratum E8 (`line 1446`)**: for `V = 2` (`S(2) = -1 < 0`), every `n ≥ 1` eigenvalue
strictly exceeds `(2n - 1)π` (hence the printed `- 2 / (...)` expression), and the printed
formula fails to approximate `λ_n` up to `O(1 / n³)`. -/
theorem neg_spectralChar_printed_sign_and_coeff_counterexample :
    spectralChar (2 : ℂ) = -1 ∧
      (∀ n : ℕ, 1 ≤ n →
        (2 * n - 1 : ℝ) * Real.pi - 2 / ((2 * n - 1 : ℝ) * Real.pi * |(spectralChar (2 : ℂ))⁻¹|) <
          constPiPosEigvalLower (2 : ℂ) (by rw [spectralChar_def]; norm_num) n) ∧
      ¬ ((fun n : ℕ ↦ constPiPosEigvalLower (2 : ℂ) (by rw [spectralChar_def]; norm_num) n -
          ((2 * n - 1 : ℝ) * Real.pi -
            2 / ((2 * n - 1 : ℝ) * Real.pi * |(spectralChar (2 : ℂ))⁻¹|))) =O[atTop]
        fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) := by
  have hs : spectralChar (2 : ℂ) = -1 := by rw [spectralChar_def]; norm_num
  have hinv2 : |(spectralChar (2 : ℂ))⁻¹| = 1 := by rw [hs]; norm_num
  refine ⟨hs, fun n hn ↦ ?_, fun hprint ↦ ?_⟩
  · have hmem := constPiPosEigvalLower_mem_Ioo (V := (2 : ℂ)) (by rw [hs]; norm_num) hn
    have h2n1 : 0 < (2 * n - 1 : ℝ) * Real.pi * |(spectralChar (2 : ℂ))⁻¹| := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [hinv2, mul_one]; exact mul_pos (by linarith) Real.pi_pos
    linarith [hmem.1, div_pos (by norm_num : (0 : ℝ) < 2) h2n1]
  · have hdiff : (fun n : ℕ ↦ (6 : ℝ) / ((2 * n + (-1 : ℤ) : ℝ) * Real.pi)) =O[atTop]
        fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3 :=
      ((inv_lt_zero_posEigval_isBigO (V := (2 : ℂ)) (by rw [hs]; norm_num)).sub
        hprint).neg_left.congr' (Eventually.of_forall fun n ↦ by
          simp only [hinv2, mul_one]; push_cast; ring) EventuallyEq.rfl
    exact not_isBigO_inv_lin_inv_cube (by norm_num) (d := -1) hdiff

end
end Papers.arxiv_2312_15775
