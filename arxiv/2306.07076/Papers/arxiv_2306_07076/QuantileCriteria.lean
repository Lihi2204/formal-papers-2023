module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.EnclosingDisk

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth Quantile Criteria for $T^*_{c_2}(z)$

Formalizes Corollary 2.12 (`corapplica3` (1)–(2), `\eqref{eqF}`, `\eqref{tcF1}`, `\eqref{tcF2}`,
`\eqref{funcw}`) and its remarks in Section 2 of Patrick Maheux, *"Upper bounds for the blow-up
time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2306_07076.pksQuantileSq`,
  `Papers.arxiv_2306_07076.pksQuantileF`,
  `Papers.arxiv_2306_07076.pksQuantileFInv`,
  `Papers.arxiv_2306_07076.pksQuantileS`:
  squared radial quantile $h_z(t) = [g_z^\leftarrow(t)]^2$, auxiliary map
  $F(X) = X + e^X (h/h')(e^{-X})$, inverse $F^{-1}$, and critical quantile value $S(Y)$.
* `Papers.arxiv_2306_07076.pksDivDeriv_a_pos_of_deriv_pos`,
  `Papers.arxiv_2306_07076.pksQuantileS_eq_deriv_form`:
  positivity remark $(h/h')(a^+) > 0$ from $h'(a^+) > 0$ and derivative formula for $S(Y)$.
* `Papers.arxiv_2306_07076.pksUpperBoundTwoPoint_eq_limit_one_of_tendsto`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwoPoint_eq_limit_one`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwoPoint_origin_eq_limit_one`:
  boundary-attained formula $T^*_{c_2}(z) = h(1^-) / (4 \ln(1/a))$.
* `Papers.arxiv_2306_07076.pksUpperBoundTwoPoint_eq_s_inv`,
  `Papers.arxiv_2306_07076.pksUpperBoundTwoPoint_origin_eq_s_inv`:
  interior-attained formula $T^*_{c_2}(z) = S(\ln(1/a))$.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * `corapplica3` (1)–(2), `\eqref{eqF}`, `\eqref{tcF1}`, `\eqref{tcF2}`, `\eqref{funcw}`,
    and remarks (`lines 1653–1915`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped ENNReal NNReal

/-! ### Smooth Quantile Criteria -/

section QuantileCriteria

/-- Squared radial quantile $h_z(t) := [g_z^{\leftarrow}(t)]^2$. -/
@[expose]
def pksQuantileSq (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  pksRadialQuantile n₀ z t ^ 2

theorem pksQuantileSq_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    pksQuantileSq n₀ z t = pksRadialQuantile n₀ z t ^ 2 := rfl

@[simp, grind =]
theorem pksQuantileSq_zero_fun (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    pksQuantileSq 0 z t = 0 := by
  rw [pksQuantileSq_def, pksRadialQuantile_def]
  rcases le_or_gt t 0 with ht | ht
  · have hset : {ρ : ℝ | 0 < ρ ∧ t ≤ pksRadialCdf 0 z ρ} = Set.Ioi 0 := by
      ext ρ; simp [ht]
    rw [hset, csInf_Ioi]; norm_num
  · have hset : {ρ : ℝ | 0 < ρ ∧ t ≤ pksRadialCdf 0 z ρ} = ∅ := by
      ext ρ; simp [not_le_of_gt ht]
    rw [hset, Real.sInf_empty]; norm_num

theorem pksQuantileSq_nonneg (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : 0 ≤ pksQuantileSq n₀ z t := by
  rw [pksQuantileSq_def]; exact sq_nonneg _

theorem pksQuantileSq_pos {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hM : 0 < ∫ x, n₀ x) (z : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < pksQuantileSq n₀ z t := by
  rw [pksQuantileSq_def]; exact sq_pos_of_pos (pksRadialQuantile_pos hn₀_int hM z ht0 ht1)

theorem pksQuantileSq_mono {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀)
    (hM : 0 < ∫ x, n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOn (pksQuantileSq n₀ z) (Set.Ioo 0 1) := by
  intro t₁ ht₁ t₂ ht₂ h₁₂; rw [pksQuantileSq_def, pksQuantileSq_def]
  have h1 := pksRadialQuantile_pos hn₀_int hM z ht₁.1 ht₁.2
  have h2 := pksRadialQuantile_mono hn₀_int hM z ht₁ ht₂ h₁₂; nlinarith

/-- Smooth quantile auxiliary map $F(X) := X + e^X (h / h')(e^{-X})$. -/
@[expose]
def pksQuantileF (h : ℝ → ℝ) (X : ℝ) : ℝ :=
  X + Real.exp X * (h (Real.exp (-X)) / deriv h (Real.exp (-X)))

theorem pksQuantileF_def (h : ℝ → ℝ) (X : ℝ) :
    pksQuantileF h X = X + Real.exp X * (h (Real.exp (-X)) / deriv h (Real.exp (-X))) := rfl

@[simp, grind =]
theorem pksQuantileF_zero_fun (X : ℝ) :
    pksQuantileF 0 X = X := by
  simp [pksQuantileF_def]

/-- Right-continuous inverse $F^{-1}(Y) := \inf \{X \in (0, \ln(1/a)) : Y \le F(X)\}$ on
`Im F`. -/
@[expose]
def pksQuantileFInv (h : ℝ → ℝ) (a Y : ℝ) : ℝ :=
  sInf {X : ℝ | X ∈ Set.Ioo 0 (Real.log (1 / a)) ∧ Y ≤ pksQuantileF h X}

theorem pksQuantileFInv_def (h : ℝ → ℝ) (a Y : ℝ) :
    pksQuantileFInv h a Y =
      sInf {X : ℝ | X ∈ Set.Ioo 0 (Real.log (1 / a)) ∧ Y ≤ pksQuantileF h X} := rfl

@[simp, grind =]
theorem pksQuantileFInv_one_right (h : ℝ → ℝ) (Y : ℝ) :
    pksQuantileFInv h 1 Y = 0 := by
  simp [pksQuantileFInv_def]

/-- Critical quantile value $S(Y) := h(e^{-F^{-1}(Y)}) / (4 (Y - F^{-1}(Y)))$. -/
@[expose]
def pksQuantileS (h : ℝ → ℝ) (a Y : ℝ) : ℝ :=
  h (Real.exp (-pksQuantileFInv h a Y)) / (4 * (Y - pksQuantileFInv h a Y))

theorem pksQuantileS_def (h : ℝ → ℝ) (a Y : ℝ) :
    pksQuantileS h a Y =
      h (Real.exp (-pksQuantileFInv h a Y)) / (4 * (Y - pksQuantileFInv h a Y)) := rfl

@[simp, grind =]
theorem pksQuantileS_zero_fun (a Y : ℝ) :
    pksQuantileS 0 a Y = 0 := by
  simp [pksQuantileS_def]

private lemma exp_neg_mem_Ioo_of_mem_Ioo {a X : ℝ} (ha_pos : 0 < a)
    (hX : X ∈ Set.Ioo 0 (Real.log (1 / a))) : Real.exp (-X) ∈ Set.Ioo a 1 :=
  ⟨by rw [← Real.exp_log ha_pos, show Real.log a = -Real.log (1 / a) by rw [one_div, Real.log_inv,
    neg_neg]]; exact Real.exp_lt_exp.mpr (neg_lt_neg hX.2),
   Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hX.1)⟩

/-- Congruence of `pksQuantileF` on `(0, \ln(1/a))` under equality on `(a, 1)`. -/
theorem pksQuantileF_congr_Ioo {h₁ h₂ : ℝ → ℝ} {a : ℝ} (ha_pos : 0 < a)
    (heq : Set.EqOn h₁ h₂ (Set.Ioo a 1)) :
    Set.EqOn (pksQuantileF h₁) (pksQuantileF h₂) (Set.Ioo 0 (Real.log (1 / a))) := fun X hX ↦ by
  have ht := exp_neg_mem_Ioo_of_mem_Ioo ha_pos hX
  rw [pksQuantileF_def, pksQuantileF_def, heq ht,
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) heq).deriv_eq]

/-- Congruence of `pksQuantileFInv` under equality on `(a, 1)`. -/
theorem pksQuantileFInv_congr_Ioo {h₁ h₂ : ℝ → ℝ} {a : ℝ} (ha_pos : 0 < a)
    (heq : Set.EqOn h₁ h₂ (Set.Ioo a 1)) (Y : ℝ) :
    pksQuantileFInv h₁ a Y = pksQuantileFInv h₂ a Y := by
  have hF := pksQuantileF_congr_Ioo ha_pos heq
  rw [pksQuantileFInv_def, pksQuantileFInv_def]; congr 1; ext X
  simp only [Set.mem_ofPred_eq]; exact and_congr_right fun hX ↦ by rw [hF hX]

/-- Congruence of `pksQuantileS` under equality on `(a, 1)` when `pksQuantileFInv` lies in
`(0, \ln(1/a))`. -/
theorem pksQuantileS_congr_Ioo {h₁ h₂ : ℝ → ℝ} {a Y : ℝ} (ha_pos : 0 < a)
    (heq : Set.EqOn h₁ h₂ (Set.Ioo a 1))
    (hmem : pksQuantileFInv h₁ a Y ∈ Set.Ioo 0 (Real.log (1 / a))) :
    pksQuantileS h₁ a Y = pksQuantileS h₂ a Y := by
  rw [pksQuantileS_def, pksQuantileS_def, ← pksQuantileFInv_congr_Ioo ha_pos heq Y,
    heq (exp_neg_mem_Ioo_of_mem_Ioo ha_pos hmem)]

theorem pksQuantileFInv_eq_of_eq {h : ℝ → ℝ} {a Y X₀ : ℝ}
    (hF_strict : StrictMonoOn (pksQuantileF h) (Set.Ioo 0 (Real.log (1 / a))))
    (hX₀ : X₀ ∈ Set.Ioo 0 (Real.log (1 / a))) (heq : pksQuantileF h X₀ = Y) :
    pksQuantileFInv h a Y = X₀ := by
  have hset : {X : ℝ | X ∈ Set.Ioo 0 (Real.log (1 / a)) ∧ Y ≤ pksQuantileF h X} =
      Set.Ico X₀ (Real.log (1 / a)) := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ico]
    refine ⟨fun ⟨hX, hY⟩ ↦ ⟨?_, hX.2⟩, fun ⟨hX₀X, hXa⟩ ↦ ⟨⟨hX₀.1.trans_le hX₀X, hXa⟩,
      heq ▸ hF_strict.monotoneOn hX₀ ⟨hX₀.1.trans_le hX₀X, hXa⟩ hX₀X⟩⟩
    by_contra hlt; push Not at hlt; have := hF_strict hX hX₀ hlt; linarith
  rw [pksQuantileFInv_def, hset]
  exact le_antisymm (csInf_le ⟨X₀, fun _ h ↦ h.1⟩ ⟨le_rfl, hX₀.2⟩)
    (le_csInf ⟨X₀, le_rfl, hX₀.2⟩ fun _ h ↦ h.1)

/-- **Positivity of `(h/h')(a^+)` from `h'(a^+) > 0`:** since `g_z(0) = 0`, `g_z` is continuous,
and `M > 8π`, the quantile square `h = (g_z^←)^2` has strictly positive right limit
`h(a^+) ≥ h(a) > 0`, so `h'(a^+) > 0` implies `(h/h')(a^+) > 0`. -/
theorem pksDivDeriv_a_pos_of_deriv_pos {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hM : 8 * π < ∫ x, n₀ x) (z : EuclideanSpace ℝ (Fin 2))
    {d : ℝ} (hd : Tendsto (deriv (pksQuantileSq n₀ z))
      (𝓝[>] (pksThresholdRatio (∫ x, n₀ x))) (𝓝 d)) (hd_pos : 0 < d) :
    ∃ ha : ℝ, 0 < ha ∧
      Tendsto (pksQuantileSq n₀ z) (𝓝[>] (pksThresholdRatio (∫ x, n₀ x))) (𝓝 ha) ∧
      0 < ha / d ∧ Tendsto (fun t : ℝ ↦ pksQuantileSq n₀ z t / deriv (pksQuantileSq n₀ z) t)
        (𝓝[>] (pksThresholdRatio (∫ x, n₀ x))) (𝓝 (ha / d)) := by
  set M : ℝ := ∫ x, n₀ x; set a : ℝ := pksThresholdRatio M
  have hM_pos : 0 < M := by linarith [pi_pos]
  have ha_pos := pksThresholdRatio_pos hM; have ha_lt := pksThresholdRatio_lt_one hM
  have hbdd : BddBelow (pksQuantileSq n₀ z '' Set.Ioo a 1) := by
    refine ⟨pksQuantileSq n₀ z a, ?_⟩; rintro _ ⟨t, ht, rfl⟩
    exact pksQuantileSq_mono hn₀_int hM_pos z ⟨ha_pos, ha_lt⟩ ⟨ha_pos.trans ht.1, ht.2⟩ ht.1.le
  set ha : ℝ := sInf (pksQuantileSq n₀ z '' Set.Ioo a 1)
  have hne : (Set.Ioo a 1).Nonempty := ⟨(a + 1) / 2, by linarith, by linarith⟩
  have hha_ge : pksQuantileSq n₀ z a ≤ ha := by
    refine le_csInf (hne.image _) ?_; rintro _ ⟨t, ht, rfl⟩
    exact pksQuantileSq_mono hn₀_int hM_pos z ⟨ha_pos, ha_lt⟩ ⟨ha_pos.trans ht.1, ht.2⟩ ht.1.le
  have hha_pos := (pksQuantileSq_pos hn₀_int hM_pos z ha_pos ha_lt).trans_le hha_ge
  have htend_h := ((pksQuantileSq_mono hn₀_int hM_pos z).mono
    (Set.Ioo_subset_Ioo_left ha_pos.le)).tendsto_nhdsWithin_Ioo_right hne hbdd
  exact ⟨ha, hha_pos, htend_h, div_pos hha_pos hd_pos, htend_h.div hd hd_pos.ne'⟩

/-- **Second formula for `S(Y)`:** for `Y ∈ pksQuantileF h '' Ioo 0 (ln(1/a))` with
`h, h' > 0` on `(a, 1)` and `F` strictly increasing on `(0, ln(1/a))`,
`S(Y) = (1 / 4) * exp (-F⁻¹(Y)) * h' (exp (-F⁻¹(Y)))`. -/
theorem pksQuantileS_eq_deriv_form {h : ℝ → ℝ} {a Y : ℝ} (ha_pos : 0 < a)
    (hF_strict : StrictMonoOn (pksQuantileF h) (Set.Ioo 0 (Real.log (1 / a))))
    (hpos : ∀ t ∈ Set.Ioo a 1, 0 < h t) (hderiv_pos : ∀ t ∈ Set.Ioo a 1, 0 < deriv h t)
    (hY : Y ∈ pksQuantileF h '' Set.Ioo 0 (Real.log (1 / a))) :
    pksQuantileS h a Y = (1 / 4 : ℝ) * Real.exp (-pksQuantileFInv h a Y) *
      deriv h (Real.exp (-pksQuantileFInv h a Y)) := by
  obtain ⟨X₀, hX₀, rfl⟩ := hY; have ht := exp_neg_mem_Ioo_of_mem_Ioo ha_pos hX₀
  have hh_ne : h (Real.exp (-X₀)) ≠ 0 := (hpos _ ht).ne'
  have hd_ne : deriv h (Real.exp (-X₀)) ≠ 0 := (hderiv_pos _ ht).ne'
  have hexp_eq : Real.exp X₀ = (Real.exp (-X₀))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hexp_ne : Real.exp (-X₀) ≠ 0 := (Real.exp_pos (-X₀)).ne'
  rw [pksQuantileS_def, pksQuantileFInv_eq_of_eq hF_strict hX₀ rfl, pksQuantileF_def]
  have hdiff : X₀ + Real.exp X₀ * (h (Real.exp (-X₀)) / deriv h (Real.exp (-X₀))) - X₀ =
      Real.exp X₀ * (h (Real.exp (-X₀)) / deriv h (Real.exp (-X₀))) := by ring
  rw [hdiff, hexp_eq]; field_simp

private lemma hasDerivAt_quantileRatio {h : ℝ → ℝ} {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < 1)
    (hdiff : DifferentiableOn ℝ h (Set.Ioo a 1)) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ h (a ^ t) / (1 - t))
      (((deriv h (a ^ θ) * (a ^ θ * Real.log a)) * (1 - θ) - h (a ^ θ) * (-1)) /
        (1 - θ) ^ 2) θ := by
  have ha_pow_gt : a < a ^ θ := by
    nth_rw 1 [← Real.rpow_one a]; exact Real.rpow_lt_rpow_of_exponent_gt ha_pos ha_lt hθ.2
  have hd_h := (hdiff.differentiableAt
    (Ioo_mem_nhds ha_pow_gt (Real.rpow_lt_one ha_pos.le ha_lt hθ.1))).hasDerivAt
  have hd_pow : HasDerivAt (fun t : ℝ ↦ a ^ t) (a ^ θ * Real.log a) θ := by
    refine (((hasDerivAt_id' θ).const_mul (Real.log a)).exp.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ Real.rpow_def_of_pos ha_pos t)).congr_deriv ?_
    rw [Real.rpow_def_of_pos ha_pos θ, mul_one]
  have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) θ := by
    simpa only [Pi.sub_def, zero_sub] using (hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id' θ)
  exact (hd_h.comp θ hd_pow).div hd_den (sub_ne_zero.mpr hθ.2.ne')

private lemma deriv_quantileRatio_eq_mul_sub {h : ℝ → ℝ} {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < 1)
    (hdiff : DifferentiableOn ℝ h (Set.Ioo a 1)) (hderiv_pos : ∀ t ∈ Set.Ioo a 1, 0 < deriv h t)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ deriv (fun t : ℝ ↦ h (a ^ t) / (1 - t)) θ =
      c * (pksQuantileF h (θ * Real.log (1 / a)) - Real.log (1 / a)) := by
  have hd := hasDerivAt_quantileRatio ha_pos ha_lt hdiff hθ; set X : ℝ := θ * Real.log (1 / a)
  have hlog_inv : Real.log (1 / a) = -Real.log a := by rw [one_div, Real.log_inv]
  have hexp_eq : Real.exp (-X) = a ^ θ := by
    rw [Real.rpow_def_of_pos ha_pos θ]; congr 1; dsimp only [X]; rw [hlog_inv]; ring
  have hd_pos := hderiv_pos _ ⟨by
    nth_rw 1 [← Real.rpow_one a]; exact Real.rpow_lt_rpow_of_exponent_gt ha_pos ha_lt hθ.2,
    Real.rpow_lt_one ha_pos.le ha_lt hθ.1⟩
  have hd_ne : deriv h (a ^ θ) ≠ 0 := hd_pos.ne'
  have h1θ_ne : 1 - θ ≠ 0 := (sub_pos.mpr hθ.2).ne'
  set c : ℝ := deriv h (a ^ θ) * a ^ θ / (1 - θ) ^ 2
  refine ⟨c, div_pos (mul_pos hd_pos (Real.rpow_pos_of_pos ha_pos θ))
    (sq_pos_of_pos (sub_pos.mpr hθ.2)), ?_⟩
  rw [hd.deriv, pksQuantileF_def, hexp_eq]
  have hexp_X : Real.exp X = (a ^ θ)⁻¹ := by rw [← hexp_eq, Real.exp_neg, inv_inv]
  have hapow_ne : a ^ θ ≠ 0 := (Real.rpow_pos_of_pos ha_pos θ).ne'
  have hlog_a : Real.log a = -Real.log (1 / a) := by linarith [hlog_inv]
  rw [hlog_a, hexp_X]; dsimp only [c, X]; field_simp; ring

private lemma tendsto_pksQuantileF_zero_right {h : ℝ → ℝ} {L1 : ℝ}
    (ht : Tendsto (fun t : ℝ ↦ h t / deriv h t) (𝓝[<] 1) (𝓝 L1)) :
    Tendsto (pksQuantileF h) (𝓝[>] 0) (𝓝 L1) := by
  have hexp_tend : Tendsto (fun X : ℝ ↦ Real.exp (-X)) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hcont : ContinuousAt (fun X : ℝ ↦ Real.exp (-X)) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with X hX
         exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hX)⟩
  have hexp1 : Tendsto (fun X : ℝ ↦ Real.exp X) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.exp_zero] using
      (Real.continuous_exp.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun X ↦ X + Real.exp X * (h (Real.exp (-X)) / deriv h (Real.exp (-X))))
      (𝓝[>] 0) (𝓝 (0 + 1 * L1)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add (hexp1.mul (ht.comp hexp_tend))
  rw [zero_add, one_mul] at hlim; exact hlim.congr fun X ↦ (pksQuantileF_def h X).symm

private lemma tendsto_pksQuantileF_left_log_inv {h : ℝ → ℝ} {a L2 : ℝ} (ha_pos : 0 < a)
    (ht : Tendsto (fun t : ℝ ↦ h t / deriv h t) (𝓝[>] a) (𝓝 L2)) :
    Tendsto (pksQuantileF h) (𝓝[<] (Real.log (1 / a))) (𝓝 (Real.log (1 / a) + a⁻¹ * L2)) := by
  have hval : Real.exp (-Real.log (1 / a)) = a := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log ha_pos]
  have hexp_tend : Tendsto (fun X : ℝ ↦ Real.exp (-X)) (𝓝[<] (Real.log (1 / a))) (𝓝[>] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hcont : ContinuousAt (fun X : ℝ ↦ Real.exp (-X)) (Real.log (1 / a)) := by fun_prop
      simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with X hX
         have hlog : Real.log a = -Real.log (1 / a) := by rw [one_div, Real.log_inv, neg_neg]
         rw [← Real.exp_log ha_pos, hlog]; exact Real.exp_lt_exp.mpr (neg_lt_neg hX)⟩
  have hexp_val : Tendsto (fun X : ℝ ↦ Real.exp X) (𝓝[<] (Real.log (1 / a))) (𝓝 a⁻¹) := by
    have hv : Real.exp (Real.log (1 / a)) = a⁻¹ := by
      rw [one_div, Real.exp_log (inv_pos.mpr ha_pos)]
    simpa only [hv] using (Real.continuous_exp.continuousAt
      (x := Real.log (1 / a))).tendsto.mono_left nhdsWithin_le_nhds
  exact ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add
    (hexp_val.mul (ht.comp hexp_tend))).congr fun X ↦ (pksQuantileF_def h X).symm

private lemma pksUpperBoundTwoPoint_eq_of_sInf_quantileRatio {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    (z : EuclideanSpace ℝ (Fin 2)) {val : ℝ}
    (hsInf : sInf ((fun θ : ℝ ↦ pksQuantileSq n₀ z
      (pksThresholdRatio (∫ x, n₀ x) ^ θ) / (1 - θ)) '' Set.Ioo 0 1) = val) :
    (pksUpperBoundTwoPoint n₀ z).toReal =
        val / (4 * Real.log (1 / pksThresholdRatio (∫ x, n₀ x))) ∧
      pksUpperBoundTwoPoint n₀ z =
        ENNReal.ofReal (val / (4 * Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))) := by
  set M : ℝ := ∫ x, n₀ x; set a : ℝ := pksThresholdRatio M
  have hlog_eq : Real.log (1 + (M - 8 * π) / (2 * M)) = Real.log (1 / a) := by
    rw [one_div, ← inv_pksThresholdRatio hM]
  have hS_eq : ((fun θ : ℝ ↦ pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ)) '' Set.Ioo 0 1) =
      ((fun θ : ℝ ↦ pksQuantileSq n₀ z (a ^ θ) / (1 - θ)) '' Set.Ioo 0 1) := by
    ext y; simp only [pksQuantileSq_def]
  have hq := pksUpperBoundTwoPoint_eq_quantile_inf hn₀_int hn₀_nn hM z
  change _ = (4 * Real.log (1 + (M - 8 * π) / (2 * M)))⁻¹ * _ ∧
    _ = ENNReal.ofReal ((4 * Real.log (1 + (M - 8 * π) / (2 * M)))⁻¹ * _) at hq
  rw [hlog_eq, hS_eq, hsInf] at hq; simpa only [inv_mul_eq_div] using hq

private lemma quantileRatio_monotoneOn {h : ℝ → ℝ} {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < 1)
    (hdiff : DifferentiableOn ℝ h (Set.Ioo a 1)) (hderiv_pos : ∀ t ∈ Set.Ioo a 1, 0 < deriv h t)
    {D : Set ℝ} (hDc : Convex ℝ D) (hD_sub : D ⊆ Set.Ioo 0 1)
    (hge : ∀ θ ∈ interior D, Real.log (1 / a) ≤ pksQuantileF h (θ * Real.log (1 / a))) :
    MonotoneOn (fun θ : ℝ ↦ h (a ^ θ) / (1 - θ)) D :=
  monotoneOn_of_deriv_nonneg hDc
    (fun θ hθ ↦ (hasDerivAt_quantileRatio ha_pos ha_lt hdiff
      (hD_sub hθ)).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ (hasDerivAt_quantileRatio ha_pos ha_lt hdiff
      (hD_sub (interior_subset hθ))).differentiableAt.differentiableWithinAt)
    fun θ hθ ↦ by
      obtain ⟨c, hc_pos, hdv⟩ :=
        deriv_quantileRatio_eq_mul_sub ha_pos ha_lt hdiff hderiv_pos
          (hD_sub (interior_subset hθ))
      rw [hdv]; exact mul_nonneg hc_pos.le (sub_nonneg.mpr (hge θ hθ))

private lemma quantileRatio_antitoneOn {h : ℝ → ℝ} {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < 1)
    (hdiff : DifferentiableOn ℝ h (Set.Ioo a 1)) (hderiv_pos : ∀ t ∈ Set.Ioo a 1, 0 < deriv h t)
    {D : Set ℝ} (hDc : Convex ℝ D) (hD_sub : D ⊆ Set.Ioo 0 1)
    (hle : ∀ θ ∈ interior D, pksQuantileF h (θ * Real.log (1 / a)) ≤ Real.log (1 / a)) :
    AntitoneOn (fun θ : ℝ ↦ h (a ^ θ) / (1 - θ)) D :=
  antitoneOn_of_deriv_nonpos hDc
    (fun θ hθ ↦ (hasDerivAt_quantileRatio ha_pos ha_lt hdiff
      (hD_sub hθ)).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ (hasDerivAt_quantileRatio ha_pos ha_lt hdiff
      (hD_sub (interior_subset hθ))).differentiableAt.differentiableWithinAt)
    fun θ hθ ↦ by
      obtain ⟨c, hc_pos, hdv⟩ :=
        deriv_quantileRatio_eq_mul_sub ha_pos ha_lt hdiff hderiv_pos
          (hD_sub (interior_subset hθ))
      rw [hdv]; exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (sub_nonpos.mpr (hle θ hθ))

private lemma exists_tendsto_pksQuantileSq_left_one {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hM : 8 * π < ∫ x, n₀ x) (z : EuclideanSpace ℝ (Fin 2))
    (hdiff : DifferentiableOn ℝ (pksQuantileSq n₀ z)
      (Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1))
    (hderiv_pos : ∀ t ∈ Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1,
      0 < deriv (pksQuantileSq n₀ z) t)
    {L1 : ℝ} (hL1 : Tendsto (fun t : ℝ ↦ pksQuantileSq n₀ z t / deriv (pksQuantileSq n₀ z) t)
      (𝓝[<] 1) (𝓝 L1)) (hlog_le : Real.log (1 / pksThresholdRatio (∫ x, n₀ x)) ≤ L1) :
    ∃ h1 : ℝ, Tendsto (pksQuantileSq n₀ z) (𝓝[<] 1) (𝓝 h1) := by
  set M : ℝ := ∫ x, n₀ x; set a : ℝ := pksThresholdRatio M; set h : ℝ → ℝ := pksQuantileSq n₀ z
  have hM_pos : 0 < M := by linarith [pi_pos]
  have ha_pos := pksThresholdRatio_pos hM
  have hlog_pos : 0 < Real.log (1 / a) := by
    rw [one_div]; exact Real.log_pos (one_lt_inv_pksThresholdRatio hM)
  have hL1_pos : 0 < L1 := hlog_pos.trans_le hlog_le
  have hev := hL1.eventually (Ioi_mem_nhds (half_lt_self hL1_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, _, hδ⟩ := hev; set t₀ : ℝ := max ((a + 1) / 2) (1 - δ / 2)
  have ht₀_gt_a : a < t₀ := lt_of_lt_of_le (by linarith [pksThresholdRatio_lt_one hM])
    (le_max_left _ _)
  have ht₀_lt_1 : t₀ < 1 := max_lt (by linarith [pksThresholdRatio_lt_one hM]) (by linarith)
  have ht₀_dist : 1 - t₀ < δ := by linarith [le_max_right ((a + 1) / 2) (1 - δ / 2)]
  set φ : ℝ → ℝ := fun t ↦ Real.log (h t)
  have hφ_deriv : ∀ t ∈ Set.Ico t₀ 1, HasDerivAt φ (deriv h t / h t) t := fun t ht ↦
    ((hdiff.differentiableAt (Ioo_mem_nhds (ht₀_gt_a.trans_le ht.1) ht.2)).hasDerivAt).log
      (pksQuantileSq_pos hn₀_int hM_pos z (ha_pos.trans (ht₀_gt_a.trans_le ht.1)) ht.2).ne'
  have hφ_le : ∀ t ∈ interior (Set.Ico t₀ 1), deriv φ t ≤ 2 / L1 := fun t ht ↦ by
    have ht_Ico := interior_subset ht
    have ht_Ioo : t ∈ Set.Ioo a 1 := ⟨ht₀_gt_a.trans_le ht_Ico.1, ht_Ico.2⟩
    have hdist_lt : dist t 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_Ico.2), neg_sub]; linarith [ht_Ico.1]
    have h1 := (lt_div_iff₀ (hderiv_pos t ht_Ioo)).mp (hδ hdist_lt ht_Ico.2)
    rw [(hφ_deriv t ht_Ico).deriv, div_le_div_iff₀
      (pksQuantileSq_pos hn₀_int hM_pos z (ha_pos.trans ht_Ioo.1) ht_Ioo.2) hL1_pos]; linarith
  have hbdd_above : BddAbove (h '' Set.Ioo a 1) := by
    refine ⟨Real.exp (φ t₀ + (2 / L1) * (1 - t₀)), ?_⟩; rintro _ ⟨t, ht, rfl⟩
    have hnn : 0 ≤ (2 / L1) * (1 - t₀) := mul_nonneg (by positivity) (by linarith)
    have ht₀_le : h t₀ ≤ Real.exp (φ t₀ + (2 / L1) * (1 - t₀)) := by
      rw [← Real.log_le_iff_le_exp (pksQuantileSq_pos hn₀_int hM_pos z
        (ha_pos.trans ht₀_gt_a) ht₀_lt_1)]
      change φ t₀ ≤ φ t₀ + (2 / L1) * (1 - t₀); linarith
    by_cases ht_ge : t₀ ≤ t
    · have hmvt := (convex_Ico t₀ 1).image_sub_le_mul_sub_of_deriv_le
        (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        hφ_le t₀ ⟨le_rfl, ht₀_lt_1⟩ t ⟨ht_ge, ht.2⟩ ht_ge
      have hmul := mul_le_mul_of_nonneg_left (show t - t₀ ≤ 1 - t₀ by linarith [ht.2])
        (show 0 ≤ 2 / L1 by positivity)
      rw [← Real.log_le_iff_le_exp
        (pksQuantileSq_pos hn₀_int hM_pos z (ha_pos.trans ht.1) ht.2)]
      change φ t ≤ _; linarith
    · push Not at ht_ge
      exact (pksQuantileSq_mono hn₀_int hM_pos z
        ⟨ha_pos.trans ht.1, ht.2⟩ ⟨ha_pos.trans ht₀_gt_a, ht₀_lt_1⟩ ht_ge.le).trans ht₀_le
  exact ⟨sSup (h '' Set.Ioo a 1), ((pksQuantileSq_mono hn₀_int hM_pos z).mono
    (Set.Ioo_subset_Ioo_left ha_pos.le)).tendsto_nhdsWithin_Ioo_left
    ⟨t₀, ht₀_gt_a, ht₀_lt_1⟩ hbdd_above⟩

/-- **Smooth quantile criterion (1), explicit limit `h(1^-) = h₁`**. -/
theorem pksUpperBoundTwoPoint_eq_limit_one_of_tendsto {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    (z : EuclideanSpace ℝ (Fin 2))
    (hdiff : DifferentiableOn ℝ (pksQuantileSq n₀ z)
      (Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1))
    (hderiv_pos : ∀ t ∈ Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1,
      0 < deriv (pksQuantileSq n₀ z) t)
    (hF_mono : MonotoneOn (pksQuantileF (pksQuantileSq n₀ z))
      (Set.Ioo 0 (Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))))
    {L1 : ℝ} (hL1 : Tendsto (fun t : ℝ ↦ pksQuantileSq n₀ z t / deriv (pksQuantileSq n₀ z) t)
      (𝓝[<] 1) (𝓝 L1)) (hlog_le : Real.log (1 / pksThresholdRatio (∫ x, n₀ x)) ≤ L1)
    {h1 : ℝ} (hh1 : Tendsto (pksQuantileSq n₀ z) (𝓝[<] 1) (𝓝 h1)) :
    (pksUpperBoundTwoPoint n₀ z).toReal =
        h1 / (4 * Real.log (1 / pksThresholdRatio (∫ x, n₀ x))) ∧
      pksUpperBoundTwoPoint n₀ z =
        ENNReal.ofReal (h1 / (4 * Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))) := by
  set M : ℝ := ∫ x, n₀ x; set a : ℝ := pksThresholdRatio M; set h : ℝ → ℝ := pksQuantileSq n₀ z
  have ha_pos := pksThresholdRatio_pos hM; have ha_lt := pksThresholdRatio_lt_one hM
  have hlog_pos : 0 < Real.log (1 / a) := by
    rw [one_div]; exact Real.log_pos (one_lt_inv_pksThresholdRatio hM)
  have hF_ge : ∀ X ∈ Set.Ioo 0 (Real.log (1 / a)), Real.log (1 / a) ≤ pksQuantileF h X := by
    intro X hX; refine hlog_le.trans (le_of_tendsto (tendsto_pksQuantileF_zero_right hL1) ?_)
    filter_upwards [Ioo_mem_nhdsGT hX.1] with Y hY
    exact hF_mono ⟨hY.1, hY.2.trans hX.2⟩ hX hY.2.le
  have hV_mono : MonotoneOn (fun θ : ℝ ↦ h (a ^ θ) / (1 - θ)) (Set.Ioo 0 1) :=
    quantileRatio_monotoneOn ha_pos ha_lt hdiff hderiv_pos (convex_Ioo 0 1) Subset.rfl fun θ hθ ↦
      hF_ge _ ⟨mul_pos (interior_subset hθ).1 hlog_pos,
        (mul_lt_iff_lt_one_left hlog_pos).mpr (interior_subset hθ).2⟩
  have hV_tend : Tendsto (fun θ : ℝ ↦ h (a ^ θ) / (1 - θ)) (𝓝[>] 0) (𝓝 h1) := by
    have ha_tend : Tendsto (fun θ : ℝ ↦ a ^ θ) (𝓝[>] 0) (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hcont : ContinuousAt (fun θ : ℝ ↦ Real.exp (Real.log a * θ)) 0 := by fun_prop
        have h1' : (fun θ : ℝ ↦ a ^ θ) = fun θ : ℝ ↦ Real.exp (Real.log a * θ) := by
          ext θ; exact Real.rpow_def_of_pos ha_pos θ
        rw [h1']; simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with θ hθ
           exact Real.rpow_lt_one ha_pos.le ha_lt hθ⟩
    have h0 : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hden_tend : Tendsto (fun θ : ℝ ↦ 1 - θ) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hlim : Tendsto (fun θ : ℝ ↦ h (a ^ θ) / (1 - θ)) (𝓝[>] 0) (𝓝 (h1 / 1)) :=
      (hh1.comp ha_tend).div hden_tend one_ne_zero
    simpa only [div_one] using hlim
  set S_q : Set ℝ := (fun θ : ℝ ↦ h (a ^ θ) / (1 - θ)) '' Set.Ioo 0 1
  have hS_bdd : BddBelow S_q := by
    refine ⟨0, ?_⟩; rintro _ ⟨θ', hθ', rfl⟩
    exact div_nonneg (pksQuantileSq_nonneg _ _ _) (sub_nonneg.mpr hθ'.2.le)
  have hinf_eq : sInf S_q = h1 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ fun _ ⟨θ, hθ, hV⟩ ↦ hV ▸
        le_of_tendsto hV_tend ?_)
    · obtain ⟨θ, hθ, hV_lt⟩ :=
        ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
          (hV_tend.eventually (Iio_mem_nhds (lt_add_of_pos_right h1 hε)))).exists
      exact (csInf_le hS_bdd ⟨θ, hθ, rfl⟩).trans hV_lt.le
    · filter_upwards [Ioo_mem_nhdsGT hθ.1] with θ' hθ'
      exact hV_mono ⟨hθ'.1, hθ'.2.trans hθ.2⟩ hθ hθ'.2.le
  exact pksUpperBoundTwoPoint_eq_of_sInf_quantileRatio hn₀_int hn₀_nn hM z hinf_eq

/-- **Smooth quantile criterion in the boundary-limit regime:** when `F` is non-decreasing on
`(0, ln(1/a))` and `(h/h')(1^-) ≥ ln(1/a)`, `h(1^-)` exists in `ℝ` automatically and
`T^*_{c_2}(z) = h(1^-) / (4 ln(1/a))`. -/
theorem pksUpperBoundTwoPoint_eq_limit_one {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    (z : EuclideanSpace ℝ (Fin 2))
    (hdiff : DifferentiableOn ℝ (pksQuantileSq n₀ z)
      (Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1))
    (hderiv_pos : ∀ t ∈ Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1,
      0 < deriv (pksQuantileSq n₀ z) t)
    (hF_mono : MonotoneOn (pksQuantileF (pksQuantileSq n₀ z))
      (Set.Ioo 0 (Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))))
    {L1 : ℝ} (hL1 : Tendsto (fun t : ℝ ↦ pksQuantileSq n₀ z t / deriv (pksQuantileSq n₀ z) t)
      (𝓝[<] 1) (𝓝 L1)) (hlog_le : Real.log (1 / pksThresholdRatio (∫ x, n₀ x)) ≤ L1) :
    ∃ h1 : ℝ, Tendsto (pksQuantileSq n₀ z) (𝓝[<] 1) (𝓝 h1) ∧
      (pksUpperBoundTwoPoint n₀ z).toReal =
        h1 / (4 * Real.log (1 / pksThresholdRatio (∫ x, n₀ x))) ∧
      pksUpperBoundTwoPoint n₀ z =
        ENNReal.ofReal (h1 / (4 * Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))) := by
  obtain ⟨h1, hh1⟩ :=
    exists_tendsto_pksQuantileSq_left_one hn₀_int hM z hdiff hderiv_pos hL1 hlog_le
  exact ⟨h1, hh1, pksUpperBoundTwoPoint_eq_limit_one_of_tendsto hn₀_int hn₀_nn hM z
    hdiff hderiv_pos hF_mono hL1 hlog_le hh1⟩

/-- Origin specialization of the smooth quantile criterion `pksUpperBoundTwoPoint_eq_limit_one`
in the boundary-limit regime. -/
theorem pksUpperBoundTwoPoint_origin_eq_limit_one {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    (hdiff : DifferentiableOn ℝ (pksQuantileSq n₀ 0)
      (Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1))
    (hderiv_pos : ∀ t ∈ Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1,
      0 < deriv (pksQuantileSq n₀ 0) t)
    (hF_mono : MonotoneOn (pksQuantileF (pksQuantileSq n₀ 0))
      (Set.Ioo 0 (Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))))
    {L1 : ℝ} (hL1 : Tendsto (fun t : ℝ ↦ pksQuantileSq n₀ 0 t / deriv (pksQuantileSq n₀ 0) t)
      (𝓝[<] 1) (𝓝 L1)) (hlog_le : Real.log (1 / pksThresholdRatio (∫ x, n₀ x)) ≤ L1) :
    ∃ h1 : ℝ, Tendsto (pksQuantileSq n₀ 0) (𝓝[<] 1) (𝓝 h1) ∧
      (pksUpperBoundTwoPoint n₀ 0).toReal =
        h1 / (4 * Real.log (1 / pksThresholdRatio (∫ x, n₀ x))) ∧
      pksUpperBoundTwoPoint n₀ 0 =
        ENNReal.ofReal (h1 / (4 * Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))) :=
  pksUpperBoundTwoPoint_eq_limit_one hn₀_int hn₀_nn hM 0 hdiff hderiv_pos hF_mono hL1 hlog_le

/-- **Smooth quantile criterion in the interior-minimum regime:** under continuity and strict
monotonicity of `F` on `(0, ln(1/a))` with `(h/h')(1^-) < ln(1/a)` and `(h/h')(a^+) > 0`,
`T^*_{c_2}(z) = S(ln(1/a))`. -/
theorem pksUpperBoundTwoPoint_eq_s_inv {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    (z : EuclideanSpace ℝ (Fin 2))
    (hdiff : DifferentiableOn ℝ (pksQuantileSq n₀ z)
      (Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1))
    (hderiv_pos : ∀ t ∈ Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1,
      0 < deriv (pksQuantileSq n₀ z) t)
    (hF_cont : ContinuousOn (pksQuantileF (pksQuantileSq n₀ z))
      (Set.Ioo 0 (Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))))
    (hF_strict : StrictMonoOn (pksQuantileF (pksQuantileSq n₀ z))
      (Set.Ioo 0 (Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))))
    {L1 : ℝ} (hL1 : Tendsto (fun t : ℝ ↦ pksQuantileSq n₀ z t / deriv (pksQuantileSq n₀ z) t)
      (𝓝[<] 1) (𝓝 L1)) (hL1_lt : L1 < Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))
    {L2 : ℝ} (hL2 : Tendsto (fun t : ℝ ↦ pksQuantileSq n₀ z t / deriv (pksQuantileSq n₀ z) t)
      (𝓝[>] (pksThresholdRatio (∫ x, n₀ x))) (𝓝 L2)) (hL2_pos : 0 < L2) :
    (pksUpperBoundTwoPoint n₀ z).toReal = pksQuantileS (pksQuantileSq n₀ z)
        (pksThresholdRatio (∫ x, n₀ x)) (Real.log (1 / pksThresholdRatio (∫ x, n₀ x))) ∧
      pksUpperBoundTwoPoint n₀ z = ENNReal.ofReal (pksQuantileS (pksQuantileSq n₀ z)
        (pksThresholdRatio (∫ x, n₀ x)) (Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))) := by
  set M : ℝ := ∫ x, n₀ x; set a : ℝ := pksThresholdRatio M; set h : ℝ → ℝ := pksQuantileSq n₀ z
  have ha_pos := pksThresholdRatio_pos hM; have ha_lt := pksThresholdRatio_lt_one hM
  have hlog_pos : 0 < Real.log (1 / a) := by
    rw [one_div]; exact Real.log_pos (one_lt_inv_pksThresholdRatio hM)
  obtain ⟨X₁, hX₁, hFX₁⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hlog_pos)).and
    ((tendsto_pksQuantileF_zero_right hL1).eventually (Iio_mem_nhds hL1_lt))).exists
  have hL2_gt : Real.log (1 / a) < Real.log (1 / a) + a⁻¹ * L2 :=
    lt_add_of_pos_right _ (mul_pos (inv_pos.mpr ha_pos) hL2_pos)
  obtain ⟨X₂, hX₂, hFX₂⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT hX₁.2)).and
    ((tendsto_pksQuantileF_left_log_inv ha_pos hL2).eventually (Ioi_mem_nhds hL2_gt))).exists
  have hIcc_sub : Set.Icc X₁ X₂ ⊆ Set.Ioo 0 (Real.log (1 / a)) := fun X hX ↦
    ⟨hX₁.1.trans_le hX.1, hX.2.trans_lt hX₂.2⟩
  obtain ⟨X₀, hX₀, hFX₀⟩ := intermediate_value_Icc hX₂.1.le (hF_cont.mono hIcc_sub)
    ⟨hFX₁.le, hFX₂.le⟩
  have hX₀_mem : X₀ ∈ Set.Ioo 0 (Real.log (1 / a)) := hIcc_sub hX₀
  set θ₀ : ℝ := X₀ / Real.log (1 / a)
  have hθ₀_pos : 0 < θ₀ := div_pos hX₀_mem.1 hlog_pos
  have hθ₀_lt : θ₀ < 1 := (div_lt_one hlog_pos).mpr hX₀_mem.2
  set V : ℝ → ℝ := fun θ ↦ h (a ^ θ) / (1 - θ)
  have hV_anti : AntitoneOn V (Set.Ioc 0 θ₀) := quantileRatio_antitoneOn ha_pos ha_lt hdiff
    hderiv_pos (convex_Ioc 0 θ₀) (fun θ hθ ↦ ⟨hθ.1, hθ.2.trans_lt hθ₀_lt⟩) fun θ hθ ↦ by
      have hm : θ ∈ Set.Ioo 0 θ₀ := by simpa [interior_Ioc] using hθ
      exact hFX₀ ▸ (hF_strict ⟨mul_pos hm.1 hlog_pos, (mul_lt_iff_lt_one_left hlog_pos).mpr
        (hm.2.trans hθ₀_lt)⟩ hX₀_mem ((lt_div_iff₀ hlog_pos).mp hm.2)).le
  have hV_mono : MonotoneOn V (Set.Ico θ₀ 1) := quantileRatio_monotoneOn ha_pos ha_lt hdiff
    hderiv_pos (convex_Ico θ₀ 1) (fun θ hθ ↦ ⟨hθ₀_pos.trans_le hθ.1, hθ.2⟩) fun θ hθ ↦ by
      have hm : θ ∈ Set.Ioo θ₀ 1 := by simpa [interior_Ico] using hθ
      exact hFX₀ ▸ (hF_strict hX₀_mem ⟨mul_pos (hθ₀_pos.trans hm.1) hlog_pos,
        (mul_lt_iff_lt_one_left hlog_pos).mpr hm.2⟩ ((div_lt_iff₀ hlog_pos).mp hm.1)).le
  set S_q : Set ℝ := V '' Set.Ioo 0 1
  have hS_bdd : BddBelow S_q := by
    refine ⟨0, ?_⟩; rintro _ ⟨θ, hθ, rfl⟩
    exact div_nonneg (pksQuantileSq_nonneg _ _ _) (sub_nonneg.mpr hθ.2.le)
  have hinf_eq : sInf S_q = V θ₀ := le_antisymm (csInf_le hS_bdd ⟨θ₀, ⟨hθ₀_pos, hθ₀_lt⟩, rfl⟩)
    (le_csInf ⟨V θ₀, θ₀, ⟨hθ₀_pos, hθ₀_lt⟩, rfl⟩ fun _ ⟨θ, hθ, hV⟩ ↦ hV ▸
      (le_total θ θ₀).elim (fun hle ↦ hV_anti ⟨hθ.1, hle⟩ ⟨hθ₀_pos, le_rfl⟩ hle)
        (fun hge ↦ hV_mono ⟨le_rfl, hθ₀_lt⟩ ⟨hge, hθ.2⟩ hge))
  have ha_pow : a ^ θ₀ = Real.exp (-X₀) := by
    have ha_pos' : 0 < a := ha_pos; rw [Real.rpow_def_of_pos ha_pos' θ₀]; congr 1
    have hlogne : Real.log a ≠ 0 := (Real.log_neg ha_pos ha_lt).ne
    dsimp only [θ₀]; rw [one_div, Real.log_inv]; field_simp
  have hval_eq : V θ₀ / (4 * Real.log (1 / a)) = pksQuantileS h a (Real.log (1 / a)) := by
    have hlog_ne : Real.log (1 / a) ≠ 0 := hlog_pos.ne'
    have h1θ_ne : 1 - θ₀ ≠ 0 := (sub_pos.mpr hθ₀_lt).ne'
    have hsub_ne : Real.log (1 / a) - X₀ ≠ 0 := (sub_pos.mpr hX₀_mem.2).ne'
    rw [pksQuantileS_def, pksQuantileFInv_eq_of_eq hF_strict hX₀_mem hFX₀]
    dsimp only [V]; rw [ha_pow]; dsimp only [θ₀]; field_simp
  have hq := pksUpperBoundTwoPoint_eq_of_sInf_quantileRatio hn₀_int hn₀_nn hM z hinf_eq
  dsimp only [h, a, M] at hval_eq; rwa [hval_eq] at hq

/-- Origin specialization of the smooth quantile criterion `pksUpperBoundTwoPoint_eq_s_inv`
in the interior-minimum regime. -/
theorem pksUpperBoundTwoPoint_origin_eq_s_inv {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) (hM : 8 * π < ∫ x, n₀ x)
    (hdiff : DifferentiableOn ℝ (pksQuantileSq n₀ 0)
      (Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1))
    (hderiv_pos : ∀ t ∈ Set.Ioo (pksThresholdRatio (∫ x, n₀ x)) 1,
      0 < deriv (pksQuantileSq n₀ 0) t)
    (hF_cont : ContinuousOn (pksQuantileF (pksQuantileSq n₀ 0))
      (Set.Ioo 0 (Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))))
    (hF_strict : StrictMonoOn (pksQuantileF (pksQuantileSq n₀ 0))
      (Set.Ioo 0 (Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))))
    {L1 : ℝ} (hL1 : Tendsto (fun t : ℝ ↦ pksQuantileSq n₀ 0 t / deriv (pksQuantileSq n₀ 0) t)
      (𝓝[<] 1) (𝓝 L1)) (hL1_lt : L1 < Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))
    {L2 : ℝ} (hL2 : Tendsto (fun t : ℝ ↦ pksQuantileSq n₀ 0 t / deriv (pksQuantileSq n₀ 0) t)
      (𝓝[>] (pksThresholdRatio (∫ x, n₀ x))) (𝓝 L2)) (hL2_pos : 0 < L2) :
    (pksUpperBoundTwoPoint n₀ 0).toReal = pksQuantileS (pksQuantileSq n₀ 0)
        (pksThresholdRatio (∫ x, n₀ x)) (Real.log (1 / pksThresholdRatio (∫ x, n₀ x))) ∧
      pksUpperBoundTwoPoint n₀ 0 = ENNReal.ofReal (pksQuantileS (pksQuantileSq n₀ 0)
        (pksThresholdRatio (∫ x, n₀ x)) (Real.log (1 / pksThresholdRatio (∫ x, n₀ x)))) :=
  pksUpperBoundTwoPoint_eq_s_inv hn₀_int hn₀_nn hM 0 hdiff hderiv_pos hF_cont hF_strict
    hL1 hL1_lt hL2 hL2_pos

end QuantileCriteria

end Papers.arxiv_2306_07076

end
