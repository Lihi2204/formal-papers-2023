module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Golse, "A Duality-Based Proof of
   the Triangle Inequality for the Wasserstein Distances", arXiv:2308.03133,
   https://arxiv.org/abs/2308.03133. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03133.KantorovichDuality

/-!
# A Duality-Based Proof of the Triangle Inequality for $\mathcal W_2$

Section 3 of François Golse, *A Duality-Based Proof of the Triangle Inequality for the
Wasserstein Distances* (`arXiv:2308.03133`, `main.tex`).

The proof proceeds purely through Kantorovich duality and the `2`-Legendre transform, without
disintegration or multi-marginal couplings.

## Main declarations

- `Papers.arxiv_2308_03133.two_mul_le_eta_sq_add_inv_eta_sq` and
  `dist_sq_le_one_add_eta_dist_sq_add`: quadratic metric splitting inequality
  `d(x, z)^2 ≤ (1 + η) d(x, y)^2 + (1 + 1/η) d(y, z)^2` for `η > 0`.
- `Papers.arxiv_2308_03133.betaEtaTwo`, `Papers.arxiv_2308_03133.betaEtaTwo_def`,
  `Papers.arxiv_2308_03133.betaEtaTwo_eq_iInf`, `Papers.arxiv_2308_03133.betaEtaTwo_le`,
  `Papers.arxiv_2308_03133.betaEtaTwo_add_le`,
  `Papers.arxiv_2308_03133.div_betaEtaTwo_add_div_gamma_le`,
  `Papers.arxiv_2308_03133.div_betaEtaTwo_toReal_add_div_gamma_toReal_le`,
  `Papers.arxiv_2308_03133.betaEtaTwo_div_isDPConcave`,
  `Papers.arxiv_2308_03133.upperSemicontinuous_betaEtaTwo`,
  and `Papers.arxiv_2308_03133.measurable_betaEtaTwo`: the rescaled `2`-Legendre transform potential
  `β_η(y) = (1 + 1/η) * ((1 + 1/η)⁻¹ * γ)^{[2*]}(y)` (`\eqref{DefBeta}`), its `d^2`-concavity,
  upper semicontinuity, and Borel measurability.
- `Papers.arxiv_2308_03133.betaEtaTwo_finite`, `Papers.arxiv_2308_03133.lemma1_potential_bound`,
  `Papers.arxiv_2308_03133.lemma1_potential_add_bound`, and
  `div_alpha_add_div_neg_betaEtaTwo_le`: finiteness of `β_η` and the key pointwise
  bound `α(x) - β_η(y) ≤ (1 + η) d(x, y)^2` (`main.tex:195-198, 256-301`).
- `Papers.arxiv_2308_03133.betaEtaTwo_integrable`: `L¹(m)`-integrability of `β_η` for `m ∈ 𝒫_2(E)`.
- `Papers.arxiv_2308_03133.div_betaEtaTwo_add_div_gamma_integral_le` (`\eqref{Wmunu}`),
  `Papers.arxiv_2308_03133.alpha_sub_betaEtaTwo_integral_le` (`\eqref{Wlamu}`),
  `Papers.arxiv_2308_03133.wassersteinDist_two_sq_le_eta`, and
  `wassersteinDist_two_triangle`: duality-based triangle inequality for `W_2`.

## Source correspondence

- `main.tex`, Section 3 (lines 164–302).
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2308_03133

section ERealHelpers

private lemma coe_inv_mul_coe_mul_ereal {c : ℝ} (hc : 0 < c) (w : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * w) = w := by
  induction w using EReal.rec with
  | bot =>
    rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hc),
      EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 hc))]
  | top =>
    rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hc),
      EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 hc))]
  | coe r =>
    norm_cast
    field_simp

private lemma coe_mul_ne_top_of_pos {c : ℝ} (hc : 0 < c) {w : EReal} (hw : w ≠ ⊤) :
    (c : EReal) * w ≠ ⊤ := by
  induction w using EReal.rec with
  | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.2 hc)]
  | top => exact (hw rfl).elim
  | coe r => simp [← EReal.coe_mul]

private lemma coe_mul_ne_bot_of_pos {c : ℝ} (hc : 0 < c) {w : EReal} (hw : w ≠ ⊥) :
    (c : EReal) * w ≠ ⊥ := by
  induction w using EReal.rec with
  | bot => exact (hw rfl).elim
  | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.2 hc)]
  | coe r => simp [← EReal.coe_mul]

private lemma toReal_coe_mul_ereal (c : ℝ) (w : EReal) :
    ((c : EReal) * w).toReal = c * w.toReal := by
  rw [EReal.toReal_mul, EReal.toReal_coe]

end ERealHelpers

section ElementaryInequality

/-- Young-type weighted product inequality: for `η > 0` and any `a, b : ℝ`,
`2 * a * b ≤ η * a ^ 2 + (1 / η) * b ^ 2`. -/
theorem two_mul_le_eta_sq_add_inv_eta_sq {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    2 * a * b ≤ η * a ^ 2 + (1 / η) * b ^ 2 := by
  have hsq : 0 ≤ (η * a - b) ^ 2 := sq_nonneg _
  rw [← sub_nonneg]
  have hid : η * a ^ 2 + (1 / η) * b ^ 2 - 2 * a * b = (η * a - b) ^ 2 / η := by
    field_simp
    ring
  rw [hid]
  exact div_nonneg hsq hη.le

end ElementaryInequality

section MetricInequality

variable {E : Type*} [MetricSpace E]

/-- Quadratic metric splitting inequality: for `η > 0` and any `x, y, z : E`,
`dist x z ^ 2 ≤ (1 + η) * dist x y ^ 2 + (1 + 1 / η) * dist y z ^ 2`. -/
theorem dist_sq_le_one_add_eta_dist_sq_add {η : ℝ} (hη : 0 < η) (x y z : E) :
    dist x z ^ 2 ≤ (1 + η) * dist x y ^ 2 + (1 + 1 / η) * dist y z ^ 2 := by
  have htri : dist x z ^ 2 ≤ (dist x y + dist y z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2
  have hmul := two_mul_le_eta_sq_add_inv_eta_sq hη (dist x y) (dist y z)
  linarith [show (dist x y + dist y z) ^ 2 =
      dist x y ^ 2 + dist y z ^ 2 + 2 * dist x y * dist y z by ring]

end MetricInequality

section BetaEtaPotential

variable {E : Type*} [MetricSpace E]

/-- The rescaled `2`-Legendre transform potential
`β_η(y) = (1 + 1 / η) * ((1 + 1 / η)⁻¹ * γ)^{[2*]}(y)`. -/
def betaEtaTwo (γ : E → EReal) (η : ℝ) (y : E) : EReal :=
  (((1 + 1 / η : ℝ) : EReal) *
    pLegendreTransform 2 (fun z ↦ (((((1 + 1 / η : ℝ)⁻¹ : ℝ) : EReal) * γ z))) y)

theorem betaEtaTwo_def (γ : E → EReal) (η : ℝ) (y : E) :
    betaEtaTwo γ η y =
      (((1 + 1 / η : ℝ) : EReal) *
        pLegendreTransform 2 (fun z ↦ (((((1 + 1 / η : ℝ)⁻¹ : ℝ) : EReal) * γ z))) y) := by
  rw [betaEtaTwo]

/-- Infimal representation of `β_η` for `η > 0`:
`β_η(y) = ⨅ z, ((1 + 1 / η) * d(y, z)^2 - γ(z))`. -/
theorem betaEtaTwo_eq_iInf {η : ℝ} (hη : 0 < η) (γ : E → EReal) (y : E) :
    betaEtaTwo γ η y = ⨅ z : E, (((1 + 1 / η) * dist y z ^ 2 : ℝ) : EReal) - γ z := by
  have hc : 0 < 1 + 1 / η := by positivity
  rw [betaEtaTwo_def, coe_mul_pLegendreTransform_coe_inv_mul hc]
  refine iInf_congr fun z ↦ ?_
  rw [dist_comm, Real.rpow_two]

theorem betaEtaTwo_le {η : ℝ} (hη : 0 < η) (γ : E → EReal) (y z : E) :
    betaEtaTwo γ η y ≤ (((1 + 1 / η) * dist y z ^ 2 : ℝ) : EReal) - γ z := by
  rw [betaEtaTwo_eq_iInf hη]
  exact iInf_le _ z

theorem betaEtaTwo_add_le {η : ℝ} (hη : 0 < η) (γ : E → EReal) (y z : E) :
    betaEtaTwo γ η y + γ z ≤ (((1 + 1 / η) * dist y z ^ 2 : ℝ) : EReal) :=
  EReal.add_le_of_le_sub (betaEtaTwo_le hη γ y z)

/-- Rescaled dual feasibility of `(β_η / (1 + 1/η), γ / (1 + 1/η))` for `η > 0`. -/
theorem div_betaEtaTwo_add_div_gamma_le {η : ℝ} (hη : 0 < η) (γ : E → EReal) (y z : E) :
    (((1 + 1 / η)⁻¹ : ℝ) : EReal) * betaEtaTwo γ η y +
        (((1 + 1 / η)⁻¹ : ℝ) : EReal) * γ z ≤
      ((dist y z ^ 2 : ℝ) : EReal) := by
  have hc : 0 < 1 + 1 / η := by positivity
  rw [betaEtaTwo_def, coe_inv_mul_coe_mul_ereal hc, add_comm, dist_comm, ← Real.rpow_two]
  exact add_pLegendreTransform_le 2 (fun w ↦ (((1 + 1 / η)⁻¹ : ℝ) : EReal) * γ w) z y

/-- Real-valued rescaled dual feasibility at points where `β_η(y)` and `γ(z)` are finite. -/
theorem div_betaEtaTwo_toReal_add_div_gamma_toReal_le {η : ℝ} (hη : 0 < η)
    {γ : E → EReal} {y z : E} (hβ_bot : betaEtaTwo γ η y ≠ ⊥)
    (hβ_top : betaEtaTwo γ η y ≠ ⊤) (hγ_bot : γ z ≠ ⊥) (hγ_top : γ z ≠ ⊤) :
    (1 + 1 / η)⁻¹ * (betaEtaTwo γ η y).toReal + (1 + 1 / η)⁻¹ * (γ z).toReal ≤
      dist y z ^ 2 := by
  have hle := div_betaEtaTwo_add_div_gamma_le hη γ y z
  have hβ : ((betaEtaTwo γ η y).toReal : EReal) = betaEtaTwo γ η y :=
    EReal.coe_toReal hβ_top hβ_bot
  have hγ : ((γ z).toReal : EReal) = γ z := EReal.coe_toReal hγ_top hγ_bot
  rw [← hβ, ← hγ, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact hle

/-- The potential `y ↦ (1 + 1/η)⁻¹ * β_η(y)` is `d^2`-concave for `η > 0` when `γ` avoids `⊤`
everywhere and is not identically `⊥`. -/
theorem betaEtaTwo_div_isDPConcave {η : ℝ} (hη : 0 < η) {γ : E → EReal}
    (hγ_top : ∀ z, γ z ≠ ⊤) (hγ_bot : ∃ z₀, γ z₀ ≠ ⊥) :
    IsDPConcave 2 (fun y ↦ (((1 + 1 / η)⁻¹ : ℝ) : EReal) * betaEtaTwo γ η y) := by
  have hc : 0 < 1 + 1 / η := by positivity
  have hcinv : 0 < (1 + 1 / η)⁻¹ := inv_pos.2 hc
  let f : E → EReal := fun z ↦ (((1 + 1 / η)⁻¹ : ℝ) : EReal) * γ z
  have hf_top : ∀ z, f z ≠ ⊤ := fun z ↦ coe_mul_ne_top_of_pos hcinv (hγ_top z)
  obtain ⟨z₀, hz₀⟩ := hγ_bot
  have hf_bot : ∃ z, f z ≠ ⊥ := ⟨z₀, coe_mul_ne_bot_of_pos hcinv hz₀⟩
  have heq : (fun y ↦ (((1 + 1 / η)⁻¹ : ℝ) : EReal) * betaEtaTwo γ η y) =
      pLegendreTransform 2 f := by
    ext y
    rw [betaEtaTwo_def, coe_inv_mul_coe_mul_ereal hc]
  rw [heq]
  exact isDPConcave_pLegendreTransform 2 hf_top hf_bot

/-- Upper semicontinuity of `β_η` for `η > 0`. -/
theorem upperSemicontinuous_betaEtaTwo {η : ℝ} (hη : 0 < η) (γ : E → EReal) :
    UpperSemicontinuous (betaEtaTwo γ η) := by
  have hc : 0 < 1 + 1 / η := by positivity
  let f : E → EReal := fun z ↦ (((1 + 1 / η)⁻¹ : ℝ) : EReal) * γ z
  have hg : UpperSemicontinuous (pLegendreTransform 2 f) :=
    upperSemicontinuous_pLegendreTransform (by norm_num) f
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro a
  induction a using EReal.rec with
  | bot => simp [Set.preimage]
  | top =>
    have hset : betaEtaTwo γ η ⁻¹' Set.Iio ⊤ = pLegendreTransform 2 f ⁻¹' Set.Iio ⊤ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iio, lt_top_iff_ne_top, betaEtaTwo_def]
      refine ⟨fun h htop ↦ h ?_, coe_mul_ne_top_of_pos hc⟩
      change ((1 + 1 / η : ℝ) : EReal) * pLegendreTransform 2 f y = ⊤
      rw [htop, EReal.mul_top_of_pos (EReal.coe_pos.2 hc)]
    rw [hset]
    exact upperSemicontinuous_iff_isOpen_preimage.1 hg ⊤
  | coe r =>
    have hset : betaEtaTwo γ η ⁻¹' Set.Iio (r : EReal) =
        pLegendreTransform 2 f ⁻¹' Set.Iio (((1 + 1 / η)⁻¹ * r : ℝ) : EReal) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iio, betaEtaTwo_def]
      change ((1 + 1 / η : ℝ) : EReal) * pLegendreTransform 2 f y < (r : EReal) ↔
        pLegendreTransform 2 f y < (((1 + 1 / η)⁻¹ * r : ℝ) : EReal)
      cases pLegendreTransform 2 f y with
      | bot =>
        rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hc)]
        exact iff_of_true (EReal.bot_lt_coe _) (EReal.bot_lt_coe _)
      | top =>
        rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hc)]
        simp
      | coe s =>
        rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
        exact ⟨fun h ↦ by calc s = (1 + 1 / η)⁻¹ * ((1 + 1 / η) * s) := by field_simp
          _ < (1 + 1 / η)⁻¹ * r := mul_lt_mul_of_pos_left h (inv_pos.2 hc),
          fun h ↦ by calc (1 + 1 / η) * s < (1 + 1 / η) * ((1 + 1 / η)⁻¹ * r) :=
            mul_lt_mul_of_pos_left h hc
          _ = r := by field_simp⟩
    rw [hset]
    exact upperSemicontinuous_iff_isOpen_preimage.1 hg _

end BetaEtaPotential

section BetaEtaMeasurability

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Borel measurability of `β_η`. -/
theorem measurable_betaEtaTwo (γ : E → EReal) (η : ℝ) :
    Measurable (betaEtaTwo γ η) := by
  have heq : betaEtaTwo γ η = fun y ↦ (((1 + 1 / η : ℝ) : EReal) *
      pLegendreTransform 2 (fun z ↦ (((((1 + 1 / η : ℝ)⁻¹ : ℝ) : EReal) * γ z))) y) := by
    ext y
    exact betaEtaTwo_def γ η y
  rw [heq]
  exact measurable_const.mul (measurable_pLegendreTransform (by norm_num) _)

end BetaEtaMeasurability

section LemmaOne

variable {E : Type*} [MetricSpace E]

private lemma coe_alpha_add_gamma_le_dist_sq {α γ : E → EReal}
    (hαγ : α ≤ pLegendreTransform 2 γ) (hα_top : ∀ x, α x ≠ ⊤) (hγ_top : ∀ z, γ z ≠ ⊤)
    {x z : E} (hx : α x ≠ ⊥) (hz : γ z ≠ ⊥) :
    (α x).toReal + (γ z).toReal ≤ dist x z ^ 2 := by
  have hle : α x ≤ ((dist z x ^ (2 : ℝ) : ℝ) : EReal) - γ z :=
    (hαγ x).trans (pLegendreTransform_le 2 γ z x)
  rw [dist_comm, Real.rpow_two] at hle
  have hax : ((α x).toReal : EReal) = α x := EReal.coe_toReal (hα_top x) hx
  have hgz : ((γ z).toReal : EReal) = γ z := EReal.coe_toReal (hγ_top z) hz
  rw [← hax, ← hgz, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  linarith

private lemma betaEtaTwo_lower_bound_at {α γ : E → EReal} {η : ℝ} (hη : 0 < η)
    (hαγ : α ≤ pLegendreTransform 2 γ) (hα_top : ∀ x, α x ≠ ⊤) (hγ_top : ∀ z, γ z ≠ ⊤)
    {x : E} (hx : α x ≠ ⊥) (y : E) :
    (((α x).toReal - (1 + η) * dist x y ^ 2 : ℝ) : EReal) ≤ betaEtaTwo γ η y := by
  rw [betaEtaTwo_eq_iInf hη]
  refine le_iInf fun z ↦ ?_
  by_cases hz : γ z = ⊥
  · rw [hz, EReal.sub_bot (EReal.coe_ne_bot _)]
    exact le_top
  · have hgz : ((γ z).toReal : EReal) = γ z := EReal.coe_toReal (hγ_top z) hz
    rw [← hgz, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have h1 := coe_alpha_add_gamma_le_dist_sq hαγ hα_top hγ_top hx hz
    have h2 := dist_sq_le_one_add_eta_dist_sq_add hη x y z
    linarith

/-- Finiteness of `β_η(y)` everywhere on `E` when `α ≤ γ^{[2*]}` and both `α` and `γ` avoid `⊤`
everywhere and are not identically `⊥`. -/
theorem betaEtaTwo_finite {α γ : E → EReal} {η : ℝ} (hη : 0 < η)
    (hαγ : α ≤ pLegendreTransform 2 γ)
    (hα_top : ∀ x, α x ≠ ⊤) (hα_bot : ∃ x₀, α x₀ ≠ ⊥)
    (hγ_top : ∀ z, γ z ≠ ⊤) (hγ_bot : ∃ z₀, γ z₀ ≠ ⊥) (y : E) :
    betaEtaTwo γ η y ≠ ⊥ ∧ betaEtaTwo γ η y ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hα_bot
  obtain ⟨z₀, hz₀⟩ := hγ_bot
  have hlow := betaEtaTwo_lower_bound_at hη hαγ hα_top hγ_top hx₀ y
  have hbot : betaEtaTwo γ η y ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hlow)
  have hup := betaEtaTwo_le hη γ y z₀
  have hgz₀ : ((γ z₀).toReal : EReal) = γ z₀ := EReal.coe_toReal (hγ_top z₀) hz₀
  rw [← hgz₀, ← EReal.coe_sub] at hup
  have htop : betaEtaTwo γ η y ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hup (EReal.coe_lt_top _))
  exact ⟨hbot, htop⟩

/-- Key pointwise potential difference bound: `α(x) - β_η(y) ≤ (1 + η) d(x, y)^2` for all
`x, y : E`. -/
theorem lemma1_potential_bound {α γ : E → EReal} {η : ℝ} (hη : 0 < η)
    (hαγ : α ≤ pLegendreTransform 2 γ)
    (hα_top : ∀ x, α x ≠ ⊤) (hα_bot : ∃ x₀, α x₀ ≠ ⊥)
    (hγ_top : ∀ z, γ z ≠ ⊤) (hγ_bot : ∃ z₀, γ z₀ ≠ ⊥) (x y : E) :
    α x - betaEtaTwo γ η y ≤ (((1 + η) * dist x y ^ 2 : ℝ) : EReal) := by
  have hfin := betaEtaTwo_finite hη hαγ hα_top hα_bot hγ_top hγ_bot y
  set B : ℝ := (betaEtaTwo γ η y).toReal
  have hβ : (B : EReal) = betaEtaTwo γ η y := EReal.coe_toReal hfin.2 hfin.1
  by_cases hx : α x = ⊥
  · rw [hx, ← hβ]
    simp
  have hax : ((α x).toReal : EReal) = α x := EReal.coe_toReal (hα_top x) hx
  rw [← hax, ← hβ, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : betaEtaTwo γ η y < ((B + ε : ℝ) : EReal) := by
    rw [← hβ, EReal.coe_lt_coe_iff]
    linarith
  rw [betaEtaTwo_eq_iInf hη, iInf_lt_iff] at hlt
  obtain ⟨zε, hzε⟩ := hlt
  have hzε_bot : γ zε ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.sub_bot (EReal.coe_ne_bot _)] at hzε
    exact not_top_lt hzε
  have hgzε : ((γ zε).toReal : EReal) = γ zε := EReal.coe_toReal (hγ_top zε) hzε_bot
  rw [← hgzε, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hzε
  have hαzε := coe_alpha_add_gamma_le_dist_sq hαγ hα_top hγ_top hx hzε_bot
  have htri := dist_sq_le_one_add_eta_dist_sq_add hη x y zε
  linarith

/-- Additive form of the pointwise potential bound: `α(x) ≤ (1 + η) d(x, y)^2 + β_η(y)` for all
`x, y : E`. -/
theorem lemma1_potential_add_bound {α γ : E → EReal} {η : ℝ} (hη : 0 < η)
    (hαγ : α ≤ pLegendreTransform 2 γ)
    (hα_top : ∀ x, α x ≠ ⊤) (hα_bot : ∃ x₀, α x₀ ≠ ⊥)
    (hγ_top : ∀ z, γ z ≠ ⊤) (hγ_bot : ∃ z₀, γ z₀ ≠ ⊥) (x y : E) :
    α x ≤ (((1 + η) * dist x y ^ 2 : ℝ) : EReal) + betaEtaTwo γ η y := by
  have hfin := betaEtaTwo_finite hη hαγ hα_top hα_bot hγ_top hγ_bot y
  have hβ : ((betaEtaTwo γ η y).toReal : EReal) = betaEtaTwo γ η y :=
    EReal.coe_toReal hfin.2 hfin.1
  by_cases hx : α x = ⊥
  · rw [hx]
    exact bot_le
  have hbound := lemma1_potential_bound hη hαγ hα_top hα_bot hγ_top hγ_bot x y
  have hax : ((α x).toReal : EReal) = α x := EReal.coe_toReal (hα_top x) hx
  rw [← hax, ← hβ, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hbound
  rw [← hax, ← hβ, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Rescaled dual feasibility of `(α / (1 + η), -β_η / (1 + η))` for `η > 0`. -/
theorem div_alpha_add_div_neg_betaEtaTwo_le {α γ : E → EReal} {η : ℝ} (hη : 0 < η)
    (hαγ : α ≤ pLegendreTransform 2 γ)
    (hα_top : ∀ x, α x ≠ ⊤) (hα_bot : ∃ x₀, α x₀ ≠ ⊥)
    (hγ_top : ∀ z, γ z ≠ ⊤) (hγ_bot : ∃ z₀, γ z₀ ≠ ⊥) (x y : E) :
    (((1 + η)⁻¹ : ℝ) : EReal) * α x + (((1 + η)⁻¹ : ℝ) : EReal) * (-betaEtaTwo γ η y) ≤
      ((dist x y ^ 2 : ℝ) : EReal) := by
  have hfin := betaEtaTwo_finite hη hαγ hα_top hα_bot hγ_top hγ_bot y
  have hβ : ((betaEtaTwo γ η y).toReal : EReal) = betaEtaTwo γ η y :=
    EReal.coe_toReal hfin.2 hfin.1
  have hpos : 0 < (1 + η)⁻¹ := inv_pos.2 (by positivity)
  by_cases hx : α x = ⊥
  · rw [hx, EReal.mul_bot_of_pos (EReal.coe_pos.2 hpos), ← hβ, ← EReal.coe_neg,
      ← EReal.coe_mul]
    simp
  have hbound := lemma1_potential_bound hη hαγ hα_top hα_bot hγ_top hγ_bot x y
  have hax : ((α x).toReal : EReal) = α x := EReal.coe_toReal (hα_top x) hx
  rw [← hax, ← hβ, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hbound
  rw [← hax, ← hβ, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hmul := mul_le_mul_of_nonneg_left hbound hpos.le
  calc (1 + η)⁻¹ * (α x).toReal + (1 + η)⁻¹ * -(betaEtaTwo γ η y).toReal
      = (1 + η)⁻¹ * ((α x).toReal - (betaEtaTwo γ η y).toReal) := by ring
    _ ≤ (1 + η)⁻¹ * ((1 + η) * dist x y ^ 2) := hmul
    _ = dist x y ^ 2 := by
        have h1 : 1 + η ≠ 0 := by positivity
        field_simp

end LemmaOne

section BetaEtaIntegrability

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- `L¹(m)`-integrability of `β_η` for any finite Borel measure `m` with finite second moment
(`TauCeti.HasFiniteMoment (ENNReal.ofReal 2) m`), proved by sandwiching `(betaEtaTwo γ η y).toReal`
between `(α x₀).toReal - (1 + η) d(x₀, y)^2` and `(1 + 1/η) d(y, z₀)^2 - (γ z₀).toReal`. -/
theorem betaEtaTwo_integrable {m : Measure E} [IsFiniteMeasure m]
    (hm : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) m)
    {α γ : E → EReal} {η : ℝ} (hη : 0 < η)
    (hαγ : α ≤ pLegendreTransform 2 γ)
    (hα_top : ∀ x, α x ≠ ⊤) (hα_bot : ∃ x₀, α x₀ ≠ ⊥)
    (hγ_top : ∀ z, γ z ≠ ⊤) (hγ_bot : ∃ z₀, γ z₀ ≠ ⊥) :
    Integrable (fun y ↦ (betaEtaTwo γ η y).toReal) m := by
  obtain ⟨x₀, hx₀⟩ := hα_bot
  obtain ⟨z₀, hz₀⟩ := hγ_bot
  have : Nonempty E := ⟨x₀⟩
  have hmom := (hasFiniteMoment_iff_forall_integrable_dist_rpow (p := 2) (by norm_num)).1 hm
  have hdx₀ : Integrable (fun y ↦ dist x₀ y ^ 2) m := by
    simpa only [Real.rpow_two] using hmom x₀
  have hdz₀ : Integrable (fun y ↦ dist z₀ y ^ 2) m := by
    simpa only [Real.rpow_two] using hmom z₀
  have hdom : Integrable
      (fun y ↦ |(α x₀).toReal| + (1 + η) * dist x₀ y ^ 2 +
        ((1 + 1 / η) * dist z₀ y ^ 2 + |(γ z₀).toReal|)) m :=
    ((integrable_const _).add (hdx₀.const_mul (1 + η))).add
      ((hdz₀.const_mul (1 + 1 / η)).add (integrable_const _))
  refine hdom.mono' (measurable_betaEtaTwo γ η).ereal_toReal.aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  have hfin := betaEtaTwo_finite hη hαγ hα_top ⟨x₀, hx₀⟩ hγ_top ⟨z₀, hz₀⟩ y
  have hβ : ((betaEtaTwo γ η y).toReal : EReal) = betaEtaTwo γ η y :=
    EReal.coe_toReal hfin.2 hfin.1
  have hlow := lemma1_potential_bound hη hαγ hα_top ⟨x₀, hx₀⟩ hγ_top ⟨z₀, hz₀⟩ x₀ y
  have hax₀ : ((α x₀).toReal : EReal) = α x₀ := EReal.coe_toReal (hα_top x₀) hx₀
  rw [← hax₀, ← hβ, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hlow
  have hup := betaEtaTwo_le hη γ y z₀
  have hgz₀ : ((γ z₀).toReal : EReal) = γ z₀ := EReal.coe_toReal (hγ_top z₀) hz₀
  rw [← hβ, ← hgz₀, ← EReal.coe_sub, EReal.coe_le_coe_iff, dist_comm y z₀] at hup
  have hm1 : 0 ≤ (1 + η) * dist x₀ y ^ 2 := by positivity
  have hm2 : 0 ≤ (1 + 1 / η) * dist z₀ y ^ 2 := by positivity
  rw [Real.norm_eq_abs]
  exact abs_le.2
    ⟨by linarith [neg_abs_le ((α x₀).toReal), abs_nonneg ((γ z₀).toReal)],
      by linarith [le_abs_self ((γ z₀).toReal), neg_abs_le ((γ z₀).toReal),
        abs_nonneg ((α x₀).toReal)]⟩

end BetaEtaIntegrability

section QuadraticTriangle

variable {E : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Weak Kantorovich duality applied to `(β_η / (1 + 1/η), γ / (1 + 1/η))`. -/
theorem div_betaEtaTwo_add_div_gamma_integral_le
    {m n : Measure E} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (hm : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) m)
    (hn : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) n)
    {γ : E → EReal} {η : ℝ} (hη : 0 < η)
    (hγ_top : ∀ z, γ z ≠ ⊤) (hγ_bot : ∀ᵐ z ∂n, γ z ≠ ⊥)
    (hγ_int : Integrable (fun z ↦ (γ z).toReal) n)
    (hβ_bot : ∀ᵐ y ∂m, betaEtaTwo γ η y ≠ ⊥)
    (hβ_int : Integrable (fun y ↦ (betaEtaTwo γ η y).toReal) m) :
    (1 + 1 / η)⁻¹ * ∫ y, (betaEtaTwo γ η y).toReal ∂m +
        (1 + 1 / η)⁻¹ * ∫ z, (γ z).toReal ∂n ≤
      wassersteinDist 2 m n ^ 2 := by
  have hc : 0 < (1 + 1 / η)⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨z₀, hz₀⟩ := hγ_bot.exists
  let a : E → EReal := fun y ↦ (((1 + 1 / η)⁻¹ : ℝ) : EReal) * betaEtaTwo γ η y
  let b : E → EReal := fun z ↦ (((1 + 1 / η)⁻¹ : ℝ) : EReal) * γ z
  have ha_top : ∀ y, a y ≠ ⊤ := fun y ↦ by
    have hup := betaEtaTwo_le hη γ y z₀
    have hgz₀ : ((γ z₀).toReal : EReal) = γ z₀ := EReal.coe_toReal (hγ_top z₀) hz₀
    rw [← hgz₀, ← EReal.coe_sub] at hup
    exact coe_mul_ne_top_of_pos hc (lt_of_le_of_lt hup (EReal.coe_lt_top _)).ne
  have hb_top : ∀ z, b z ≠ ⊤ := fun z ↦ coe_mul_ne_top_of_pos hc (hγ_top z)
  have ha_bot : ∀ᵐ y ∂m, a y ≠ ⊥ := hβ_bot.mono fun y hy ↦ coe_mul_ne_bot_of_pos hc hy
  have hb_bot : ∀ᵐ z ∂n, b z ≠ ⊥ := hγ_bot.mono fun z hz ↦ coe_mul_ne_bot_of_pos hc hz
  have ha_int : Integrable (fun y ↦ (a y).toReal) m := by
    simpa only [a, toReal_coe_mul_ereal] using hβ_int.const_mul (1 + 1 / η)⁻¹
  have hb_int : Integrable (fun z ↦ (b z).toReal) n := by
    simpa only [b, toReal_coe_mul_ereal] using hγ_int.const_mul (1 + 1 / η)⁻¹
  have hdual := kantorovichDualValue_ereal_le_wassersteinDist_rpow (p := 2) (by norm_num)
    hm hn ha_top hb_top ha_bot hb_bot ha_int hb_int fun y z ↦ by
      rw [Real.rpow_two]
      exact div_betaEtaTwo_add_div_gamma_le hη γ y z
  rw [Real.rpow_two] at hdual
  simpa only [a, b, toReal_coe_mul_ereal, integral_const_mul] using hdual

/-- Weak Kantorovich duality applied to `(α / (1 + η), -β_η / (1 + η))`. -/
theorem alpha_sub_betaEtaTwo_integral_le
    {l m : Measure E} [IsProbabilityMeasure l] [IsProbabilityMeasure m]
    (hl : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) l)
    (hm : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) m)
    {α γ : E → EReal} {η : ℝ} (hη : 0 < η)
    (hαγ : α ≤ pLegendreTransform 2 γ)
    (hα_top : ∀ x, α x ≠ ⊤) (hα_bot : ∀ᵐ x ∂l, α x ≠ ⊥)
    (hγ_top : ∀ z, γ z ≠ ⊤) (hγ_bot : ∃ z₀, γ z₀ ≠ ⊥)
    (hα_int : Integrable (fun x ↦ (α x).toReal) l)
    (hβ_int : Integrable (fun y ↦ (betaEtaTwo γ η y).toReal) m) :
    (1 + η)⁻¹ * ∫ x, (α x).toReal ∂l -
        (1 + η)⁻¹ * ∫ y, (betaEtaTwo γ η y).toReal ∂m ≤
      wassersteinDist 2 l m ^ 2 := by
  have hc : 0 < (1 + η)⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨x₀, hx₀⟩ := hα_bot.exists
  let a : E → EReal := fun x ↦ (((1 + η)⁻¹ : ℝ) : EReal) * α x
  let b : E → EReal := fun y ↦ (((1 + η)⁻¹ : ℝ) : EReal) * (-betaEtaTwo γ η y)
  have hfin : ∀ y, betaEtaTwo γ η y ≠ ⊥ ∧ betaEtaTwo γ η y ≠ ⊤ :=
    betaEtaTwo_finite hη hαγ hα_top ⟨x₀, hx₀⟩ hγ_top hγ_bot
  have ha_top : ∀ x, a x ≠ ⊤ := fun x ↦ coe_mul_ne_top_of_pos hc (hα_top x)
  have hb_top : ∀ y, b y ≠ ⊤ := fun y ↦ coe_mul_ne_top_of_pos hc (by simp [(hfin y).1])
  have ha_bot : ∀ᵐ x ∂l, a x ≠ ⊥ := hα_bot.mono fun x hx ↦ coe_mul_ne_bot_of_pos hc hx
  have hb_bot : ∀ᵐ y ∂m, b y ≠ ⊥ := .of_forall fun y ↦
    coe_mul_ne_bot_of_pos hc (by simp [(hfin y).2])
  have ha_int : Integrable (fun x ↦ (a x).toReal) l := by
    simpa only [a, toReal_coe_mul_ereal] using hα_int.const_mul (1 + η)⁻¹
  have hb_int : Integrable (fun y ↦ (b y).toReal) m := by
    have hb_eq : (fun y ↦ (b y).toReal) = fun y ↦ (1 + η)⁻¹ * -(betaEtaTwo γ η y).toReal := by
      ext y; simp only [b, toReal_coe_mul_ereal, EReal.toReal_neg_eq]
    rw [hb_eq]
    simpa only [Pi.neg_apply] using hβ_int.neg.const_mul (1 + η)⁻¹
  have hdual := kantorovichDualValue_ereal_le_wassersteinDist_rpow (p := 2) (by norm_num)
    hl hm ha_top hb_top ha_bot hb_bot ha_int hb_int fun x y ↦ by
      rw [Real.rpow_two]
      exact div_alpha_add_div_neg_betaEtaTwo_le hη hαγ hα_top ⟨x₀, hx₀⟩ hγ_top hγ_bot x y
  rw [Real.rpow_two] at hdual
  have ha_eq : ∫ x, (a x).toReal ∂l = (1 + η)⁻¹ * ∫ x, (α x).toReal ∂l := by
    simp only [a, toReal_coe_mul_ereal, integral_const_mul]
  have hb_eq : ∫ y, (b y).toReal ∂m = -((1 + η)⁻¹ * ∫ y, (betaEtaTwo γ η y).toReal ∂m) := by
    simp_rw [b, toReal_coe_mul_ereal, EReal.toReal_neg_eq, integral_const_mul, integral_neg,
      mul_neg]
  rw [ha_eq, hb_eq, ← sub_eq_add_neg] at hdual
  exact hdual

/-- Pre-optimization quadratic Wasserstein bound: for `l, m, n ∈ 𝒫_2(E)` and `η > 0`,
`W_2(l, n)^2 ≤ (1 + η) * W_2(l, m)^2 + (1 + 1 / η) * W_2(m, n)^2`. -/
theorem wassersteinDist_two_sq_le_eta (l m n : ProbabilityMeasure E)
    (hl : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (l : Measure E))
    (hm : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (m : Measure E))
    (hn : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (n : Measure E))
    {η : ℝ} (hη : 0 < η) :
    wassersteinDist 2 (l : Measure E) (n : Measure E) ^ 2 ≤
      (1 + η) * wassersteinDist 2 (l : Measure E) (m : Measure E) ^ 2 +
        (1 + 1 / η) * wassersteinDist 2 (m : Measure E) (n : Measure E) ^ 2 := by
  obtain ⟨α, γ, _, _, _, hαγ_eq, hα_top, hγ_top, hα_bot, hγ_bot, hα_int, hγ_int, hval⟩ :=
    exists_optimal_kantorovich_potentials (p := 2) (by norm_num) l n hl hn
  have hαγ : α ≤ pLegendreTransform 2 γ := hαγ_eq.le
  obtain ⟨x₀, hx₀⟩ := hα_bot.exists
  obtain ⟨z₀, hz₀⟩ := hγ_bot.exists
  have hβ_bot : ∀ᵐ y ∂(m : Measure E), betaEtaTwo γ η y ≠ ⊥ := .of_forall fun y ↦
    (betaEtaTwo_finite hη hαγ hα_top ⟨x₀, hx₀⟩ hγ_top ⟨z₀, hz₀⟩ y).1
  have hβ_int : Integrable (fun y ↦ (betaEtaTwo γ η y).toReal) (m : Measure E) :=
    betaEtaTwo_integrable hm hη hαγ hα_top ⟨x₀, hx₀⟩ hγ_top ⟨z₀, hz₀⟩
  have hWmn := div_betaEtaTwo_add_div_gamma_integral_le hm hn hη hγ_top hγ_bot hγ_int
    hβ_bot hβ_int
  have hWlm := alpha_sub_betaEtaTwo_integral_le hl hm hη hαγ hα_top hα_bot hγ_top ⟨z₀, hz₀⟩
    hα_int hβ_int
  have hc₁ : 0 < 1 + η := by positivity
  have hc₂ : 0 < 1 + 1 / η := by positivity
  have hWlm' := mul_le_mul_of_nonneg_left hWlm hc₁.le
  rw [mul_sub] at hWlm'
  simp_rw [mul_inv_cancel_left₀ hc₁.ne'] at hWlm'
  have hWmn' := mul_le_mul_of_nonneg_left hWmn hc₂.le
  rw [mul_add] at hWmn'
  simp_rw [mul_inv_cancel_left₀ hc₂.ne'] at hWmn'
  rw [Real.rpow_two] at hval
  linarith

/-- **Triangle inequality for `W_2`**: proved via Kantorovich duality and `2`-Legendre transforms
without gluing of couplings. -/
theorem wassersteinDist_two_triangle (l m n : ProbabilityMeasure E)
    (hl : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (l : Measure E))
    (hm : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (m : Measure E))
    (hn : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) (n : Measure E)) :
    wassersteinDist 2 (l : Measure E) (n : Measure E) ≤
      wassersteinDist 2 (l : Measure E) (m : Measure E) +
        wassersteinDist 2 (m : Measure E) (n : Measure E) := by
  by_cases hlm : l = m
  · subst hlm; rw [wassersteinDist_self, zero_add]
  by_cases hmn : m = n
  · subst hmn; rw [wassersteinDist_self, add_zero]
  have ha := wassersteinDist_pos_of_ne (p := 2) (by norm_num) hl hm hlm
  have hb := wassersteinDist_pos_of_ne (p := 2) (by norm_num) hm hn hmn
  set a := wassersteinDist 2 (l : Measure E) (m : Measure E)
  set b := wassersteinDist 2 (m : Measure E) (n : Measure E)
  set η := b / a
  have hη : 0 < η := div_pos hb ha
  have hsq := wassersteinDist_two_sq_le_eta l m n hl hm hn hη
  have hid : (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 = (a + b) ^ 2 := by
    dsimp [η]; field_simp; ring
  rw [hid] at hsq
  have hc := wassersteinDist_nonneg 2 (l : Measure E) (n : Measure E)
  nlinarith

end QuadraticTriangle

end Papers.arxiv_2308_03133

end
