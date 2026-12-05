module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruchira Ray, Marco Avella Medina, Cynthia
   Rush, "Asymptotics for power posterior mean estimation", arXiv:2310.07900 (v1),
   https://arxiv.org/abs/2310.07900, DOI: https://doi.org/10.1109/Allerton58177.2023.10313460.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07900.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Technical Lemmas for Power Posterior Moment Convergence

Formalizes the technical lemmas of Ruchira Ray, Marco Avella Medina, and Cynthia Rush,
*Asymptotics for power posterior mean estimation* (`arXiv:2310.07900v1`, Sections II-B and V).

## Main declarations

* `Papers.«arxiv-2310.07900».momentTVbound`: weighted total-variation and moment comparison bound
  in terms of likelihood-ratio discrepancies on a compact set $K$ and tail integrals on $K^c$
  (Lemma 1, `\label{lem:momentTVbound}`).
* `Papers.«arxiv-2310.07900».tail_moment_le_rpow_mul`: Markov-type tail moment bound
  $\int_{\|z\|_2 > r} \|z\|_2^k f_Z(z)\,dz \le r^{-k\gamma} \int \|z\|_2^{k(1+\gamma)} f_Z(z)\,dz$.
* `Papers.«arxiv-2310.07900».tendsto_expectation_tail_moment`: vanishing of expected tail moments
  under a uniform $(k(1+\gamma))$-th moment bound as $r_n \to \infty$ (Lemma 2, `\label{MomentKc}`).
* `Papers.«arxiv-2310.07900».tendsto_posterior_tail_prob_of_assumptionA3`: $\sqrt{n}$-posterior
  concentration around $\theta^*$ implied by Assumption `(A3)` (Eq. 3, `\label{post_conc}`).

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07900v1`):

* Section II-B, Eq. (3) (`\label{post_conc}`): `tendsto_posterior_tail_prob_of_assumptionA3`.
* Section V, Lemma 1 (`\label{lem:momentTVbound}`): `momentTVbound`.
* Section V, Lemma 2 (`\label{MomentKc}`, `\label{eq:lemma3_eq1}`):
  `tail_moment_le_rpow_mul`, `tendsto_expectation_tail_moment`.

## Formalization notes

1. In Lemma 1 (`\label{lem:momentTVbound}`, line 466) and its proof (unnumbered display, line 526),
   the stated bound omits the relative mass mismatch
   $|\int_K \varphi_n - \int_K \psi_n| / \max(\int_K \varphi_n, \int_K \psi_n)$ on $K$:
   since $\tilde{f}_n^+$ and $\tilde{f}_n^-$ are invariant under rescaling $\varphi_n$ or $\psi_n$
   by a positive constant on $K$, the inequality without that term fails when
   $\int_K \varphi_n \ne \int_K \psi_n$. `momentTVbound` establishes the sharp repaired bound with
   that term included, and `momentTVbound_of_integral_eq` recovers the exact original bound when
   $\int_K \varphi = \int_K \psi$.
2. In Lemma 2 (`\label{MomentKc}`, line 556), the statement writes
   $\mathbb{E}_{f_{0,n}}[\mathbb{E}[\|Z\|_2^{k(1+\gamma)}]] < \infty$ without explicitly stating
   uniform boundedness in $n$, whereas Eq. (32) (`\label{eq:final_bound}`, line 631) divides by
   $r_n^\gamma$ and uses a uniform bound across $n$ as supplied by Assumption `(A3)`.
   `tendsto_expectation_tail_moment` makes this uniform bound `≤ M` explicit.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07900

/-! ### 1. Elementary Bounds for Likelihood-Ratio Discrepancies and Jensen's Inequality -/

section RatioAndJensen

variable {ι : Type*}

private lemma max_zero_mul_of_nonneg {a b : ℝ} (ha : 0 ≤ a) :
    max 0 (a * b) = a * max 0 b := by
  rcases le_total 0 b with hb | hb
  · simp [max_eq_right hb, max_eq_right (mul_nonneg ha hb)]
  · simp [max_eq_left hb, max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hb)]

private lemma lrRatioPos_le_one {φ ψ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) (g h : EuclideanSpace ℝ ι) :
    lrRatioPos φ ψ g h ≤ 1 := by
  rw [lrRatioPos_def, posPart_apply, max_le_iff]
  refine ⟨zero_le_one, sub_le_self 1 ?_⟩
  exact div_nonneg (mul_nonneg (hφ h) (hψ g)) (mul_nonneg (hψ h) (hφ g))

private lemma lrRatioNeg_le_one {φ ψ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) (g h : EuclideanSpace ℝ ι) :
    lrRatioNeg φ ψ g h ≤ 1 := by
  rw [lrRatioNeg_eq_lrRatioPos_swap]
  exact lrRatioPos_le_one hφ hψ h g

private lemma lrRatioPos_swap_densities (φ ψ : EuclideanSpace ℝ ι → ℝ)
    (g h : EuclideanSpace ℝ ι) :
    lrRatioPos ψ φ g h = lrRatioNeg φ ψ g h := by
  rw [lrRatioPos_def, lrRatioNeg_def, ← posPart_one_sub]

private lemma lrRatioNeg_swap_densities (φ ψ : EuclideanSpace ℝ ι → ℝ)
    (g h : EuclideanSpace ℝ ι) :
    lrRatioNeg ψ φ g h = lrRatioPos φ ψ g h := by
  rw [lrRatioNeg_def, lrRatioPos_def, ← posPart_one_sub]

private lemma posPart_one_sub_integral_div_le {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {K : Set E} {u v : E → ℝ} (hK : MeasurableSet K)
    (hW_pos : 0 < ∫ x in K, u x ∂μ)
    (hu_int : IntegrableOn u K μ) (hv_int : IntegrableOn v K μ) :
    posPart (1 - (∫ x in K, v x ∂μ) / (∫ x in K, u x ∂μ)) ≤
      (∫ x in K, posPart (u x - v x) ∂μ) / (∫ x in K, u x ∂μ) := by
  set W := ∫ x in K, u x ∂μ
  have hpos_int : IntegrableOn (fun x ↦ posPart (u x - v x)) K μ := by
    simp only [posPart_def]
    exact integrableOn_zero.sup (hu_int.sub hv_int)
  have hRHS_nonneg : 0 ≤ (∫ x in K, posPart (u x - v x) ∂μ) / W :=
    div_nonneg (setIntegral_nonneg hK fun _ _ ↦ posPart_nonneg _) hW_pos.le
  rw [posPart_apply, max_le_iff]
  refine ⟨hRHS_nonneg, ?_⟩
  rw [sub_div' hW_pos.ne', one_mul, div_le_div_iff_of_pos_right hW_pos,
    ← integral_sub hu_int hv_int]
  refine setIntegral_mono_on (hu_int.sub hv_int) hpos_int hK fun x _ ↦ ?_
  simp only [posPart_apply]
  exact le_max_right 0 (u x - v x)

private lemma negPart_integral_div_sub_one_le {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {K : Set E} {u v : E → ℝ} (hK : MeasurableSet K)
    (hW_pos : 0 < ∫ x in K, u x ∂μ)
    (hu_int : IntegrableOn u K μ) (hv_int : IntegrableOn v K μ) :
    negPart ((∫ x in K, v x ∂μ) / (∫ x in K, u x ∂μ) - 1) ≤
      (∫ x in K, negPart (v x - u x) ∂μ) / (∫ x in K, u x ∂μ) := by
  rw [← posPart_one_sub]
  have hcongr : (∫ x in K, negPart (v x - u x) ∂μ) =
      (∫ x in K, posPart (u x - v x) ∂μ) := by
    refine setIntegral_congr_fun hK fun x _ ↦ ?_
    rw [negPart_def, posPart_def]
    congr 1
    ring
  rw [hcongr]
  exact posPart_one_sub_integral_div_le hK hW_pos hu_int hv_int

private lemma posPart_sub_mul_ratio_le {φ ψ : EuclideanSpace ℝ ι → ℝ}
    {g h : EuclideanSpace ℝ ι} (hφg : 0 < φ g) (hψg : 0 ≤ ψ g)
    (hφh : 0 ≤ φ h) (hψh : 0 < ψ h) {c : ℝ} (hc : 1 ≤ c) :
    posPart (φ g - c * (φ h / ψ h) * ψ g) ≤ φ g * lrRatioPos φ ψ g h := by
  have h_eq : φ g - c * (φ h / ψ h) * ψ g =
      φ g * (1 - c * ((φ h * ψ g) / (ψ h * φ g))) := by
    field_simp [hφg.ne', hψh.ne']
  rw [h_eq, posPart_apply, max_zero_mul_of_nonneg hφg.le]
  refine mul_le_mul_of_nonneg_left ?_ hφg.le
  have hx : 0 ≤ (φ h * ψ g) / (ψ h * φ g) :=
    div_nonneg (mul_nonneg hφh hψg) (mul_nonneg hψh.le hφg.le)
  rw [← posPart_apply, lrRatioPos_def]
  exact posPart_one_sub_mul_le hc hx

end RatioAndJensen

/-! ### 2. Lemma 1: Weighted Moment Comparison via Likelihood-Ratio Discrepancies -/

section MomentTVBound

variable {ι : Type*} [Fintype ι]

/-- Pointwise bound for $\{\psi(h) - \rho \varphi(h)\}^+$ where
$\rho = (\int_K \psi) / (\int_K \varphi) \le 1$. -/
private lemma point_pos_bound {φ ψ : EuclideanSpace ℝ ι → ℝ}
    {K : Set (EuclideanSpace ℝ ι)} (hK : MeasurableSet K)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    (hφ_pos : ∀ x ∈ K, 0 < φ x) (hψ_pos : ∀ x ∈ K, 0 < ψ x)
    (hφ_int : IntegrableOn φ K volume) (hψ_int : IntegrableOn ψ K volume)
    (hIφ_pos : 0 < ∫ g in K, φ g ∂volume) (hIψ_pos : 0 < ∫ g in K, ψ g ∂volume)
    (h_mass : ∫ g in K, ψ g ∂volume ≤ ∫ g in K, φ g ∂volume)
    {h : EuclideanSpace ℝ ι} (hh : h ∈ K) :
    posPart (ψ h - ((∫ g in K, ψ g ∂volume) / (∫ g in K, φ g ∂volume)) * φ h) ≤
      sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K)) * ψ h := by
  set Iφ := ∫ g in K, φ g ∂volume
  set Iψ := ∫ g in K, ψ g ∂volume
  set ρ := Iψ / Iφ
  set Spos := sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
    lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K))
  have hρ_nonneg : 0 ≤ ρ := div_nonneg hIψ_pos.le hIφ_pos.le
  have hψh : 0 < ψ h := hψ_pos h hh
  have h_decomp : posPart (ψ h - ρ * φ h) = ψ h * posPart (1 - ρ * (φ h / ψ h)) := by
    have h1 : ψ h - ρ * φ h = ψ h * (1 - ρ * (φ h / ψ h)) := by field_simp [hψh.ne']
    rw [h1, posPart_apply, max_zero_mul_of_nonneg hψh.le, posPart_apply]
  set v : EuclideanSpace ℝ ι → ℝ := fun g ↦ (φ h / ψ h) * ψ g
  have hv_int : IntegrableOn v K volume := hψ_int.const_mul _
  have hv_ratio : (∫ g in K, v g ∂volume) / Iφ = ρ * (φ h / ψ h) := by
    have hv_eq : ∫ g in K, v g ∂volume = (φ h / ψ h) * Iψ := integral_const_mul _ _
    rw [hv_eq]
    dsimp only [ρ]
    ring
  have hjensen : posPart (1 - ρ * (φ h / ψ h)) ≤
      (∫ g in K, posPart (φ g - v g) ∂volume) / Iφ := by
    rw [← hv_ratio]
    exact posPart_one_sub_integral_div_le hK hIφ_pos hφ_int hv_int
  have hS_bdd : BddAbove ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K)) :=
    ⟨1, by rintro _ ⟨p, _, rfl⟩; exact lrRatioPos_le_one hφ_nonneg hψ_nonneg p.1 p.2⟩
  have hint_pos_int : IntegrableOn (fun g ↦ posPart (φ g - v g)) K volume := by
    have h_eq : (fun g ↦ posPart (φ g - v g)) = (0 ⊔ (φ - v)) := by
      ext g
      simp
    rw [h_eq]
    exact integrableOn_zero.sup (hφ_int.sub hv_int)
  have hint_le : ∫ g in K, posPart (φ g - v g) ∂volume ≤ Spos * Iφ := by
    have h_rhs : Spos * Iφ = ∫ g in K, φ g * Spos ∂volume := by
      rw [mul_comm, ← integral_mul_const]
    rw [h_rhs]
    refine setIntegral_mono_on hint_pos_int (hφ_int.mul_const Spos) hK fun g hg ↦ ?_
    have h_pt : posPart (φ g - v g) = φ g * lrRatioPos φ ψ g h := by
      have h1 : posPart (φ g - 1 * (φ h / ψ h) * ψ g) ≤ φ g * lrRatioPos φ ψ g h :=
        posPart_sub_mul_ratio_le (hφ_pos g hg) (hψ_nonneg g) (hφ_nonneg h) hψh le_rfl
      have h2 : posPart (φ g - v g) ≤ φ g * lrRatioPos φ ψ g h := by
        simpa only [v, one_mul] using h1
      have h3 : φ g * lrRatioPos φ ψ g h ≤ posPart (φ g - v g) := by
        dsimp only [v]
        have h_eq : φ g - (φ h / ψ h) * ψ g =
            φ g * (1 - (φ h * ψ g) / (ψ h * φ g)) := by
          field_simp [(hφ_pos g hg).ne', hψh.ne']
        rw [h_eq, posPart_apply, max_zero_mul_of_nonneg (hφ_pos g hg).le, lrRatioPos_def,
          posPart_apply]
      exact le_antisymm h2 h3
    rw [h_pt]
    exact mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨(g, h), ⟨hg, hh⟩, rfl⟩) (hφ_nonneg g)
  have _ := h_mass
  have _ := hρ_nonneg
  calc
    posPart (ψ h - ρ * φ h) = ψ h * posPart (1 - ρ * (φ h / ψ h)) := h_decomp
    _ ≤ ψ h * ((∫ g in K, posPart (φ g - v g) ∂volume) / Iφ) :=
      mul_le_mul_of_nonneg_left hjensen hψh.le
    _ ≤ ψ h * ((Spos * Iφ) / Iφ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hint_le hIφ_pos.le) hψh.le
    _ = Spos * ψ h := by
      rw [mul_div_cancel_right₀ _ hIφ_pos.ne', mul_comm]

/-- Pointwise bound for $\{\psi(h) - \rho \varphi(h)\}^-$ where
$\rho = (\int_K \psi) / (\int_K \varphi) \le 1$. -/
private lemma point_neg_bound {φ ψ : EuclideanSpace ℝ ι → ℝ}
    {K : Set (EuclideanSpace ℝ ι)} (hK : MeasurableSet K)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    (hφ_pos : ∀ x ∈ K, 0 < φ x) (hψ_pos : ∀ x ∈ K, 0 < ψ x)
    (hφ_int : IntegrableOn φ K volume) (hψ_int : IntegrableOn ψ K volume)
    (hIφ_pos : 0 < ∫ g in K, φ g ∂volume) (hIψ_pos : 0 < ∫ g in K, ψ g ∂volume)
    (h_mass : ∫ g in K, ψ g ∂volume ≤ ∫ g in K, φ g ∂volume)
    {h : EuclideanSpace ℝ ι} (hh : h ∈ K) :
    negPart (ψ h - ((∫ g in K, ψ g ∂volume) / (∫ g in K, φ g ∂volume)) * φ h) ≤
      sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        lrRatioNeg φ ψ p.1 p.2) '' (K ×ˢ K)) * φ h := by
  set Iφ := ∫ g in K, φ g ∂volume
  set Iψ := ∫ g in K, ψ g ∂volume
  set ρ := Iψ / Iφ
  set c := Iφ / Iψ
  set Sneg := sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
    lrRatioNeg φ ψ p.1 p.2) '' (K ×ˢ K))
  have hρ_nonneg : 0 ≤ ρ := div_nonneg hIψ_pos.le hIφ_pos.le
  have hρ_le_one : ρ ≤ 1 := (div_le_one hIφ_pos).mpr h_mass
  have hφh : 0 < φ h := hφ_pos h hh
  have h_decomp : negPart (ψ h - ρ * φ h) = ρ * φ h * negPart (c * (ψ h / φ h) - 1) := by
    have h1 : ψ h - ρ * φ h = ρ * φ h * (c * (ψ h / φ h) - 1) := by
      dsimp only [ρ, c]
      field_simp [hIφ_pos.ne', hIψ_pos.ne', hφh.ne']
    rw [h1, negPart_apply, ← mul_neg,
      max_zero_mul_of_nonneg (mul_nonneg hρ_nonneg hφh.le), negPart_apply]
  set v : EuclideanSpace ℝ ι → ℝ := fun g ↦ (ψ h / φ h) * φ g
  have hv_int : IntegrableOn v K volume := hφ_int.const_mul _
  have hv_ratio : (∫ g in K, v g ∂volume) / Iψ = c * (ψ h / φ h) := by
    have hv_eq : ∫ g in K, v g ∂volume = (ψ h / φ h) * Iφ := integral_const_mul _ _
    rw [hv_eq]
    dsimp only [c]
    ring
  have hjensen : negPart (c * (ψ h / φ h) - 1) ≤
      (∫ g in K, negPart (v g - ψ g) ∂volume) / Iψ := by
    rw [← hv_ratio]
    exact negPart_integral_div_sub_one_le hK hIψ_pos hψ_int hv_int
  have hS_bdd : BddAbove ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      lrRatioNeg φ ψ p.1 p.2) '' (K ×ˢ K)) :=
    ⟨1, by rintro _ ⟨p, _, rfl⟩; exact lrRatioNeg_le_one hφ_nonneg hψ_nonneg p.1 p.2⟩
  have hint_neg_int : IntegrableOn (fun g ↦ negPart (v g - ψ g)) K volume := by
    have h_eq : (fun g ↦ negPart (v g - ψ g)) = (0 ⊔ (ψ - v)) := by
      ext g
      simp
    rw [h_eq]
    exact integrableOn_zero.sup (hψ_int.sub hv_int)
  have hint_le : ∫ g in K, negPart (v g - ψ g) ∂volume ≤ Sneg * Iψ := by
    have h_rhs : Sneg * Iψ = ∫ g in K, ψ g * Sneg ∂volume := by
      rw [mul_comm, ← integral_mul_const]
    rw [h_rhs]
    refine setIntegral_mono_on hint_neg_int (hψ_int.mul_const Sneg) hK fun g hg ↦ ?_
    have h_pt : negPart (v g - ψ g) = ψ g * lrRatioNeg φ ψ g h := by
      dsimp only [v]
      have h_eq : (ψ h / φ h) * φ g - ψ g =
          ψ g * ((ψ h * φ g) / (φ h * ψ g) - 1) := by
        field_simp [hφh.ne', (hψ_pos g hg).ne']
      rw [h_eq, negPart_apply, ← mul_neg, max_zero_mul_of_nonneg (hψ_pos g hg).le,
        lrRatioNeg_def, negPart_apply]
    rw [h_pt]
    exact mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨(g, h), ⟨hg, hh⟩, rfl⟩) (hψ_nonneg g)
  have hSneg_nonneg : 0 ≤ Sneg :=
    le_trans (lrRatioNeg_nonneg φ ψ h h) (le_csSup hS_bdd ⟨(h, h), ⟨hh, hh⟩, rfl⟩)
  calc
    negPart (ψ h - ρ * φ h) = ρ * φ h * negPart (c * (ψ h / φ h) - 1) := h_decomp
    _ ≤ ρ * φ h * ((∫ g in K, negPart (v g - ψ g) ∂volume) / Iψ) :=
      mul_le_mul_of_nonneg_left hjensen (mul_nonneg hρ_nonneg hφh.le)
    _ ≤ ρ * φ h * ((Sneg * Iψ) / Iψ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hint_le hIψ_pos.le)
        (mul_nonneg hρ_nonneg hφh.le)
    _ = ρ * (Sneg * φ h) := by
      rw [mul_div_cancel_right₀ _ hIψ_pos.ne']
      ring
    _ ≤ 1 * (Sneg * φ h) :=
      mul_le_mul_of_nonneg_right hρ_le_one (mul_nonneg hSneg_nonneg hφh.le)
    _ = Sneg * φ h := one_mul _

private lemma momentTVbound_of_le {s φ ψ : EuclideanSpace ℝ ι → ℝ}
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hs_nonneg : ∀ x, 0 ≤ s x)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    (hφ_pos : ∀ x ∈ K, 0 < φ x) (hψ_pos : ∀ x ∈ K, 0 < ψ x)
    (hφ_int : IntegrableOn φ K volume) (hψ_int : IntegrableOn ψ K volume)
    (hIφ_pos : 0 < ∫ g in K, φ g ∂volume) (hIψ_pos : 0 < ∫ g in K, ψ g ∂volume)
    (hsφ_int : Integrable (fun h ↦ s h * φ h) volume)
    (hsψ_int : Integrable (fun h ↦ s h * ψ h) volume)
    (h_mass : ∫ g in K, ψ g ∂volume ≤ ∫ g in K, φ g ∂volume) :
    ∫ h, s h * |φ h - ψ h| ∂volume ≤
      sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K)) * (∫ h, s h * ψ h ∂volume) +
        sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          lrRatioNeg φ ψ p.1 p.2) '' (K ×ˢ K)) * (∫ h, s h * φ h ∂volume) +
        (|(∫ g in K, φ g ∂volume) - ∫ g in K, ψ g ∂volume| /
          max (∫ g in K, φ g ∂volume) (∫ g in K, ψ g ∂volume)) *
          (∫ h in K, s h * max (φ h) (ψ h) ∂volume) +
        ∫ h in Kᶜ, s h * (ψ h + φ h) ∂volume := by
  set Iφ := ∫ g in K, φ g ∂volume
  set Iψ := ∫ g in K, ψ g ∂volume
  set ρ := Iψ / Iφ
  set Spos := sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
    lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K))
  set Sneg := sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
    lrRatioNeg φ ψ p.1 p.2) '' (K ×ˢ K))
  have hSpos_bdd : BddAbove ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K)) :=
    ⟨1, by rintro _ ⟨p, _, rfl⟩; exact lrRatioPos_le_one hφ_nonneg hψ_nonneg p.1 p.2⟩
  have hSneg_bdd : BddAbove ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      lrRatioNeg φ ψ p.1 p.2) '' (K ×ˢ K)) :=
    ⟨1, by rintro _ ⟨p, _, rfl⟩; exact lrRatioNeg_le_one hφ_nonneg hψ_nonneg p.1 p.2⟩
  rcases hK_ne with ⟨g₀, hg₀⟩
  have hSpos_nonneg : 0 ≤ Spos := le_trans (lrRatioPos_nonneg φ ψ g₀ g₀)
    (le_csSup hSpos_bdd ⟨(g₀, g₀), ⟨hg₀, hg₀⟩, rfl⟩)
  have hSneg_nonneg : 0 ≤ Sneg := le_trans (lrRatioNeg_nonneg φ ψ g₀ g₀)
    (le_csSup hSneg_bdd ⟨(g₀, g₀), ⟨hg₀, hg₀⟩, rfl⟩)
  have hdom : Integrable (fun h ↦ s h * (ψ h + φ h)) volume := by
    have : (fun h ↦ s h * (ψ h + φ h)) = (fun h ↦ s h * ψ h + s h * φ h) := by
      ext h; ring
    rw [this]
    exact hsψ_int.add hsφ_int
  have habs_int : Integrable (fun h ↦ s h * |φ h - ψ h|) volume := by
    refine hdom.mono' ((hsφ_int.sub hsψ_int).aestronglyMeasurable.norm.congr
      (ae_of_all _ fun h ↦ ?_)) (ae_of_all _ fun h ↦ ?_)
    · dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hs_nonneg h)]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs_nonneg h), abs_abs]
      refine mul_le_mul_of_nonneg_left ?_ (hs_nonneg h)
      exact (abs_sub (φ h) (ψ h)).trans_eq
        (by rw [abs_of_nonneg (hφ_nonneg h), abs_of_nonneg (hψ_nonneg h), add_comm])
  have hmass_ratio :
      |Iφ - Iψ| / max Iφ Iψ = 1 - ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr h_mass), max_eq_left h_mass, sub_div,
      div_self hIφ_pos.ne']
  have hmax_int : IntegrableOn (fun h ↦ s h * max (φ h) (ψ h)) K volume := by
    refine hdom.integrableOn.mono'
      (((hsφ_int.sup hsψ_int).aestronglyMeasurable.restrict).congr (ae_of_all _ fun h ↦ ?_))
      (ae_of_all _ fun h ↦ ?_)
    · simp only [Pi.sup_apply]
      exact (mul_max_of_nonneg (φ h) (ψ h) (hs_nonneg h)).symm
    · rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (hs_nonneg h) (le_max_of_le_left (hφ_nonneg h)))]
      refine mul_le_mul_of_nonneg_left ?_ (hs_nonneg h)
      exact max_le (le_add_of_nonneg_left (hψ_nonneg h)) (le_add_of_nonneg_right (hφ_nonneg h))
  rw [← integral_add_compl hK.measurableSet habs_int]
  have hK_bound : ∫ h in K, s h * |φ h - ψ h| ∂volume ≤
      Spos * (∫ h, s h * ψ h ∂volume) + Sneg * (∫ h, s h * φ h ∂volume) +
        (1 - ρ) * (∫ h in K, s h * max (φ h) (ψ h) ∂volume) := by
    have hK_rhs : IntegrableOn
        (fun h ↦ (Spos * (s h * ψ h) + Sneg * (s h * φ h)) +
          (1 - ρ) * (s h * max (φ h) (ψ h))) K volume :=
      (((hsψ_int.const_mul Spos).add (hsφ_int.const_mul Sneg)).integrableOn).add
        (hmax_int.const_mul (1 - ρ))
    have h1 : ∫ h in K, s h * |φ h - ψ h| ∂volume ≤
        ∫ h in K, ((Spos * (s h * ψ h) + Sneg * (s h * φ h)) +
          (1 - ρ) * (s h * max (φ h) (ψ h))) ∂volume := by
      refine setIntegral_mono_on habs_int.integrableOn hK_rhs hK.measurableSet fun h hh ↦ ?_
      have habs_tri : |φ h - ψ h| ≤
          posPart (ψ h - ρ * φ h) + negPart (ψ h - ρ * φ h) + (1 - ρ) * max (φ h) (ψ h) := by
        have h_split : φ h - ψ h = -(ψ h - ρ * φ h) + (1 - ρ) * φ h := by ring
        have h_abs1 : |-(ψ h - ρ * φ h)| =
            posPart (ψ h - ρ * φ h) + negPart (ψ h - ρ * φ h) := by
          rw [abs_neg, ← posPart_add_negPart]
        have h_nonneg_rem : 0 ≤ (1 - ρ) * φ h :=
          mul_nonneg (sub_nonneg.mpr ((div_le_one hIφ_pos).mpr h_mass)) (hφ_nonneg h)
        calc
          |φ h - ψ h| = |-(ψ h - ρ * φ h) + (1 - ρ) * φ h| := by rw [h_split]
          _ ≤ |-(ψ h - ρ * φ h)| + |(1 - ρ) * φ h| := abs_add_le _ _
          _ = posPart (ψ h - ρ * φ h) + negPart (ψ h - ρ * φ h) + (1 - ρ) * φ h := by
            rw [h_abs1, abs_of_nonneg h_nonneg_rem]
          _ ≤ posPart (ψ h - ρ * φ h) + negPart (ψ h - ρ * φ h) +
                (1 - ρ) * max (φ h) (ψ h) := by
            gcongr
            · exact sub_nonneg.mpr ((div_le_one hIφ_pos).mpr h_mass)
            · exact le_max_left _ _
      have hp := point_pos_bound hK.measurableSet hφ_nonneg hψ_nonneg hφ_pos hψ_pos
        hφ_int hψ_int hIφ_pos hIψ_pos h_mass hh
      have hn := point_neg_bound hK.measurableSet hφ_nonneg hψ_nonneg hφ_pos hψ_pos
        hφ_int hψ_int hIφ_pos hIψ_pos h_mass hh
      have h_pt_all : s h * |φ h - ψ h| ≤
          (Spos * (s h * ψ h) + Sneg * (s h * φ h)) +
            (1 - ρ) * (s h * max (φ h) (ψ h)) := by
        calc
          s h * |φ h - ψ h| ≤
              s h * (posPart (ψ h - ρ * φ h) + negPart (ψ h - ρ * φ h) +
                (1 - ρ) * max (φ h) (ψ h)) :=
            mul_le_mul_of_nonneg_left habs_tri (hs_nonneg h)
          _ ≤ s h * (Spos * ψ h + Sneg * φ h + (1 - ρ) * max (φ h) (ψ h)) := by
            refine mul_le_mul_of_nonneg_left ?_ (hs_nonneg h)
            linarith
          _ = (Spos * (s h * ψ h) + Sneg * (s h * φ h)) +
                (1 - ρ) * (s h * max (φ h) (ψ h)) := by ring
      exact h_pt_all
    have h2 : ∫ h in K, ((Spos * (s h * ψ h) + Sneg * (s h * φ h)) +
          (1 - ρ) * (s h * max (φ h) (ψ h))) ∂volume =
        Spos * (∫ h in K, s h * ψ h ∂volume) + Sneg * (∫ h in K, s h * φ h ∂volume) +
          (1 - ρ) * (∫ h in K, s h * max (φ h) (ψ h) ∂volume) := by
      have ha : IntegrableOn (fun h ↦ Spos * (s h * ψ h)) K volume :=
        (hsψ_int.const_mul Spos).integrableOn
      have hb : IntegrableOn (fun h ↦ Sneg * (s h * φ h)) K volume :=
        (hsφ_int.const_mul Sneg).integrableOn
      have hc : IntegrableOn (fun h ↦ (1 - ρ) * (s h * max (φ h) (ψ h))) K volume :=
        hmax_int.const_mul (1 - ρ)
      rw [integral_add (f := fun h ↦ Spos * (s h * ψ h) + Sneg * (s h * φ h))
          (g := fun h ↦ (1 - ρ) * (s h * max (φ h) (ψ h))) (ha.add hb) hc,
        integral_add (f := fun h ↦ Spos * (s h * ψ h))
          (g := fun h ↦ Sneg * (s h * φ h)) ha hb,
        integral_const_mul, integral_const_mul, integral_const_mul]
    have h3 : ∫ h in K, s h * ψ h ∂volume ≤ ∫ h, s h * ψ h ∂volume :=
      setIntegral_le_integral hsψ_int (ae_of_all _ fun h ↦ mul_nonneg (hs_nonneg h) (hψ_nonneg h))
    have h4 : ∫ h in K, s h * φ h ∂volume ≤ ∫ h, s h * φ h ∂volume :=
      setIntegral_le_integral hsφ_int (ae_of_all _ fun h ↦ mul_nonneg (hs_nonneg h) (hφ_nonneg h))
    linarith [mul_le_mul_of_nonneg_left h3 hSpos_nonneg, mul_le_mul_of_nonneg_left h4 hSneg_nonneg]
  have hKc_bound : ∫ h in Kᶜ, s h * |φ h - ψ h| ∂volume ≤
      ∫ h in Kᶜ, s h * (ψ h + φ h) ∂volume := by
    refine setIntegral_mono_on habs_int.integrableOn hdom.integrableOn hK.measurableSet.compl
      fun h _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hs_nonneg h)
    exact (abs_sub (φ h) (ψ h)).trans_eq
      (by rw [abs_of_nonneg (hφ_nonneg h), abs_of_nonneg (hψ_nonneg h), add_comm])
  rw [hmass_ratio]
  linarith

/-- **Lemma 1 (Sharp Repaired Form)** (`\label{lem:momentTVbound}`): for nonnegative densities
$\varphi, \psi$ strictly positive on a nonempty compact set $K \subseteq \mathbb{R}^\iota$ and any
nonnegative weight function $s(h) \ge 0$, the weighted $L^1$ distance
$\int s(h)|\varphi(h) - \psi(h)|\,dh$ is bounded by the likelihood-ratio discrepancy suprema on
$K \times K$, the relative mass mismatch
$|\int_K \varphi - \int_K \psi| / \max(\int_K \varphi, \int_K \psi)$ on $K$, and the tail
integral outside $K$. -/
theorem momentTVbound {s φ ψ : EuclideanSpace ℝ ι → ℝ}
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hs_nonneg : ∀ x, 0 ≤ s x)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    (hφ_pos : ∀ x ∈ K, 0 < φ x) (hψ_pos : ∀ x ∈ K, 0 < ψ x)
    (hφ_int : IntegrableOn φ K volume) (hψ_int : IntegrableOn ψ K volume)
    (hIφ_pos : 0 < ∫ g in K, φ g ∂volume) (hIψ_pos : 0 < ∫ g in K, ψ g ∂volume)
    (hsφ_int : Integrable (fun h ↦ s h * φ h) volume)
    (hsψ_int : Integrable (fun h ↦ s h * ψ h) volume) :
    ∫ h, s h * |φ h - ψ h| ∂volume ≤
      sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K)) * (∫ h, s h * ψ h ∂volume) +
        sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          lrRatioNeg φ ψ p.1 p.2) '' (K ×ˢ K)) * (∫ h, s h * φ h ∂volume) +
        (|(∫ g in K, φ g ∂volume) - ∫ g in K, ψ g ∂volume| /
          max (∫ g in K, φ g ∂volume) (∫ g in K, ψ g ∂volume)) *
          (∫ h in K, s h * max (φ h) (ψ h) ∂volume) +
        ∫ h in Kᶜ, s h * (ψ h + φ h) ∂volume := by
  rcases le_total (∫ g in K, ψ g ∂volume) (∫ g in K, φ g ∂volume) with h_mass | h_mass
  · exact momentTVbound_of_le hK hK_ne hs_nonneg hφ_nonneg hψ_nonneg hφ_pos hψ_pos
      hφ_int hψ_int hIφ_pos hIψ_pos hsφ_int hsψ_int h_mass
  · have hswap := momentTVbound_of_le hK hK_ne hs_nonneg hψ_nonneg hφ_nonneg hψ_pos hφ_pos
      hψ_int hφ_int hIψ_pos hIφ_pos hsψ_int hsφ_int h_mass
    have h_lhs : (∫ h, s h * |ψ h - φ h| ∂volume) = ∫ h, s h * |φ h - ψ h| ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
      dsimp only
      rw [abs_sub_comm]
    have h_spos : sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        lrRatioPos ψ φ p.1 p.2) '' (K ×ˢ K)) =
      sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        lrRatioNeg φ ψ p.1 p.2) '' (K ×ˢ K)) := by
      congr 1; ext y
      simp [lrRatioPos_swap_densities]
    have h_sneg : sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        lrRatioNeg ψ φ p.1 p.2) '' (K ×ˢ K)) =
      sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K)) := by
      congr 1; ext y
      simp [lrRatioNeg_swap_densities]
    have h_mass_symm :
        |(∫ g in K, ψ g ∂volume) - ∫ g in K, φ g ∂volume| /
          max (∫ g in K, ψ g ∂volume) (∫ g in K, φ g ∂volume) =
        |(∫ g in K, φ g ∂volume) - ∫ g in K, ψ g ∂volume| /
          max (∫ g in K, φ g ∂volume) (∫ g in K, ψ g ∂volume) := by
      rw [abs_sub_comm, max_comm]
    have h_max_symm : (∫ h in K, s h * max (ψ h) (φ h) ∂volume) =
        ∫ h in K, s h * max (φ h) (ψ h) ∂volume := by
      refine setIntegral_congr_fun hK.measurableSet fun h _ ↦ ?_
      rw [max_comm]
    have h_tail : (∫ h in Kᶜ, s h * (φ h + ψ h) ∂volume) =
        ∫ h in Kᶜ, s h * (ψ h + φ h) ∂volume := by
      refine setIntegral_congr_fun hK.measurableSet.compl fun h _ ↦ ?_
      ring
    rw [h_lhs, h_spos, h_sneg, h_mass_symm, h_max_symm, h_tail] at hswap
    linarith

/-- **Lemma 1 (Equal-Mass Specialization)**: when $\int_K \varphi = \int_K \psi$, the original
Lemma 1 bound without a mass-mismatch term holds verbatim. -/
theorem momentTVbound_of_integral_eq {s φ ψ : EuclideanSpace ℝ ι → ℝ}
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hs_nonneg : ∀ x, 0 ≤ s x)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    (hφ_pos : ∀ x ∈ K, 0 < φ x) (hψ_pos : ∀ x ∈ K, 0 < ψ x)
    (hφ_int : IntegrableOn φ K volume) (hψ_int : IntegrableOn ψ K volume)
    (hIφ_pos : 0 < ∫ g in K, φ g ∂volume) (hIψ_pos : 0 < ∫ g in K, ψ g ∂volume)
    (hsφ_int : Integrable (fun h ↦ s h * φ h) volume)
    (hsψ_int : Integrable (fun h ↦ s h * ψ h) volume)
    (h_eq : ∫ g in K, φ g ∂volume = ∫ g in K, ψ g ∂volume) :
    ∫ h, s h * |φ h - ψ h| ∂volume ≤
      sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K)) * (∫ h, s h * ψ h ∂volume) +
        sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          lrRatioNeg φ ψ p.1 p.2) '' (K ×ˢ K)) * (∫ h, s h * φ h ∂volume) +
        ∫ h in Kᶜ, s h * (ψ h + φ h) ∂volume := by
  have h := momentTVbound hK hK_ne hs_nonneg hφ_nonneg hψ_nonneg hφ_pos hψ_pos
    hφ_int hψ_int hIφ_pos hIψ_pos hsφ_int hsψ_int
  rw [h_eq, sub_self, abs_zero, zero_div, zero_mul, add_zero] at h
  exact h

end MomentTVBound

/-! ### 3. Lemma 2: Tail Moment Vanishing and Posterior Concentration -/

section TailMoments

variable {ι : Type*} [Fintype ι]

/-- Markov-type tail moment inequality on $\mathbb{R}^\iota$: for $r > 0$, $k \ge 0$, $\gamma > 0$,
and any nonnegative measurable integrable density $f_Z$,
$\int_{\|z\|_2 > r} \|z\|_2^k f_Z(z)\,dz \le r^{-k\gamma} \int \|z\|_2^{k(1+\gamma)} f_Z(z)\,dz$. -/
theorem tail_moment_le_rpow_mul {fZ : EuclideanSpace ℝ ι → ℝ}
    (hfZ_meas : Measurable fZ) (hfZ_nonneg : ∀ z, 0 ≤ fZ z)
    {r k γ : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hγ : 0 < γ)
    (hint : Integrable (fun z ↦ ‖z‖ ^ (k * (1 + γ)) * fZ z) volume) :
    ∫ z in {z : EuclideanSpace ℝ ι | r < ‖z‖}, ‖z‖ ^ k * fZ z ∂volume ≤
      r ^ (-(k * γ)) * ∫ z, ‖z‖ ^ (k * (1 + γ)) * fZ z ∂volume := by
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ ι | r < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hr_pow_pos : 0 < r ^ (k * γ) := Real.rpow_pos_of_pos hr _
  have hdom : IntegrableOn (fun z ↦ r ^ (-(k * γ)) * (‖z‖ ^ (k * (1 + γ)) * fZ z))
      {z : EuclideanSpace ℝ ι | r < ‖z‖} volume :=
    (hint.const_mul (r ^ (-(k * γ)))).integrableOn
  have hpt : ∀ z ∈ {z : EuclideanSpace ℝ ι | r < ‖z‖},
      ‖z‖ ^ k * fZ z ≤ r ^ (-(k * γ)) * (‖z‖ ^ (k * (1 + γ)) * fZ z) := by
    intro z hz
    rw [mem_ofPred_eq] at hz
    have hz_pos : 0 < ‖z‖ := lt_trans hr hz
    have hpow_le : r ^ (k * γ) ≤ ‖z‖ ^ (k * γ) :=
      Real.rpow_le_rpow hr.le hz.le (mul_nonneg hk hγ.le)
    have h1 : 1 ≤ r ^ (-(k * γ)) * ‖z‖ ^ (k * γ) := by
      rw [Real.rpow_neg hr.le, inv_mul_eq_div, one_le_div hr_pow_pos]
      exact hpow_le
    have hexp : ‖z‖ ^ (k * γ) * ‖z‖ ^ k = ‖z‖ ^ (k * (1 + γ)) := by
      rw [← Real.rpow_add hz_pos]
      congr 1
      ring
    calc
      ‖z‖ ^ k * fZ z = 1 * (‖z‖ ^ k * fZ z) := (one_mul _).symm
      _ ≤ (r ^ (-(k * γ)) * ‖z‖ ^ (k * γ)) * (‖z‖ ^ k * fZ z) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_nonneg hz_pos.le _) (hfZ_nonneg z))
      _ = r ^ (-(k * γ)) * (‖z‖ ^ (k * (1 + γ)) * fZ z) := by
        rw [← hexp]
        ring
  have hmeas_norm_rpow : Measurable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ k) :=
    continuous_norm.rpow_const (fun _ ↦ Or.inr hk) |>.measurable
  have hint_tail : IntegrableOn (fun z ↦ ‖z‖ ^ k * fZ z)
      {z : EuclideanSpace ℝ ι | r < ‖z‖} volume := by
    refine hdom.mono' (hmeas_norm_rpow.mul hfZ_meas).aestronglyMeasurable
      ((ae_restrict_mem hmeas).mono fun z hz ↦ ?_)
    have hnn : 0 ≤ ‖z‖ ^ k * fZ z :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (hfZ_nonneg z)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hpt z hz
  calc
    ∫ z in {z : EuclideanSpace ℝ ι | r < ‖z‖}, ‖z‖ ^ k * fZ z ∂volume ≤
        ∫ z in {z : EuclideanSpace ℝ ι | r < ‖z‖},
          r ^ (-(k * γ)) * (‖z‖ ^ (k * (1 + γ)) * fZ z) ∂volume :=
      setIntegral_mono_on hint_tail hdom hmeas hpt
    _ = r ^ (-(k * γ)) *
          ∫ z in {z : EuclideanSpace ℝ ι | r < ‖z‖}, ‖z‖ ^ (k * (1 + γ)) * fZ z ∂volume :=
      integral_const_mul _ _
    _ ≤ r ^ (-(k * γ)) * ∫ z, ‖z‖ ^ (k * (1 + γ)) * fZ z ∂volume := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
      exact setIntegral_le_integral hint (ae_of_all _ fun z ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (hfZ_nonneg z))

/-- **Lemma 2** (`\label{MomentKc}`, `\label{eq:lemma3_eq1}`): if $f_{Z,n}(\cdot)$ are nonnegative
measurable densities on $\mathbb{R}^\iota$ with uniformly bounded $(k(1+\gamma))$-th moments
$\sup_n \mathbb{E}_{P_{0,n}}[\int \|z\|_2^{k(1+\gamma)} f_{Z,n}(z)\,dz] \le M$ for $k \ge 1$ and
$\gamma > 0$, then for every $\varepsilon > 0$ and $r_n \to \infty$,
$\mathbb{E}_{P_{0,n}}[\int_{\|z\|_2 > r_n} \|z\|_2^k f_{Z,n}(z)\,dz] < \varepsilon$ for all
sufficiently large $n$. -/
theorem tendsto_expectation_tail_moment {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P₀ : (n : ℕ) → Measure (Ω n)}
    {fZ : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    (hfZ_meas : ∀ n ω, Measurable (fZ n ω))
    (hfZ_nonneg : ∀ n ω z, 0 ≤ fZ n ω z)
    {k : ℕ} (hk : 1 ≤ k) {γ M : ℝ} (hγ : 0 < γ)
    (hint_inner : ∀ n ω, Integrable (fun z ↦ ‖z‖ ^ ((k : ℝ) * (1 + γ)) * fZ n ω z) volume)
    (hint_outer : ∀ n, Integrable (fun ω ↦ ∫ z, ‖z‖ ^ ((k : ℝ) * (1 + γ)) * fZ n ω z ∂volume)
      (P₀ n))
    (hbound : ∀ n, ∫ ω, (∫ z, ‖z‖ ^ ((k : ℝ) * (1 + γ)) * fZ n ω z ∂volume) ∂(P₀ n) ≤ M)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∫ ω, (∫ z in {z : EuclideanSpace ℝ ι | r n < ‖z‖}, ‖z‖ ^ (k : ℝ) * fZ n ω z ∂volume)
        ∂(P₀ n) < ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmeas : ∀ n, MeasurableSet {z : EuclideanSpace ℝ ι | r n < ‖z‖} := fun _ ↦
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have h_rpow_tendsto : Tendsto (fun n ↦ (r n) ^ (-((k : ℝ) * γ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (mul_pos hk_pos hγ)).comp hr
  have h_prod_tendsto : Tendsto (fun n ↦ (r n) ^ (-((k : ℝ) * γ)) * (M + 1)) atTop (𝓝 0) := by
    simpa using h_rpow_tendsto.mul tendsto_const_nhds
  filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℝ)),
    h_prod_tendsto.eventually (eventually_lt_nhds hε)] with n hr_pos h_small
  have h_inner_bound : ∀ ω : Ω n,
      (∫ z in {z : EuclideanSpace ℝ ι | r n < ‖z‖}, ‖z‖ ^ (k : ℝ) * fZ n ω z ∂volume) ≤
        (r n) ^ (-((k : ℝ) * γ)) *
          ∫ z, ‖z‖ ^ ((k : ℝ) * (1 + γ)) * fZ n ω z ∂volume := fun ω ↦
    tail_moment_le_rpow_mul (hfZ_meas n ω) (hfZ_nonneg n ω) hr_pos hk_pos.le hγ (hint_inner n ω)
  have h_outer_le :
      (∫ ω, (∫ z in {z : EuclideanSpace ℝ ι | r n < ‖z‖}, ‖z‖ ^ (k : ℝ) * fZ n ω z ∂volume)
        ∂(P₀ n)) ≤
      ∫ ω, ((r n) ^ (-((k : ℝ) * γ)) *
        ∫ z, ‖z‖ ^ ((k : ℝ) * (1 + γ)) * fZ n ω z ∂volume) ∂(P₀ n) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ?_)
      ((hint_outer n).const_mul _) (ae_of_all _ h_inner_bound)
    exact setIntegral_nonneg (hmeas n) fun z _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _) (hfZ_nonneg n ω z)
  calc
    (∫ ω, (∫ z in {z : EuclideanSpace ℝ ι | r n < ‖z‖}, ‖z‖ ^ (k : ℝ) * fZ n ω z ∂volume)
        ∂(P₀ n)) ≤
      ∫ ω, ((r n) ^ (-((k : ℝ) * γ)) *
        ∫ z, ‖z‖ ^ ((k : ℝ) * (1 + γ)) * fZ n ω z ∂volume) ∂(P₀ n) := h_outer_le
    _ = (r n) ^ (-((k : ℝ) * γ)) *
          ∫ ω, (∫ z, ‖z‖ ^ ((k : ℝ) * (1 + γ)) * fZ n ω z ∂volume) ∂(P₀ n) :=
      integral_const_mul _ _
    _ ≤ (r n) ^ (-((k : ℝ) * γ)) * M :=
      mul_le_mul_of_nonneg_left (hbound n) (Real.rpow_nonneg hr_pos.le _)
    _ ≤ (r n) ^ (-((k : ℝ) * γ)) * (M + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hr_pos.le _)
    _ < ε := h_small

/-- **Posterior concentration** (`\label{post_conc}`, Eq. 3): under model regularity and
Assumption `(A3)` with $k_0 \ge 1$, the scaled $\alpha$-posterior tail probability outside
$B_0(r_n)$ vanishes in expectation as $r_n \to \infty$. -/
theorem tendsto_posterior_tail_prob_of_assumptionA3
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P₀ : (n : ℕ) → Measure (Ω n)}
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    {θStar : EuclideanSpace ℝ ι} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hReg : IsRegularStatisticalModel f π Θ α)
    (hA3 : AssumptionA3 P₀ f π Θ α θStar k₀)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n ↦ ∫ ω,
      (∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
        scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) ∂(P₀ n))
      atTop (𝓝 0) := by
  rw [isRegularStatisticalModel_def] at hReg
  rw [assumptionA3_def] at hA3
  rcases hReg with ⟨_, hΘ, hπ_meas, hπ_nn, hf_meas, hf_nn, _, hZ_pos⟩
  rcases hA3 with ⟨γ, hγ, M, _, hint_in, hint_out, hbound⟩
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
  have hexp_pos : 0 < (k₀ : ℝ) * (1 + γ) := by positivity
  have hmeas : ∀ n, MeasurableSet {h : EuclideanSpace ℝ ι | r n < ‖h‖} := fun _ ↦
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmeas_dens : ∀ n ω, Measurable (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar) := by
    intro n ω
    rw [scaledPowerPosteriorDensity_def]
    refine measurable_const.mul ?_
    rw [powerPosteriorDensity_def]
    have hf_slice : Measurable (f n ω) := (hf_meas n).comp (measurable_const.prodMk measurable_id)
    have hnum : Measurable (fun u ↦
        f n ω u ^ α * π u / powerPosteriorNormConst (f n ω) π Θ α) :=
      ((hf_slice.pow_const α).mul hπ_meas).div_const _
    exact (hnum.indicator hΘ).comp
      (by fun_prop : Measurable fun h : EuclideanSpace ℝ ι ↦ θStar + (Real.sqrt n)⁻¹ • h)
  have hnn_dens : ∀ n ω h, 0 ≤ scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h := fun n ω h ↦
    scaledPowerPosteriorDensity_nonneg n θStar (hf_nn n ω) hπ_nn (hZ_pos n ω).le h
  have h_upper_tendsto : Tendsto (fun n ↦ (r n) ^ (-((k₀ : ℝ) * (1 + γ))) * M) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hexp_pos).comp hr).mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tendsto ?_ ?_
  · refine Eventually.of_forall fun n ↦ integral_nonneg fun ω ↦ ?_
    exact setIntegral_nonneg (hmeas n) fun h _ ↦ hnn_dens n ω h
  · filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℝ))] with n hr_pos
    have hr_pow_pos : 0 < (r n) ^ ((k₀ : ℝ) * (1 + γ)) := Real.rpow_pos_of_pos hr_pos _
    have h_inner : ∀ ω : Ω n,
        (∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
          scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) ≤
        (r n) ^ (-((k₀ : ℝ) * (1 + γ))) *
          ∫ h, ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
            scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume := by
      intro ω
      have hpt : ∀ h ∈ {h : EuclideanSpace ℝ ι | r n < ‖h‖},
          scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ≤
            (r n) ^ (-((k₀ : ℝ) * (1 + γ))) *
              (‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
                scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) := by
        intro h hh
        rw [mem_ofPred_eq] at hh
        have hpow_le : (r n) ^ ((k₀ : ℝ) * (1 + γ)) ≤ ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) :=
          Real.rpow_le_rpow hr_pos.le hh.le hexp_pos.le
        have h1 : 1 ≤ (r n) ^ (-((k₀ : ℝ) * (1 + γ))) * ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) := by
          rw [Real.rpow_neg hr_pos.le, inv_mul_eq_div, one_le_div hr_pow_pos]
          exact hpow_le
        calc
          scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h =
              1 * scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h := (one_mul _).symm
          _ ≤ ((r n) ^ (-((k₀ : ℝ) * (1 + γ))) * ‖h‖ ^ ((k₀ : ℝ) * (1 + γ))) *
                scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h :=
            mul_le_mul_of_nonneg_right h1 (hnn_dens n ω h)
          _ = (r n) ^ (-((k₀ : ℝ) * (1 + γ))) *
                (‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
                  scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) := by
            ring
      have hdom : IntegrableOn (fun h ↦ (r n) ^ (-((k₀ : ℝ) * (1 + γ))) *
          (‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
            scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h))
          {h : EuclideanSpace ℝ ι | r n < ‖h‖} volume :=
        ((hint_in n ω).const_mul _).integrableOn
      have hint_tail : IntegrableOn (scaledPowerPosteriorDensity (f n ω) π Θ α n θStar)
          {h : EuclideanSpace ℝ ι | r n < ‖h‖} volume := by
        refine hdom.mono' (hmeas_dens n ω).aestronglyMeasurable
          ((ae_restrict_mem (hmeas n)).mono fun h hh ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn_dens n ω h)]
        exact hpt h hh
      calc
        (∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
            scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) ≤
          ∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
            (r n) ^ (-((k₀ : ℝ) * (1 + γ))) *
              (‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
                scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) ∂volume :=
          setIntegral_mono_on hint_tail hdom (hmeas n) hpt
        _ = (r n) ^ (-((k₀ : ℝ) * (1 + γ))) *
              ∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
                ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
                  scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume :=
          integral_const_mul _ _
        _ ≤ (r n) ^ (-((k₀ : ℝ) * (1 + γ))) *
              ∫ h, ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
                scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr_pos.le _)
          exact setIntegral_le_integral (hint_in n ω) (ae_of_all _ fun h ↦
            mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hnn_dens n ω h))
    have h_outer :
        (∫ ω, (∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
          scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) ∂(P₀ n)) ≤
        ∫ ω, ((r n) ^ (-((k₀ : ℝ) * (1 + γ))) *
          ∫ h, ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
            scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) ∂(P₀ n) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦
        setIntegral_nonneg (hmeas n) fun h _ ↦ hnn_dens n ω h)
        ((hint_out n).const_mul _) (ae_of_all _ h_inner)
    calc
      (∫ ω, (∫ h in {h : EuclideanSpace ℝ ι | r n < ‖h‖},
          scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) ∂(P₀ n)) ≤
        ∫ ω, ((r n) ^ (-((k₀ : ℝ) * (1 + γ))) *
          ∫ h, ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
            scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) ∂(P₀ n) := h_outer
      _ = (r n) ^ (-((k₀ : ℝ) * (1 + γ))) *
            ∫ ω, (∫ h, ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
              scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) ∂(P₀ n) :=
        integral_const_mul _ _
      _ ≤ (r n) ^ (-((k₀ : ℝ) * (1 + γ))) * M :=
        mul_le_mul_of_nonneg_left (hbound n) (Real.rpow_nonneg hr_pos.le _)

end TailMoments

end Papers.arxiv_2310_07900
