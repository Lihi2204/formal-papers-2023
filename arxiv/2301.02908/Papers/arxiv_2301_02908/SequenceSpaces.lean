module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ivkovic, Serap Oztop, Seyyed
   Mohammad Tabatabaie, "Dynamical properties and some classes of non-porous subsets",
   arXiv:2301.02908, https://arxiv.org/abs/2301.02908, DOI: https://doi.org/10.11650/tjm/231204.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2301_02908.Porosity
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2301_02908.LebesgueSpaces
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Non-$\sigma$-Porous Subsets of Sequence Spaces $\ell^p(A)$ and $c_0(\Omega)$

This module formalizes Corollary 2.6 on Mathlib's canonical sequence space `lp (fun _ : A ↦ ℂ) p`
and Remark 2.8 on the space $c_0(\Omega) = C_0(\Omega, \mathbb{C})$ (`ZeroAtInftyContinuousMap Ω ℂ`)
from Section 2 of Ivković, Öztop, and Tabatabaie, *Dynamical Properties and Some Classes of
Non-porous Subsets of Lebesgue Spaces* (`arXiv:2301.02908v1`).

## Main declarations

* `Papers.arxiv_2301_02908.gammaSetSeqLp`: the lower-envelope subset
  $\Gamma_g := \{f \in \ell^p(A) : |f| \ge |g|\}$ in `lp (fun _ : A ↦ ℂ) p`.
* `Papers.arxiv_2301_02908.not_isSigmaLambdaPorous_gammaSetSeqLp`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_gammaSetSeqLp`: Corollary 2.6 on $\ell^p(A)$.
* `Papers.arxiv_2301_02908.gammaSetC0`: the lower-envelope subset
  $\Gamma_g := \{f \in c_0(\Omega) : |f| \ge |g|\}$ in $C_0(\Omega, \mathbb{C})$.
* `Papers.arxiv_2301_02908.not_isSigmaLambdaPorous_gammaSetC0`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_gammaSetC0`: Remark 2.8 on $c_0(\Omega)$.

## Source correspondence

* `main.tex`:
  * Corollary 2.6 (lines 228–232)
  * Remark 2.8 (lines 254–256)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02908

open Filter MeasureTheory Metric Set Topology ZeroAtInfty
open scoped ENNReal NNReal ZeroAtInfty

/-! ### Corollary 2.6 on Mathlib's Sequence Space `lp (fun _ : A ↦ ℂ) p` -/

section SequenceLp

variable {A : Type*}

/-- The lower-envelope subset $\Gamma_g := \{f \in \ell^p(A) : |f| \ge |g|\}$ in Mathlib's
canonical sequence space `lp (fun _ : A ↦ ℂ) p`. -/
@[expose] def gammaSetSeqLp (p : ℝ≥0∞) (g : lp (fun _ : A ↦ ℂ) p) : Set (lp (fun _ : A ↦ ℂ) p) :=
  {f : lp (fun _ : A ↦ ℂ) p | ∀ j : A, ‖g j‖ ≤ ‖f j‖}

/-- Defining formula for `gammaSetSeqLp`. -/
theorem gammaSetSeqLp_def (p : ℝ≥0∞) (g : lp (fun _ : A ↦ ℂ) p) :
  gammaSetSeqLp p g = {f : lp (fun _ : A ↦ ℂ) p | ∀ j : A, ‖g j‖ ≤ ‖f j‖} :=
  rfl

/-- Membership characterization for `gammaSetSeqLp`. -/
@[simp, grind =]
theorem mem_gammaSetSeqLp_iff {p : ℝ≥0∞} {g f : lp (fun _ : A ↦ ℂ) p} :
    f ∈ gammaSetSeqLp p g ↔ ∀ j : A, ‖g j‖ ≤ ‖f j‖ :=
  Iff.rfl

/-- Internal combined form of **Corollary 2.6** on `lp (fun _ : A ↦ ℂ) p`. -/
private theorem not_isSigmaPorous_and_lambda_gammaSetSeqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : lp (fun _ : A ↦ ℂ) p) :
    (∀ lam : ℝ, 0 < lam → ¬ IsSigmaLambdaPorous lam (gammaSetSeqLp p g)) ∧
      ¬ IsSigmaPorous (gammaSetSeqLp p g) := by
  classical
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let _ : MeasurableSpace A := ⊤
  have : BorelSpace A := ⟨by rw [borel_eq_top_of_discrete]⟩
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmemLp_of_memℓp : ∀ (f : A → ℂ), Memℓp f p → MemLp f p (Measure.count : Measure A) := by
    intro f hf
    have haesm : AEStronglyMeasurable f (Measure.count : Measure A) :=
      AEMeasurable.aestronglyMeasurable (by measurability)
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp haesm, lintegral_count]
    have hsum := Memℓp.summable hp_pos hf
    have hlt : (∑' j : A, ‖f j‖ₑ ^ p.toReal) < ⊤ := by
      have hconv : (fun j : A ↦ ‖f j‖ₑ ^ p.toReal) =
          fun j : A ↦ ENNReal.ofReal (‖f j‖ ^ p.toReal) := by
        ext j
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
      rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le) hlt.ne
  have hmemℓp_of_memLp : ∀ (f : A → ℂ), MemLp f p (Measure.count : Measure A) → Memℓp f p := by
    intro f hf
    rw [memℓp_gen_iff hp_pos]
    have hlt := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable,
      lintegral_count] at hlt
    have htop : (∑' j : A, ‖f j‖ₑ ^ p.toReal) ≠ ⊤ := by
      intro heq
      rw [heq, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hlt
      exact lt_irrefl ⊤ hlt
    have hconv : ∀ j : A, ‖f j‖ₑ ^ p.toReal = ENNReal.ofReal (‖f j‖ ^ p.toReal) := fun j ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    simp_rw [hconv] at htop
    exact ENNReal.summable_toReal htop |> fun h ↦ by
      convert h with j
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  have hae_count_iff : ∀ {P : A → Prop},
      (∀ᵐ j ∂(Measure.count : Measure A), P j) ↔ ∀ j, P j := by
    intro P
    refine ⟨fun h j ↦ by_contra fun hj ↦ ?_, Eventually.of_forall⟩
    have h0 : (Measure.count : Measure A) {x | ¬ P x} = 0 := ae_iff.mp h
    have h1 : (1 : ℝ≥0∞) ≤ (Measure.count : Measure A) {x | ¬ P x} := by
      rw [← Measure.count_singleton j]
      exact measure_mono (singleton_subset_iff.mpr hj)
    rw [h0] at h1
    exact not_le_of_gt zero_lt_one h1
  let toLpFn : lp (fun _ : A ↦ ℂ) p → Lp ℂ p (Measure.count : Measure A) :=
    fun f ↦ (hmemLp_of_memℓp (fun j ↦ f j) f.2).toLp (fun j ↦ f j)
  let ofLpFn : Lp ℂ p (Measure.count : Measure A) → lp (fun _ : A ↦ ℂ) p :=
    fun f ↦ ⟨fun j ↦ f j, hmemℓp_of_memLp (fun j ↦ f j) (Lp.memLp f)⟩
  have hcoe_toLp : ∀ (f : lp (fun _ : A ↦ ℂ) p) (j : A), (toLpFn f) j = f j := by
    intro f j
    have hae := (hmemLp_of_memℓp (fun i ↦ f i) f.2).coeFn_toLp
    rw [Filter.EventuallyEq, hae_count_iff] at hae
    exact hae j
  have hnorm_eq : ∀ (f : lp (fun _ : A ↦ ℂ) p), ‖toLpFn f‖ = ‖f‖ := by
    intro f
    have h1 : ‖toLpFn f‖ = (eLpNorm (fun j ↦ f j) p (Measure.count : Measure A)).toReal :=
      Lp.norm_toLp (fun j ↦ f j) (hmemLp_of_memℓp (fun j ↦ f j) f.2)
    have h2 : ‖f‖ = (∑' j : A, ‖f j‖ ^ p.toReal) ^ (1 / p.toReal) :=
      lp.norm_eq_tsum_rpow hp_pos f
    rw [h1, h2,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
        (hmemLp_of_memℓp (fun j ↦ f j) f.2).aestronglyMeasurable,
      lintegral_count, ← ENNReal.toReal_rpow]
    refine congrArg (fun x : ℝ ↦ x ^ (1 / p.toReal)) ?_
    have hsum : Summable (fun j : A ↦ ‖f j‖ ^ p.toReal) := Memℓp.summable hp_pos f.2
    have hconv : (fun j : A ↦ ‖f j‖ₑ ^ p.toReal) =
        fun j : A ↦ ENNReal.ofReal (‖f j‖ ^ p.toReal) := by
      ext j
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have hdist_toLp :
      ∀ f₁ f₂ : lp (fun _ : A ↦ ℂ) p, dist (toLpFn f₁) (toLpFn f₂) = dist f₁ f₂ := by
    intro f₁ f₂
    have hsub_eq : toLpFn (f₁ - f₂) = toLpFn f₁ - toLpFn f₂ := by
      rw [Lp.ext_iff, Filter.EventuallyEq, hae_count_iff]
      intro j
      have hsub := Lp.coeFn_sub (toLpFn f₁) (toLpFn f₂)
      rw [Filter.EventuallyEq, hae_count_iff] at hsub
      rw [hsub j, hcoe_toLp (f₁ - f₂) j, Pi.sub_apply, hcoe_toLp f₁ j, hcoe_toLp f₂ j,
        lp.coeFn_sub, Pi.sub_apply]
    rw [dist_eq_norm, dist_eq_norm, ← hnorm_eq (f₁ - f₂), hsub_eq]
  have hleft_inv : ∀ f : lp (fun _ : A ↦ ℂ) p, ofLpFn (toLpFn f) = f := by
    intro f
    ext j
    exact hcoe_toLp f j
  have hright_inv : ∀ f : Lp ℂ p (Measure.count : Measure A), toLpFn (ofLpFn f) = f := by
    intro f
    rw [Lp.ext_iff, Filter.EventuallyEq, hae_count_iff]
    intro j
    exact hcoe_toLp (ofLpFn f) j
  have hdist_ofLp : ∀ f₁ f₂ : Lp ℂ p (Measure.count : Measure A),
      dist (ofLpFn f₁) (ofLpFn f₂) = dist f₁ f₂ := by
    intro f₁ f₂
    rw [← hdist_toLp (ofLpFn f₁) (ofLpFn f₂), hright_inv f₁, hright_inv f₂]
  have hpor_preimage : ∀ {lam : ℝ} {S : Set (lp (fun _ : A ↦ ℂ) p)},
      IsLambdaPorous lam S → IsLambdaPorous lam (ofLpFn ⁻¹' S) := by
    intro lam S hS f hf δ hδ
    rcases hS (ofLpFn f) hf δ hδ with ⟨y, ⟨hy_ball, hy_ne⟩, hy_disj⟩
    refine ⟨toLpFn y, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, ← hdist_ofLp, hleft_inv]
      exact mem_ball.mp hy_ball
    · intro heq
      apply hy_ne
      rw [mem_singleton_iff] at heq ⊢
      rw [← hleft_inv y, heq]
    · rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz_ball, hz_S⟩
      have hdz : dist (ofLpFn z) y = dist z (toLpFn y) := by
        rw [← hdist_toLp, hright_inv]
      have hdf : dist (ofLpFn f) y = dist f (toLpFn y) := by
        rw [← hdist_toLp, hright_inv]
      have h1 : ofLpFn z ∈ ball y (lam * dist (ofLpFn f) y) ∩ S := by
        refine ⟨?_, hz_S⟩
        rw [mem_ball, hdz, hdf]
        exact mem_ball.mp hz_ball
      rw [hy_disj] at h1
      exact h1
  have hgamma_eq : ∀ {E : ℕ → Set (lp (fun _ : A ↦ ℂ) p)},
      gammaSetSeqLp p g = ⋃ n : ℕ, E n →
        gammaSetLpUniv p (Measure.count : Measure A) (toLpFn g) =
          ⋃ n : ℕ, ofLpFn ⁻¹' (E n) := by
    intro E hEq
    ext f
    simp only [mem_gammaSetLpUniv_iff, hae_count_iff, mem_iUnion, mem_preimage]
    rw [← mem_iUnion, ← hEq, mem_gammaSetSeqLp_iff]
    refine forall_congr' fun j ↦ ?_
    rw [hcoe_toLp g j]
  refine ⟨fun lam hlam hpor ↦ ?_, fun hpor ↦ ?_⟩
  · rcases hpor with ⟨E, hE, hEq⟩
    exact not_isSigmaLambdaPorous_gammaSetLpUniv_count hp (toLpFn g) hlam
      ⟨fun n ↦ ofLpFn ⁻¹' (E n), fun n ↦ hpor_preimage (hE n), hgamma_eq hEq⟩
  · rcases hpor with ⟨E, hE, hEq⟩
    refine not_isSigmaPorous_gammaSetLpUniv_count hp (toLpFn g)
      ⟨fun n ↦ ofLpFn ⁻¹' (E n), fun n ↦ ?_, hgamma_eq hEq⟩
    rcases hE n with ⟨lam, hlam, hEn⟩
    exact ⟨lam, hlam, hpor_preimage hEn⟩

/-- **Corollary 2.6** (on `lp (fun _ : A ↦ ℂ) p`): For $1 \le p < \infty$ and any type $A$, for
each $g \in \ell^p(A)$, the set $\Gamma_g := \{f \in \ell^p(A) : |f| \ge |g|\}$ is not
$\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_gammaSetSeqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : lp (fun _ : A ↦ ℂ) p) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam (gammaSetSeqLp p g) :=
  (not_isSigmaPorous_and_lambda_gammaSetSeqLp p hp g).1 lam hlam

/-- **Corollary 2.6** (on `lp (fun _ : A ↦ ℂ) p`): $\Gamma_g$ is not $\sigma$-porous in
$\ell^p(A)$. -/
theorem not_isSigmaPorous_gammaSetSeqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : lp (fun _ : A ↦ ℂ) p) :
    ¬ IsSigmaPorous (gammaSetSeqLp p g) :=
  (not_isSigmaPorous_and_lambda_gammaSetSeqLp p hp g).2

end SequenceLp

/-! ### Remark 2.8: Non-$\sigma$-Porosity in $c_0(\Omega)$ -/

section Remark28

variable {Ω : Type*} [TopologicalSpace Ω]

/-- The lower-envelope subset $\Gamma_g := \{f \in c_0(\Omega) : |f| \ge |g|\}$ in
$C_0(\Omega, \mathbb{C})$ from Remark 2.8. -/
@[expose] def gammaSetC0 (g : C₀(Ω, ℂ)) : Set C₀(Ω, ℂ) :=
  {f : C₀(Ω, ℂ) | ∀ x : Ω, ‖g x‖ ≤ ‖f x‖}

/-- Defining formula for `gammaSetC0`. -/
theorem gammaSetC0_def (g : C₀(Ω, ℂ)) :
    gammaSetC0 g = {f : C₀(Ω, ℂ) | ∀ x : Ω, ‖g x‖ ≤ ‖f x‖} :=
  rfl

/-- Membership characterization for `gammaSetC0`. -/
@[simp, grind =]
theorem mem_gammaSetC0_iff {g f : C₀(Ω, ℂ)} :
    f ∈ gammaSetC0 g ↔ ∀ x : Ω, ‖g x‖ ≤ ‖f x‖ :=
  Iff.rfl

private lemma isClosed_gammaSetC0 (g : C₀(Ω, ℂ)) : IsClosed (gammaSetC0 g) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu huf x
  have hnorm_tendsto : Tendsto (fun n : ℕ ↦ ‖u n - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp huf
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hnorm_tendsto) (Eventually.of_forall fun n ↦ ?_)
  have h1 : ‖g x‖ ≤ ‖u n x‖ := hu n x
  have h2 : ‖u n x - f x‖ ≤ ‖u n - f‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm (u n - f) x
  have h3 : ‖u n x‖ ≤ ‖f x‖ + ‖u n x - f x‖ := by
    simpa using norm_add_le (f x) (u n x - f x)
  linarith

variable [DiscreteTopology Ω]

/-- Internal combined form of **Remark 2.8** on $c_0(\Omega)$. -/
private theorem not_isSigmaPorous_and_lambda_gammaSetC0 (g : C₀(Ω, ℂ)) :
    (∀ lam : ℝ, 0 < lam → ¬ IsSigmaLambdaPorous lam (gammaSetC0 g)) ∧
      ¬ IsSigmaPorous (gammaSetC0 g) := by
  classical
  let ℱ : Set (Set C₀(Ω, ℂ)) := Set.range gammaSetC0
  have hne : ∀ F ∈ ℱ, F.Nonempty := by
    rintro _ ⟨h, rfl⟩
    exact ⟨h, fun _ ↦ le_rfl⟩
  have hcl : ∀ F ∈ ℱ, IsClosed F := by
    rintro _ ⟨h, rfl⟩
    exact isClosed_gammaSetC0 h
  have hstep : ∀ lam' : ℝ, 0 < lam' → lam' ≤ 1 / 2 →
      ∀ F ∈ ℱ, ∀ f : C₀(Ω, ℂ), ∀ r > 0, (ball f r ∩ F).Nonempty →
        ∃ J ∈ ℱ, (J ∩ ball f r).Nonempty ∧ J ∩ ball f r ⊆ F ∩ ball f r ∧
          ∀ u ∈ J ∩ ball f r, ¬ IsLambdaPorousAt lam' (F ∩ ball f r) u := by
    rintro lam' hlam'0 hlam'_le _ ⟨g₀, rfl⟩ f r hr ⟨k, hk_ball, hk_gamma⟩
    let β : ℝ := lam' / 2
    have hβ_pos : 0 < β := half_pos hlam'0
    have hβ_lt : β < lam' := half_lt_self hlam'0
    have hβ_lt_one : β < 1 := by linarith
    have hkf : ‖k - f‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hk_ball
    let δ : ℝ := (r - ‖k - f‖) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      linarith
    let D : Set Ω := {x : Ω | ¬ (‖f x‖ < r / 4 ∧ ‖g₀ x‖ < β * (r / 4))}
    have hnotD : ∀ᶠ x in cofinite, x ∉ D := by
      have hf_ev : ∀ᶠ x in cofinite, ‖f x‖ < r / 4 := by
        have h1 : ∀ᶠ x in cofinite, f x ∈ ball (0 : ℂ) (r / 4) :=
          f.tendsto_cofinite.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < r / 4))
        exact h1.mono fun x hx ↦ by simpa [mem_ball_zero_iff] using hx
      have hg_ev : ∀ᶠ x in cofinite, ‖g₀ x‖ < β * (r / 4) := by
        have h2 : ∀ᶠ x in cofinite, g₀ x ∈ ball (0 : ℂ) (β * (r / 4)) :=
          g₀.tendsto_cofinite.eventually
            (Metric.ball_mem_nhds 0 (mul_pos hβ_pos (by positivity : 0 < r / 4)))
        exact h2.mono fun x hx ↦ by simpa [mem_ball_zero_iff] using hx
      filter_upwards [hf_ev, hg_ev] with x hxf hxg
      dsimp only [D]
      rw [Set.mem_ofPred, not_not]
      exact ⟨hxf, hxg⟩
    have hD_bound : ∀ x ∉ D, ‖f x‖ + β⁻¹ * ‖g₀ x‖ < r / 2 := by
      intro x hx
      dsimp only [D] at hx
      rw [Set.mem_ofPred, not_not] at hx
      have h1 : β⁻¹ * ‖g₀ x‖ < r / 4 := by
        have := mul_lt_mul_of_pos_left hx.2 (inv_pos.mpr hβ_pos)
        rwa [inv_mul_cancel_left₀ hβ_pos.ne'] at this
      linarith [hx.1]
    let h_fn : Ω → ℂ := fun x ↦
      if x ∈ D then ((‖g₀ x‖ + δ : ℝ) : ℂ) else ((β⁻¹ * ‖g₀ x‖ : ℝ) : ℂ)
    have hh_c0 : Tendsto h_fn cofinite (𝓝 0) := by
      have h1 : Tendsto (fun x : Ω ↦ ((β⁻¹ * ‖g₀ x‖ : ℝ) : ℂ)) cofinite (𝓝 0) := by
        have hc : Continuous (fun z : ℂ ↦ ((β⁻¹ * ‖z‖ : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.mul continuous_norm)
        have hcomp := (hc.tendsto 0).comp g₀.tendsto_cofinite
        simpa [Function.comp_def] using hcomp
      exact h1.congr' (hnotD.mono fun x hxD ↦ by simp [h_fn, hxD])
    let h' : C₀(Ω, ℂ) := ZeroAtInftyContinuousMap.mkOfDiscrete h_fn hh_c0
    let ξ_fn : Ω → ℂ := fun x ↦
      if x ∈ D then ((‖k x‖ + δ : ℝ) : ℂ) * unitPhase (k x) else h_fn x
    have hξ_c0 : Tendsto ξ_fn cofinite (𝓝 0) :=
      hh_c0.congr' (hnotD.mono fun x hxD ↦ by simp [ξ_fn, hxD])
    let ξ : C₀(Ω, ℂ) := ZeroAtInftyContinuousMap.mkOfDiscrete ξ_fn hξ_c0
    have hξ_ball : ξ ∈ ball f r := by
      rw [mem_ball, dist_eq_norm]
      have hlt_le : ‖ξ - f‖ ≤ max (‖k - f‖ + δ) (r / 2) := by
        rw [ZeroAtInftyContinuousMap.norm_le (by positivity)]
        intro x
        rw [FunLike.coe_sub, Pi.sub_apply,
          ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
        by_cases hxD : x ∈ D
        · simp only [ξ_fn, hxD, ↓reduceIte]
          have h1 : ((‖k x‖ + δ : ℝ) : ℂ) * unitPhase (k x) - f x =
              (((‖k x‖ + δ : ℝ) : ℂ) * unitPhase (k x) - k x) + (k x - f x) := by ring
          rw [h1]
          have h2 := norm_add_le (((‖k x‖ + δ : ℝ) : ℂ) * unitPhase (k x) - k x) (k x - f x)
          rw [norm_add_mul_unitPhase_sub_self (k x) hδ_pos.le] at h2
          have h3 : ‖k x - f x‖ ≤ ‖k - f‖ := by
            simpa [FunLike.coe_sub] using ZeroAtInftyContinuousMap.norm_coe_le_norm (k - f) x
          exact (h2.trans (by linarith)).trans (le_max_left _ _)
        · simp only [ξ_fn, hxD, ↓reduceIte, h_fn]
          have hΨx := hD_bound x hxD
          have htri : ‖((β⁻¹ * ‖g₀ x‖ : ℝ) : ℂ) - f x‖ ≤ ‖f x‖ + β⁻¹ * ‖g₀ x‖ := by
            have h1 := norm_sub_le (((β⁻¹ * ‖g₀ x‖ : ℝ) : ℂ)) (f x)
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
            linarith
          exact (htri.trans hΨx.le).trans (le_max_right _ _)
      have hmax_lt : max (‖k - f‖ + δ) (r / 2) < r := by
        dsimp only [δ]
        exact max_lt (by linarith) (half_lt_self hr)
      exact hlt_le.trans_lt hmax_lt
    have hξ_gamma : ξ ∈ gammaSetC0 h' := by
      intro x
      dsimp only [h', ξ]
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      by_cases hxD : x ∈ D
      · simp only [h_fn, ξ_fn, hxD, ↓reduceIte, norm_add_mul_unitPhase (k x) hδ_pos.le,
          Complex.norm_real, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hδ_pos.le)]
        linarith [hk_gamma x]
      · simp [h_fn, ξ_fn, hxD]
    have hsub : gammaSetC0 h' ∩ ball f r ⊆ gammaSetC0 g₀ ∩ ball f r := by
      rintro u ⟨hu_gamma, hu_ball⟩
      refine ⟨fun x ↦ ?_, hu_ball⟩
      have hux : ‖h_fn x‖ ≤ ‖u x‖ := by
        simpa [h', ZeroAtInftyContinuousMap.coe_mkOfDiscrete] using hu_gamma x
      by_cases hxD : x ∈ D
      · simp only [h_fn, hxD, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hδ_pos.le)] at hux
        linarith
      · simp only [h_fn, hxD, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hβ_pos.le) (norm_nonneg _))] at hux
        have h1_le_inv : 1 ≤ β⁻¹ := one_le_inv₀ hβ_pos |>.mpr hβ_lt_one.le
        have hle : 1 * ‖g₀ x‖ ≤ β⁻¹ * ‖g₀ x‖ :=
          mul_le_mul_of_nonneg_right h1_le_inv (norm_nonneg _)
        linarith
    refine ⟨gammaSetC0 h', ⟨h', rfl⟩, ⟨ξ, hξ_gamma, hξ_ball⟩, hsub, ?_⟩
    rintro u ⟨hu_gamma, hu_ball⟩
    have huf : ‖u - f‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hu_ball
    let r' : ℝ := min δ (lam' * (r - ‖u - f‖))
    have hr'_pos : 0 < r' := lt_min hδ_pos (mul_pos hlam'0 (sub_pos.mpr huf))
    refine not_isLambdaPorousAt_of_exists_pos ⟨r', hr'_pos, fun v hv_ball hvu ↦ ?_⟩
    have hvu_lt : ‖v - u‖ < r' := by simpa [dist_eq_norm] using mem_ball.mp hv_ball
    have hvu_le_δ : ‖v - u‖ ≤ δ := hvu_lt.le.trans (min_le_left _ _)
    have hvu_lt_lam : ‖v - u‖ < lam' * (r - ‖u - f‖) := hvu_lt.trans_le (min_le_right _ _)
    let γ_fn : Ω → ℂ := fun x ↦
      if x ∈ D then v x else ((‖v x‖ + β * ‖u x - v x‖ : ℝ) : ℂ) * unitPhase (v x)
    have hγ_c0 : Tendsto γ_fn cofinite (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hv0 : ∀ᶠ x in cofinite, v x ∈ ball (0 : ℂ) (ε / 2) :=
        v.tendsto_cofinite.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
      have huv0 : ∀ᶠ x in cofinite, (u - v) x ∈ ball (0 : ℂ) (ε / 2 / β) :=
        (u - v).tendsto_cofinite.eventually
          (Metric.ball_mem_nhds 0 (div_pos (half_pos hε) hβ_pos))
      filter_upwards [hv0, huv0, hnotD] with x hxv hxuv hxD
      rw [dist_zero_right]
      rw [mem_ball_zero_iff] at hxv hxuv
      rw [FunLike.coe_sub, Pi.sub_apply] at hxuv
      simp only [γ_fn, hxD, ↓reduceIte,
        norm_add_mul_unitPhase (v x) (mul_nonneg hβ_pos.le (norm_nonneg _))]
      have : β * ‖u x - v x‖ < ε / 2 := (lt_div_iff₀' hβ_pos).mp hxuv
      linarith
    let γ : C₀(Ω, ℂ) := ZeroAtInftyContinuousMap.mkOfDiscrete γ_fn hγ_c0
    have hγ_v_norm : ‖γ - v‖ ≤ β * ‖u - v‖ := by
      rw [ZeroAtInftyContinuousMap.norm_le (mul_nonneg hβ_pos.le (norm_nonneg _))]
      intro x
      rw [FunLike.coe_sub, Pi.sub_apply,
        ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      by_cases hxD : x ∈ D
      · simp [γ_fn, hxD, mul_nonneg hβ_pos.le (norm_nonneg _)]
      · simp only [γ_fn, hxD, ↓reduceIte,
          norm_add_mul_unitPhase_sub_self (v x) (mul_nonneg hβ_pos.le (norm_nonneg _))]
        have huv_x : ‖u x - v x‖ ≤ ‖u - v‖ := by
          simpa [FunLike.coe_sub] using ZeroAtInftyContinuousMap.norm_coe_le_norm (u - v) x
        exact mul_le_mul_of_nonneg_left huv_x hβ_pos.le
    have hγ_ball_v : γ ∈ ball v (lam' * dist u v) := by
      rw [mem_ball, dist_eq_norm, dist_eq_norm]
      have huv_pos : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr (Ne.symm hvu)
      nlinarith
    have hγ_ball_f : γ ∈ ball f r := by
      rw [mem_ball, dist_eq_norm]
      have htri : ‖γ - f‖ ≤ ‖γ - v‖ + ‖v - u‖ + ‖u - f‖ := by
        simpa [dist_eq_norm] using dist_triangle4 γ v u f
      have huv_eq : ‖u - v‖ = ‖v - u‖ := norm_sub_rev u v
      have hvu_pos : 0 ≤ ‖v - u‖ := norm_nonneg _
      have hγv_le : ‖γ - v‖ ≤ β * ‖v - u‖ := by rwa [← huv_eq]
      nlinarith
    have hγ_gamma : γ ∈ gammaSetC0 g₀ := by
      intro x
      dsimp only [γ]
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      have hux : ‖h_fn x‖ ≤ ‖u x‖ := by
        simpa [h', ZeroAtInftyContinuousMap.coe_mkOfDiscrete] using hu_gamma x
      have htri : ‖u x‖ ≤ ‖v x‖ + ‖u x - v x‖ := by
        simpa using norm_add_le (v x) (u x - v x)
      by_cases hxD : x ∈ D
      · simp only [h_fn, hxD, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hδ_pos.le)] at hux
        simp only [γ_fn, hxD, ↓reduceIte]
        have huv_x : ‖u x - v x‖ ≤ δ := by
          have h1 : ‖u x - v x‖ ≤ ‖u - v‖ := by
            simpa [FunLike.coe_sub] using ZeroAtInftyContinuousMap.norm_coe_le_norm (u - v) x
          have h2 : ‖u - v‖ = ‖v - u‖ := norm_sub_rev u v
          linarith
        linarith
      · simp only [h_fn, hxD, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hβ_pos.le) (norm_nonneg _))] at hux
        simp only [γ_fn, hxD, ↓reduceIte,
          norm_add_mul_unitPhase (v x) (mul_nonneg hβ_pos.le (norm_nonneg _))]
        have h1 : ‖g₀ x‖ ≤ β * ‖u x‖ := by
          have := mul_le_mul_of_nonneg_left hux hβ_pos.le
          rwa [mul_inv_cancel_left₀ hβ_pos.ne'] at this
        have hβ_le_one : β ≤ 1 := hβ_lt_one.le
        have h2 : β * ‖v x‖ ≤ 1 * ‖v x‖ :=
          mul_le_mul_of_nonneg_right hβ_le_one (norm_nonneg _)
        nlinarith
    exact ⟨γ, hγ_ball_v, hγ_gamma, hγ_ball_f⟩
  exact not_isSigmaPorous_of_family_le_half hne hcl hstep ⟨g, rfl⟩

/-- **Remark 2.8**: For any discrete space $\Omega$ and any
$g \in c_0(\Omega) = C_0(\Omega, \mathbb{C})$, the set
$\Gamma_g := \{f \in c_0(\Omega) : |f| \ge |g|\}$ is not $\sigma$-$\lambda$-porous for any
$\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_gammaSetC0 (g : C₀(Ω, ℂ)) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam (gammaSetC0 g) :=
  (not_isSigmaPorous_and_lambda_gammaSetC0 g).1 lam hlam

/-- **Remark 2.8**: For any discrete space $\Omega$ and any $g \in c_0(\Omega)$, $\Gamma_g$ is not
$\sigma$-porous in $c_0(\Omega)$. -/
theorem not_isSigmaPorous_gammaSetC0 (g : C₀(Ω, ℂ)) :
    ¬ IsSigmaPorous (gammaSetC0 g) :=
  (not_isSigmaPorous_and_lambda_gammaSetC0 g).2

end Remark28

end Papers.arxiv_2301_02908
