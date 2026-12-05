module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim,
   "Optimal exercise decision of American options under model uncertainty",
   arXiv:2310.14473 (v2), https://arxiv.org/abs/2310.14473. Original paper copyright (c) 2023
   the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Irreducible
public import Papers.arxiv_2310_14473.Duality

import PaperLib.Analysis.Convex.ConvexSubdifferential1D
import PaperLib.Probability.ConvexOrder.IrreducibleCompactness
import PaperLib.Probability.ConvexOrder.MartingaleStrassen
import Mathlib.Analysis.Convex.Continuous
import Papers.arxiv_2310_14473.DualSelection
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.Topology.Instances.ENNReal

/-!
# Dual Attainment for Vectorial Relaxed Martingale Transports

Attainment of an extended measurable dual optimizer `(\phi, \psi, \vec{\theta})` with
`\phi, \psi : \mathbb{R} \to \mathbb{R} \cup \{+\infty\}` real-valued `\mu, \nu`-a.s. and
`\theta_l : \mathbb{R} \to \mathbb{R}` measurable satisfying complementary slackness `\gamma_l`-a.e.
for every relaxed primal optimizer `\vec{\gamma} \in \mathcal{M}_L(\mu, \nu)` when `(\mu, \nu)`
is irreducible in convex order (Section 2, Proposition 2.2, `\label{dualattainment}` of Tongseok
Lim, *Optimal exercise decision of American options under model uncertainty*,
`arXiv:2310.14473v2`).

## Main declarations

* `Papers.arxiv_2310_14473.IsExtendedRelaxedDualOptimizer`: predicate defining an extended
  measurable dual optimizer `(\phi, \psi, \theta)` (`\phi, \psi : \mathbb{R} \to \mathrm{EReal}`
  with `\phi > -\infty`, `\psi > -\infty`, finite `\mu, \nu`-a.e., and pathwise equality
  `\gamma_l`-a.e. on every relaxed primal optimizer `\gamma`).
* `Papers.arxiv_2310_14473.exists_isExtendedRelaxedDualOptimizer_of_isIrreducibleConvexOrder`:
  dual attainment under continuous `L¹`-dominated payoff vectors and `IsIrreducibleConvexOrder μ ν`
  (Proposition 2.2).

## Source correspondence

* Section 2 (`arXiv:2310.14473v2`, Proposition 2.2 `\label{dualattainment}`,
  `\eqref{relaxedsubdualeq}`):
  `Papers.arxiv_2310_14473.IsExtendedRelaxedDualOptimizer`,
  `Papers.arxiv_2310_14473.exists_isExtendedRelaxedDualOptimizer_of_isIrreducibleConvexOrder`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2310_14473

/-- An extended measurable triple `(φ, ψ, θ)` with `φ, ψ : ℝ → EReal` (`φ x ≠ ⊥`, `ψ y ≠ ⊥`,
real-valued `μ`-a.e. and `ν`-a.e.) and Borel measurable `θ l : ℝ → ℝ` is an **extended relaxed
dual optimizer** for `(c, μ, ν)` if `c l (x, y) ≤ φ x + ψ y + θ l x * (y - x)` everywhere on
`ℝ × ℝ` and equality holds `(γ l)`-a.e. for every relaxed primal optimizer `γ`. -/
def IsExtendedRelaxedDualOptimizer {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ)
    (φ ψ : ℝ → EReal) (θ : Fin L → ℝ → ℝ) : Prop :=
  Measurable φ ∧ (∀ x : ℝ, φ x ≠ ⊥) ∧ (∀ᵐ x ∂μ, φ x ≠ ⊤) ∧
  Measurable ψ ∧ (∀ y : ℝ, ψ y ≠ ⊥) ∧ (∀ᵐ y ∂ν, ψ y ≠ ⊤) ∧
  (∀ l : Fin L, Measurable (θ l)) ∧
  (∀ (l : Fin L) (x y : ℝ),
    ((c l (x, y) : ℝ) : EReal) ≤ φ x + ψ y + ((θ l x * (y - x) : ℝ) : EReal)) ∧
  ∀ (γ : Fin L → Measure (ℝ × ℝ)), IsRelaxedPrimalOptimizer c μ ν γ →
    ∀ l : Fin L, ∀ᵐ p ∂(γ l),
      ((c l p : ℝ) : EReal) = φ p.1 + ψ p.2 + ((θ l p.1 * (p.2 - p.1) : ℝ) : EReal)

lemma isExtendedRelaxedDualOptimizer_def {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ)
    (φ ψ : ℝ → EReal) (θ : Fin L → ℝ → ℝ) :
    IsExtendedRelaxedDualOptimizer c μ ν φ ψ θ =
      (Measurable φ ∧ (∀ x : ℝ, φ x ≠ ⊥) ∧ (∀ᵐ x ∂μ, φ x ≠ ⊤) ∧
       Measurable ψ ∧ (∀ y : ℝ, ψ y ≠ ⊥) ∧ (∀ᵐ y ∂ν, ψ y ≠ ⊤) ∧
       (∀ l : Fin L, Measurable (θ l)) ∧
       (∀ (l : Fin L) (x y : ℝ),
         ((c l (x, y) : ℝ) : EReal) ≤ φ x + ψ y + ((θ l x * (y - x) : ℝ) : EReal)) ∧
       ∀ (γ : Fin L → Measure (ℝ × ℝ)), IsRelaxedPrimalOptimizer c μ ν γ →
         ∀ l : Fin L, ∀ᵐ p ∂(γ l),
           ((c l p : ℝ) : EReal) = φ p.1 + ψ p.2 + ((θ l p.1 * (p.2 - p.1) : ℝ) : EReal)) := by rfl

@[simp, grind =]
lemma isExtendedRelaxedDualOptimizer_iff {L : ℕ} {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    {φ ψ : ℝ → EReal} {θ : Fin L → ℝ → ℝ} :
    IsExtendedRelaxedDualOptimizer c μ ν φ ψ θ ↔
      Measurable φ ∧ (∀ x : ℝ, φ x ≠ ⊥) ∧ (∀ᵐ x ∂μ, φ x ≠ ⊤) ∧
      Measurable ψ ∧ (∀ y : ℝ, ψ y ≠ ⊥) ∧ (∀ᵐ y ∂ν, ψ y ≠ ⊤) ∧
      (∀ l : Fin L, Measurable (θ l)) ∧
      (∀ (l : Fin L) (x y : ℝ),
        ((c l (x, y) : ℝ) : EReal) ≤ φ x + ψ y + ((θ l x * (y - x) : ℝ) : EReal)) ∧
      ∀ (γ : Fin L → Measure (ℝ × ℝ)), IsRelaxedPrimalOptimizer c μ ν γ →
        ∀ l : Fin L, ∀ᵐ p ∂(γ l),
          ((c l p : ℝ) : EReal) = φ p.1 + ψ p.2 + ((θ l p.1 * (p.2 - p.1) : ℝ) : EReal) := by rfl

private lemma ereal_add_coe_ne_bot {z : EReal} (hz : z ≠ ⊥) (r : ℝ) :
    z + (r : EReal) ≠ ⊥ := by
  cases z using EReal.rec with
  | bot => exact absurd rfl hz
  | coe a => exact EReal.coe_ne_bot (a + r)
  | top => simp

private lemma ereal_sub_coe_ne_bot {z : EReal} (hz : z ≠ ⊥) (r : ℝ) :
    z - (r : EReal) ≠ ⊥ := by
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  exact ereal_add_coe_ne_bot hz (-r)

private lemma ereal_sub_coe_add_coe_eq {z : EReal} (hz : z ≠ ⊥) (r : ℝ) :
    (z - (r : EReal)) + (r : EReal) = z := by
  cases z using EReal.rec with
  | bot => exact absurd rfl hz
  | coe a => norm_cast; ring
  | top => rw [EReal.top_sub_coe, EReal.top_add_coe]

private lemma ereal_add_coe_sub_coe_eq {z : EReal} (hz : z ≠ ⊥) (r : ℝ) :
    (z + (r : EReal)) - (r : EReal) = z := by
  cases z using EReal.rec with
  | bot => exact absurd rfl hz
  | coe a => norm_cast; ring
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe]

private lemma ereal_add_rearrange_coe {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (v w t : ℝ) :
    (a - (v : EReal)) + (b - (w : EReal)) + (t : EReal) =
      (a + b + (t : EReal)) - ((v + w : ℝ) : EReal) := by
  cases a using EReal.rec with
  | bot => exact absurd rfl ha
  | coe x =>
    cases b using EReal.rec with
    | bot => exact absurd rfl hb
    | coe y => norm_cast; ring
    | top =>
      rw [← EReal.coe_sub, EReal.top_sub_coe, EReal.coe_add_top, EReal.top_add_coe,
        EReal.coe_add_top, EReal.top_add_coe, EReal.top_sub_coe]
  | top =>
    cases b using EReal.rec with
    | bot => exact absurd rfl hb
    | coe y =>
      rw [EReal.top_sub_coe, ← EReal.coe_sub, EReal.top_add_coe, EReal.top_add_coe,
        EReal.top_add_coe, EReal.top_add_coe, EReal.top_sub_coe]
    | top =>
      rw [EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_add_top, EReal.top_add_coe,
        EReal.top_sub_coe]

/-- Cost-shift invariance of extended dual optimizers under `addMarginalsCost c v w`. -/
private lemma exists_isExtendedRelaxedDualOptimizer_of_add_marginals {L : ℕ} [NeZero L]
    {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ} {v w : ℝ → ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (hμν : ConvexOrder μ ν)
    (hv_cont : Continuous v) (hw_cont : Continuous w)
    (hv_int : Integrable v μ) (hw_int : Integrable w ν)
    (hdom : ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y)
    (hopt_tilde : ∃ (φt : ℝ → EReal) (ψt : ℝ → EReal) (θ : Fin L → ℝ → ℝ),
      IsExtendedRelaxedDualOptimizer (addMarginalsCost c v w) μ ν φt ψt θ) :
    ∃ (φ : ℝ → EReal) (ψ : ℝ → EReal) (θ : Fin L → ℝ → ℝ),
      IsExtendedRelaxedDualOptimizer c μ ν φ ψ θ := by
  obtain ⟨φt, ψt, θ, hφt_m, hφt_b, hφt_t, hψt_m, hψt_b, hψt_t, hθ_m, hdual_ineq, hdual_eq⟩ :=
    hopt_tilde
  let φ : ℝ → EReal := fun x ↦ φt x - ((v x : ℝ) : EReal)
  let ψ : ℝ → EReal := fun y ↦ ψt y - ((w y : ℝ) : EReal)
  refine ⟨φ, ψ, θ, hφt_m.sub (hv_cont.measurable.coe_real_ereal),
    fun x ↦ ereal_sub_coe_ne_bot (hφt_b x) (v x),
    hφt_t.mono fun x hx htop ↦ hx (by
      have := ereal_sub_coe_add_coe_eq (hφt_b x) (v x)
      dsimp only [φ] at htop; rw [htop, EReal.top_add_coe] at this; exact this.symm),
    hψt_m.sub (hw_cont.measurable.coe_real_ereal),
    fun y ↦ ereal_sub_coe_ne_bot (hψt_b y) (w y),
    hψt_t.mono fun y hy htop ↦ hy (by
      have := ereal_sub_coe_add_coe_eq (hψt_b y) (w y)
      dsimp only [ψ] at htop; rw [htop, EReal.top_add_coe] at this; exact this.symm),
    hθ_m, fun l x y ↦ ?_, fun γ hγ l ↦ ?_⟩
  · have h1 := hdual_ineq l x y
    rw [addMarginalsCost_apply, EReal.coe_add, EReal.coe_add] at h1
    dsimp only [φ, ψ]
    rw [ereal_add_rearrange_coe (hφt_b x) (hψt_b y) (v x) (w y) (θ l x * (y - x)),
      EReal.coe_add]
    cases hφx : φt x using EReal.rec with
    | bot => exact absurd hφx (hφt_b x)
    | coe a =>
      cases hψy : ψt y using EReal.rec with
      | bot => exact absurd hψy (hψt_b y)
      | coe b =>
        rw [hφx, hψy] at h1
        norm_cast at h1 ⊢
        linarith
      | top => rw [EReal.coe_add_top, EReal.top_add_coe]; exact le_top
    | top =>
      rw [EReal.top_add_of_ne_bot (fun h ↦ hψt_b y h), EReal.top_add_coe]
      exact le_top
  · have hγ_tilde : IsRelaxedPrimalOptimizer (addMarginalsCost c v w) μ ν γ :=
      (isRelaxedPrimalOptimizer_iff_add_marginals hc hμν hv_cont hw_cont hv_int hw_int
        ⟨v, w, hv_cont, hw_cont, hv_int, hw_int, hdom⟩).mpr hγ
    filter_upwards [hdual_eq γ hγ_tilde l] with p hp
    rw [addMarginalsCost_apply, EReal.coe_add, EReal.coe_add] at hp
    dsimp only [φ, ψ]
    rw [ereal_add_rearrange_coe (hφt_b p.1) (hψt_b p.2) (v p.1) (w p.2) (θ l p.1 * (p.2 - p.1)),
      EReal.coe_add, ← hp]
    norm_cast; ring

/-- If `η` is a finite-mass martingale transport on `ℝ²` and `f : ℝ → ℝ` is globally convex and
`η.snd`-integrable, then `f` is `η.fst`-integrable and `∫ x, f x ∂η.fst ≤ ∫ y, f y ∂η.snd`. -/
private lemma integrable_fst_and_integral_le_of_isFiniteMartingaleTransport
    {η : Measure (ℝ × ℝ)} (hη : IsFiniteMartingaleTransport η) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_snd : Integrable f η.snd) :
    Integrable f η.fst ∧ ∫ x, f x ∂η.fst ≤ ∫ y, f y ∂η.snd := by
  have hf_cont : Continuous f := by
    have h := hf_conv.continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at h
  rcases eq_or_ne η 0 with rfl | hne
  · simp
  · have hfin : IsFiniteMeasure η := hη.isFiniteMeasure
    have hne0 : η Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hne
    have hnet : η Set.univ ≠ ⊤ := measure_ne_top η Set.univ
    let c : ℝ≥0∞ := (η Set.univ)⁻¹
    have hc_pos : 0 < c.toReal :=
      ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hnet) (ENNReal.inv_ne_top.mpr hne0)
    have hsmul : IsMartingaleCouplingMeasure (c • η) (c • η.fst) (c • η.snd) := by
      have h := isMartingaleCouplingMeasure_smul (isFiniteMartingaleTransport_iff.mp hη)
        (ENNReal.inv_ne_top.mpr hne0)
      dsimp only [c]
      simpa [Measure.fst, Measure.snd, Measure.map_smul] using h
    have hprob : IsProbabilityMeasure (c • η) :=
      ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel hne0 hnet⟩
    have hco : ConvexOrder (c • η.fst) (c • η.snd) := hsmul.convexOrder_of_isProbabilityMeasure
    have hfst_id : Integrable (id : ℝ → ℝ) (c • η.fst) :=
      hco.hasFiniteFirstMoment_left.integrable_id
    have hsnd_id : Integrable (id : ℝ → ℝ) (c • η.snd) :=
      hco.hasFiniteFirstMoment_right.integrable_id
    have hf_csnd : Integrable f (c • η.snd) := hf_snd.smul_measure (ENNReal.inv_ne_top.mpr hne0)
    let a : ℕ → ℝ := fun k ↦ match Encodable.decode₂ ℚ k with
      | some q => Convex.rightDeriv1D f (q : ℝ)
      | none => Convex.rightDeriv1D f 0
    let b : ℕ → ℝ := fun k ↦ match Encodable.decode₂ ℚ k with
      | some q => f (q : ℝ) - Convex.rightDeriv1D f (q : ℝ) * (q : ℝ)
      | none => f 0
    have haff_le : ∀ (k : ℕ) (x : ℝ), a k * x + b k ≤ f x := fun k x ↦ by
      dsimp only [a, b]
      cases Encodable.decode₂ ℚ k with
      | none =>
        have h := Convex.le_add_rightDeriv1D_mul hf_conv 0 x
        simp only [sub_zero] at h; linarith
      | some q =>
        have h := Convex.le_add_rightDeriv1D_mul hf_conv (q : ℝ) x
        linarith
    let g : ℕ → ℝ → ℝ := fun N x ↦
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        (fun k ↦ a k * x + b k)
    have hg_mono : Monotone g := fun m n hmn x ↦
      Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hmn 1)) _
    have hg_le : ∀ (N : ℕ) (x : ℝ), g N x ≤ f x := fun N x ↦
      (Finset.sup'_le_iff _ _).mpr fun k _ ↦ haff_le k x
    have hg_ge0 : ∀ (N : ℕ) (x : ℝ), a 0 * x + b 0 ≤ g N x := fun N x ↦
      Finset.le_sup' (fun k ↦ a k * x + b k) (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    have hg_eq_clm : ∀ (N : ℕ) (x : ℝ), g N x =
        (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
          (fun k ↦ b k + (a k • ContinuousLinearMap.id ℝ ℝ) x) := fun N x ↦ by
      dsimp only [g]
      congr 1; ext k
      simp [add_comm]
    have hg_conv : ∀ N : ℕ, ConvexOn ℝ Set.univ (g N) := fun N ↦ by
      have h := convexOn_finset_sup'_affine (Finset.range (N + 1))
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ b
        (fun k ↦ a k • ContinuousLinearMap.id ℝ ℝ)
      convert h using 1
      ext x; exact hg_eq_clm N x
    have hg_lip : ∀ N : ℕ, ∃ K : ℝ≥0, LipschitzWith K (g N) := fun N ↦ by
      refine ⟨(Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        (fun k ↦ ‖a k • ContinuousLinearMap.id ℝ ℝ‖₊), ?_⟩
      have h := lipschitzWith_finset_sup'_affine (Finset.range (N + 1))
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ b
        (fun k ↦ a k • ContinuousLinearMap.id ℝ ℝ)
      convert h using 1
      ext x; exact hg_eq_clm N x
    have hg_tendsto : ∀ x : ℝ, Tendsto (fun N : ℕ ↦ g N x) atTop (𝓝 (f x)) := fun x ↦ by
      refine tendsto_atTop_isLUB (fun m n hmn ↦ hg_mono hmn x)
        ⟨by rintro _ ⟨N, rfl⟩; exact hg_le N x, ?_⟩
      intro u hu
      by_contra hlt
      push Not at hlt
      set ε : ℝ := f x - u
      have hε : 0 < ε := sub_pos.mpr hlt
      let M : ℝ := |Convex.leftDeriv1D f (x - 1)| + |Convex.rightDeriv1D f (x + 1)| + 1
      have hM : 0 < M := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x))
        (ε / 2) (by positivity)
      let η₀ : ℝ := min δ (ε / (2 * M))
      have hη₀_pos : 0 < η₀ := lt_min hδ_pos (by positivity)
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show x < x + min η₀ 1 by
        linarith [lt_min hη₀_pos zero_lt_one])
      have hq_sub : (q : ℝ) - x < min η₀ 1 := by linarith
      have hq_dist : dist (q : ℝ) x < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_lo)]
        exact hq_sub.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hfq_close : |f (q : ℝ) - f x| < ε / 2 := by
        simpa [Real.dist_eq] using hδ hq_dist
      have hq_lt_xp1 : (q : ℝ) < x + 1 := by
        linarith [min_le_right η₀ 1]
      have hslope_le : |Convex.rightDeriv1D f (q : ℝ)| ≤ M := by
        have h1 : Convex.leftDeriv1D f (x - 1) ≤ Convex.rightDeriv1D f (q : ℝ) := by
          have ha1 := Convex.le_add_leftDeriv1D_mul hf_conv (x - 1) (q : ℝ)
          have ha2 := Convex.le_add_rightDeriv1D_mul hf_conv (q : ℝ) (x - 1)
          have hpos : 0 < (q : ℝ) - (x - 1) := by linarith
          have hmul : Convex.leftDeriv1D f (x - 1) * ((q : ℝ) - (x - 1)) ≤
              Convex.rightDeriv1D f (q : ℝ) * ((q : ℝ) - (x - 1)) := by linarith
          exact le_of_mul_le_mul_right hmul hpos
        have h2 : Convex.rightDeriv1D f (q : ℝ) ≤ Convex.rightDeriv1D f (x + 1) := by
          have hb1 := Convex.le_add_rightDeriv1D_mul hf_conv (q : ℝ) (x + 1)
          have hb2 := Convex.le_add_rightDeriv1D_mul hf_conv (x + 1) (q : ℝ)
          have hpos : 0 < (x + 1) - (q : ℝ) := by linarith
          have hmul : Convex.rightDeriv1D f (q : ℝ) * ((x + 1) - (q : ℝ)) ≤
              Convex.rightDeriv1D f (x + 1) * ((x + 1) - (q : ℝ)) := by linarith
          exact le_of_mul_le_mul_right hmul hpos
        have hlo : -M ≤ Convex.rightDeriv1D f (q : ℝ) := by
          have := neg_abs_le (Convex.leftDeriv1D f (x - 1))
          have := abs_nonneg (Convex.rightDeriv1D f (x + 1))
          dsimp only [M]; linarith
        have hhi : Convex.rightDeriv1D f (q : ℝ) ≤ M := by
          have := le_abs_self (Convex.rightDeriv1D f (x + 1))
          have := abs_nonneg (Convex.leftDeriv1D f (x - 1))
          dsimp only [M]; linarith
        exact abs_le.mpr ⟨hlo, hhi⟩
      let k : ℕ := Encodable.encode q
      have hdec : Encodable.decode₂ ℚ k = some q := by simp [k]
      have hhk : a k * x + b k = f (q : ℝ) + Convex.rightDeriv1D f (q : ℝ) * (x - (q : ℝ)) := by
        dsimp only [a, b]; rw [hdec]; ring
      have hterm_gt : u < a k * x + b k := by
        have hmul : |Convex.rightDeriv1D f (q : ℝ) * (x - (q : ℝ))| < ε / 2 := by
          rw [abs_mul, abs_of_neg (sub_neg.mpr hq_lo), neg_sub]
          calc |Convex.rightDeriv1D f (q : ℝ)| * ((q : ℝ) - x)
              ≤ M * ((q : ℝ) - x) := mul_le_mul_of_nonneg_right hslope_le (by linarith)
            _ < M * η₀ := mul_lt_mul_of_pos_left (hq_sub.trans_le (min_le_left _ _)) hM
            _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
            _ = ε / 2 := by field_simp [hM.ne']
        rw [hhk]
        linarith [(abs_lt.mp hfq_close).1, (abs_lt.mp hmul).1]
      exact not_lt_of_ge ((Finset.le_sup' (fun j ↦ a j * x + b j)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hu ⟨k, rfl⟩)) hterm_gt
    have : IsProbabilityMeasure (c • η.fst) := hco.hasFiniteFirstMoment_left.isProbabilityMeasure
    have : IsProbabilityMeasure (c • η.snd) := hco.hasFiniteFirstMoment_right.isProbabilityMeasure
    have hg_cont : ∀ N : ℕ, Continuous (g N) := fun N ↦ (hg_lip N).choose_spec.continuous
    have hg_int_cfst : ∀ N : ℕ, Integrable (g N) (c • η.fst) := fun N ↦
      integrable_of_lipschitzWith_of_integrable_id hfst_id (hg_lip N).choose_spec
    have hg_int_csnd : ∀ N : ℕ, Integrable (g N) (c • η.snd) := fun N ↦
      integrable_of_lipschitzWith_of_integrable_id hsnd_id (hg_lip N).choose_spec
    have hg_int_le : ∀ N : ℕ, ∫ x, g N x ∂(c • η.fst) ≤ ∫ y, f y ∂(c • η.snd) := fun N ↦
      (hco.integral_le (hg_conv N) (hg_cont N) (hg_int_cfst N) (hg_int_csnd N)).trans
        (integral_mono (hg_int_csnd N) hf_csnd (hg_le N))
    let d : ℕ → ℝ → ℝ≥0∞ := fun N x ↦ ENNReal.ofReal (g N x - (a 0 * x + b 0))
    let df : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x - (a 0 * x + b 0))
    have hd_meas : ∀ N : ℕ, Measurable (d N) := fun N ↦
      ENNReal.measurable_ofReal.comp ((hg_cont N).measurable.sub
        ((measurable_const.mul measurable_id).add measurable_const))
    have hd_mono : Monotone d := fun m n hmn x ↦
      ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_mono hmn x) _)
    have hd_sup : ∀ x : ℝ, (⨆ N : ℕ, d N x) = df x := fun x ↦ by
      refine le_antisymm
        (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_le N x) _)) ?_
      refine ENNReal.ofReal_le_of_le_toReal ?_
      have ht := ENNReal.tendsto_ofReal ((hg_tendsto x).sub_const (a 0 * x + b 0))
      have hle_sup : Tendsto (fun N : ℕ ↦ d N x) atTop (𝓝 (⨆ N : ℕ, d N x)) :=
        tendsto_atTop_iSup fun m n hmn ↦ hd_mono hmn x
      have heq := tendsto_nhds_unique ht hle_sup
      rw [← heq, ENNReal.toReal_ofReal (sub_nonneg.mpr (haff_le 0 x))]
    have h0_cfst : Integrable (fun x : ℝ ↦ a 0 * x + b 0) (c • η.fst) :=
      (hfst_id.const_mul (a 0)).add (integrable_const (b 0))
    have hdf_lint : ∫⁻ x, df x ∂(c • η.fst) < ⊤ := by
      have h_eq : (∫⁻ x, df x ∂(c • η.fst)) = ⨆ N : ℕ, ∫⁻ x, d N x ∂(c • η.fst) := by
        simp_rw [← hd_sup]; exact lintegral_iSup hd_meas hd_mono
      rw [h_eq, iSup_lt_iff]
      refine ⟨ENNReal.ofReal ((∫ y, f y ∂(c • η.snd)) - ∫ x, (a 0 * x + b 0) ∂(c • η.fst)) + 1,
        ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩, fun N ↦ ?_⟩
      have hdn_int : Integrable (fun x : ℝ ↦ g N x - (a 0 * x + b 0)) (c • η.fst) :=
        (hg_int_cfst N).sub h0_cfst
      rw [← ofReal_integral_eq_lintegral_ofReal hdn_int
        (ae_of_all _ fun x ↦ sub_nonneg.mpr (hg_ge0 N x))]
      refine (ENNReal.ofReal_le_ofReal ?_).trans le_self_add
      rw [integral_sub (hg_int_cfst N) h0_cfst]
      linarith [hg_int_le N]
    have hdf_int : Integrable (fun x : ℝ ↦ f x - (a 0 * x + b 0)) (c • η.fst) := by
      have hcont : Continuous (fun x : ℝ ↦ f x - (a 0 * x + b 0)) :=
        hf_cont.sub ((continuous_const.mul continuous_id).add continuous_const)
      refine ⟨hcont.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sub_nonneg.mpr (haff_le 0 x))]
      exact hdf_lint
    have hf_cfst : Integrable f (c • η.fst) :=
      (hdf_int.add h0_cfst).congr (ae_of_all _ fun x ↦ by simp)
    have hf_fst : Integrable f η.fst := by
      have hback : (η Set.univ) • (c • η.fst) = η.fst := by
        rw [smul_smul, ENNReal.mul_inv_cancel hne0 hnet, one_smul]
      rw [← hback]
      exact hf_cfst.smul_measure hnet
    refine ⟨hf_fst, ?_⟩
    have hfin_le : ∫ x, f x ∂(c • η.fst) ≤ ∫ y, f y ∂(c • η.snd) :=
      hco.integral_le hf_conv hf_cont hf_cfst hf_csnd
    simp only [integral_smul_measure, smul_eq_mul] at hfin_le
    exact le_of_mul_le_mul_left hfin_le hc_pos

/-- Step 2a: For `0 ≤ c l p` and a reference point `x₀ : ℝ`, constructs a minimizing dual sequence
`(φ₁ n, ψ₁ n, θ₁ n)` together with gauge-normalized nonnegative convex envelopes `χ₁ n`
(`χ₁ n x₀ = 0`, `0 ≤ χ₁ n`, `-φ₁ n ≤ χ₁ n ≤ ψ₁ n`, and
`∫ χ₁ n dν - ∫ χ₁ n dμ ≤ \overline{P}_c + 1`). -/
private lemma exists_gauge_normalized_minimizing_dual_seq {L : ℕ} [NeZero L]
    {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ} (x₀ : ℝ)
    (hc : ∀ l : Fin L, Continuous (c l)) (hμν : ConvexOrder μ ν)
    (hc_nn : ∀ (l : Fin L) (p : ℝ × ℝ), 0 ≤ c l p)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) :
    ∃ (φ₁ : ℕ → ℝ → ℝ) (ψ₁ : ℕ → ℝ → ℝ) (θ₁ : ℕ → Fin L → ℝ → ℝ) (χ₁ : ℕ → ℝ → ℝ),
      (∀ n : ℕ, IsRelaxedDualFeasible c μ ν (φ₁ n) (ψ₁ n) (θ₁ n)) ∧
      (∀ n : ℕ, (∫ x, φ₁ n x ∂μ) + (∫ y, ψ₁ n y ∂ν) ≤
        relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, ConvexOn ℝ Set.univ (χ₁ n)) ∧
      (∀ n : ℕ, χ₁ n x₀ = 0) ∧
      (∀ (n : ℕ) (y : ℝ), 0 ≤ χ₁ n y) ∧
      (∀ (n : ℕ) (y : ℝ), -φ₁ n y ≤ χ₁ n y) ∧
      (∀ (n : ℕ) (y : ℝ), χ₁ n y ≤ ψ₁ n y) ∧
      (∀ n : ℕ, Integrable (χ₁ n) μ) ∧
      (∀ n : ℕ, Integrable (χ₁ n) ν) ∧
      (∀ n : ℕ, ∫ x, χ₁ n x ∂μ ≤ ∫ y, χ₁ n y ∂ν) ∧
      (∀ n : ℕ, (∫ y, χ₁ n y ∂ν) - (∫ x, χ₁ n x ∂μ) ≤ relaxedPrimalValue c μ ν + 1) := by
  have hμ_prob : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have hν_prob : IsProbabilityMeasure ν := hμν.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ_int : Integrable (fun x : ℝ ↦ x) μ := hμν.hasFiniteFirstMoment_left.integrable_id
  have hν_int : Integrable (fun y : ℝ ↦ y) ν := hμν.hasFiniteFirstMoment_right.integrable_id
  have hduality : relaxedPrimalValue c μ ν = relaxedDualValue c μ ν :=
    relaxedPrimalValue_eq_relaxedDualValue hc hμν hdom
  let S := {r : ℝ | ∃ (φ : ℝ → ℝ) (ψ : ℝ → ℝ) (θ : Fin L → ℝ → ℝ),
    IsRelaxedDualFeasible c μ ν φ ψ θ ∧ r = (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν)}
  have hS_ne : S.Nonempty := nonempty_relaxedDualValue_set hdom
  have hmin_step : ∀ n : ℕ, ∃ (φ₀ : ℝ → ℝ) (ψ₀ : ℝ → ℝ) (θ₀ : Fin L → ℝ → ℝ),
      IsRelaxedDualFeasible c μ ν φ₀ ψ₀ θ₀ ∧
      (∫ x, φ₀ x ∂μ) + (∫ y, ψ₀ y ∂ν) ≤ relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : sInf S < relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1) := by
      rw [← relaxedDualValue_def, ← hduality]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨r, ⟨φ₀, ψ₀, θ₀, hdual₀, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨φ₀, ψ₀, θ₀, hdual₀, hr_lt.le⟩
  choose φ₀ ψ₀ θ₀ hdual₀ hint₀ using hmin_step
  let l₀ : Fin L := ⟨0, NeZero.pos L⟩
  let χ₀ : ℕ → ℝ → ℝ := fun n y ↦
    sSup {r : ℝ | ∃ (l : Fin L) (x : ℝ), r = -φ₀ n x - θ₀ n l x * (y - x)}
  have hχ₀_bdd : ∀ (n : ℕ) (y : ℝ),
      BddAbove {r : ℝ | ∃ (l : Fin L) (x : ℝ), r = -φ₀ n x - θ₀ n l x * (y - x)} := fun n y ↦ by
    refine ⟨ψ₀ n y, ?_⟩
    rintro _ ⟨l, x, rfl⟩
    have h1 := (isRelaxedDualFeasible_iff.mp (hdual₀ n)).2.2.2.2.2 l x y
    linarith [hc_nn l (x, y)]
  have hχ₀_mem_self : ∀ (n : ℕ) (y : ℝ),
      -φ₀ n y ∈ {r : ℝ | ∃ (l : Fin L) (x : ℝ), r = -φ₀ n x - θ₀ n l x * (y - x)} :=
    fun n y ↦ ⟨l₀, y, by simp only [sub_self]; ring⟩
  have hχ₀_ge_neg : ∀ (n : ℕ) (y : ℝ), -φ₀ n y ≤ χ₀ n y := fun n y ↦
    le_csSup (hχ₀_bdd n y) (hχ₀_mem_self n y)
  have hχ₀_le_ψ : ∀ (n : ℕ) (y : ℝ), χ₀ n y ≤ ψ₀ n y := fun n y ↦
    csSup_le ⟨-φ₀ n y, hχ₀_mem_self n y⟩
      fun _ ⟨l, x, hr⟩ ↦ by
        rw [hr]
        linarith [(isRelaxedDualFeasible_iff.mp (hdual₀ n)).2.2.2.2.2 l x y, hc_nn l (x, y)]
  have hχ₀_conv : ∀ n : ℕ, ConvexOn ℝ Set.univ (χ₀ n) := fun n ↦ by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    refine csSup_le ⟨-φ₀ n (a • y₁ + b • y₂), hχ₀_mem_self n (a • y₁ + b • y₂)⟩ ?_
    rintro _ ⟨l, x, rfl⟩
    have h1 : -φ₀ n x - θ₀ n l x * (y₁ - x) ≤ χ₀ n y₁ :=
      le_csSup (hχ₀_bdd n y₁) ⟨l, x, rfl⟩
    have h2 : -φ₀ n x - θ₀ n l x * (y₂ - x) ≤ χ₀ n y₂ :=
      le_csSup (hχ₀_bdd n y₂) ⟨l, x, rfl⟩
    simp only [smul_eq_mul]
    have hcomb : -φ₀ n x - θ₀ n l x * (a * y₁ + b * y₂ - x) =
        a * (-φ₀ n x - θ₀ n l x * (y₁ - x)) + b * (-φ₀ n x - θ₀ n l x * (y₂ - x)) := by
      calc -φ₀ n x - θ₀ n l x * (a * y₁ + b * y₂ - x)
          = (a + b) * (-φ₀ n x) - θ₀ n l x * (a * y₁ + b * y₂ - (a + b) * x) := by
              rw [hab]; ring
        _ = a * (-φ₀ n x - θ₀ n l x * (y₁ - x)) + b * (-φ₀ n x - θ₀ n l x * (y₂ - x)) := by
              ring
    rw [hcomb]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  let a : ℕ → ℝ := fun n ↦ Convex.rightDeriv1D (χ₀ n) x₀
  let b : ℕ → ℝ := fun n ↦ χ₀ n x₀ - a n * x₀
  let φ₁ : ℕ → ℝ → ℝ := fun n x ↦ φ₀ n x + a n * x + b n
  let ψ₁ : ℕ → ℝ → ℝ := fun n y ↦ ψ₀ n y - a n * y - b n
  let θ₁ : ℕ → Fin L → ℝ → ℝ := fun n l x ↦ θ₀ n l x + a n
  let χ₁ : ℕ → ℝ → ℝ := fun n y ↦ χ₀ n y - a n * y - b n
  have hdual₁ : ∀ n : ℕ, IsRelaxedDualFeasible c μ ν (φ₁ n) (ψ₁ n) (θ₁ n) := by
    intro n
    rcases isRelaxedDualFeasible_iff.mp (hdual₀ n) with
      ⟨hφ_c, hφ_i, hψ_c, hψ_i, hθ_cb, hpw⟩
    refine isRelaxedDualFeasible_iff.mpr
      ⟨(hφ_c.add (continuous_const.mul continuous_id)).add continuous_const,
      (hφ_i.add (hμ_int.const_mul (a n))).add (integrable_const (b n)),
      (hψ_c.sub (continuous_const.mul continuous_id)).sub continuous_const,
      (hψ_i.sub (hν_int.const_mul (a n))).sub (integrable_const (b n)),
      fun l ↦ ⟨(hθ_cb l).1.add continuous_const, ?_⟩, fun l x y ↦ ?_⟩
    · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hθ_cb l).2
      refine isBounded_iff_forall_norm_le.mpr ⟨M + |a n|, ?_⟩
      rintro _ ⟨x, rfl⟩
      dsimp only [θ₁]
      rw [Real.norm_eq_abs]
      have hMx : |θ₀ n l x| ≤ M := by simpa [Real.norm_eq_abs] using hM (θ₀ n l x) ⟨x, rfl⟩
      linarith [abs_add_le (θ₀ n l x) (a n), hMx]
    · dsimp only [φ₁, ψ₁, θ₁]
      linarith [hpw l x y]
  have hint₁ : ∀ n : ℕ, (∫ x, φ₁ n x ∂μ) + (∫ y, ψ₁ n y ∂ν) ≤
      relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1) := by
    intro n
    rcases isRelaxedDualFeasible_iff.mp (hdual₀ n) with ⟨_, hφ_i, _, hψ_i, _, _⟩
    have hμ_eq : ∫ x, φ₁ n x ∂μ = (∫ x, φ₀ n x ∂μ) + a n * (∫ x, x ∂μ) + b n := by
      have hadd1 : Integrable (fun x : ℝ ↦ φ₀ n x + a n * x) μ := hφ_i.add (hμ_int.const_mul (a n))
      have hcmul : ∫ x, a n * x ∂μ = a n * ∫ x, x ∂μ := integral_const_mul (a n) (fun x : ℝ ↦ x)
      calc ∫ x, (φ₀ n x + a n * x + b n) ∂μ
          = (∫ x, (φ₀ n x + a n * x) ∂μ) + ∫ _ : ℝ, b n ∂μ := by
              simpa using integral_add hadd1 (integrable_const (b n))
        _ = (∫ x, φ₀ n x ∂μ) + (∫ x, a n * x ∂μ) + b n := by
            simp [integral_add hφ_i (hμ_int.const_mul (a n))]
        _ = (∫ x, φ₀ n x ∂μ) + a n * (∫ x, x ∂μ) + b n := by rw [hcmul]
    have hν_eq : ∫ y, ψ₁ n y ∂ν = (∫ y, ψ₀ n y ∂ν) - a n * (∫ y, y ∂ν) - b n := by
      have hsub1 : Integrable (fun y : ℝ ↦ ψ₀ n y - a n * y) ν := hψ_i.sub (hν_int.const_mul (a n))
      have hcmul : ∫ y, a n * y ∂ν = a n * ∫ y, y ∂ν := integral_const_mul (a n) (fun y : ℝ ↦ y)
      calc ∫ y, (ψ₀ n y - a n * y - b n) ∂ν
          = (∫ y, (ψ₀ n y - a n * y) ∂ν) - ∫ _ : ℝ, b n ∂ν := by
              simpa using integral_sub hsub1 (integrable_const (b n))
        _ = (∫ y, ψ₀ n y ∂ν) - (∫ y, a n * y ∂ν) - b n := by
            simp [integral_sub hψ_i (hν_int.const_mul (a n))]
        _ = (∫ y, ψ₀ n y ∂ν) - a n * (∫ y, y ∂ν) - b n := by rw [hcmul]
    rw [hμ_eq, hν_eq, hμν.integral_id_eq]
    linarith [hint₀ n]
  have hχ₁_conv : ∀ n : ℕ, ConvexOn ℝ Set.univ (χ₁ n) := fun n ↦ by
    refine ⟨convex_univ, fun y₁ _ y₂ _ u v hu hv huv ↦ ?_⟩
    have h0 := (hχ₀_conv n).2 (Set.mem_univ y₁) (Set.mem_univ y₂) hu hv huv
    simp only [smul_eq_mul] at h0
    simp only [smul_eq_mul, χ₁]
    have hlin : a n * (u * y₁ + v * y₂) + b n = u * (a n * y₁ + b n) + v * (a n * y₂ + b n) := by
      calc a n * (u * y₁ + v * y₂) + b n
          = u * (a n * y₁) + v * (a n * y₂) + (u + v) * b n := by rw [huv]; ring
        _ = u * (a n * y₁ + b n) + v * (a n * y₂ + b n) := by ring
    linarith
  have hχ₁_x₀ : ∀ n : ℕ, χ₁ n x₀ = 0 := fun n ↦ by dsimp only [χ₁, b]; ring
  have hχ₁_nn : ∀ (n : ℕ) (y : ℝ), 0 ≤ χ₁ n y := fun n y ↦ by
    have hsup := Convex.le_add_rightDeriv1D_mul (hχ₀_conv n) x₀ y
    dsimp only [χ₁, a, b]; linarith
  have hχ₁_ge : ∀ (n : ℕ) (y : ℝ), -φ₁ n y ≤ χ₁ n y := fun n y ↦ by
    dsimp only [φ₁, χ₁]; linarith [hχ₀_ge_neg n y]
  have hχ₁_le : ∀ (n : ℕ) (y : ℝ), χ₁ n y ≤ ψ₁ n y := fun n y ↦ by
    dsimp only [ψ₁, χ₁]; linarith [hχ₀_le_ψ n y]
  have hχ₁_cont : ∀ n : ℕ, Continuous (χ₁ n) := fun n ↦ by
    have h := (hχ₁_conv n).continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at h
  have hχ₁_intν : ∀ n : ℕ, Integrable (χ₁ n) ν := fun n ↦ by
    rcases isRelaxedDualFeasible_iff.mp (hdual₁ n) with ⟨_, _, _, hψ₁_i, _, _⟩
    exact hψ₁_i.mono' (hχ₁_cont n).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hχ₁_nn n y)]
        exact hχ₁_le n y)
  obtain ⟨π₀, hπ₀⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder_real hμν
  have hπ₀_fmt : IsFiniteMartingaleTransport π₀ :=
    isFiniteMartingaleTransport_of_isMartingaleCouplingMeasure hπ₀
  have hχ₁_int_ord : ∀ n : ℕ, Integrable (χ₁ n) μ ∧ ∫ x, χ₁ n x ∂μ ≤ ∫ y, χ₁ n y ∂ν := fun n ↦ by
    have h := integrable_fst_and_integral_le_of_isFiniteMartingaleTransport hπ₀_fmt
      (hχ₁_conv n) (by rw [hπ₀.snd_eq]; exact hχ₁_intν n)
    rwa [hπ₀.fst_eq, hπ₀.snd_eq] at h
  have hχ₁_intμ : ∀ n : ℕ, Integrable (χ₁ n) μ := fun n ↦ (hχ₁_int_ord n).1
  have hχ₁_order : ∀ n : ℕ, ∫ x, χ₁ n x ∂μ ≤ ∫ y, χ₁ n y ∂ν := fun n ↦ (hχ₁_int_ord n).2
  have hχ₁_gap : ∀ n : ℕ,
      (∫ y, χ₁ n y ∂ν) - (∫ x, χ₁ n x ∂μ) ≤ relaxedPrimalValue c μ ν + 1 := fun n ↦ by
    rcases isRelaxedDualFeasible_iff.mp (hdual₁ n) with ⟨_, hφ₁_i, _, hψ₁_i, _, _⟩
    have h1 : -∫ x, φ₁ n x ∂μ ≤ ∫ x, χ₁ n x ∂μ := by
      have h1' : ∫ x, (-φ₁ n x) ∂μ ≤ ∫ x, χ₁ n x ∂μ :=
        integral_mono hφ₁_i.neg (hχ₁_intμ n) (hχ₁_ge n)
      rwa [integral_neg] at h1'
    have h2 : ∫ y, χ₁ n y ∂ν ≤ ∫ y, ψ₁ n y ∂ν :=
      integral_mono (hχ₁_intν n) hψ₁_i (hχ₁_le n)
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    calc (∫ y, χ₁ n y ∂ν) - (∫ x, χ₁ n x ∂μ)
        ≤ (∫ y, ψ₁ n y ∂ν) + (∫ x, φ₁ n x ∂μ) := by linarith [h1, h2]
      _ ≤ relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1) := by linarith [hint₁ n]
      _ ≤ relaxedPrimalValue c μ ν + 1 := by linarith
  exact ⟨φ₁, ψ₁, θ₁, χ₁, hdual₁, hint₁, hχ₁_conv, hχ₁_x₀, hχ₁_nn, hχ₁_ge, hχ₁_le,
    hχ₁_intμ, hχ₁_intν, hχ₁_order, hχ₁_gap⟩

private lemma exists_strictMono_le_add_inv_of_liminf_lt_top {u : ℕ → ℝ≥0∞}
    (hL : Filter.liminf u atTop < ⊤) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ m : ℕ, u (τ m) ≤ Filter.liminf u atTop + ((m : ℝ≥0∞) + 1)⁻¹ := by
  classical
  let L : ℝ≥0∞ := Filter.liminf u atTop
  have hfreq : ∀ m N : ℕ, ∃ n ≥ N, u n < L + ((m : ℝ≥0∞) + 1)⁻¹ := by
    intro m N
    have hpos : ((m : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
    have hlt : L < L + ((m : ℝ≥0∞) + 1)⁻¹ := ENNReal.lt_add_right hL.ne hpos
    exact Filter.frequently_atTop.mp
      (Filter.frequently_lt_of_liminf_lt (f := atTop) ⟨⊤, fun _ _ ↦ le_top⟩ hlt) N
  let τ : ℕ → ℕ :=
    Nat.rec (Classical.choose (hfreq 0 0)) fun m k ↦ Classical.choose (hfreq (m + 1) (k + 1))
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun m ↦ by
    change τ m < Classical.choose (hfreq (m + 1) (τ m + 1))
    exact Nat.lt_of_succ_le (Classical.choose_spec (hfreq (m + 1) (τ m + 1))).1
  refine ⟨τ, hτ_mono, fun m ↦ ?_⟩
  cases m with
  | zero => exact (Classical.choose_spec (hfreq 0 0)).2.le
  | succ m => exact (Classical.choose_spec (hfreq (m + 1) (τ m + 1))).2.le

private lemma liminf_le_of_le_add_inv {u : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hu : ∀ k : ℕ, u k ≤ L + ((k : ℝ≥0∞) + 1)⁻¹) :
    Filter.liminf u atTop ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · simp
  · obtain ⟨K, hK⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    have hev : ∀ᶠ k in atTop, u k ≤ L + ε := by
      refine eventually_atTop.mpr ⟨K, fun k hk ↦ (hu k).trans ?_⟩
      refine add_le_add (le_refl L) ?_
      rcases eq_or_ne K 0 with rfl | hK0
      · simp at hK
      · have hle : (K : ℝ≥0∞) ≤ (k : ℝ≥0∞) + 1 :=
          (Nat.cast_le.mpr hk).trans (by simp)
        exact (ENNReal.inv_le_inv.mpr hle).trans hK.le
    exact Filter.liminf_le_of_frequently_le hev.frequently

private lemma liminf_add_two_le_liminf_add (u₁ u₂ : ℕ → ℝ≥0∞) :
    Filter.liminf u₁ (atTop : Filter ℕ) + Filter.liminf u₂ (atTop : Filter ℕ) ≤
      Filter.liminf (fun n : ℕ ↦ u₁ n + u₂ n) (atTop : Filter ℕ) := by
  have h := ENNReal.sum_liminf_le_liminf_sum (l := (atTop : Filter ℕ))
    (Finset.univ : Finset Bool) (fun b : Bool ↦ bif b then u₁ else u₂)
  simpa only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] using h

private lemma liminf_add_three_le_liminf_add (u₁ u₂ u₃ : ℕ → ℝ≥0∞) :
    Filter.liminf u₁ (atTop : Filter ℕ) + Filter.liminf u₂ (atTop : Filter ℕ) +
      Filter.liminf u₃ (atTop : Filter ℕ) ≤
      Filter.liminf (fun n : ℕ ↦ u₁ n + u₂ n + u₃ n) (atTop : Filter ℕ) :=
  (add_le_add (liminf_add_two_le_liminf_add u₁ u₂) le_rfl).trans
    (liminf_add_two_le_liminf_add (fun n ↦ u₁ n + u₂ n) u₃)

/-- Step 4 (nonnegative costs, `L ≠ 0`): any `HasDualApproximantLimits c μ ν φ ψ θ` extracted from
a minimizing dual sequence satisfies pathwise complementary slackness on every relaxed primal
optimizer `γ`. -/
private lemma hasDualApproximantLimits_eq_ae_of_optimizer {L : ℕ}
    {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ} (hc : ∀ l : Fin L, Continuous (c l))
    (h_irr : IsIrreducibleConvexOrder μ ν) (hc_nn : ∀ (l : Fin L) (p : ℝ × ℝ), 0 ≤ c l p)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y)
    {φ ψ : ℝ → EReal} {θ : Fin L → ℝ → ℝ} (hlim : HasDualApproximantLimits c μ ν φ ψ θ)
    {γ : Fin L → Measure (ℝ × ℝ)} (hopt : IsRelaxedPrimalOptimizer c μ ν γ) :
    ∀ l : Fin L, ∀ᵐ p ∂(γ l),
      ((c l p : ℝ) : EReal) = φ p.1 + ψ p.2 + ((θ l p.1 * (p.2 - p.1) : ℝ) : EReal) := by
  classical
  have : IsProbabilityMeasure μ := h_irr.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := h_irr.isProbabilityMeasure_right
  have hopt_u := isRelaxedPrimalOptimizer_iff.mp hopt
  rcases hasDualApproximantLimits_iff.mp hlim with
    ⟨φₙ, ψₙ, θₙ, χₙ, χ, χ_ν, A_φ, A_ψ, cI, dI, MI, C,
      -, hfeasₙ, hminₙ, hχₙ_conv, hχₙ_nn, hφₙ_le, hψₙ_ge, hχₙ_intμ, hχₙ_intν, -,
      hA_φ_m, hA_φ_sub, hA_φ_null, hA_ψ_m, hA_ψ_null,
      hφ_m, hφ_bot, _, hφ_in, hψ_m, hψ_bot, _, hψ_in,
      hχ_tend_I, hχ_tend_Aψ, -, -, -, hsub_I, hunion_I, -, hMI, hθ_m, hpw_lim⟩
  have hfeasₙ_u : ∀ n : ℕ, Continuous (φₙ n) ∧ Integrable (φₙ n) μ ∧
      Continuous (ψₙ n) ∧ Integrable (ψₙ n) ν ∧
      (∀ l : Fin L, Continuous (θₙ n l) ∧ Bornology.IsBounded (Set.range (θₙ n l))) ∧
      (∀ (l : Fin L) (x y : ℝ), c l (x, y) ≤ φₙ n x + ψₙ n y + θₙ n l x * (y - x)) := fun n ↦
    isRelaxedDualFeasible_iff.mp (hfeasₙ n)
  let χ_meas : ℝ → ℝ := fun x ↦ if x ∈ A_φ then χ x else 0
  let χ_ν_meas : ℝ → ℝ := fun y ↦ if y ∈ A_ψ then χ_ν y else 0
  have hχₙ_cont : ∀ n : ℕ, Continuous (χₙ n) := fun n ↦ by
    have h := (hχₙ_conv n).continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at h
  have hχ_meas_m : Measurable χ_meas := by
    refine measurable_of_tendsto_metrizable (f := fun n x ↦ if x ∈ A_φ then χₙ n x else 0)
      (fun n ↦ (hχₙ_cont n).measurable.ite hA_φ_m measurable_const)
      (tendsto_pi_nhds.mpr fun x ↦ ?_)
    dsimp only [χ_meas]
    by_cases hx : x ∈ A_φ
    · simp only [hx, ↓reduceIte]; exact hχ_tend_I x (hA_φ_sub hx)
    · simp only [hx, ↓reduceIte]; exact tendsto_const_nhds
  have hχ_ν_meas_m : Measurable χ_ν_meas := by
    refine measurable_of_tendsto_metrizable (f := fun n y ↦ if y ∈ A_ψ then χₙ n y else 0)
      (fun n ↦ (hχₙ_cont n).measurable.ite hA_ψ_m measurable_const)
      (tendsto_pi_nhds.mpr fun y ↦ ?_)
    dsimp only [χ_ν_meas]
    by_cases hy : y ∈ A_ψ
    · simp only [hy, ↓reduceIte]; exact hχ_tend_Aψ y hy
    · simp only [hy, ↓reduceIte]; exact tendsto_const_nhds
  let D : Fin L → ℝ → ℝ → ℝ := fun l x y ↦ (φ x).toReal + (ψ y).toReal + θ l x * (y - x)
  have hD_m : ∀ l : Fin L, Measurable (fun p : ℝ × ℝ ↦ D l p.1 p.2) := fun l ↦
    ((hφ_m.ereal_toReal.comp measurable_fst).add (hψ_m.ereal_toReal.comp measurable_snd)).add
      (((hθ_m l).comp measurable_fst).mul (measurable_snd.sub measurable_fst))
  let C₀ : ℝ := max (relaxedPrimalValue c μ ν + 1) 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  have hφₙ_int_l : ∀ (k : Fin L) (n : ℕ), Integrable (φₙ n) (γ k).fst := fun k n ↦
    (hfeasₙ_u n).2.1.mono_measure (hopt_u.1.fst_le k)
  have hψₙ_int_l : ∀ (k : Fin L) (n : ℕ), Integrable (ψₙ n) (γ k).snd := fun k n ↦
    (hfeasₙ_u n).2.2.2.1.mono_measure (hopt_u.1.snd_le k)
  have hsum_nn_k : ∀ (k : Fin L) (n : ℕ),
      0 ≤ (∫ x, φₙ n x ∂(γ k).fst) + (∫ y, ψₙ n y ∂(γ k).snd) := fun k n ↦ by
    have hc_int_k := hopt_u.1.integrable_of_exists_dom hc hdom k
    have hk_mart := hopt_u.1.isFiniteMartingaleTransport k
    have hcoupl_k : TauCeti.IsCoupling (γ k) (γ k).fst (γ k).snd := ⟨rfl, rfl⟩
    have hφ_k : Integrable (fun p : ℝ × ℝ ↦ φₙ n p.1) (γ k) :=
      hcoupl_k.integrable_comp_fst (hφₙ_int_l k n)
    have hψ_k : Integrable (fun p : ℝ × ℝ ↦ ψₙ n p.2) (γ k) :=
      hcoupl_k.integrable_comp_snd (hψₙ_int_l k n)
    have hθ_k : Integrable (fun p : ℝ × ℝ ↦ θₙ n k p.1 * (p.2 - p.1)) (γ k) :=
      hk_mart.integrable_mul_sub ((hfeasₙ_u n).2.2.2.2.1 k).1.measurable
        ((hfeasₙ_u n).2.2.2.2.1 k).2
    have hθ_z : ∫ p, θₙ n k p.1 * (p.2 - p.1) ∂(γ k) = 0 :=
      hk_mart.integral_mul_sub_eq_zero ((hfeasₙ_u n).2.2.2.2.1 k).1.measurable
        ((hfeasₙ_u n).2.2.2.2.1 k).2
    have hnonneg_c : 0 ≤ ∫ p, c k p ∂(γ k) :=
      integral_nonneg (fun p ↦ hc_nn k p)
    have hle_k : ∫ p, c k p ∂(γ k) ≤
        ∫ p, (φₙ n p.1 + ψₙ n p.2 + θₙ n k p.1 * (p.2 - p.1)) ∂(γ k) :=
      integral_mono hc_int_k ((hφ_k.add hψ_k).add hθ_k)
        (fun p ↦ (hfeasₙ_u n).2.2.2.2.2 k p.1 p.2)
    have hadd1 : ∫ p, (φₙ n p.1 + ψₙ n p.2) ∂(γ k) =
        (∫ p, φₙ n p.1 ∂(γ k)) + ∫ p, ψₙ n p.2 ∂(γ k) := integral_add hφ_k hψ_k
    have hadd2 : ∫ p, (φₙ n p.1 + ψₙ n p.2 + θₙ n k p.1 * (p.2 - p.1)) ∂(γ k) =
        (∫ p, (φₙ n p.1 + ψₙ n p.2) ∂(γ k)) + ∫ p, θₙ n k p.1 * (p.2 - p.1) ∂(γ k) :=
      integral_add (hφ_k.add hψ_k) hθ_k
    rw [hadd2, hadd1, hθ_z, add_zero,
      hcoupl_k.integral_comp_fst (hfeasₙ_u n).1.aestronglyMeasurable,
      hcoupl_k.integral_comp_snd (hfeasₙ_u n).2.2.1.aestronglyMeasurable] at hle_k
    linarith
  have hbound_l : ∀ l : Fin L, ∫⁻ p, ENNReal.ofReal (D l p.1 p.2) ∂(γ l) ≤
      Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal ((∫ x, φₙ n x ∂(γ l).fst) + (∫ y, ψₙ n y ∂(γ l).snd))) atTop := by
    intro l
    let μ_l := (γ l).fst
    let ν_l := (γ l).snd
    have hγ_l := hopt_u.1.isFiniteMartingaleTransport l
    have hγ_l_mart : IsMartingaleCouplingMeasure (γ l) (γ l).fst (γ l).snd :=
      isFiniteMartingaleTransport_iff.mp hγ_l
    have hfin_l : IsFiniteMeasure (γ l) := hγ_l.isFiniteMeasure
    have hfin_μl : IsFiniteMeasure μ_l := hγ_l_mart.isFiniteMeasure_left
    have hfin_νl : IsFiniteMeasure ν_l := hγ_l_mart.isFiniteMeasure_right
    let κ_l := (γ l).condKernel
    have hcoupl_l : TauCeti.IsCoupling (γ l) μ_l ν_l := ⟨rfl, rfl⟩
    have hcomp_l : μ_l ⊗ₘ κ_l = γ l := hcoupl_l.compProd_condKernel
    have hbind_l : κ_l ∘ₘ μ_l = ν_l := hcoupl_l.condKernel_comp
    have hμl_le : μ_l ≤ μ := hopt_u.1.fst_le l
    have hνl_le : ν_l ≤ ν := hopt_u.1.snd_le l
    have hA_φ_ae : ∀ᵐ x ∂μ_l, x ∈ A_φ :=
      ae_mono hμl_le (ae_iff.mpr hA_φ_null)
    have hA_ψ_ae : ∀ᵐ y ∂ν_l, y ∈ A_ψ :=
      ae_mono hνl_le (ae_iff.mpr hA_ψ_null)
    have hsum_le_C₀ : ∀ n : ℕ, (∫ x, φₙ n x ∂μ_l) + (∫ y, ψₙ n y ∂ν_l) ≤ C₀ := fun n ↦ by
      have hsingle : (∫ x, φₙ n x ∂μ_l) + (∫ y, ψₙ n y ∂ν_l) ≤
          ∑ k : Fin L, ((∫ x, φₙ n x ∂(γ k).fst) + (∫ y, ψₙ n y ∂(γ k).snd)) :=
        Finset.single_le_sum (fun k _ ↦ hsum_nn_k k n) (Finset.mem_univ l)
      have htot : ∑ k : Fin L, ((∫ x, φₙ n x ∂(γ k).fst) + (∫ y, ψₙ n y ∂(γ k).snd)) =
          (∫ x, φₙ n x ∂μ) + (∫ y, ψₙ n y ∂ν) := by
        rw [Finset.sum_add_distrib,
          ← integral_finsetSum_measure (fun k _ ↦ hφₙ_int_l k n),
          ← integral_finsetSum_measure (fun k _ ↦ hψₙ_int_l k n),
          hopt_u.1.fst_sum_eq, hopt_u.1.snd_sum_eq]
      have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (hsingle.trans_eq htot).trans <|
        (hminₙ n).trans ((add_le_add le_rfl hinv).trans (le_max_left _ _))
    let f₁ : ℕ → ℝ → ℝ := fun n x ↦ φₙ n x + χₙ n x
    let f₂ : ℕ → ℝ → ℝ := fun n y ↦ ψₙ n y - χₙ n y
    have hf₁_nn : ∀ (n : ℕ) (x : ℝ), 0 ≤ f₁ n x := fun n x ↦ by
      dsimp only [f₁]; linarith [hφₙ_le n x]
    have hf₂_nn : ∀ (n : ℕ) (y : ℝ), 0 ≤ f₂ n y := fun n y ↦ by
      dsimp only [f₂]; linarith [hψₙ_ge n y]
    have hf₁_int : ∀ n : ℕ, Integrable (f₁ n) μ_l := fun n ↦
      (hφₙ_int_l l n).add ((hχₙ_intμ n).mono_measure hμl_le)
    have hf₂_int : ∀ n : ℕ, Integrable (f₂ n) ν_l := fun n ↦
      (hψₙ_int_l l n).sub ((hχₙ_intν n).mono_measure hνl_le)
    let ξₙ : ℕ → ℝ → ℝ := fun n x ↦ Convex.rightDeriv1D (χₙ n) x
    have hξₙ_m : ∀ n : ℕ, Measurable (ξₙ n) := fun n ↦
      Convex.measurable_rightDeriv1D
        (H := fun _ y ↦ χₙ n y) (fun _ ↦ measurable_const) (fun _ ↦ hχₙ_conv n)
    let gₙ : ℕ → ℝ → ℝ → ℝ := fun n x y ↦ χₙ n y - χₙ n x - ξₙ n x * (y - x)
    have hgₙ_nn : ∀ (n : ℕ) (x y : ℝ), 0 ≤ gₙ n x y := fun n x y ↦ by
      dsimp only [gₙ, ξₙ]
      linarith [Convex.le_add_rightDeriv1D_mul (hχₙ_conv n) x y]
    let Gₙ_enn : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ ∫⁻ y, ENNReal.ofReal (gₙ n x y) ∂(κ_l x)
    have hGₙ_m : ∀ n : ℕ, Measurable (Gₙ_enn n) := fun n ↦ by
      refine Measurable.lintegral_kernel_prod_right ?_
      refine ENNReal.measurable_ofReal.comp ?_
      exact (((hχₙ_cont n).measurable.comp measurable_snd).sub
        ((hχₙ_cont n).measurable.comp measurable_fst)).sub
        (((hξₙ_m n).comp measurable_fst).mul (measurable_snd.sub measurable_fst))
    have hae_id_κ : ∀ᵐ x ∂μ_l, Integrable (fun y : ℝ ↦ y) (κ_l x) := by
      have hsnd_int : Integrable (Prod.snd : ℝ × ℝ → ℝ) (μ_l ⊗ₘ κ_l) := by
        rw [hcomp_l]; exact hγ_l_mart.integrable_snd
      exact ((Measure.integrable_compProd_iff hsnd_int.aestronglyMeasurable).mp hsnd_int).1
    have hae_bary_κ : ∀ᵐ x ∂μ_l, ∫ y, y ∂(κ_l x) = x := hγ_l_mart.ae_integral_condKernel_eq
    have hae_χₙ_κ : ∀ᵐ x ∂μ_l, ∀ n : ℕ, Integrable (χₙ n) (κ_l x) := by
      rw [ae_all_iff]
      intro n
      have hcomp_int : Integrable (fun p : ℝ × ℝ ↦ χₙ n p.2) (μ_l ⊗ₘ κ_l) := by
        rw [hcomp_l]
        exact hcoupl_l.integrable_comp_snd ((hχₙ_intν n).mono_measure hνl_le)
      exact ((Measure.integrable_compProd_iff hcomp_int.aestronglyMeasurable).mp hcomp_int).1
    have hgx_eq : ∀ (n : ℕ) (x : ℝ), Integrable (fun y : ℝ ↦ y) (κ_l x) →
        ∫ y, y ∂(κ_l x) = x → Integrable (χₙ n) (κ_l x) →
        ∫ y, gₙ n x y ∂(κ_l x) =
          ∫ y, (χₙ n y - χₙ n x + θₙ n l x * (y - x)) ∂(κ_l x) :=
      fun n x hx_id hx_bary hx_χ ↦ by
        have hlin_int : ∀ a : ℝ, Integrable (fun y : ℝ ↦ a * (y - x)) (κ_l x) := fun a ↦
          (hx_id.sub (integrable_const x)).const_mul a
        have hlin_zero : ∀ a : ℝ, ∫ y, a * (y - x) ∂(κ_l x) = 0 := fun a ↦ by
          have hsub : ∫ y, (y - x) ∂(κ_l x) = (∫ y, y ∂(κ_l x)) - ∫ y, x ∂(κ_l x) :=
            integral_sub hx_id (integrable_const x)
          rw [integral_const_mul, hsub, hx_bary, integral_const, smul_eq_mul,
            probReal_univ, one_mul, sub_self, mul_zero]
        have hdiff_int : Integrable (fun y : ℝ ↦ χₙ n y - χₙ n x) (κ_l x) :=
          hx_χ.sub (integrable_const (χₙ n x))
        have hg_split : ∫ y, gₙ n x y ∂(κ_l x) =
            (∫ y, (χₙ n y - χₙ n x) ∂(κ_l x)) - ∫ y, ξₙ n x * (y - x) ∂(κ_l x) :=
          integral_sub hdiff_int (hlin_int (ξₙ n x))
        have hθ_split : ∫ y, (χₙ n y - χₙ n x + θₙ n l x * (y - x)) ∂(κ_l x) =
            (∫ y, (χₙ n y - χₙ n x) ∂(κ_l x)) + ∫ y, θₙ n l x * (y - x) ∂(κ_l x) :=
          integral_add hdiff_int (hlin_int (θₙ n l x))
        rw [hg_split, hθ_split, hlin_zero (ξₙ n x), hlin_zero (θₙ n l x), sub_zero, add_zero]
    have hGₙ_eq : ∀ n : ℕ, ∀ᵐ x ∂μ_l, Gₙ_enn n x =
        ENNReal.ofReal (∫ y, (χₙ n y - χₙ n x + θₙ n l x * (y - x)) ∂(κ_l x)) := by
      intro n
      filter_upwards [hae_id_κ, hae_bary_κ, hae_χₙ_κ] with x hx_id hx_bary hx_χ
      have hlin_int : Integrable (fun y : ℝ ↦ ξₙ n x * (y - x)) (κ_l x) :=
        (hx_id.sub (integrable_const x)).const_mul _
      have hg_int : Integrable (gₙ n x) (κ_l x) :=
        ((hx_χ n).sub (integrable_const (χₙ n x))).sub hlin_int
      dsimp only [Gₙ_enn]
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ (hgₙ_nn n x)),
        hgx_eq n x hx_id hx_bary (hx_χ n)]
    have hsplit_int_eq : ∀ n : ℕ,
        (∫ x, f₁ n x ∂μ_l) + (∫ y, f₂ n y ∂ν_l) +
          (∫ p, (χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) ∂(γ l)) =
        (∫ x, φₙ n x ∂μ_l) + (∫ y, ψₙ n y ∂ν_l) := fun n ↦ by
      have hχμ_l := (hχₙ_intμ n).mono_measure hμl_le
      have hχν_l := (hχₙ_intν n).mono_measure hνl_le
      have hχp1 : Integrable (fun p : ℝ × ℝ ↦ χₙ n p.1) (γ l) :=
        hcoupl_l.integrable_comp_fst hχμ_l
      have hχp2 : Integrable (fun p : ℝ × ℝ ↦ χₙ n p.2) (γ l) :=
        hcoupl_l.integrable_comp_snd hχν_l
      have hθ_int : Integrable (fun p : ℝ × ℝ ↦ θₙ n l p.1 * (p.2 - p.1)) (γ l) :=
        hγ_l.integrable_mul_sub ((hfeasₙ_u n).2.2.2.2.1 l).1.measurable
          ((hfeasₙ_u n).2.2.2.2.1 l).2
      have hθ_zero : ∫ p, θₙ n l p.1 * (p.2 - p.1) ∂(γ l) = 0 :=
        hγ_l.integral_mul_sub_eq_zero ((hfeasₙ_u n).2.2.2.2.1 l).1.measurable
          ((hfeasₙ_u n).2.2.2.2.1 l).2
      have h1 : ∫ x, f₁ n x ∂μ_l = (∫ x, φₙ n x ∂μ_l) + (∫ x, χₙ n x ∂μ_l) :=
        integral_add (hφₙ_int_l l n) hχμ_l
      have h2 : ∫ y, f₂ n y ∂ν_l = (∫ y, ψₙ n y ∂ν_l) - (∫ y, χₙ n y ∂ν_l) :=
        integral_sub (hψₙ_int_l l n) hχν_l
      have h3a : ∫ p, (χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) ∂(γ l) =
          (∫ p, (χₙ n p.2 - χₙ n p.1) ∂(γ l)) + ∫ p, θₙ n l p.1 * (p.2 - p.1) ∂(γ l) :=
        integral_add (hχp2.sub hχp1) hθ_int
      have h3b : ∫ p, (χₙ n p.2 - χₙ n p.1) ∂(γ l) =
          (∫ p, χₙ n p.2 ∂(γ l)) - ∫ p, χₙ n p.1 ∂(γ l) := integral_sub hχp2 hχp1
      have h3 : ∫ p, (χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) ∂(γ l) =
          (∫ y, χₙ n y ∂ν_l) - (∫ x, χₙ n x ∂μ_l) := by
        rw [h3a, h3b, hθ_zero, add_zero,
          hcoupl_l.integral_comp_snd (hχₙ_cont n).aestronglyMeasurable,
          hcoupl_l.integral_comp_fst (hχₙ_cont n).aestronglyMeasurable]
      linarith
    have hGₙ_lint_eq : ∀ n : ℕ, ∫⁻ x, Gₙ_enn n x ∂μ_l =
        ENNReal.ofReal (∫ p, (χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) ∂(γ l)) := by
      intro n
      have hχp1 : Integrable (fun p : ℝ × ℝ ↦ χₙ n p.1) (γ l) :=
        hcoupl_l.integrable_comp_fst ((hχₙ_intμ n).mono_measure hμl_le)
      have hχp2 : Integrable (fun p : ℝ × ℝ ↦ χₙ n p.2) (γ l) :=
        hcoupl_l.integrable_comp_snd ((hχₙ_intν n).mono_measure hνl_le)
      have hθ_int : Integrable (fun p : ℝ × ℝ ↦ θₙ n l p.1 * (p.2 - p.1)) (γ l) :=
        hγ_l.integrable_mul_sub ((hfeasₙ_u n).2.2.2.2.1 l).1.measurable
          ((hfeasₙ_u n).2.2.2.2.1 l).2
      have hcomp_int : Integrable
          (fun p : ℝ × ℝ ↦ χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) (μ_l ⊗ₘ κ_l) := by
        rw [hcomp_l]; exact (hχp2.sub hχp1).add hθ_int
      have hinner_int : Integrable
          (fun x : ℝ ↦ ∫ y, (χₙ n y - χₙ n x + θₙ n l x * (y - x)) ∂(κ_l x)) μ_l :=
        hcomp_int.integral_compProd
      have hinner_nn : 0 ≤ᵐ[μ_l]
          fun x : ℝ ↦ ∫ y, (χₙ n y - χₙ n x + θₙ n l x * (y - x)) ∂(κ_l x) := by
        filter_upwards [hae_id_κ, hae_bary_κ, hae_χₙ_κ] with x hx_id hx_bary hx_χ
        rw [← hgx_eq n x hx_id hx_bary (hx_χ n)]
        exact integral_nonneg (hgₙ_nn n x)
      calc ∫⁻ x, Gₙ_enn n x ∂μ_l
          = ∫⁻ x, ENNReal.ofReal
              (∫ y, (χₙ n y - χₙ n x + θₙ n l x * (y - x)) ∂(κ_l x)) ∂μ_l :=
            lintegral_congr_ae (hGₙ_eq n)
        _ = ENNReal.ofReal
              (∫ x, (∫ y, (χₙ n y - χₙ n x + θₙ n l x * (y - x)) ∂(κ_l x)) ∂μ_l) :=
            (ofReal_integral_eq_lintegral_ofReal hinner_int hinner_nn).symm
        _ = ENNReal.ofReal (∫ p, (χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) ∂(γ l)) := by
            rw [← Measure.integral_compProd hcomp_int, hcomp_l]
    have hGₙ_int_nn : ∀ n : ℕ,
        0 ≤ ∫ p, (χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) ∂(γ l) := by
      intro n
      have hχp1 : Integrable (fun p : ℝ × ℝ ↦ χₙ n p.1) (γ l) :=
        hcoupl_l.integrable_comp_fst ((hχₙ_intμ n).mono_measure hμl_le)
      have hχp2 : Integrable (fun p : ℝ × ℝ ↦ χₙ n p.2) (γ l) :=
        hcoupl_l.integrable_comp_snd ((hχₙ_intν n).mono_measure hνl_le)
      have hθ_int : Integrable (fun p : ℝ × ℝ ↦ θₙ n l p.1 * (p.2 - p.1)) (γ l) :=
        hγ_l.integrable_mul_sub ((hfeasₙ_u n).2.2.2.2.1 l).1.measurable
          ((hfeasₙ_u n).2.2.2.2.1 l).2
      have hcomp_int : Integrable
          (fun p : ℝ × ℝ ↦ χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) (μ_l ⊗ₘ κ_l) := by
        rw [hcomp_l]; exact (hχp2.sub hχp1).add hθ_int
      rw [← hcomp_l, Measure.integral_compProd hcomp_int]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae_id_κ, hae_bary_κ, hae_χₙ_κ] with x hx_id hx_bary hx_χ
      rw [← hgx_eq n x hx_id hx_bary (hx_χ n)]
      exact integral_nonneg (hgₙ_nn n x)
    have hterm1 : ∫⁻ x, ENNReal.ofReal ((φ x).toReal + χ_meas x) ∂μ_l ≤
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (∫ x, f₁ n x ∂μ_l)) atTop := by
      have hae_lim : ∀ᵐ x ∂μ_l, ENNReal.ofReal ((φ x).toReal + χ_meas x) =
          Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (f₁ n x)) atTop := by
        filter_upwards [hA_φ_ae] with x hx
        have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (f₁ n x)) atTop
            (𝓝 (ENNReal.ofReal ((φ x).toReal + χ_meas x))) := by
          refine ENNReal.tendsto_ofReal ((hφ_in x hx).2.add ?_)
          dsimp only [χ_meas]; simp only [hx, ↓reduceIte]
          exact hχ_tend_I x (hA_φ_sub hx)
        exact ht.liminf_eq.symm
      rw [lintegral_congr_ae hae_lim]
      refine (lintegral_liminf_le (fun n ↦ ENNReal.measurable_ofReal.comp
        ((hfeasₙ_u n).1.measurable.add (hχₙ_cont n).measurable))).trans (le_of_eq ?_)
      congr 1; ext n
      exact (ofReal_integral_eq_lintegral_ofReal (hf₁_int n) (ae_of_all _ (hf₁_nn n))).symm
    have hterm2 : ∫⁻ y, ENNReal.ofReal ((ψ y).toReal - χ_ν_meas y) ∂ν_l ≤
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (∫ y, f₂ n y ∂ν_l)) atTop := by
      have hae_lim : ∀ᵐ y ∂ν_l, ENNReal.ofReal ((ψ y).toReal - χ_ν_meas y) =
          Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (f₂ n y)) atTop := by
        filter_upwards [hA_ψ_ae] with y hy
        have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (f₂ n y)) atTop
            (𝓝 (ENNReal.ofReal ((ψ y).toReal - χ_ν_meas y))) := by
          refine ENNReal.tendsto_ofReal ((hψ_in y hy).2.sub ?_)
          dsimp only [χ_ν_meas]; simp only [hy, ↓reduceIte]
          exact hχ_tend_Aψ y hy
        exact ht.liminf_eq.symm
      rw [lintegral_congr_ae hae_lim]
      refine (lintegral_liminf_le (fun n ↦ ENNReal.measurable_ofReal.comp
        ((hfeasₙ_u n).2.2.1.measurable.sub (hχₙ_cont n).measurable))).trans (le_of_eq ?_)
      congr 1; ext n
      exact (ofReal_integral_eq_lintegral_ofReal (hf₂_int n) (ae_of_all _ (hf₂_nn n))).symm
    have hterm2_lt : ∫⁻ y, ENNReal.ofReal ((ψ y).toReal - χ_ν_meas y) ∂ν_l < ⊤ := by
      refine hterm2.trans_lt ?_
      have hle_c0 : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (∫ y, f₂ n y ∂ν_l)) atTop ≤
          ENNReal.ofReal C₀ := by
        refine Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall fun n ↦ ?_)
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ ∫ x, f₁ n x ∂μ_l := integral_nonneg (hf₁_nn n)
        have h3 := hGₙ_int_nn n
        linarith [hsplit_int_eq n, hsum_le_C₀ n]
      exact hle_c0.trans_lt ENNReal.ofReal_lt_top
    have hψχ_νl_int : Integrable (fun y : ℝ ↦ (ψ y).toReal - χ_ν_meas y) ν_l := by
      have hae_nn : 0 ≤ᵐ[ν_l] fun y : ℝ ↦ (ψ y).toReal - χ_ν_meas y := by
        filter_upwards [hA_ψ_ae] with y hy
        have ht : Tendsto (fun n : ℕ ↦ f₂ n y) atTop (𝓝 ((ψ y).toReal - χ_ν_meas y)) := by
          refine (hψ_in y hy).2.sub ?_
          dsimp only [χ_ν_meas]; simp only [hy, ↓reduceIte]; exact hχ_tend_Aψ y hy
        exact ge_of_tendsto' ht (fun n ↦ hf₂_nn n y)
      refine ⟨(hψ_m.ereal_toReal.sub hχ_ν_meas_m).aestronglyMeasurable, ?_⟩
      rwa [hasFiniteIntegral_iff_ofReal hae_nn]
    have hae_ψχ_κ : ∀ᵐ x ∂μ_l, Integrable (fun y : ℝ ↦ (ψ y).toReal - χ_ν_meas y) (κ_l x) := by
      have hcomp_int : Integrable (fun p : ℝ × ℝ ↦ (ψ p.2).toReal - χ_ν_meas p.2) (μ_l ⊗ₘ κ_l) := by
        rw [hcomp_l]; exact hcoupl_l.integrable_comp_snd hψχ_νl_int
      exact ((Measure.integrable_compProd_iff hcomp_int.aestronglyMeasurable).mp hcomp_int).1
    have hterm3 : ∫⁻ x, Filter.liminf (fun n : ℕ ↦ Gₙ_enn n x) atTop ∂μ_l ≤
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal
          (∫ p, (χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) ∂(γ l))) atTop := by
      refine (lintegral_liminf_le hGₙ_m).trans (le_of_eq ?_)
      congr 1; ext n; exact hGₙ_lint_eq n
    have hterm3_lt : ∫⁻ x, Filter.liminf (fun n : ℕ ↦ Gₙ_enn n x) atTop ∂μ_l < ⊤ := by
      refine hterm3.trans_lt ?_
      have hle_c0 : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal
          (∫ p, (χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) ∂(γ l))) atTop ≤
          ENNReal.ofReal C₀ := by
        refine Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall fun n ↦ ?_)
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ ∫ x, f₁ n x ∂μ_l := integral_nonneg (hf₁_nn n)
        have h2 : 0 ≤ ∫ y, f₂ n y ∂ν_l := integral_nonneg (hf₂_nn n)
        linarith [hsplit_int_eq n, hsum_le_C₀ n]
      exact hle_c0.trans_lt ENNReal.ofReal_lt_top
    have hae_G_lt : ∀ᵐ x ∂μ_l, Filter.liminf (fun n : ℕ ↦ Gₙ_enn n x) atTop < ⊤ :=
      ae_lt_top (Measurable.liminf hGₙ_m) hterm3_lt.ne
    have hae_A_ψ_κ : ∀ᵐ x ∂μ_l, ∀ᵐ y ∂(κ_l x), y ∈ A_ψ := by
      have hp2 : ∀ᵐ p ∂(μ_l ⊗ₘ κ_l), p.2 ∈ A_ψ := by
        rw [hcomp_l]
        exact (ae_iff.mpr <| by
          have : {p : ℝ × ℝ | ¬ p.2 ∈ A_ψ} = Prod.snd ⁻¹' A_ψᶜ := rfl
          rw [this, ← Measure.snd_apply hA_ψ_m.compl]
          exact measure_mono_null Set.Subset.rfl (ae_iff.mp hA_ψ_ae))
      exact Measure.ae_ae_of_ae_compProd hp2
    have hpointwise_x : ∀ᵐ x ∂μ_l,
        ∫⁻ y, ENNReal.ofReal (D l x y) ∂(κ_l x) ≤
          ENNReal.ofReal ((φ x).toReal + χ_meas x) +
            (∫⁻ y, ENNReal.ofReal ((ψ y).toReal - χ_ν_meas y) ∂(κ_l x)) +
            Filter.liminf (fun n : ℕ ↦ Gₙ_enn n x) atTop := by
      filter_upwards [hA_φ_ae, hae_id_κ, hae_bary_κ, hae_ψχ_κ, hae_G_lt, hae_A_ψ_κ] with
        x hxA hx_id hx_bary hx_ψχ hxG_lt hx_Aψ
      have hxI : x ∈ potentialStrictSet μ ν := hA_φ_sub hxA
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp h_irr.isOpen x hxI
      have hxL : x - δ / 2 ∈ potentialStrictSet μ ν := by
        apply hball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      have hxR : x + δ / 2 ∈ potentialStrictSet μ ν := by
        apply hball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      rw [← hunion_I, Set.mem_iUnion] at hxL hxR
      obtain ⟨k₁, hk₁⟩ := hxL
      obtain ⟨k₂, hk₂⟩ := hxR
      let M_x : ℝ := max (MI k₁) (MI k₂) / (δ / 2)
      have hξ_bdd : ∀ n : ℕ, |ξₙ n x| ≤ M_x := fun n ↦ by
        have hR_le : ξₙ n x ≤ MI k₂ / (δ / 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hs := Convex.le_add_rightDeriv1D_mul (hχₙ_conv n) x (x + δ / 2)
          have hup := hMI k₂ n (x + δ / 2) hk₂
          dsimp only [ξₙ]; linarith [hχₙ_nn n x]
        have hL_le : -(MI k₁ / (δ / 2)) ≤ ξₙ n x := by
          rw [neg_le, le_div_iff₀ (by positivity)]
          have hs := Convex.le_add_rightDeriv1D_mul (hχₙ_conv n) x (x - δ / 2)
          have hup := hMI k₁ n (x - δ / 2) hk₁
          dsimp only [ξₙ]; linarith [hχₙ_nn n x]
        rw [abs_le]
        have hM1 : MI k₁ / (δ / 2) ≤ M_x :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
        have hM2 : MI k₂ / (δ / 2) ≤ M_x :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
        exact ⟨by linarith, by linarith⟩
      obtain ⟨τ, hτ_mono, hτ_le⟩ := exists_strictMono_le_add_inv_of_liminf_lt_top hxG_lt
      have hξ_mem : ∀ m : ℕ, ξₙ (τ m) x ∈ Set.Icc (-M_x) M_x := fun m ↦
        abs_le.mp (hξ_bdd (τ m))
      obtain ⟨ξ_x, _, ρ, hρ_mono, hρ_tend⟩ := isCompact_Icc.tendsto_subseq hξ_mem
      let σ : ℕ → ℕ := τ ∘ ρ
      have hσ_le : ∀ k : ℕ,
          Gₙ_enn (σ k) x ≤ Filter.liminf (fun n : ℕ ↦ Gₙ_enn n x) atTop + ((k : ℝ≥0∞) + 1)⁻¹ :=
        fun k ↦ (hτ_le (ρ k)).trans (add_le_add (le_refl _) (ENNReal.inv_le_inv.mpr (by
          norm_cast; exact Nat.add_le_add_right (hρ_mono.id_le k) 1)))
      have hlim_σ : Filter.liminf (fun k : ℕ ↦ Gₙ_enn (σ k) x) atTop ≤
          Filter.liminf (fun n : ℕ ↦ Gₙ_enn n x) atTop :=
        liminf_le_of_le_add_inv hσ_le
      let term3 : ℝ → ℝ := fun y ↦ χ_ν_meas y - χ_meas x - ξ_x * (y - x)
      have hterm3_m : Measurable term3 :=
        (hχ_ν_meas_m.sub measurable_const).sub
          (measurable_const.mul (measurable_id.sub measurable_const))
      have hterm3_nn : 0 ≤ᵐ[κ_l x] term3 := by
        filter_upwards [hx_Aψ] with y hyA
        have hχy_t : Tendsto (fun k : ℕ ↦ χₙ (σ k) y) atTop (𝓝 (χ_ν_meas y)) := by
          dsimp only [χ_ν_meas]; simp only [hyA, ↓reduceIte]
          exact (hχ_tend_Aψ y hyA).comp (hτ_mono.comp hρ_mono).tendsto_atTop
        have hχx_t : Tendsto (fun k : ℕ ↦ χₙ (σ k) x) atTop (𝓝 (χ_meas x)) := by
          dsimp only [χ_meas]; simp only [hxA, ↓reduceIte]
          exact (hχ_tend_I x hxI).comp (hτ_mono.comp hρ_mono).tendsto_atTop
        have ht : Tendsto (fun k : ℕ ↦ gₙ (σ k) x y) atTop (𝓝 (term3 y)) :=
          (hχy_t.sub hχx_t).sub (hρ_tend.mul tendsto_const_nhds)
        exact ge_of_tendsto' ht (fun k ↦ hgₙ_nn (σ k) x y)
      have hterm3_lint : ∫⁻ y, ENNReal.ofReal (term3 y) ∂(κ_l x) ≤
          Filter.liminf (fun n : ℕ ↦ Gₙ_enn n x) atTop := by
        have hae_lim : ∀ᵐ y ∂(κ_l x), ENNReal.ofReal (term3 y) =
            Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (gₙ (σ k) x y)) atTop := by
          filter_upwards [hx_Aψ] with y hyA
          have hχy_t : Tendsto (fun k : ℕ ↦ χₙ (σ k) y) atTop (𝓝 (χ_ν_meas y)) := by
            dsimp only [χ_ν_meas]; simp only [hyA, ↓reduceIte]
            exact (hχ_tend_Aψ y hyA).comp (hτ_mono.comp hρ_mono).tendsto_atTop
          have hχx_t : Tendsto (fun k : ℕ ↦ χₙ (σ k) x) atTop (𝓝 (χ_meas x)) := by
            dsimp only [χ_meas]; simp only [hxA, ↓reduceIte]
            exact (hχ_tend_I x hxI).comp (hτ_mono.comp hρ_mono).tendsto_atTop
          have ht : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (gₙ (σ k) x y)) atTop
              (𝓝 (ENNReal.ofReal (term3 y))) :=
            ENNReal.tendsto_ofReal ((hχy_t.sub hχx_t).sub (hρ_tend.mul tendsto_const_nhds))
          exact ht.liminf_eq.symm
        rw [lintegral_congr_ae hae_lim]
        refine (lintegral_liminf_le (fun k ↦ ENNReal.measurable_ofReal.comp
          (((hχₙ_cont (σ k)).measurable.sub measurable_const).sub
            (measurable_const.mul (measurable_id.sub measurable_const))))).trans hlim_σ
      have hterm3_int : Integrable term3 (κ_l x) := by
        refine ⟨hterm3_m.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal hterm3_nn]
        exact hterm3_lint.trans_lt hxG_lt
      have hdiff_int : Integrable (fun y : ℝ ↦ (θ l x + ξ_x) * (y - x)) (κ_l x) :=
        (hx_id.sub (integrable_const x)).const_mul _
      have hdiff_zero : ∫ y, (θ l x + ξ_x) * (y - x) ∂(κ_l x) = 0 := by
        have hsub : ∫ y, (y - x) ∂(κ_l x) = (∫ y, y ∂(κ_l x)) - ∫ y, x ∂(κ_l x) :=
          integral_sub hx_id (integrable_const x)
        rw [integral_const_mul, hsub, hx_bary, integral_const, smul_eq_mul,
          probReal_univ, one_mul, sub_self, mul_zero]
      have hterm3_θ_int :
          Integrable (fun y : ℝ ↦ χ_ν_meas y - χ_meas x + θ l x * (y - x)) (κ_l x) :=
        (hterm3_int.add hdiff_int).congr
          (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply, term3]; ring)
      have hterm3_θ_eq : ∫ y, (χ_ν_meas y - χ_meas x + θ l x * (y - x)) ∂(κ_l x) =
          ∫ y, term3 y ∂(κ_l x) := by
        have hcongr : (fun y : ℝ ↦ χ_ν_meas y - χ_meas x + θ l x * (y - x)) =
            fun y ↦ term3 y + (θ l x + ξ_x) * (y - x) := by
          ext y; dsimp only [term3]; ring
        have hadd := integral_add hterm3_int hdiff_int
        rw [hcongr, hadd, hdiff_zero, add_zero]
      have h12_int : Integrable
          (fun y : ℝ ↦ (φ x).toReal + χ_meas x + ((ψ y).toReal - χ_ν_meas y)) (κ_l x) :=
        (integrable_const ((φ x).toReal + χ_meas x)).add hx_ψχ
      have hD_int_x : Integrable (D l x) (κ_l x) := by
        have hsplit : D l x = fun y ↦ ((φ x).toReal + χ_meas x + ((ψ y).toReal - χ_ν_meas y)) +
            (χ_ν_meas y - χ_meas x + θ l x * (y - x)) := by
          ext y; dsimp only [D]; ring
        rw [hsplit]
        exact h12_int.add hterm3_θ_int
      have hD_nn_x : 0 ≤ᵐ[κ_l x] D l x := by
        filter_upwards [hx_Aψ] with y hyA
        have hpw := hpw_lim l x y
        have hφ_coe : ((φ x).toReal : EReal) = φ x :=
          EReal.coe_toReal (hφ_in x hxA).1 (hφ_bot x)
        have hψ_coe : ((ψ y).toReal : EReal) = ψ y :=
          EReal.coe_toReal (hψ_in y hyA).1 (hψ_bot y)
        rw [← hφ_coe, ← hψ_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hpw
        exact (hc_nn l (x, y)).trans hpw
      have hD_eq_split : ∫ y, D l x y ∂(κ_l x) = ((φ x).toReal + χ_meas x) +
          (∫ y, ((ψ y).toReal - χ_ν_meas y) ∂(κ_l x)) + ∫ y, term3 y ∂(κ_l x) := by
        have hsplit : D l x = fun y ↦ ((φ x).toReal + χ_meas x + ((ψ y).toReal - χ_ν_meas y)) +
            (χ_ν_meas y - χ_meas x + θ l x * (y - x)) := by
          ext y; dsimp only [D]; ring
        have hadd2 := integral_add h12_int hterm3_θ_int
        have hadd1 := integral_add
          (f := fun _ : ℝ ↦ (φ x).toReal + χ_meas x)
          (g := fun y : ℝ ↦ (ψ y).toReal - χ_ν_meas y)
          (integrable_const ((φ x).toReal + χ_meas x)) hx_ψχ
        rw [hsplit]
        dsimp only
        rw [hadd2, hadd1, integral_const, hterm3_θ_eq]
        simp
      have hφχ_nn : 0 ≤ (φ x).toReal + χ_meas x := by
        have ht : Tendsto (fun n : ℕ ↦ f₁ n x) atTop (𝓝 ((φ x).toReal + χ_meas x)) := by
          refine (hφ_in x hxA).2.add ?_
          dsimp only [χ_meas]; simp only [hxA, ↓reduceIte]; exact hχ_tend_I x hxI
        exact ge_of_tendsto' ht (fun n ↦ hf₁_nn n x)
      have hψχ_nn : 0 ≤ᵐ[κ_l x] fun y : ℝ ↦ (ψ y).toReal - χ_ν_meas y := by
        filter_upwards [hx_Aψ] with y hyA
        have ht : Tendsto (fun n : ℕ ↦ f₂ n y) atTop (𝓝 ((ψ y).toReal - χ_ν_meas y)) := by
          refine (hψ_in y hyA).2.sub ?_
          dsimp only [χ_ν_meas]; simp only [hyA, ↓reduceIte]; exact hχ_tend_Aψ y hyA
        exact ge_of_tendsto' ht (fun n ↦ hf₂_nn n y)
      rw [← ofReal_integral_eq_lintegral_ofReal hD_int_x hD_nn_x, hD_eq_split,
        ENNReal.ofReal_add (add_nonneg hφχ_nn (integral_nonneg_of_ae hψχ_nn))
          (integral_nonneg_of_ae hterm3_nn),
        ENNReal.ofReal_add hφχ_nn (integral_nonneg_of_ae hψχ_nn),
        ofReal_integral_eq_lintegral_ofReal hx_ψχ hψχ_nn,
        ofReal_integral_eq_lintegral_ofReal hterm3_int hterm3_nn]
      exact add_le_add le_rfl hterm3_lint
    calc ∫⁻ p, ENNReal.ofReal (D l p.1 p.2) ∂(γ l)
        = ∫⁻ x, (∫⁻ y, ENNReal.ofReal (D l x y) ∂(κ_l x)) ∂μ_l := by
          rw [← hcomp_l]
          exact Measure.lintegral_compProd
            (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (D l p.1 p.2))
            (ENNReal.measurable_ofReal.comp (hD_m l))
      _ ≤ ∫⁻ x, (ENNReal.ofReal ((φ x).toReal + χ_meas x) +
            (∫⁻ y, ENNReal.ofReal ((ψ y).toReal - χ_ν_meas y) ∂(κ_l x)) +
            Filter.liminf (fun n : ℕ ↦ Gₙ_enn n x) atTop) ∂μ_l :=
          lintegral_mono_ae hpointwise_x
      _ = (∫⁻ x, ENNReal.ofReal ((φ x).toReal + χ_meas x) ∂μ_l) +
            (∫⁻ x, (∫⁻ y, ENNReal.ofReal ((ψ y).toReal - χ_ν_meas y) ∂(κ_l x)) ∂μ_l) +
            (∫⁻ x, Filter.liminf (fun n : ℕ ↦ Gₙ_enn n x) atTop ∂μ_l) := by
          have hm1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((φ x).toReal + χ_meas x)) :=
            ENNReal.measurable_ofReal.comp (hφ_m.ereal_toReal.add hχ_meas_m)
          have hm2 : Measurable
              (fun x : ℝ ↦ ∫⁻ y, ENNReal.ofReal ((ψ y).toReal - χ_ν_meas y) ∂(κ_l x)) :=
            Measurable.lintegral_kernel_prod_right
              (ENNReal.measurable_ofReal.comp
                ((hψ_m.ereal_toReal.sub hχ_ν_meas_m).comp measurable_snd))
          rw [lintegral_add_left (f := fun x ↦
                ENNReal.ofReal ((φ x).toReal + χ_meas x) +
                  ∫⁻ y, ENNReal.ofReal ((ψ y).toReal - χ_ν_meas y) ∂(κ_l x)) (hm1.add hm2),
            lintegral_add_left (f := fun x ↦ ENNReal.ofReal ((φ x).toReal + χ_meas x)) hm1]
      _ = (∫⁻ x, ENNReal.ofReal ((φ x).toReal + χ_meas x) ∂μ_l) +
            (∫⁻ y, ENNReal.ofReal ((ψ y).toReal - χ_ν_meas y) ∂ν_l) +
            (∫⁻ x, Filter.liminf (fun n : ℕ ↦ Gₙ_enn n x) atTop ∂μ_l) := by
          congr 1; congr 1
          rw [← hbind_l]
          exact (Measure.lintegral_bind
            (f := fun y : ℝ ↦ ENNReal.ofReal ((ψ y).toReal - χ_ν_meas y))
            (Kernel.aemeasurable _)
            (ENNReal.measurable_ofReal.comp
              (hψ_m.ereal_toReal.sub hχ_ν_meas_m)).aemeasurable).symm
      _ ≤ Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (∫ x, f₁ n x ∂μ_l)) atTop +
            Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (∫ y, f₂ n y ∂ν_l)) atTop +
            Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal
              (∫ p, (χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) ∂(γ l))) atTop :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ ≤ Filter.liminf (fun n : ℕ ↦
            ENNReal.ofReal ((∫ x, φₙ n x ∂μ_l) + (∫ y, ψₙ n y ∂ν_l))) atTop := by
          have h123 := liminf_add_three_le_liminf_add
            (fun n : ℕ ↦ ENNReal.ofReal (∫ x, f₁ n x ∂μ_l))
            (fun n : ℕ ↦ ENNReal.ofReal (∫ y, f₂ n y ∂ν_l))
            (fun n : ℕ ↦ ENNReal.ofReal
              (∫ p, (χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) ∂(γ l)))
          have heq_seq :
              (fun n : ℕ ↦
                ENNReal.ofReal (∫ x, f₁ n x ∂μ_l) + ENNReal.ofReal (∫ y, f₂ n y ∂ν_l) +
                  ENNReal.ofReal (∫ p, (χₙ n p.2 - χₙ n p.1 + θₙ n l p.1 * (p.2 - p.1)) ∂(γ l))) =
              fun n : ℕ ↦ ENNReal.ofReal ((∫ x, φₙ n x ∂μ_l) + (∫ y, ψₙ n y ∂ν_l)) :=
            funext fun n ↦ by
              have h1 : 0 ≤ ∫ x, f₁ n x ∂μ_l := integral_nonneg (hf₁_nn n)
              have h2 : 0 ≤ ∫ y, f₂ n y ∂ν_l := integral_nonneg (hf₂_nn n)
              have h3 := hGₙ_int_nn n
              rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3,
                hsplit_int_eq n]
          exact h123.trans_eq (congrArg (fun s ↦ Filter.liminf s atTop) heq_seq)
  have hsum_D_le : ∑ l : Fin L, ∫⁻ p, ENNReal.ofReal (D l p.1 p.2) ∂(γ l) ≤
      ENNReal.ofReal (relaxedPrimalValue c μ ν) := by
    have h1 : ∑ l : Fin L, ∫⁻ p, ENNReal.ofReal (D l p.1 p.2) ∂(γ l) ≤
        ∑ l : Fin L, Filter.liminf (fun n : ℕ ↦
          ENNReal.ofReal ((∫ x, φₙ n x ∂(γ l).fst) + (∫ y, ψₙ n y ∂(γ l).snd))) atTop :=
      Finset.sum_le_sum fun l _ ↦ hbound_l l
    have h2 : ∑ l : Fin L, Filter.liminf (fun n : ℕ ↦
          ENNReal.ofReal ((∫ x, φₙ n x ∂(γ l).fst) + (∫ y, ψₙ n y ∂(γ l).snd))) atTop ≤
        Filter.liminf (fun n : ℕ ↦ ∑ l : Fin L,
          ENNReal.ofReal ((∫ x, φₙ n x ∂(γ l).fst) + (∫ y, ψₙ n y ∂(γ l).snd))) atTop :=
      ENNReal.sum_liminf_le_liminf_sum Finset.univ _
    have hsum_eq : ∀ n : ℕ,
        ∑ l : Fin L, ENNReal.ofReal ((∫ x, φₙ n x ∂(γ l).fst) + (∫ y, ψₙ n y ∂(γ l).snd)) =
          ENNReal.ofReal ((∫ x, φₙ n x ∂μ) + (∫ y, ψₙ n y ∂ν)) := fun n ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hsum_nn_k l n), Finset.sum_add_distrib,
        ← integral_finsetSum_measure (fun l _ ↦ hφₙ_int_l l n),
        ← integral_finsetSum_measure (fun l _ ↦ hψₙ_int_l l n),
        hopt_u.1.fst_sum_eq, hopt_u.1.snd_sum_eq]
    have h3 : Filter.liminf (fun n : ℕ ↦
          ENNReal.ofReal ((∫ x, φₙ n x ∂μ) + (∫ y, ψₙ n y ∂ν))) atTop ≤
        Filter.liminf (fun n : ℕ ↦
          ENNReal.ofReal (relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1))) atTop :=
      Filter.liminf_le_liminf
        (Filter.Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hminₙ n))
    have h4 : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal (relaxedPrimalValue c μ ν))) := by
      refine ENNReal.tendsto_ofReal ?_
      simpa using (tendsto_const_nhds (x := relaxedPrimalValue c μ ν)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine (h1.trans h2).trans ?_
    simp_rw [hsum_eq]
    exact h3.trans_eq h4.liminf_eq
  have hc_le_D_ae : ∀ l : Fin L, ∀ᵐ p ∂(γ l), c l p ≤ D l p.1 p.2 := by
    intro l
    have hp1 : ∀ᵐ p ∂(γ l), p.1 ∈ A_φ := by
      rw [ae_iff]
      have hpre : {p : ℝ × ℝ | ¬ p.1 ∈ A_φ} = Prod.fst ⁻¹' A_φᶜ := rfl
      rw [hpre, ← Measure.fst_apply hA_φ_m.compl]
      exact nonpos_iff_eq_zero.mp ((hopt_u.1.fst_le l _).trans_eq hA_φ_null)
    have hp2 : ∀ᵐ p ∂(γ l), p.2 ∈ A_ψ := by
      rw [ae_iff]
      have hpre : {p : ℝ × ℝ | ¬ p.2 ∈ A_ψ} = Prod.snd ⁻¹' A_ψᶜ := rfl
      rw [hpre, ← Measure.snd_apply hA_ψ_m.compl]
      exact nonpos_iff_eq_zero.mp ((hopt_u.1.snd_le l _).trans_eq hA_ψ_null)
    filter_upwards [hp1, hp2] with p h1 h2
    have hpw := hpw_lim l p.1 p.2
    have hφ_coe : ((φ p.1).toReal : EReal) = φ p.1 := EReal.coe_toReal (hφ_in p.1 h1).1 (hφ_bot p.1)
    have hψ_coe : ((ψ p.2).toReal : EReal) = ψ p.2 := EReal.coe_toReal (hψ_in p.2 h2).1 (hψ_bot p.2)
    rw [← hφ_coe, ← hψ_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hpw
    exact hpw
  have hc_lint_le : ∀ l : Fin L,
      ∫⁻ p, ENNReal.ofReal (c l p) ∂(γ l) ≤ ∫⁻ p, ENNReal.ofReal (D l p.1 p.2) ∂(γ l) := fun l ↦
    lintegral_mono_ae ((hc_le_D_ae l).mono fun p hp ↦ ENNReal.ofReal_le_ofReal hp)
  have hsum_c_eq : ∑ l : Fin L, ∫⁻ p, ENNReal.ofReal (c l p) ∂(γ l) =
      ENNReal.ofReal (relaxedPrimalValue c μ ν) := by
    have hcl_eq : ∀ l : Fin L,
        ∫⁻ p, ENNReal.ofReal (c l p) ∂(γ l) = ENNReal.ofReal (∫ p, c l p ∂(γ l)) := fun l ↦
      (ofReal_integral_eq_lintegral_ofReal (hopt_u.1.integrable_of_exists_dom hc hdom l)
        (ae_of_all _ (hc_nn l))).symm
    simp_rw [hcl_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ integral_nonneg (fun p ↦ hc_nn l p)),
      ← relaxedPrimalPayoff_apply, hopt_u.2]
  have hterm_eq : ∀ l : Fin L,
      ∫⁻ p, ENNReal.ofReal (c l p) ∂(γ l) = ∫⁻ p, ENNReal.ofReal (D l p.1 p.2) ∂(γ l) := by
    intro l
    refine le_antisymm (hc_lint_le l) ?_
    by_contra! hlt
    have hsum_lt : ∑ k : Fin L, ∫⁻ p, ENNReal.ofReal (c k p) ∂(γ k) <
        ∑ k : Fin L, ∫⁻ p, ENNReal.ofReal (D k p.1 p.2) ∂(γ k) := by
      rw [← Finset.add_sum_erase Finset.univ (fun k : Fin L ↦
            ∫⁻ p, ENNReal.ofReal (c k p) ∂(γ k)) (Finset.mem_univ l),
          ← Finset.add_sum_erase Finset.univ (fun k : Fin L ↦
            ∫⁻ p, ENNReal.ofReal (D k p.1 p.2) ∂(γ k)) (Finset.mem_univ l)]
      have hrest_lt_top : ∑ k ∈ Finset.univ.erase l, ∫⁻ p, ENNReal.ofReal (c k p) ∂(γ k) < ⊤ := by
        have hle : ∑ k ∈ Finset.univ.erase l, ∫⁻ p, ENNReal.ofReal (c k p) ∂(γ k) ≤
            ∑ k : Fin L, ∫⁻ p, ENNReal.ofReal (c k p) ∂(γ k) :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset l Finset.univ)
        exact (hle.trans_eq hsum_c_eq).trans_lt ENNReal.ofReal_lt_top
      exact ENNReal.add_lt_add_of_lt_of_le hrest_lt_top.ne hlt
        (Finset.sum_le_sum fun k _ ↦ hc_lint_le k)
    rw [hsum_c_eq] at hsum_lt
    exact not_lt_of_ge hsum_D_le hsum_lt
  intro l
  let Δ : ℝ × ℝ → ℝ := fun p ↦ D l p.1 p.2 - c l p
  have hΔ_m : Measurable Δ := (hD_m l).sub (hc l).measurable
  have hadd_lint : (∫⁻ p, ENNReal.ofReal (c l p) ∂(γ l)) + ∫⁻ p, ENNReal.ofReal (Δ p) ∂(γ l) =
      ∫⁻ p, ENNReal.ofReal (D l p.1 p.2) ∂(γ l) := by
    rw [← lintegral_add_left (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (c l p))
      (ENNReal.measurable_ofReal.comp (hc l).measurable)]
    refine lintegral_congr_ae ((hc_le_D_ae l).mono fun p hp ↦ ?_)
    dsimp only [Δ]
    rw [← ENNReal.ofReal_add (hc_nn l p) (sub_nonneg.mpr hp), add_sub_cancel]
  have hc_lt_top : ∫⁻ p, ENNReal.ofReal (c l p) ∂(γ l) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hopt_u.1.integrable_of_exists_dom hc hdom l)
      (ae_of_all _ (hc_nn l))]
    exact ENNReal.ofReal_lt_top
  have hΔ_zero : ∫⁻ p, ENNReal.ofReal (Δ p) ∂(γ l) = 0 := by
    rw [← hterm_eq l] at hadd_lint
    have h0 : (∫⁻ p, ENNReal.ofReal (c l p) ∂(γ l)) + ∫⁻ p, ENNReal.ofReal (Δ p) ∂(γ l) =
        (∫⁻ p, ENNReal.ofReal (c l p) ∂(γ l)) + 0 := by
      rw [add_zero, hadd_lint]
    exact WithTop.add_left_cancel hc_lt_top.ne h0
  have hae_Δ : ∀ᵐ p ∂(γ l), ENNReal.ofReal (Δ p) = 0 :=
    (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hΔ_m)).mp hΔ_zero
  have hp1 : ∀ᵐ p ∂(γ l), p.1 ∈ A_φ := by
    rw [ae_iff]
    have hpre : {p : ℝ × ℝ | ¬ p.1 ∈ A_φ} = Prod.fst ⁻¹' A_φᶜ := rfl
    rw [hpre, ← Measure.fst_apply hA_φ_m.compl]
    exact nonpos_iff_eq_zero.mp ((hopt_u.1.fst_le l _).trans_eq hA_φ_null)
  have hp2 : ∀ᵐ p ∂(γ l), p.2 ∈ A_ψ := by
    rw [ae_iff]
    have hpre : {p : ℝ × ℝ | ¬ p.2 ∈ A_ψ} = Prod.snd ⁻¹' A_ψᶜ := rfl
    rw [hpre, ← Measure.snd_apply hA_ψ_m.compl]
    exact nonpos_iff_eq_zero.mp ((hopt_u.1.snd_le l _).trans_eq hA_ψ_null)
  filter_upwards [hc_le_D_ae l, hae_Δ, hp1, hp2] with p hle h0 h1 h2
  have hΔ_le : Δ p ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
  have heq_real : c l p = D l p.1 p.2 := by dsimp only [Δ] at hΔ_le; linarith
  have hφ_coe : ((φ p.1).toReal : EReal) = φ p.1 := EReal.coe_toReal (hφ_in p.1 h1).1 (hφ_bot p.1)
  have hψ_coe : ((ψ p.2).toReal : EReal) = ψ p.2 := EReal.coe_toReal (hψ_in p.2 h2).1 (hψ_bot p.2)
  rw [heq_real]
  dsimp only [D]
  rw [EReal.coe_add, EReal.coe_add, hφ_coe, hψ_coe]

/-- **Vectorial dual attainment** (Proposition 2.2): under `[A']` and
`IsIrreducibleConvexOrder μ ν`, there exists an extended measurable dual optimizer `(φ, ψ, θ)`
satisfying `c l (x, y) ≤ φ x + ψ y + θ l x * (y - x)` everywhere on `ℝ²`, and equality `(γ l)`-a.e.
for every `l : Fin L` and every relaxed primal optimizer `γ`. -/
theorem exists_isExtendedRelaxedDualOptimizer_of_isIrreducibleConvexOrder {L : ℕ}
    (c : Fin L → ℝ × ℝ → ℝ) {μ ν : Measure ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (h_irr : IsIrreducibleConvexOrder μ ν)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y) :
    ∃ (φ ψ : ℝ → EReal) (θ : Fin L → ℝ → ℝ), IsExtendedRelaxedDualOptimizer c μ ν φ ψ θ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · exact ⟨0, 0, Fin.elim0, measurable_const, fun _ ↦ EReal.coe_ne_bot _,
      ae_of_all _ fun _ ↦ EReal.coe_ne_top _, measurable_const, fun _ ↦ EReal.coe_ne_bot _,
      ae_of_all _ fun _ ↦ EReal.coe_ne_top _, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l,
      fun _ _ l ↦ Fin.elim0 l⟩
  · have : NeZero L := ⟨Nat.ne_of_gt hL_pos⟩
    have : IsProbabilityMeasure μ := h_irr.isProbabilityMeasure_left
    have : IsProbabilityMeasure ν := h_irr.isProbabilityMeasure_right
    obtain ⟨v₀, w₀, hv₀_c, hw₀_c, hv₀_i, hw₀_i, hdom₀⟩ := hdom
    let v : ℝ → ℝ := fun x ↦ max (v₀ x) 0
    let w : ℝ → ℝ := fun y ↦ max (w₀ y) 0
    have hv_c : Continuous v := hv₀_c.max continuous_const
    have hw_c : Continuous w := hw₀_c.max continuous_const
    have hv_i : Integrable v μ := hv₀_i.pos_part
    have hw_i : Integrable w ν := hw₀_i.pos_part
    have hv_nn : ∀ x : ℝ, 0 ≤ v x := fun x ↦ le_max_right _ _
    have hw_nn : ∀ y : ℝ, 0 ≤ w y := fun y ↦ le_max_right _ _
    have hdom_vw : ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y := fun x y ↦
      (hdom₀ x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    refine exists_isExtendedRelaxedDualOptimizer_of_add_marginals hc h_irr.convexOrder
      hv_c hw_c hv_i hw_i hdom_vw ?_
    let c₁ := addMarginalsCost c v w
    have hc₁_cont : ∀ l : Fin L, Continuous (c₁ l) := fun l ↦
      (((hc l).add (hv_c.comp continuous_fst)).add (hw_c.comp continuous_snd)).congr fun p ↦
        (addMarginalsCost_apply c v w l p).symm
    have hc₁_nn : ∀ (l : Fin L) (p : ℝ × ℝ), 0 ≤ c₁ l p := fun l p ↦ by
      have habs : |c l p| ≤ v p.1 + w p.2 :=
        (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)).trans
          (hdom_vw p.1 p.2)
      simp only [c₁, addMarginalsCost_apply]
      linarith [(abs_le.mp habs).1]
    have hdom₁ : ∃ v' w' : ℝ → ℝ, Continuous v' ∧ Continuous w' ∧
        Integrable v' μ ∧ Integrable w' ν ∧
        ∀ x y : ℝ, ∑ l : Fin L, |c₁ l (x, y)| ≤ v' x + w' y := by
      refine ⟨fun x ↦ (1 + (L : ℝ)) * v x, fun y ↦ (1 + (L : ℝ)) * w y,
        continuous_const.mul hv_c, continuous_const.mul hw_c,
        hv_i.const_mul _, hw_i.const_mul _, fun x y ↦ ?_⟩
      have hterm : ∀ l : Fin L, |c₁ l (x, y)| ≤ |c l (x, y)| + v x + w y := fun l ↦ by
        simp only [c₁, addMarginalsCost_apply]
        have hpos := hc₁_nn l (x, y)
        simp only [c₁, addMarginalsCost_apply] at hpos
        rw [abs_of_nonneg hpos]
        linarith [le_abs_self (c l (x, y))]
      calc ∑ l : Fin L, |c₁ l (x, y)|
          ≤ ∑ l : Fin L, (|c l (x, y)| + v x + w y) := Finset.sum_le_sum fun l _ ↦ hterm l
        _ = (∑ l : Fin L, |c l (x, y)|) + (L : ℝ) * v x + (L : ℝ) * w y := by
            simp [Finset.sum_add_distrib, add_assoc]
        _ ≤ (v x + w y) + (L : ℝ) * v x + (L : ℝ) * w y := by linarith [hdom_vw x y]
        _ = (1 + (L : ℝ)) * v x + (1 + (L : ℝ)) * w y := by ring
    obtain ⟨x₀, hx₀⟩ := h_irr.nonempty_potentialStrictSet
    obtain ⟨φ₀, ψ₀, θ₀, χ₀, hfeas₀, hmin₀, hχ₀_conv, hχ₀_x₀, hχ₀_nn, hφ₀_le, hψ₀_ge,
      hχ₀_intμ, hχ₀_intν, _, hχ₀_gap⟩ :=
      exists_gauge_normalized_minimizing_dual_seq x₀ hc₁_cont h_irr.convexOrder hc₁_nn hdom₁
    let C₁ : ℝ := max (relaxedPrimalValue c₁ μ ν + 1) 0
    have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
    obtain ⟨φ, ψ, θ, hlim⟩ := exists_hasDualApproximantLimits_of_isIrreducibleConvexOrder c₁ h_irr
      hc₁_cont hx₀ hC₁_nn hfeas₀ hmin₀ hχ₀_conv hχ₀_x₀ hχ₀_nn hφ₀_le hψ₀_ge hχ₀_intμ hχ₀_intν
      (fun n ↦ (hχ₀_gap n).trans (le_max_left _ _))
    rcases hasDualApproximantLimits_iff.mp hlim with
      ⟨_, _, _, _, _, _, A_φ, A_ψ, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _,
        hA_φ_m, _, hA_φ_null, hA_ψ_m, hA_ψ_null,
        hφ_m, hφ_bot, _, hφ_in, hψ_m, hψ_bot, _, hψ_in,
        _, _, _, _, _, _, _, _, _, hθ_m, hpw_lim⟩
    have hsubφ : {x : ℝ | ¬ φ x ≠ ⊤} ⊆ A_φᶜ := fun x hx hmem ↦ hx (hφ_in x hmem).1
    have hφ_top_ae : ∀ᵐ x ∂μ, φ x ≠ ⊤ :=
      ae_iff.mpr (measure_mono_null hsubφ hA_φ_null)
    have hsubψ : {y : ℝ | ¬ ψ y ≠ ⊤} ⊆ A_ψᶜ := fun y hy hmem ↦ hy (hψ_in y hmem).1
    have hψ_top_ae : ∀ᵐ y ∂ν, ψ y ≠ ⊤ :=
      ae_iff.mpr (measure_mono_null hsubψ hA_ψ_null)
    exact ⟨φ, ψ, θ, hφ_m, hφ_bot, hφ_top_ae, hψ_m, hψ_bot, hψ_top_ae, hθ_m, hpw_lim,
      fun γ hopt l ↦ hasDualApproximantLimits_eq_ae_of_optimizer hc₁_cont h_irr hc₁_nn hdom₁
        hlim hopt l⟩

end Papers.arxiv_2310_14473
