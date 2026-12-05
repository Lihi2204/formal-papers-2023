module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.HopfLyapunov
public import Papers.arxiv_2312_03962.RadialConcentration
public import Papers.arxiv_2312_03962.SmallNoiseAdjoint

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Uniform Adjoint Bounds and Exponential Small-Noise Concentration

This module establishes the two uniform analytical ingredients for the small-noise (`μ > 0`)
asymptotic expansion of `Papers.«arxiv-2312.03962».hopfLyapunov` in Baxendale (`arXiv:2312.03962`,
Section 9):

1. **Uniform `C²` adjoint bounds away from `ψ_*`**: proves uniform bounds on `hopfSmallNoiseF1` and
   `hopfSmallNoiseF2` together with their first and second radial and angular partial derivatives on
   compact annuli `[r₁, r₂]` separated by geodesic distance `≥ ε` from `hopfUnstablePsi a b` across
   `b ∈ [0, k]`.
2. **Exponential small-noise concentration away from `r ∉ [s₁, s₂]` and `ψ_*`**: using the globally
   smooth `π`-periodic test profile `H_{b, σ}(ψ) = exp(-γ sin²(ψ - ψ_*) / σ²)`, exact trigonometric
   factorization at `ψ_*`, and stationary generator annihilation, establishes `O(exp(-c₂ / σ²))`
   decay of `∫_{M₀ᶜ} (1 + r²) dν̃_{(μ, a, b, σ)}`.

## Main declarations

* `Papers.«arxiv-2312.03962».exists_uniform_bound_hopfSmallNoiseAdjoint`: uniform `C²` bounds on
  `hopfSmallNoiseF1` and `hopfSmallNoiseF2` away from `hopfUnstablePsi a b` across `0 ≤ b ≤ k`.
* `Papers.«arxiv-2312.03962».cos_mul_b_cos_add_a_sin_shift` : exact angular drift factorization
  relative to
  `hopfUnstablePsi a b`.
* `Papers.«arxiv-2312.03962».exists_exp_decay_setIntegral_compl_M0` : exponential small-noise
  concentration
  `∫_{M₀ᶜ} (1 + r²) dν̃ ≤ c₁ exp(-c₂ / σ²)` outside `M₀ = [s₁, s₂] × {d(ψ, ψ_*) ≥ δ}`.

## Source correspondence

* Section 9 (`\label{sec sigma0 proof}`), Lemma `\ref{lem unif}` ↔
  `Papers.«arxiv-2312.03962».exists_uniform_bound_hopfSmallNoiseAdjoint`.
* Section 9 (`\label{sec sigma0 proof}`), Lemma `\ref{lem nu U}`, equations `\eqref{claim}`,
  `\eqref{claim2}` , `\eqref{nu psi ineq}` ↔
  `Papers.«arxiv-2312.03962».cos_mul_b_cos_add_a_sin_shift` ,
  `Papers.«arxiv-2312.03962».exists_exp_decay_setIntegral_compl_M0`.

## Formalization notes

* In `StocHopf_Bax.tex` line 1523 (proof of Lemma `\ref{lem nu U}`), `|g''(\psi)|` is written as
  `|-2(b \sin 2\psi + a \sin 2\psi)|` instead of `|-2(b \cos 2\psi + a \sin 2\psi)|`; the bound
  `\le 2\sqrt{a^2 + b^2}` and Lemma `\ref{lem nu U}` itself are unaffected, and our proof uses the
  exact trigonometric identity `Papers.«arxiv-2312.03962».cos_mul_b_cos_add_a_sin_shift` with
  `f(\varphi) = \sin^2\varphi`.
* In `StocHopf_Bax.tex` line 1571 (proof of Lemma `\ref{lem nu U}`), `\sqrt{c_2/\gamma}` is a
  typographical slip for `\sqrt{c_4/\gamma}` (matching `c_4 - \gamma \delta^2` in line 1578).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Uniform `C²` bounds on `hopfSmallNoiseF1` and `hopfSmallNoiseF2` away from `ψ_*` -/

private def paramR (g : ℝ × (ℝ × ℝ) → ℝ) (x : ℝ × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ g x (0, (1, 0))

private def paramTheta (g : ℝ × (ℝ × ℝ) → ℝ) (x : ℝ × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ g x (0, (0, 1))

private lemma contDiffOn_paramDir {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U)
    {m n : WithTop ℕ∞} {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ n g U) (hmn : m + 1 ≤ n)
    (v : ℝ × (ℝ × ℝ)) :
    ContDiffOn ℝ m (fun x ↦ fderiv ℝ g x v) U := by
  have hdf := hg.fderivWithin hU.uniqueDiffOn hmn
  refine ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hdf).congr fun x hx ↦ ?_
  dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
  rw [fderivWithin_of_isOpen hU hx]

private lemma partial_eq_param_of_contDiffOn_one {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U)
    (hU_pos : ∀ x ∈ U, 0 < x.2.1)
    {F : ℝ → Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} {g : ℝ × (ℝ × ℝ) → ℝ}
    (hg : ContDiffOn ℝ 1 g U)
    (hFg : ∀ (b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ),
      (b, (r.1, θ)) ∈ U → F b (r, (θ : AddCircle Real.pi)) = g (b, (r.1, θ)))
    {b : ℝ} {r : Set.Ioi (0 : ℝ)} {θ : ℝ} (hx : (b, (r.1, θ)) ∈ U) :
    partialR (F b) (r, (θ : AddCircle Real.pi)) = paramR g (b, (r.1, θ)) ∧
    partialPsi (F b) (r, (θ : AddCircle Real.pi)) = paramTheta g (b, (r.1, θ)) := by
  have hd : DifferentiableAt ℝ g (b, (r.1, θ)) :=
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  constructor
  · rw [partialR_def]
    let lineR : ℝ → ℝ × (ℝ × ℝ) := fun s ↦ (b, (s, θ))
    have hcontR : Continuous lineR :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hevR : (fun s : ℝ ↦ if hs : 0 < s then F b (⟨s, hs⟩, (θ : AddCircle Real.pi)) else 0)
        =ᶠ[𝓝 r.1] (g ∘ lineR) := by
      filter_upwards [(hU.preimage hcontR).mem_nhds hx] with s hsU
      have hs : 0 < s := hU_pos (lineR s) hsU
      rw [dite_eq_left_of_eq_true (eq_true hs)]
      exact hFg b ⟨s, hs⟩ θ hsU
    have hlineR : HasDerivAt lineR (0, (1, 0)) r.1 :=
      (hasDerivAt_const r.1 b).prodMk ((hasDerivAt_id r.1).prodMk (hasDerivAt_const r.1 θ))
    rw [hevR.deriv_eq, (hd.hasFDerivAt.comp_hasDerivAt r.1 hlineR).deriv]
    rfl
  · rw [partialPsi_mk]
    let lineT : ℝ → ℝ × (ℝ × ℝ) := fun φ ↦ (b, (r.1, φ))
    have hcontT : Continuous lineT :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hevT : (fun φ : ℝ ↦ F b (r, (φ : AddCircle Real.pi))) =ᶠ[𝓝 θ] (g ∘ lineT) := by
      filter_upwards [(hU.preimage hcontT).mem_nhds hx] with φ hφU
      exact hFg b r φ hφU
    have hlineT : HasDerivAt lineT (0, (0, 1)) θ :=
      (hasDerivAt_const θ b).prodMk ((hasDerivAt_const θ r.1).prodMk (hasDerivAt_id θ))
    rw [hevT.deriv_eq, (hd.hasFDerivAt.comp_hasDerivAt θ hlineT).deriv]
    rfl

private lemma exists_rep_mem_Icc_pi (ψ : AddCircle Real.pi) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, (θ : AddCircle Real.pi) = ψ := by
  induction ψ using Quotient.inductionOn' with
  | h θ₀ =>
    let m : ℤ := ⌊θ₀ / Real.pi⌋
    let θ : ℝ := θ₀ - m * Real.pi
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlo : 0 ≤ θ := by
      have hm : (m : ℝ) ≤ θ₀ / Real.pi := Int.floor_le (θ₀ / Real.pi)
      have hmul := mul_le_mul_of_nonneg_right hm hpi.le
      rw [div_mul_cancel₀ θ₀ hpi.ne'] at hmul
      dsimp only [θ]; linarith
    have hhi : θ ≤ Real.pi := by
      have hm : θ₀ / Real.pi < (m : ℝ) + 1 := Int.lt_floor_add_one (θ₀ / Real.pi)
      have hmul := mul_lt_mul_of_pos_right hm hpi
      rw [div_mul_cancel₀ θ₀ hpi.ne'] at hmul
      dsimp only [θ]; linarith
    refine ⟨θ, ⟨hlo, hhi⟩, ?_⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨m, by dsimp only [θ]; rw [zsmul_eq_mul]; ring⟩

private lemma exists_bound_c2_of_contDiffOn {a r₁ ε : ℝ} (k r₂ : ℝ)
    (ha : 0 < a) (hr₁ : 0 < r₁) (hε : 0 < ε)
    {F : ℝ → Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} {g : ℝ × (ℝ × ℝ) → ℝ}
    (hg : ContDiffOn ℝ 2 g
      {x : ℝ × (ℝ × ℝ) | 0 < x.2.1 ∧ x.1 * Real.cos x.2.2 + a * Real.sin x.2.2 ≠ 0})
    (hFg : ∀ (b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ),
      0 < r.1 ∧ b * Real.cos θ + a * Real.sin θ ≠ 0 →
      F b (r, (θ : AddCircle Real.pi)) = g (b, (r.1, θ))) :
    ∃ K > 0, ∀ b : ℝ, 0 ≤ b → b ≤ k → ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi,
      r₁ ≤ p.1.1 → p.1.1 ≤ r₂ → ε ≤ dist p.2 (hopfUnstablePsi a b) →
      |F b p| ≤ K ∧ |partialR (F b) p| ≤ K ∧ |partialRR (F b) p| ≤ K ∧
      |partialPsi (F b) p| ≤ K ∧ |partialPsiPsi (F b) p| ≤ K := by
  let U : Set (ℝ × (ℝ × ℝ)) :=
    {x | 0 < x.2.1 ∧ x.1 * Real.cos x.2.2 + a * Real.sin x.2.2 ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_Ioi.preimage (continuous_fst.comp continuous_snd)).inter
      (isOpen_ne.preimage <|
        (continuous_fst.mul (Real.continuous_cos.comp (continuous_snd.comp continuous_snd))).add
          (continuous_const.mul (Real.continuous_sin.comp (continuous_snd.comp continuous_snd))))
  have hU_pos : ∀ x ∈ U, 0 < x.2.1 := fun _ hx ↦ hx.1
  have hg1 : ContDiffOn ℝ 1 g U := hg.of_le (by norm_num)
  have hdR1 : ContDiffOn ℝ 1 (paramR g) U :=
    contDiffOn_paramDir hU_open hg (by norm_num) (0, (1, 0))
  have hdT1 : ContDiffOn ℝ 1 (paramTheta g) U :=
    contDiffOn_paramDir hU_open hg (by norm_num) (0, (0, 1))
  have hdRR0 : ContDiffOn ℝ 0 (paramR (paramR g)) U :=
    contDiffOn_paramDir hU_open hdR1 (by norm_num) (0, (1, 0))
  have hdTT0 : ContDiffOn ℝ 0 (paramTheta (paramTheta g)) U :=
    contDiffOn_paramDir hU_open hdT1 (by norm_num) (0, (0, 1))
  have hF1 : ∀ (b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ), (b, (r.1, θ)) ∈ U →
      partialR (F b) (r, (θ : AddCircle Real.pi)) = paramR g (b, (r.1, θ)) ∧
      partialPsi (F b) (r, (θ : AddCircle Real.pi)) = paramTheta g (b, (r.1, θ)) :=
    fun _ _ _ hx ↦ partial_eq_param_of_contDiffOn_one hU_open hU_pos hg1 hFg hx
  have hF2R : ∀ (b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ), (b, (r.1, θ)) ∈ U →
      partialRR (F b) (r, (θ : AddCircle Real.pi)) = paramR (paramR g) (b, (r.1, θ)) :=
    fun b r θ hx ↦ (partial_eq_param_of_contDiffOn_one hU_open hU_pos hdR1
      (fun b' r' θ' hx' ↦ (hF1 b' r' θ' hx').1) hx).1
  have hF2T : ∀ (b : ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ), (b, (r.1, θ)) ∈ U →
      partialPsiPsi (F b) (r, (θ : AddCircle Real.pi)) =
        paramTheta (paramTheta g) (b, (r.1, θ)) :=
    fun b r θ hx ↦ (partial_eq_param_of_contDiffOn_one hU_open hU_pos hdT1
      (fun b' r' θ' hx' ↦ (hF1 b' r' θ' hx').2) hx).2
  let M_fn : ℝ × (ℝ × ℝ) → ℝ := fun x ↦
    max |g x| (max |paramR g x|
      (max |paramR (paramR g) x| (max |paramTheta g x| |paramTheta (paramTheta g) x|)))
  have hM_cont : ContinuousOn M_fn U :=
    (continuous_abs.comp_continuousOn hg.continuousOn).sup <|
      (continuous_abs.comp_continuousOn hdR1.continuousOn).sup <|
        (continuous_abs.comp_continuousOn hdRR0.continuousOn).sup <|
          (continuous_abs.comp_continuousOn hdT1.continuousOn).sup
            (continuous_abs.comp_continuousOn hdTT0.continuousOn)
  let box : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc 0 k ×ˢ (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 Real.pi)
  have hdist_cont : Continuous (fun x : ℝ × (ℝ × ℝ) ↦
      dist (x.2.2 : AddCircle Real.pi) (hopfUnstablePsi a x.1)) := by
    have h1 : Continuous (fun x : ℝ × (ℝ × ℝ) ↦ (x.2.2 : AddCircle Real.pi)) :=
      QuotientAddGroup.continuous_mk.comp (continuous_snd.comp continuous_snd)
    have h2 : Continuous (fun x : ℝ × (ℝ × ℝ) ↦ hopfUnstablePsi a x.1) := by
      have heq : (fun x : ℝ × (ℝ × ℝ) ↦ hopfUnstablePsi a x.1) =
          fun x ↦ ((Real.arctan (-x.1 / a) : ℝ) : AddCircle Real.pi) :=
        funext fun x ↦ hopfUnstablePsi_def a x.1
      rw [heq]
      exact QuotientAddGroup.continuous_mk.comp
        (Real.continuous_arctan.comp (continuous_fst.neg.div_const a))
    exact h1.dist h2
  let C : Set (ℝ × (ℝ × ℝ)) :=
    box ∩ {x | ε ≤ dist (x.2.2 : AddCircle Real.pi) (hopfUnstablePsi a x.1)}
  have hC_comp : IsCompact C :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le continuous_const hdist_cont)
  have hCU : C ⊆ U := fun x ⟨⟨_, ⟨hxr₁, _⟩, _⟩, hx_dist⟩ ↦ by
    refine ⟨lt_of_lt_of_le hr₁ hxr₁, (b_cos_add_a_sin_ne_zero_iff ha x.1 x.2.2).mpr ?_⟩
    intro heq
    change ε ≤ dist (x.2.2 : AddCircle Real.pi) (hopfUnstablePsi a x.1) at hx_dist
    rw [heq, dist_self] at hx_dist
    linarith
  obtain ⟨B, hB⟩ := hC_comp.exists_bound_of_continuousOn (hM_cont.mono hCU)
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1),
    fun b hb0 hbk ⟨r, ψ⟩ hrr₁ hrr₂ hdist ↦ ?_⟩
  obtain ⟨θ, hθ_Icc, rfl⟩ := exists_rep_mem_Icc_pi ψ
  have hxC : (b, (r.1, θ)) ∈ C := ⟨⟨⟨hb0, hbk⟩, ⟨hrr₁, hrr₂⟩, hθ_Icc⟩, hdist⟩
  have hxU : (b, (r.1, θ)) ∈ U := hCU hxC
  have hMx : M_fn (b, (r.1, θ)) ≤ max B 1 := by
    have hnorm := hB (b, (r.1, θ)) hxC
    rw [Real.norm_eq_abs] at hnorm
    exact (le_abs_self _).trans (hnorm.trans (le_max_left B 1))
  rw [hFg b r θ hxU, (hF1 b r θ hxU).1, hF2R b r θ hxU, (hF1 b r θ hxU).2, hF2T b r θ hxU]
  refine ⟨(le_max_left _ _).trans hMx, ?_, ?_, ?_, ?_⟩
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hMx
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hMx
  · exact ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hMx
  · exact ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hMx

/-- Uniform `C²` bounds on the first and second small-noise adjoint functions
`hopfSmallNoiseF1 a b` and `hopfSmallNoiseF2 μ a b` across `0 ≤ b ≤ k`, `r₁ ≤ r ≤ r₂`, and
`ε ≤ dist ψ (hopfUnstablePsi a b)` whenever `0 < μ`, `0 < a`, `0 < r₁`, and `0 < ε`. -/
theorem exists_uniform_bound_hopfSmallNoiseAdjoint {μ a r₁ ε : ℝ} (k r₂ : ℝ)
    (hμ : 0 < μ) (ha : 0 < a) (hr₁ : 0 < r₁) (hε : 0 < ε) :
    ∃ K > 0, ∀ b : ℝ, 0 ≤ b → b ≤ k → ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi,
      r₁ ≤ p.1.1 → p.1.1 ≤ r₂ → ε ≤ dist p.2 (hopfUnstablePsi a b) →
      |hopfSmallNoiseF1 a b p| ≤ K ∧
      |partialR (hopfSmallNoiseF1 a b) p| ≤ K ∧
      |partialRR (hopfSmallNoiseF1 a b) p| ≤ K ∧
      |partialPsi (hopfSmallNoiseF1 a b) p| ≤ K ∧
      |partialPsiPsi (hopfSmallNoiseF1 a b) p| ≤ K ∧
      |hopfSmallNoiseF2 μ a b p| ≤ K ∧
      |partialR (hopfSmallNoiseF2 μ a b) p| ≤ K ∧
      |partialRR (hopfSmallNoiseF2 μ a b) p| ≤ K ∧
      |partialPsi (hopfSmallNoiseF2 μ a b) p| ≤ K ∧
      |partialPsiPsi (hopfSmallNoiseF2 μ a b) p| ≤ K := by
  let U : Set (ℝ × (ℝ × ℝ)) :=
    {x | 0 < x.2.1 ∧ x.1 * Real.cos x.2.2 + a * Real.sin x.2.2 ≠ 0}
  have hr_cd : ContDiff ℝ 2 (fun x : ℝ × (ℝ × ℝ) ↦ x.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hθ_cd : ContDiff ℝ 2 (fun x : ℝ × (ℝ × ℝ) ↦ x.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hW_cd : ContDiff ℝ 2 (fun x : ℝ × (ℝ × ℝ) ↦ x.1 * Real.cos x.2.2 + a * Real.sin x.2.2) :=
    (contDiff_fst.mul (Real.contDiff_cos.comp hθ_cd)).add
      (contDiff_const.mul (Real.contDiff_sin.comp hθ_cd))
  let g₁ : ℝ × (ℝ × ℝ) → ℝ := fun x ↦
    Real.log x.2.1 - (1 / 2 : ℝ) * Real.log ((x.1 * Real.cos x.2.2 + a * Real.sin x.2.2) ^ 2)
  have hg₁ : ContDiffOn ℝ 2 g₁ U :=
    (ContDiffOn.log (s := U) hr_cd.contDiffOn fun _ hx ↦ hx.1.ne').sub
      (contDiffOn_const.mul (ContDiffOn.log (s := U) (hW_cd.pow 2).contDiffOn
        fun _ hx ↦ pow_ne_zero 2 hx.2))
  let g₂ : ℝ × (ℝ × ℝ) → ℝ := fun x ↦
    ((a ^ 2 + x.1 ^ 2) / (4 * μ ^ 2 * a ^ 2 * x.2.1 ^ 2)) *
      ((μ - a * x.2.1 ^ 2) -
        2 * μ * x.1 * (Real.cos x.2.2 / (x.1 * Real.cos x.2.2 + a * Real.sin x.2.2)) +
        μ ^ 2 * (a ^ 2 + x.1 ^ 2) *
          (Real.cos x.2.2 / (x.1 * Real.cos x.2.2 + a * Real.sin x.2.2)) ^ 2 *
          hopfRadialKernelI1 μ a x.2.1)
  have hC_cd : ContDiffOn ℝ 2
      (fun x : ℝ × (ℝ × ℝ) ↦ Real.cos x.2.2 / (x.1 * Real.cos x.2.2 + a * Real.sin x.2.2)) U :=
    (Real.contDiff_cos.comp hθ_cd).contDiffOn.div hW_cd.contDiffOn fun _ hx ↦ hx.2
  have hI1_cd : ContDiffOn ℝ 2 (fun x : ℝ × (ℝ × ℝ) ↦ hopfRadialKernelI1 μ a x.2.1) U :=
    ((contDiffOn_hopfRadialKernelI1 hμ ha).of_le (by simp)).comp hr_cd.contDiffOn fun _ hx ↦ hx.1
  have hpre_cd : ContDiffOn ℝ 2
      (fun x : ℝ × (ℝ × ℝ) ↦ (a ^ 2 + x.1 ^ 2) / (4 * μ ^ 2 * a ^ 2 * x.2.1 ^ 2)) U :=
    (contDiff_const.add (contDiff_fst.pow 2)).contDiffOn.div
      (contDiff_const.mul (hr_cd.pow 2)).contDiffOn
      fun _ hx ↦ mul_ne_zero (by positivity) (pow_ne_zero 2 hx.1.ne')
  have hg₂ : ContDiffOn ℝ 2 g₂ U :=
    hpre_cd.mul <|
      (((contDiffOn_const.sub (contDiffOn_const.mul (hr_cd.pow 2).contDiffOn)).sub
        ((contDiff_const.mul contDiff_fst).contDiffOn.mul hC_cd)).add
        (((contDiff_const.mul (contDiff_const.add (contDiff_fst.pow 2))).contDiffOn.mul
          (hC_cd.pow 2)).mul hI1_cd))
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_bound_c2_of_contDiffOn k r₂ ha hr₁ hε hg₁
    fun b r θ _ ↦ hopfSmallNoiseF1_mk a b r θ
  obtain ⟨K₂, _, hK₂⟩ := exists_bound_c2_of_contDiffOn k r₂ ha hr₁ hε hg₂
    fun b r θ _ ↦ hopfSmallNoiseF2_mk μ a b r θ
  refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁_pos (le_max_left K₁ K₂),
    fun b hb0 hbk p hrr₁ hrr₂ hdist ↦ ?_⟩
  obtain ⟨h11, h12, h13, h14, h15⟩ := hK₁ b hb0 hbk p hrr₁ hrr₂ hdist
  obtain ⟨h21, h22, h23, h24, h25⟩ := hK₂ b hb0 hbk p hrr₁ hrr₂ hdist
  exact ⟨h11.trans (le_max_left _ _), h12.trans (le_max_left _ _), h13.trans (le_max_left _ _),
    h14.trans (le_max_left _ _), h15.trans (le_max_left _ _), h21.trans (le_max_right _ _),
    h22.trans (le_max_right _ _), h23.trans (le_max_right _ _), h24.trans (le_max_right _ _),
    h25.trans (le_max_right _ _)⟩

/-! ### Part 2: Smooth radial/angular cutoffs and exponential small-noise concentration -/

private def radialBump (r₁ s₁ s₂ r₂ r : ℝ) : ℝ :=
  let a₁ := (2 * r₁ + s₁) / 3
  let b₁ := (r₁ + 2 * s₁) / 3
  let a₂ := (2 * s₂ + r₂) / 3
  let b₂ := (s₂ + 2 * r₂) / 3
  Real.smoothTransition ((r - a₁) / (b₁ - a₁)) * Real.smoothTransition ((b₂ - r) / (b₂ - a₂))

private lemma contDiff_radialBump (r₁ s₁ s₂ r₂ : ℝ) :
    ContDiff ℝ ∞ (radialBump r₁ s₁ s₂ r₂) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private lemma radialBump_bounds (r₁ s₁ s₂ r₂ r : ℝ) :
    0 ≤ radialBump r₁ s₁ s₂ r₂ r ∧ radialBump r₁ s₁ s₂ r₂ r ≤ 1 := by
  dsimp only [radialBump]
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    by nlinarith [Real.smoothTransition.nonneg ((r - (2 * r₁ + s₁) / 3) /
        ((r₁ + 2 * s₁) / 3 - (2 * r₁ + s₁) / 3)),
      Real.smoothTransition.le_one ((r - (2 * r₁ + s₁) / 3) /
        ((r₁ + 2 * s₁) / 3 - (2 * r₁ + s₁) / 3)),
      Real.smoothTransition.nonneg (((s₂ + 2 * r₂) / 3 - r) /
        ((s₂ + 2 * r₂) / 3 - (2 * s₂ + r₂) / 3)),
      Real.smoothTransition.le_one (((s₂ + 2 * r₂) / 3 - r) /
        ((s₂ + 2 * r₂) / 3 - (2 * s₂ + r₂) / 3))]⟩

private lemma radialBump_eventuallyEq_one {r₁ s₁ s₂ r₂ r : ℝ}
    (h1 : r₁ < s₁) (h2 : s₂ < r₂) (hr : r ∈ Set.Icc s₁ s₂) :
    radialBump r₁ s₁ s₂ r₂ =ᶠ[𝓝 r] fun _ ↦ 1 := by
  have hd1 : 0 < (r₁ + 2 * s₁) / 3 - (2 * r₁ + s₁) / 3 := by linarith
  have hd2 : 0 < (s₂ + 2 * r₂) / 3 - (2 * s₂ + r₂) / 3 := by linarith
  filter_upwards [Ioi_mem_nhds (show (r₁ + 2 * s₁) / 3 < r by linarith [hr.1]),
    Iio_mem_nhds (show r < (2 * s₂ + r₂) / 3 by linarith [hr.2])]
    with x (hx1 : (r₁ + 2 * s₁) / 3 < x) (hx2 : x < (2 * s₂ + r₂) / 3)
  dsimp only [radialBump]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hd1).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hd2).mpr (by linarith)), mul_one]

private lemma radialBump_eq_zero_of_notMem {r₁ s₁ s₂ r₂ r : ℝ}
    (h1 : r₁ < s₁) (h2 : s₂ < r₂) (hr : r < (2 * r₁ + s₁) / 3 ∨ (s₂ + 2 * r₂) / 3 < r) :
    radialBump r₁ s₁ s₂ r₂ r = 0 := by
  have hd1 : 0 < (r₁ + 2 * s₁) / 3 - (2 * r₁ + s₁) / 3 := by linarith
  have hd2 : 0 < (s₂ + 2 * r₂) / 3 - (2 * s₂ + r₂) / 3 := by linarith
  dsimp only [radialBump]
  rcases hr with hlo | hhi
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd1.le),
      zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le),
      mul_zero]

private lemma exists_radialBump_deriv_bound {r₁ s₁ s₂ r₂ : ℝ} (h1 : r₁ < s₁) (h2 : s₂ < r₂) :
    ∃ M ≥ 0, ∀ r : ℝ,
      |deriv (radialBump r₁ s₁ s₂ r₂) r| ≤ M ∧
      |deriv (deriv (radialBump r₁ s₁ s₂ r₂)) r| ≤ M := by
  let h := radialBump r₁ s₁ s₂ r₂
  have hh_cd : ContDiff ℝ 2 h := (contDiff_radialBump r₁ s₁ s₂ r₂).of_le (by simp)
  have hd1_cd : ContDiff ℝ 1 (deriv h) := ((contDiff_succ_iff_deriv (n := 1)).mp hh_cd).2.2
  have hd2_cont : Continuous (deriv (deriv h)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hd1_cd).2.2.continuous
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc r₁ r₂) hd1_cd.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc r₁ r₂) hd2_cont.continuousOn
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun r ↦ ?_⟩
  by_cases hr : r ∈ Set.Icc r₁ r₂
  · have hb1 : |deriv h r| ≤ M₁ := by simpa [Real.norm_eq_abs] using hM₁ r hr
    have hb2 : |deriv (deriv h) r| ≤ M₂ := by simpa [Real.norm_eq_abs] using hM₂ r hr
    exact ⟨hb1.trans ((le_max_left M₁ M₂).trans (le_max_left _ 0)),
      hb2.trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))⟩
  · have hev0 : h =ᶠ[𝓝 r] fun _ ↦ 0 := by
      rcases not_and_or.mp hr with hlt | hgt
      · push Not at hlt
        filter_upwards [Iio_mem_nhds (show r < (2 * r₁ + s₁) / 3 by linarith)] with x hx
        exact radialBump_eq_zero_of_notMem h1 h2 (Or.inl hx)
      · push Not at hgt
        filter_upwards [Ioi_mem_nhds (show (s₂ + 2 * r₂) / 3 < r by linarith)] with x hx
        exact radialBump_eq_zero_of_notMem h1 h2 (Or.inr hx)
    rw [hev0.deriv_eq, hev0.deriv.deriv_eq]
    simp only [deriv_const', deriv_const, abs_zero]
    exact ⟨le_max_right _ _, le_max_right _ _⟩

private lemma hasCompactSupport_radialBump_mul {r₁ s₁ s₂ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h1 : r₁ < s₁) (h2 : s₂ < r₂)
    (G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) :
    HasCompactSupport (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      radialBump r₁ s₁ s₂ r₂ p.1.1 * G p) := by
  have hK_rad : IsCompact (Subtype.val ⁻¹' Set.Icc r₁ r₂ : Set (Set.Ioi (0 : ℝ))) := by
    have heq : (Subtype.val ⁻¹' Set.Icc r₁ r₂ : Set (Set.Ioi (0 : ℝ))) =
        (fun x : Set.Icc r₁ r₂ ↦
          (⟨x.1, lt_of_lt_of_le hr₁ x.2.1⟩ : Set.Ioi (0 : ℝ))) '' Set.univ := by
      ext r; exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, trivial, rfl⟩, fun ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩
    rw [heq]; have _ : CompactSpace (Set.Icc r₁ r₂) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val _)
  refine HasCompactSupport.of_support_subset_isCompact (hK_rad.prod isCompact_univ) fun p hp ↦ ?_
  refine ⟨?_, trivial⟩
  by_contra hnot
  apply Function.mem_support.mp hp
  have hz : radialBump r₁ s₁ s₂ r₂ p.1.1 = 0 := by
    rcases not_and_or.mp hnot with hlt | hgt
    · push Not at hlt
      exact radialBump_eq_zero_of_notMem h1 h2 (Or.inl (by linarith))
    · push Not at hgt
      exact radialBump_eq_zero_of_notMem h1 h2 (Or.inr (by linarith))
  rw [hz, zero_mul]

private lemma hopfWeightSq_one_zero_sub_unstable (a b : ℝ) (ψ : AddCircle Real.pi) :
    hopfWeightSq 1 0 (ψ - hopfUnstablePsi a b) =
      Real.sin (dist ψ (hopfUnstablePsi a b)) ^ 2 := by
  rw [hopfWeightSq_eq_mul_sin_dist_sq zero_lt_one 0 (ψ - hopfUnstablePsi a b),
    hopfUnstablePsi_zero_right 1, dist_eq_norm, sub_zero, ← dist_eq_norm]
  ring

private lemma hopfWeightSq_one_zero_mk_sub_unstable (a b θ : ℝ) :
    hopfWeightSq 1 0 ((θ : AddCircle Real.pi) - hopfUnstablePsi a b) =
      Real.sin (θ - Real.arctan (-b / a)) ^ 2 := by
  rw [hopfUnstablePsi_def, ← QuotientAddGroup.mk_sub, hopfWeightSq_mk]
  ring

private lemma partials_fst_mul_snd (h : ℝ → ℝ) (H : AddCircle Real.pi → ℝ)
    (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    let F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun q ↦ h q.1.1 * H q.2
    let p : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ : AddCircle Real.pi))
    partialR F p = deriv h r.1 * H p.2 ∧
    partialRR F p = deriv (deriv h) r.1 * H p.2 ∧
    partialPsi F p = h r.1 * deriv (fun α : ℝ ↦ H (α : AddCircle Real.pi)) θ ∧
    partialPsiPsi F p = h r.1 * deriv (deriv (fun α : ℝ ↦ H (α : AddCircle Real.pi))) θ := by
  intro F p
  have hevR : (fun s : ℝ ↦ if hs : 0 < s then F (⟨s, hs⟩, p.2) else 0) =ᶠ[𝓝 r.1]
      fun s : ℝ ↦ h s * H p.2 := by
    filter_upwards [isOpen_Ioi.mem_nhds r.2] with s (hs : 0 < s)
    exact dite_eq_left_of_eq_true (eq_true hs)
  have hr1 : partialR F p = deriv h r.1 * H p.2 := by
    rw [partialR_def]; change deriv _ r.1 = _
    rw [hevR.deriv_eq, deriv_mul_const_field]
  have hr2 : partialRR F p = deriv (deriv h) r.1 * H p.2 := by
    rw [partialRR_eq_deriv_deriv]; change deriv (deriv _) r.1 = _
    rw [hevR.deriv.deriv_eq,
      show deriv (fun s : ℝ ↦ h s * H p.2) = fun s ↦ deriv h s * H p.2 from
        funext fun _ ↦ deriv_mul_const_field _,
      deriv_mul_const_field]
  have hp1 : partialPsi F p = h r.1 * deriv (fun α : ℝ ↦ H (α : AddCircle Real.pi)) θ := by
    dsimp only [p]; rw [partialPsi_mk]
    change deriv (fun α : ℝ ↦ h r.1 * H (α : AddCircle Real.pi)) θ = _
    rw [deriv_const_mul_field]
  have hp2 : partialPsiPsi F p =
      h r.1 * deriv (deriv (fun α : ℝ ↦ H (α : AddCircle Real.pi))) θ := by
    dsimp only [p]; rw [partialPsiPsi_mk]
    change deriv (deriv fun α : ℝ ↦ h r.1 * H (α : AddCircle Real.pi)) θ = _
    rw [show deriv (fun α : ℝ ↦ h r.1 * H (α : AddCircle Real.pi)) =
        fun α ↦ h r.1 * deriv (fun β : ℝ ↦ H (β : AddCircle Real.pi)) α from
        funext fun _ ↦ deriv_const_mul_field _,
      deriv_const_mul_field]
  exact ⟨hr1, hr2, hp1, hp2⟩

/-- Exact trigonometric factorization around the unstable fixed-point angle `θ_* = arctan(-b / a)`
for `0 < a`: `cos(θ_* + φ) (b cos(θ_* + φ) + a sin(θ_* + φ)) = (a cos φ + b sin φ) sin φ`. -/
theorem cos_mul_b_cos_add_a_sin_shift {a : ℝ} (ha : 0 < a) (b φ : ℝ) :
    Real.cos (Real.arctan (-b / a) + φ) *
        (b * Real.cos (Real.arctan (-b / a) + φ) + a * Real.sin (Real.arctan (-b / a) + φ)) =
      (a * Real.cos φ + b * Real.sin φ) * Real.sin φ := by
  let R := Real.sqrt (a ^ 2 + b ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + (-b / a) ^ 2) = R / a := by
    rw [show 1 + (-b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 by field_simp [ha.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  have hW : b * Real.cos (Real.arctan (-b / a) + φ) + a * Real.sin (Real.arctan (-b / a) + φ) =
      R * Real.sin φ := by
    rw [b_cos_add_a_sin_eq_sqrt_mul_sin ha b (Real.arctan (-b / a) + φ), add_sub_cancel_left]
  have hcos : Real.cos (Real.arctan (-b / a) + φ) = (a * Real.cos φ + b * Real.sin φ) / R := by
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, hsq, one_div_div]
    field_simp [ha.ne', hR_pos.ne']; ring
  rw [hW, hcos]
  field_simp [hR_pos.ne']

private lemma one_sub_sq_div_two_le_cos (φ : ℝ) : 1 - φ ^ 2 / 2 ≤ Real.cos φ := by
  have hdbl : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have hc := Real.cos_two_mul (φ / 2)
    have hcs := Real.cos_sq_add_sin_sq (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at hc
    linarith
  have hsin : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (φ / 2)), ← sq_abs (φ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma exp_sin_sq_derivs (c θ₀ θ : ℝ) :
    let E : ℝ → ℝ := fun α ↦ Real.exp (-c * Real.sin (α - θ₀) ^ 2)
    deriv E θ = E θ * (-2 * c * Real.sin (θ - θ₀) * Real.cos (θ - θ₀)) ∧
    deriv (deriv E) θ = E θ *
      (4 * c ^ 2 * Real.sin (θ - θ₀) ^ 2 * Real.cos (θ - θ₀) ^ 2 -
        2 * c * (Real.cos (θ - θ₀) ^ 2 - Real.sin (θ - θ₀) ^ 2)) := by
  intro E
  have hd1_all : ∀ α : ℝ, HasDerivAt E
      (E α * (-2 * c * Real.sin (α - θ₀) * Real.cos (α - θ₀))) α := fun α ↦ by
    have hsub : HasDerivAt (fun β : ℝ ↦ β - θ₀) 1 α := (hasDerivAt_id α).sub_const θ₀
    have hsin : HasDerivAt (fun β : ℝ ↦ Real.sin (β - θ₀)) (Real.cos (α - θ₀)) α := by
      have h := (Real.hasDerivAt_sin (α - θ₀)).comp α hsub
      exact h.congr_deriv (mul_one _)
    have hsq : HasDerivAt (fun β : ℝ ↦ -c * Real.sin (β - θ₀) ^ 2)
        (-2 * c * Real.sin (α - θ₀) * Real.cos (α - θ₀)) α :=
      ((hsin.pow 2).const_mul (-c)).congr_deriv (by ring)
    exact hsq.exp
  have hd1_eq : deriv E = fun α ↦ E α * (-2 * c * Real.sin (α - θ₀) * Real.cos (α - θ₀)) :=
    funext fun α ↦ (hd1_all α).deriv
  refine ⟨(hd1_all θ).deriv, ?_⟩
  rw [hd1_eq]
  have hsub : HasDerivAt (fun β : ℝ ↦ β - θ₀) 1 θ := (hasDerivAt_id θ).sub_const θ₀
  have hsin : HasDerivAt (fun β : ℝ ↦ Real.sin (β - θ₀)) (Real.cos (θ - θ₀)) θ := by
    have h := (Real.hasDerivAt_sin (θ - θ₀)).comp θ hsub
    exact h.congr_deriv (mul_one _)
  have hcos : HasDerivAt (fun β : ℝ ↦ Real.cos (β - θ₀)) (-Real.sin (θ - θ₀)) θ := by
    have h := (Real.hasDerivAt_cos (θ - θ₀)).comp θ hsub
    exact h.congr_deriv (mul_one _)
  have hfac : HasDerivAt (fun α ↦ -2 * c * Real.sin (α - θ₀) * Real.cos (α - θ₀))
      (-2 * c * (Real.cos (θ - θ₀) ^ 2 - Real.sin (θ - θ₀) ^ 2)) θ :=
    (((hsin.const_mul (-2 * c)).mul hcos)).congr_deriv (by ring)
  exact ((hd1_all θ).mul hfac).deriv.trans (by ring)

private lemma inv_sq_mul_exp_neg_le {κ c₂ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hc₂ : c₂ ≤ κ / 2) :
    (1 / σ ^ 2) * Real.exp (-κ / σ ^ 2) ≤ (2 / κ) * Real.exp (-c₂ / σ ^ 2) := by
  have hx : κ / (2 * σ ^ 2) ≤ Real.exp (κ / (2 * σ ^ 2)) := by
    linarith [Real.add_one_le_exp (κ / (2 * σ ^ 2))]
  have hmul := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ (2 / κ) * Real.exp (-κ / σ ^ 2) by positivity)
  have hlhs : (2 / κ) * Real.exp (-κ / σ ^ 2) * (κ / (2 * σ ^ 2)) =
      (1 / σ ^ 2) * Real.exp (-κ / σ ^ 2) := by field_simp [hκ.ne', hσ.ne']
  have hrhs : (2 / κ) * Real.exp (-κ / σ ^ 2) * Real.exp (κ / (2 * σ ^ 2)) =
      (2 / κ) * Real.exp (-(κ / 2) / σ ^ 2) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [hσ.ne']; ring
  rw [hlhs, hrhs] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (sq_nonneg σ))) (by positivity))

private lemma hopfGenerator_radialBump_exp_eq {μ a b σ γ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (h : ℝ → ℝ) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    let H : AddCircle Real.pi → ℝ :=
      fun ψ ↦ Real.exp (-(γ / σ ^ 2) * hopfWeightSq 1 0 (ψ - hopfUnstablePsi a b))
    let Φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun p ↦ h p.1.1 * H p.2
    let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ : AddCircle Real.pi))
    let φ : ℝ := θ - Real.arctan (-b / a)
    hopfGenerator μ a b σ Φ p₀ = H p₀.2 *
      (((μ * r.1 - a * r.1 ^ 3 + σ ^ 2 / (2 * r.1)) * deriv h r.1 +
          (σ ^ 2 / 2) * deriv (deriv h) r.1) -
        (γ * h r.1 / r.1 ^ 2) * (Real.cos φ ^ 2 - Real.sin φ ^ 2) +
        (h r.1 / σ ^ 2) *
          (-4 * γ * r.1 ^ 2 * (a * Real.cos φ + b * Real.sin φ) *
              Real.sin φ ^ 2 * Real.cos φ +
            (2 * γ ^ 2 / r.1 ^ 2) * Real.sin φ ^ 2 * Real.cos φ ^ 2)) := by
  intro H Φ p₀ φ
  let θ₀ := Real.arctan (-b / a)
  let c : ℝ := γ / σ ^ 2
  have hH_fn : (fun β : ℝ ↦ H (β : AddCircle Real.pi)) =
      fun β ↦ Real.exp (-c * Real.sin (β - θ₀) ^ 2) := by
    ext β; dsimp only [H, c, θ₀]; rw [hopfWeightSq_one_zero_mk_sub_unstable]
  obtain ⟨hpR, hpRR, hpP, hpPP⟩ := partials_fst_mul_snd h H r θ
  obtain ⟨hdE1, hdE2⟩ := exp_sin_sq_derivs c θ₀ θ
  have hdE1' : deriv (fun α : ℝ ↦ Real.exp (-c * Real.sin (α - θ₀) ^ 2)) θ =
      H p₀.2 * (-2 * c * Real.sin φ * Real.cos φ) := by
    rw [hdE1]; dsimp only [p₀, φ, θ₀]; rw [← congr_fun hH_fn θ]
  have hdE2' : deriv (deriv fun α : ℝ ↦ Real.exp (-c * Real.sin (α - θ₀) ^ 2)) θ =
      H p₀.2 * (4 * c ^ 2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 -
        2 * c * (Real.cos φ ^ 2 - Real.sin φ ^ 2)) := by
    rw [hdE2]; dsimp only [p₀, φ, θ₀]; rw [← congr_fun hH_fn θ]
  have hdrift : hopfPsiDrift a b p₀ =
      2 * r.1 ^ 2 * (a * Real.cos φ + b * Real.sin φ) * Real.sin φ := by
    dsimp only [p₀]
    rw [hopfPsiDrift_mk, mul_assoc (2 * r.1 ^ 2),
      show θ = Real.arctan (-b / a) + φ from by dsimp only [φ]; ring,
      cos_mul_b_cos_add_a_sin_shift ha b φ]; ring
  rw [hopfGenerator_apply, hopfGenR_apply, hopfGenPsi_apply, hopfRadialDrift_apply,
    hpR, hpRR, hpP, hpPP, hH_fn, hdE1', hdE2', hdrift]
  dsimp only [p₀, c]
  field_simp [hσ.ne', r.2.ne']; ring

private lemma exists_test_generator_bounds {μ a k s₁ s₂ σ₀ : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hk : 0 < k) (hs₁ : 0 < s₁) (hs₂_pos : 0 < s₂) (hσ₀ : 0 < σ₀) :
    let γ : ℝ := a * s₁ ^ 4 / 2
    let δ₁ : ℝ := min (1 / 2) (a / (4 * k))
    let A : ℝ := γ / (2 * s₂ ^ 2)
    ∃ B > 0, ∀ b σ : ℝ, 0 ≤ b → b ≤ k → 0 < σ → σ ≤ σ₀ →
      let H : AddCircle Real.pi → ℝ :=
        fun ψ ↦ Real.exp (-(γ / σ ^ 2) * hopfWeightSq 1 0 (ψ - hopfUnstablePsi a b))
      let Φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ :=
        fun p ↦ radialBump (s₁ / 2) s₁ s₂ (s₂ + 1) p.1.1 * H p.2
      IsHopfSmooth 2 Φ ∧ HasCompactSupport Φ ∧
      ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi,
        ((s₁ ≤ p.1.1 ∧ p.1.1 ≤ s₂ ∧ dist p.2 (hopfUnstablePsi a b) ≤ δ₁) →
          hopfGenerator μ a b σ Φ p ≤ -A * H p.2) ∧
        hopfGenerator μ a b σ Φ p ≤ (B / σ ^ 2) * H p.2 := by
  intro γ δ₁ A
  let r₁ : ℝ := s₁ / 2
  let r₂ : ℝ := s₂ + 1
  have hr₁_pos : 0 < r₁ := half_pos hs₁
  have hr₁_lt : r₁ < s₁ := half_lt_self hs₁
  have hs₂_lt : s₂ < r₂ := lt_add_one s₂
  have hr₂_pos : 0 < r₂ := by positivity
  let h : ℝ → ℝ := radialBump r₁ s₁ s₂ r₂
  obtain ⟨Mh, hMh_nn, hMh⟩ := exists_radialBump_deriv_bound hr₁_lt hs₂_lt
  have hγ_pos : 0 < γ := by positivity
  let B_rad : ℝ := (μ * r₂ + a * r₂ ^ 3) * Mh + σ₀ ^ 2 * (Mh / (2 * r₁) + Mh / 2)
  have hBrad_nn : 0 ≤ B_rad := by dsimp only [B_rad]; positivity
  let B : ℝ := σ₀ ^ 2 * (B_rad + 2 * γ / r₁ ^ 2) +
    4 * γ * r₂ ^ 2 * (a + k) + 2 * γ ^ 2 / r₁ ^ 2 + 1
  refine ⟨B, by positivity, fun b σ hb0 hbk hσ hσσ₀ ↦ ?_⟩
  intro H Φ
  let θ₀ := Real.arctan (-b / a)
  have hH_fn : (fun β : ℝ ↦ H (β : AddCircle Real.pi)) =
      fun β ↦ Real.exp (-(γ / σ ^ 2) * Real.sin (β - θ₀) ^ 2) := by
    ext β; dsimp only [H, θ₀]; rw [hopfWeightSq_one_zero_mk_sub_unstable]
  have hΦ_smooth : IsHopfSmooth 2 Φ :=
    (isHopfSmooth_fst_comp ((contDiff_radialBump r₁ s₁ s₂ r₂).of_le (by simp) |>.contDiffOn)).mul
      (isHopfSmooth_snd_comp (by rw [hH_fn]; fun_prop))
  refine ⟨hΦ_smooth, hasCompactSupport_radialBump_mul hr₁_pos hr₁_lt hs₂_lt _, fun ⟨r, ψ⟩ ↦ ?_⟩
  obtain ⟨θ_raw, hθ_raw⟩ := Quotient.exists_rep ψ
  have hθ_raw' : (θ_raw : AddCircle Real.pi) = ψ := hθ_raw
  let m : ℤ := round (Real.pi⁻¹ * (θ_raw - θ₀))
  let φ : ℝ := (θ_raw - θ₀) - m * Real.pi
  let θ : ℝ := θ₀ + φ
  have hθ_mk : (θ : AddCircle Real.pi) = ψ := by
    rw [← hθ_raw', QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨m, by dsimp only [θ, φ]; rw [zsmul_eq_mul]; ring⟩
  have hdist_φ : dist ψ (hopfUnstablePsi a b) = |φ| := by
    rw [← hθ_raw', dist_eq_norm, hopfUnstablePsi_def, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
  rw [← hθ_mk]
  let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ : AddCircle Real.pi))
  have hH_pos : 0 < H p₀.2 := Real.exp_pos _
  have hgen_eq := hopfGenerator_radialBump_exp_eq (μ := μ) (b := b) (γ := γ) ha hσ h r θ
  have hθ_sub : θ - Real.arctan (-b / a) = φ := by dsimp only [θ, θ₀]; ring
  rw [hθ_sub] at hgen_eq
  change (_ → hopfGenerator μ a b σ Φ p₀ ≤ -A * H p₀.2) ∧
    hopfGenerator μ a b σ Φ p₀ ≤ (B / σ ^ 2) * H p₀.2
  constructor
  · intro hpS₁
    have hrs : r.1 ∈ Set.Icc s₁ s₂ := ⟨hpS₁.1, hpS₁.2.1⟩
    have hφ_le : |φ| ≤ δ₁ := hdist_φ ▸ (hθ_mk.symm ▸ hpS₁.2.2)
    have hev1 := radialBump_eventuallyEq_one hr₁_lt hs₂_lt hrs
    have hh_val : h r.1 = 1 := hev1.self_of_nhds
    have hdh1 : deriv h r.1 = 0 := by rw [hev1.deriv_eq, deriv_const]
    have hdh2 : deriv (deriv h) r.1 = 0 := by rw [hev1.deriv.deriv_eq]; simp
    have hφ_half : |φ| ≤ 1 / 2 := hφ_le.trans (min_le_left _ _)
    have hφ_sq : φ ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs φ]; exact (pow_le_pow_left₀ (abs_nonneg φ) hφ_half 2).trans (by norm_num)
    have hcos_ge : 3 / 4 ≤ Real.cos φ := by linarith [one_sub_sq_div_two_le_cos φ]
    have hsin_sq : Real.sin φ ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs (Real.sin φ)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans hφ_half) 2).trans
        (by norm_num)
    have hcos2_sub : 1 / 2 ≤ Real.cos φ ^ 2 - Real.sin φ ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq φ]
    have hbsin : -a / 4 ≤ b * Real.sin φ := by
      have habs : |b * Real.sin φ| ≤ a / 4 := by
        rw [abs_mul, abs_of_nonneg hb0]
        calc b * |Real.sin φ| ≤ k * |φ| :=
              mul_le_mul hbk Real.abs_sin_le_abs (abs_nonneg _) hk.le
          _ ≤ k * (a / (4 * k)) :=
              mul_le_mul_of_nonneg_left (hφ_le.trans (min_le_right _ _)) hk.le
          _ = a / 4 := by field_simp [hk.ne']
      linarith [neg_abs_le (b * Real.sin φ)]
    have hdr_ge : (a / 2) * Real.cos φ ≤ a * Real.cos φ + b * Real.sin φ := by
      have hc_half : a * (1 / 2) ≤ a * Real.cos φ :=
        mul_le_mul_of_nonneg_left (by linarith [hcos_ge]) ha.le
      linarith
    have hbr_nonpos :
        -4 * γ * r.1 ^ 2 * (a * Real.cos φ + b * Real.sin φ) * Real.sin φ ^ 2 * Real.cos φ +
          (2 * γ ^ 2 / r.1 ^ 2) * Real.sin φ ^ 2 * Real.cos φ ^ 2 ≤ 0 := by
      have hsc_nn : 0 ≤ 4 * γ * r.1 ^ 2 * (Real.sin φ ^ 2 * Real.cos φ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ_pos.le) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (by linarith))
      have hstep1 :
          -4 * γ * r.1 ^ 2 * (a * Real.cos φ + b * Real.sin φ) * Real.sin φ ^ 2 * Real.cos φ ≤
            -4 * γ * r.1 ^ 2 * ((a / 2) * Real.cos φ) * Real.sin φ ^ 2 * Real.cos φ := by
        have hm := mul_le_mul_of_nonneg_left hdr_ge hsc_nn; linarith
      have hγ_sub : γ - a * r.1 ^ 4 ≤ 0 := by
        have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁.le hrs.1 4) ha.le
        have hs4 : 0 ≤ a * s₁ ^ 4 := mul_nonneg ha.le (pow_nonneg hs₁.le 4)
        dsimp only [γ]; linarith
      have hid : -4 * γ * r.1 ^ 2 * ((a / 2) * Real.cos φ) * Real.sin φ ^ 2 * Real.cos φ +
          (2 * γ ^ 2 / r.1 ^ 2) * Real.sin φ ^ 2 * Real.cos φ ^ 2 =
          (2 * γ / r.1 ^ 2) * (γ - a * r.1 ^ 4) * (Real.sin φ ^ 2 * Real.cos φ ^ 2) := by
        field_simp [r.2.ne']; ring
      have hprod_np :
          (2 * γ / r.1 ^ 2) * (γ - a * r.1 ^ 4) * (Real.sin φ ^ 2 * Real.cos φ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (mul_nonneg zero_le_two hγ_pos.le) (sq_nonneg _)) hγ_sub)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith
    have hdiff_term : A ≤ (γ / r.1 ^ 2) * (Real.cos φ ^ 2 - Real.sin φ ^ 2) := by
      calc A = (γ / s₂ ^ 2) * (1 / 2) := by dsimp only [A]; ring
        _ ≤ (γ / r.1 ^ 2) * (1 / 2) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hγ_pos.le (sq_pos_of_pos r.2)
                (pow_le_pow_left₀ r.2.le hrs.2 2)) (by norm_num)
        _ ≤ (γ / r.1 ^ 2) * (Real.cos φ ^ 2 - Real.sin φ ^ 2) :=
            mul_le_mul_of_nonneg_left hcos2_sub (div_nonneg hγ_pos.le (sq_nonneg _))
    rw [hgen_eq, hdh1, hdh2, hh_val, mul_one γ, mul_comm (-A)]
    refine mul_le_mul_of_nonneg_left ?_ hH_pos.le
    linarith [mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (sq_nonneg σ)) hbr_nonpos]
  · by_cases hr_box : r.1 ∈ Set.Icc r₁ r₂
    · obtain ⟨hd1_le, hd2_le⟩ := hMh r.1
      obtain ⟨hh0, hh1⟩ := radialBump_bounds r₁ s₁ s₂ r₂ r.1
      have hσ2_le : σ ^ 2 ≤ σ₀ ^ 2 := pow_le_pow_left₀ hσ.le hσσ₀ 2
      have hrad_part :
          (μ * r.1 - a * r.1 ^ 3 + σ ^ 2 / (2 * r.1)) * deriv h r.1 +
            (σ ^ 2 / 2) * deriv (deriv h) r.1 ≤ B_rad := by
        have h1 : |μ * r.1 - a * r.1 ^ 3| ≤ μ * r₂ + a * r₂ ^ 3 :=
          (abs_sub _ _).trans <| by
            rw [abs_of_pos (mul_pos hμ r.2), abs_of_pos (mul_pos ha (pow_pos r.2 3))]
            exact add_le_add (mul_le_mul_of_nonneg_left hr_box.2 hμ.le)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.2.le hr_box.2 3) ha.le)
        have h2 : σ ^ 2 / (2 * r.1) ≤ σ₀ ^ 2 / (2 * r₁) :=
          div_le_div₀ (sq_nonneg σ₀) hσ2_le (mul_pos zero_lt_two hr₁_pos) (by linarith [hr_box.1])
        have hp1 : (μ * r.1 - a * r.1 ^ 3) * deriv h r.1 ≤ (μ * r₂ + a * r₂ ^ 3) * Mh :=
          (le_abs_self _).trans <| by
            rw [abs_mul]; exact mul_le_mul h1 hd1_le (abs_nonneg _)
              (add_nonneg (mul_nonneg hμ.le hr₂_pos.le)
                (mul_nonneg ha.le (pow_nonneg hr₂_pos.le 3)))
        have hp2 : (σ ^ 2 / (2 * r.1)) * deriv h r.1 ≤ σ₀ ^ 2 * (Mh / (2 * r₁)) := by
          calc (σ ^ 2 / (2 * r.1)) * deriv h r.1
            _ ≤ (σ ^ 2 / (2 * r.1)) * |deriv h r.1| :=
                mul_le_mul_of_nonneg_left (le_abs_self _)
                  (div_nonneg (sq_nonneg σ) (mul_nonneg zero_le_two r.2.le))
            _ ≤ (σ₀ ^ 2 / (2 * r₁)) * Mh :=
                mul_le_mul h2 hd1_le (abs_nonneg _)
                  (div_nonneg (sq_nonneg σ₀) (mul_nonneg zero_le_two hr₁_pos.le))
            _ = σ₀ ^ 2 * (Mh / (2 * r₁)) := by ring
        have hp3 : (σ ^ 2 / 2) * deriv (deriv h) r.1 ≤ σ₀ ^ 2 * (Mh / 2) := by
          calc (σ ^ 2 / 2) * deriv (deriv h) r.1
            _ ≤ (σ ^ 2 / 2) * |deriv (deriv h) r.1| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (sq_nonneg σ) zero_le_two)
            _ ≤ (σ₀ ^ 2 / 2) * Mh :=
                mul_le_mul (by linarith) hd2_le (abs_nonneg _)
                  (div_nonneg (sq_nonneg σ₀) zero_le_two)
            _ = σ₀ ^ 2 * (Mh / 2) := by ring
        dsimp only [B_rad]; linarith
      have hang1 : -(γ * h r.1 / r.1 ^ 2) * (Real.cos φ ^ 2 - Real.sin φ ^ 2) ≤
          2 * γ / r₁ ^ 2 := by
        have hcs : |Real.cos φ ^ 2 - Real.sin φ ^ 2| ≤ 2 :=
          (abs_sub _ _).trans <| by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
            linarith [Real.cos_sq_add_sin_sq φ]
        have hr_inv : γ * h r.1 / r.1 ^ 2 ≤ γ / r₁ ^ 2 :=
          (div_le_div_of_nonneg_right (mul_le_of_le_one_right hγ_pos.le hh1) (sq_nonneg _)).trans
            (div_le_div_of_nonneg_left hγ_pos.le (sq_pos_of_pos hr₁_pos)
              (pow_le_pow_left₀ hr₁_pos.le hr_box.1 2))
        calc -(γ * h r.1 / r.1 ^ 2) * (Real.cos φ ^ 2 - Real.sin φ ^ 2)
          _ ≤ (γ * h r.1 / r.1 ^ 2) * |Real.cos φ ^ 2 - Real.sin φ ^ 2| := by
              have hc0 := div_nonneg (mul_nonneg hγ_pos.le hh0) (sq_nonneg r.1)
              have hm :=
                mul_le_mul_of_nonneg_left (neg_abs_le (Real.cos φ ^ 2 - Real.sin φ ^ 2)) hc0
              linarith
          _ ≤ (γ / r₁ ^ 2) * 2 :=
              mul_le_mul hr_inv hcs (abs_nonneg _) (div_nonneg hγ_pos.le (sq_nonneg _))
          _ = 2 * γ / r₁ ^ 2 := by ring
      have hang2 : (h r.1 / σ ^ 2) *
          (-4 * γ * r.1 ^ 2 * (a * Real.cos φ + b * Real.sin φ) *
              Real.sin φ ^ 2 * Real.cos φ +
            (2 * γ ^ 2 / r.1 ^ 2) * Real.sin φ ^ 2 * Real.cos φ ^ 2) ≤
          (4 * γ * r₂ ^ 2 * (a + k) + 2 * γ ^ 2 / r₁ ^ 2) / σ ^ 2 := by
        have h1 : |a * Real.cos φ + b * Real.sin φ| ≤ a + k :=
          (abs_add_le _ _).trans <| by
            rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg hb0]
            linarith [mul_le_of_le_one_right ha.le (Real.abs_cos_le_one φ),
              mul_le_mul hbk (Real.abs_sin_le_one φ) (abs_nonneg _) hk.le]
        have hsc1 : |Real.sin φ ^ 2 * Real.cos φ| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one φ)).trans
            (Real.sin_sq_le_one φ)
        have hsc2 : Real.sin φ ^ 2 * Real.cos φ ^ 2 ≤ 1 :=
          (mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one φ)).trans
            (Real.sin_sq_le_one φ)
        have hc4 : 0 < 4 * γ * r.1 ^ 2 := mul_pos (mul_pos (by norm_num) hγ_pos) (sq_pos_of_pos r.2)
        have hc4_2 : 0 ≤ 4 * γ * r₂ ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) hγ_pos.le) (sq_nonneg r₂)
        have ht1 : -4 * γ * r.1 ^ 2 * (a * Real.cos φ + b * Real.sin φ) *
            Real.sin φ ^ 2 * Real.cos φ ≤ 4 * γ * r₂ ^ 2 * (a + k) := by
          refine (le_abs_self _).trans ?_
          rw [show -4 * γ * r.1 ^ 2 * (a * Real.cos φ + b * Real.sin φ) *
              Real.sin φ ^ 2 * Real.cos φ =
            -(4 * γ * r.1 ^ 2 * (a * Real.cos φ + b * Real.sin φ) *
              (Real.sin φ ^ 2 * Real.cos φ)) by ring,
            abs_neg, abs_mul, abs_mul, abs_of_pos hc4]
          exact (mul_le_of_le_one_right (mul_nonneg hc4.le (abs_nonneg _)) hsc1).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.2.le hr_box.2 2)
              (mul_nonneg (by norm_num) hγ_pos.le)) h1 (abs_nonneg _) hc4_2)
        have ht2 : (2 * γ ^ 2 / r.1 ^ 2) * Real.sin φ ^ 2 * Real.cos φ ^ 2 ≤
            2 * γ ^ 2 / r₁ ^ 2 := by
          rw [mul_assoc]
          exact (mul_le_of_le_one_right
            (div_nonneg (mul_nonneg zero_le_two (sq_nonneg γ)) (sq_nonneg _)) hsc2).trans
            (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (sq_nonneg γ))
              (sq_pos_of_pos hr₁_pos) (pow_le_pow_left₀ hr₁_pos.le hr_box.1 2))
        have hrhs_nn : 0 ≤ 4 * γ * r₂ ^ 2 * (a + k) + 2 * γ ^ 2 / r₁ ^ 2 :=
          add_nonneg (mul_nonneg hc4_2 (add_nonneg ha.le hk.le))
            (div_nonneg (mul_nonneg zero_le_two (sq_nonneg γ)) (sq_nonneg _))
        calc (h r.1 / σ ^ 2) *
              (-4 * γ * r.1 ^ 2 * (a * Real.cos φ + b * Real.sin φ) *
                  Real.sin φ ^ 2 * Real.cos φ +
                (2 * γ ^ 2 / r.1 ^ 2) * Real.sin φ ^ 2 * Real.cos φ ^ 2)
          _ ≤ (h r.1 / σ ^ 2) * (4 * γ * r₂ ^ 2 * (a + k) + 2 * γ ^ 2 / r₁ ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (div_nonneg hh0 (sq_nonneg σ))
          _ ≤ (1 / σ ^ 2) * (4 * γ * r₂ ^ 2 * (a + k) + 2 * γ ^ 2 / r₁ ^ 2) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh1 (sq_nonneg σ)) hrhs_nn
          _ = (4 * γ * r₂ ^ 2 * (a + k) + 2 * γ ^ 2 / r₁ ^ 2) / σ ^ 2 := one_div_mul_eq_div _ _
      have hconst_div : B_rad + 2 * γ / r₁ ^ 2 ≤
          (σ₀ ^ 2 * (B_rad + 2 * γ / r₁ ^ 2)) / σ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hσ), mul_comm (σ₀ ^ 2)]
        exact mul_le_mul_of_nonneg_left hσ2_le
          (add_nonneg hBrad_nn (div_nonneg (mul_nonneg zero_le_two hγ_pos.le) (sq_nonneg r₁)))
      have hB_split : B / σ ^ 2 = (σ₀ ^ 2 * (B_rad + 2 * γ / r₁ ^ 2)) / σ ^ 2 +
          (4 * γ * r₂ ^ 2 * (a + k) + 2 * γ ^ 2 / r₁ ^ 2) / σ ^ 2 + 1 / σ ^ 2 := by
        dsimp only [B]; ring
      rw [hgen_eq, mul_comm (B / σ ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ hH_pos.le
      rw [hB_split]; linarith [one_div_nonneg.mpr (sq_nonneg σ)]
    · have hev0 : h =ᶠ[𝓝 r.1] fun _ ↦ 0 := by
        rcases not_and_or.mp hr_box with hlt | hgt
        · push Not at hlt
          filter_upwards [Iio_mem_nhds (show r.1 < (2 * r₁ + s₁) / 3 by linarith)] with x hx
          exact radialBump_eq_zero_of_notMem hr₁_lt hs₂_lt (Or.inl hx)
        · push Not at hgt
          filter_upwards [Ioi_mem_nhds (show (s₂ + 2 * r₂) / 3 < r.1 by linarith)] with x hx
          exact radialBump_eq_zero_of_notMem hr₁_lt hs₂_lt (Or.inr hx)
      rw [hgen_eq, show h r.1 = 0 from hev0.self_of_nhds,
        show deriv h r.1 = 0 by rw [hev0.deriv_eq, deriv_const],
        show deriv (deriv h) r.1 = 0 by rw [hev0.deriv.deriv_eq]; simp]
      simp only [mul_zero, zero_mul, add_zero, zero_div, sub_zero]
      have hB_pos : 0 < B :=
        add_pos_of_nonneg_of_pos
          (add_nonneg
            (add_nonneg
              (mul_nonneg (sq_nonneg σ₀)
                (add_nonneg hBrad_nn (div_nonneg (mul_nonneg zero_le_two hγ_pos.le) (sq_nonneg _))))
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ_pos.le) (sq_nonneg r₂))
                (add_nonneg ha.le hk.le)))
            (div_nonneg (mul_nonneg zero_le_two (sq_nonneg γ)) (sq_nonneg _)))
          zero_lt_one
      exact mul_nonneg (div_nonneg hB_pos.le (sq_nonneg σ)) hH_pos.le

/-- Exponential small-noise concentration of `hopfInvariantMeasure μ a b σ` away from
`r ∉ [s₁, s₂]` and `ψ = hopfUnstablePsi a b`: for `0 < μ`, `0 < a`, `0 < k`,
`0 < s₁ < √(μ / a) < s₂`, and `0 < σ₀`, there exist `c₁, c₂, δ > 0` such that
`∫_{M₀ᶜ} (1 + r²) dν̃_{(μ, a, b, σ)} ≤ c₁ exp(-c₂ / σ²)` uniformly for `0 ≤ b ≤ k` and
`0 < σ ≤ σ₀`. -/
theorem exists_exp_decay_setIntegral_compl_M0 {μ a k s₁ s₂ σ₀ : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hk : 0 < k) (hs₁ : 0 < s₁)
    (hs₁_lt : s₁ < Real.sqrt (μ / a)) (hs₂_gt : Real.sqrt (μ / a) < s₂) (hσ₀ : 0 < σ₀) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ δ > 0, ∀ b σ : ℝ, 0 ≤ b → b ≤ k → 0 < σ → σ ≤ σ₀ →
      (∫ p in ({p : Set.Ioi (0 : ℝ) × AddCircle Real.pi |
          s₁ ≤ p.1.1 ∧ p.1.1 ≤ s₂ ∧ δ ≤ dist p.2 (hopfUnstablePsi a b)}ᶜ),
        (1 + p.1.1 ^ 2) ∂(hopfInvariantMeasure μ a b σ)) ≤
      c₁ * Real.exp (-c₂ / σ ^ 2) := by
  have hs₂_pos : 0 < s₂ := (hs₁.trans hs₁_lt).trans hs₂_gt
  obtain ⟨c₃, c₄, hc₃_pos, hc₄_pos, hrad_decay⟩ :=
    exists_setIntegral_one_add_sq_radialMeasure_le hμ ha hs₁ hs₁_lt hs₂_gt hσ₀
  let γ : ℝ := a * s₁ ^ 4 / 2
  have hγ_pos : 0 < γ := by positivity
  let δ₁ : ℝ := min (1 / 2) (a / (4 * k))
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  have hδ₁_lt_pi2 : δ₁ < Real.pi / 2 :=
    (min_le_left _ _).trans_lt (by linarith [Real.two_le_pi])
  let A : ℝ := γ / (2 * s₂ ^ 2)
  have hA_pos : 0 < A := by positivity
  obtain ⟨B, hB_pos, htest⟩ := exists_test_generator_bounds hμ ha hk hs₁ hs₂_pos hσ₀
  let δ : ℝ := min (δ₁ / 2) ((1 / 2) * Real.sqrt (c₄ / γ))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (by positivity)
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hsin_δ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [hδ_lt_δ₁, hδ₁_lt_pi2])
  have hsin_lt : Real.sin δ < Real.sin δ₁ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hδ₁_lt_pi2.le hδ_lt_δ₁
  let κ₁ : ℝ := γ * (Real.sin δ₁ ^ 2 - Real.sin δ ^ 2)
  have hκ₁_pos : 0 < κ₁ :=
    mul_pos hγ_pos (sub_pos.mpr (pow_lt_pow_left₀ hsin_lt hsin_δ_pos.le (by norm_num)))
  have hγ_sin_δ_lt : γ * Real.sin δ ^ 2 < c₄ := by
    have hsq : Real.sin δ ^ 2 ≤ c₄ / (4 * γ) := by
      calc Real.sin δ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hsin_δ_pos.le (Real.sin_lt hδ_pos).le 2
        _ ≤ ((1 / 2) * Real.sqrt (c₄ / γ)) ^ 2 := pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2
        _ = c₄ / (4 * γ) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hmul := mul_le_mul_of_nonneg_left hsq hγ_pos.le
    have hval : γ * (c₄ / (4 * γ)) = c₄ / 4 := by field_simp [hγ_pos.ne']
    linarith
  let κ₂ : ℝ := c₄ - γ * Real.sin δ ^ 2
  have hκ₂_pos : 0 < κ₂ := sub_pos.mpr hγ_sin_δ_lt
  let c₂ : ℝ := min c₄ (min (κ₁ / 2) (κ₂ / 2))
  have hc₂_pos : 0 < c₂ := lt_min hc₄_pos (lt_min (half_pos hκ₁_pos) (half_pos hκ₂_pos))
  let c₁ : ℝ := c₃ + (1 + s₂ ^ 2) * (B / A) * (2 / κ₁ + c₃ * (2 / κ₂))
  refine ⟨c₁, by positivity, c₂, hc₂_pos, δ, hδ_pos, fun b σ hb0 hbk hσ hσσ₀ ↦ ?_⟩
  let ν := hopfInvariantMeasure μ a b σ
  have hν_inv := isHopfInvariantProbMeasure_hopfInvariantMeasure (μ := μ) (b := b) hσ (Or.inl ha)
  have _ : IsProbabilityMeasure ν := hν_inv.isProbabilityMeasure
  let ψ₀ := hopfUnstablePsi a b
  let H : AddCircle Real.pi → ℝ := fun ψ ↦ Real.exp (-(γ / σ ^ 2) * hopfWeightSq 1 0 (ψ - ψ₀))
  let Φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ :=
    fun p ↦ radialBump (s₁ / 2) s₁ s₂ (s₂ + 1) p.1.1 * H p.2
  obtain ⟨hΦ_smooth, hΦ_supp, hclaim⟩ := htest b σ hb0 hbk hσ hσσ₀
  have hH_cont : Continuous (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ H p.2) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_hopfWeightSq 1 0).comp (continuous_snd.sub continuous_const)))
  have hH_le_one : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi, H p.2 ≤ 1 := fun p ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity))
      (by rw [hopfWeightSq_one_zero_sub_unstable]; exact sq_nonneg _))
  have hH_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ H p.2) ν :=
    (integrable_const (1 : ℝ)).mono' hH_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hH_le_one p)
  let S₁ : Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi) :=
    {p | s₁ ≤ p.1.1 ∧ p.1.1 ≤ s₂ ∧ dist p.2 ψ₀ ≤ δ₁}
  have hr_cont : Continuous (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hS₁_meas : MeasurableSet S₁ :=
    ((isClosed_le continuous_const hr_cont).inter
      ((isClosed_le hr_cont continuous_const).inter
        (isClosed_le (continuous_snd.dist continuous_const) continuous_const))).measurableSet
  have hgen_int : Integrable (hopfGenerator μ a b σ Φ) ν :=
    (hΦ_smooth.continuous_hopfGenerator μ a b σ).integrable_of_hasCompactSupport
      (HasCompactSupport.hopfGenerator μ a b σ hΦ_supp)
  have hclaim2 : (∫ p, S₁.indicator (fun q ↦ H q.2) p ∂ν) ≤
      (B / (A * σ ^ 2)) * ∫ p, S₁ᶜ.indicator (fun q ↦ H q.2) p ∂ν := by
    have hpt : ∀ p, A * S₁.indicator (fun q ↦ H q.2) p ≤
        (B / σ ^ 2) * S₁ᶜ.indicator (fun q ↦ H q.2) p - hopfGenerator μ a b σ Φ p := fun p ↦ by
      by_cases hp : p ∈ S₁
      · rw [Set.indicator_of_mem hp, Set.indicator_of_notMem (not_not_intro hp), mul_zero, zero_sub]
        linarith [(hclaim p).1 hp]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_mem hp, mul_zero]; linarith [(hclaim p).2]
    have hmono : (∫ p, A * S₁.indicator (fun q ↦ H q.2) p ∂ν) ≤
        ∫ p, ((B / σ ^ 2) * S₁ᶜ.indicator (fun q ↦ H q.2) p - hopfGenerator μ a b σ Φ p) ∂ν :=
      integral_mono ((hH_int.indicator hS₁_meas).const_mul A)
        (((hH_int.indicator hS₁_meas.compl).const_mul (B / σ ^ 2)).sub hgen_int) hpt
    rw [integral_const_mul, integral_sub ((hH_int.indicator hS₁_meas.compl).const_mul _) hgen_int,
      integral_const_mul, hν_inv.integral_hopfGenerator_eq_zero hΦ_smooth hΦ_supp, sub_zero]
      at hmono
    rw [show (B / (A * σ ^ 2)) * (∫ p, S₁ᶜ.indicator (fun q ↦ H q.2) p ∂ν) =
        ((B / σ ^ 2) * ∫ p, S₁ᶜ.indicator (fun q ↦ H q.2) p ∂ν) / A by ring,
      le_div_iff₀ hA_pos, mul_comm]
    exact hmono
  let R_out : Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi) := {p | p.1.1 ∉ Set.Icc s₁ s₂}
  have hR_out_meas : MeasurableSet R_out :=
    (measurableSet_Icc.preimage (measurable_subtype_coe.comp measurable_fst)).compl
  have hfst : Measure.map Prod.fst ν = radialMeasure μ a σ :=
    map_fst_hopfInvariantMeasure hσ (Or.inl ha)
  have _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
  have h1sq_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ 1 + r.1 ^ 2) (radialMeasure μ a σ) :=
    (integrable_const 1).add (integrable_sq_radialMeasure μ ha hσ)
  have h1sq_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ 1 + p.1.1 ^ 2) ν := by
    have hm : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ 1 + r.1 ^ 2) (Measure.map Prod.fst ν) := by
      rwa [hfst]
    exact (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp hm
  have hR_out_bound : (∫ p, R_out.indicator (fun q ↦ 1 + q.1.1 ^ 2) p ∂ν) ≤
      c₃ * Real.exp (-c₄ / σ ^ 2) := by
    let S_rad : Set (Set.Ioi (0 : ℝ)) := {r | r.1 ∉ Set.Icc s₁ s₂}
    have hS_rad_meas : MeasurableSet S_rad :=
      (measurableSet_Icc.preimage measurable_subtype_coe).compl
    have hind_eq : (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
          R_out.indicator (fun q ↦ 1 + q.1.1 ^ 2) p) =
        fun p ↦ S_rad.indicator (fun r : Set.Ioi (0 : ℝ) ↦ 1 + r.1 ^ 2) p.1 := by
      ext p; by_cases hp : p.1 ∈ S_rad
      · have hp' : p ∈ R_out := hp
        rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
      · have hp' : p ∉ R_out := hp
        rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
    rw [hind_eq, ← integral_map measurable_fst.aemeasurable
      (by rw [hfst]; exact (h1sq_rad.indicator hS_rad_meas).aestronglyMeasurable),
      hfst, integral_indicator hS_rad_meas]
    exact hrad_decay σ hσ hσσ₀
  have hS₁c_bound : (∫ p, S₁ᶜ.indicator (fun q ↦ H q.2) p ∂ν) ≤
      Real.exp (-γ * Real.sin δ₁ ^ 2 / σ ^ 2) + c₃ * Real.exp (-c₄ / σ ^ 2) := by
    have hpt : ∀ p, S₁ᶜ.indicator (fun q ↦ H q.2) p ≤
        Real.exp (-γ * Real.sin δ₁ ^ 2 / σ ^ 2) + R_out.indicator (fun q ↦ 1 + q.1.1 ^ 2) p :=
      fun p ↦ by
      by_cases hp : p ∈ S₁
      · rw [Set.indicator_of_notMem (not_not_intro hp)]
        exact add_nonneg (Real.exp_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ by positivity) p)
      · rw [Set.indicator_of_mem hp]
        by_cases hr : p.1.1 ∈ Set.Icc s₁ s₂
        · have hd_gt : δ₁ < dist p.2 ψ₀ := by
            by_contra hle; push Not at hle; exact hp ⟨hr.1, hr.2, hle⟩
          have hd_pi2 : dist p.2 ψ₀ ≤ Real.pi / 2 := by
            rw [dist_eq_norm]
            exact (AddCircle.norm_le_half_period Real.pi Real.pi_pos.ne').trans_eq
              (by rw [abs_of_pos Real.pi_pos])
          have hsin_ge := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hd_pi2 hd_gt.le
          have hsin_nn := (Real.sin_pos_of_pos_of_lt_pi hδ₁_pos (by linarith [hδ₁_lt_pi2])).le
          have hH_le : H p.2 ≤ Real.exp (-γ * Real.sin δ₁ ^ 2 / σ ^ 2) := by
            dsimp only [H]; rw [hopfWeightSq_one_zero_sub_unstable]; refine Real.exp_le_exp.mpr ?_
            have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_nn hsin_ge 2)
              (show 0 ≤ γ / σ ^ 2 by positivity)
            have hid : -(γ / σ ^ 2) * Real.sin δ₁ ^ 2 = -γ * Real.sin δ₁ ^ 2 / σ ^ 2 := by ring
            linarith
          exact le_add_of_le_of_nonneg hH_le (Set.indicator_nonneg (fun _ _ ↦ by positivity) p)
        · rw [Set.indicator_of_mem (s := R_out) hr]
          linarith [hH_le_one p, Real.exp_nonneg (-γ * Real.sin δ₁ ^ 2 / σ ^ 2), sq_nonneg p.1.1]
    have hmono : (∫ p, S₁ᶜ.indicator (fun q ↦ H q.2) p ∂ν) ≤
        ∫ p, (Real.exp (-γ * Real.sin δ₁ ^ 2 / σ ^ 2) +
          R_out.indicator (fun q ↦ 1 + q.1.1 ^ 2) p) ∂ν :=
      integral_mono (hH_int.indicator hS₁_meas.compl)
        ((integrable_const _).add (h1sq_int.indicator hR_out_meas)) hpt
    rw [integral_add (integrable_const _) (h1sq_int.indicator hR_out_meas),
      integral_const, probReal_univ, one_smul] at hmono
    linarith [hR_out_bound]
  let M₀ : Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi) :=
    {p | s₁ ≤ p.1.1 ∧ p.1.1 ≤ s₂ ∧ δ ≤ dist p.2 ψ₀}
  have hM₀_meas : MeasurableSet M₀ :=
    ((isClosed_le continuous_const hr_cont).inter
      ((isClosed_le hr_cont continuous_const).inter
        (isClosed_le continuous_const (continuous_snd.dist continuous_const)))).measurableSet
  have hM₀c_pt : ∀ p, M₀ᶜ.indicator (fun q ↦ 1 + q.1.1 ^ 2) p ≤
      R_out.indicator (fun q ↦ 1 + q.1.1 ^ 2) p +
        ((1 + s₂ ^ 2) * Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2)) *
          S₁.indicator (fun q ↦ H q.2) p := fun p ↦ by
    by_cases hp : p ∈ M₀
    · rw [Set.indicator_of_notMem (not_not_intro hp)]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) p)
        (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) p))
    · rw [Set.indicator_of_mem hp]
      by_cases hr : p.1.1 ∈ Set.Icc s₁ s₂
      · have hd_lt : dist p.2 ψ₀ < δ := by
          by_contra hge; push Not at hge; exact hp ⟨hr.1, hr.2, hge⟩
        rw [Set.indicator_of_mem (s := S₁) ⟨hr.1, hr.2, hd_lt.le.trans hδ_lt_δ₁.le⟩]
        have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [dist_nonneg (x := p.2) (y := ψ₀)]) (by linarith [hδ_lt_δ₁, hδ₁_lt_pi2])
          hd_lt.le
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi dist_nonneg
          (by linarith [hd_lt, hδ_lt_δ₁, hδ₁_lt_pi2])
        have hexp_ge : 1 ≤ Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2) * H p.2 := by
          dsimp only [H]; rw [hopfWeightSq_one_zero_sub_unstable, ← Real.exp_add,
            Real.one_le_exp_iff]
          have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_nn hsin_le 2)
            (show 0 ≤ γ / σ ^ 2 by positivity)
          have hid : γ * Real.sin δ ^ 2 / σ ^ 2 + -(γ / σ ^ 2) * Real.sin (dist p.2 ψ₀) ^ 2 =
              (γ / σ ^ 2) * (Real.sin δ ^ 2 - Real.sin (dist p.2 ψ₀) ^ 2) := by ring
          rw [hid]; nlinarith
        have hprod : 1 + p.1.1 ^ 2 ≤
            ((1 + s₂ ^ 2) * Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2)) * H p.2 := by
          calc 1 + p.1.1 ^ 2 ≤ 1 + s₂ ^ 2 := by linarith [pow_le_pow_left₀ p.1.2.le hr.2 2]
            _ ≤ (1 + s₂ ^ 2) * (Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2) * H p.2) :=
                le_mul_of_one_le_right (by positivity) hexp_ge
            _ = _ := (mul_assoc _ _ _).symm
        linarith [Set.indicator_nonneg (s := R_out) (fun q _ ↦ show 0 ≤ 1 + q.1.1 ^ 2 by positivity)
          p]
      · rw [Set.indicator_of_mem (s := R_out) hr]
        exact le_add_of_nonneg_right
          (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) p))
  have hM₀c_int : (∫ p, M₀ᶜ.indicator (fun q ↦ 1 + q.1.1 ^ 2) p ∂ν) ≤
      ∫ p, (R_out.indicator (fun q ↦ 1 + q.1.1 ^ 2) p +
        ((1 + s₂ ^ 2) * Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2)) *
          S₁.indicator (fun q ↦ H q.2) p) ∂ν :=
    integral_mono (h1sq_int.indicator hM₀_meas.compl)
      ((h1sq_int.indicator hR_out_meas).add ((hH_int.indicator hS₁_meas).const_mul _)) hM₀c_pt
  rw [integral_indicator hM₀_meas.compl,
    integral_add (h1sq_int.indicator hR_out_meas) ((hH_int.indicator hS₁_meas).const_mul _),
    integral_const_mul] at hM₀c_int
  have hS₁_tot : Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2) *
      (∫ p, S₁.indicator (fun q ↦ H q.2) p ∂ν) ≤
      (B / A) * ((2 / κ₁ + c₃ * (2 / κ₂)) * Real.exp (-c₂ / σ ^ 2)) := by
    have hstep : Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2) *
        (∫ p, S₁.indicator (fun q ↦ H q.2) p ∂ν) ≤
        (B / A) * ((1 / σ ^ 2) * Real.exp (-κ₁ / σ ^ 2) +
          c₃ * ((1 / σ ^ 2) * Real.exp (-κ₂ / σ ^ 2))) := by
      have hmul := mul_le_mul_of_nonneg_left
        (hclaim2.trans (mul_le_mul_of_nonneg_left hS₁c_bound (by positivity)))
        (Real.exp_nonneg (γ * Real.sin δ ^ 2 / σ ^ 2))
      refine hmul.trans_eq ?_
      have he1 : Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2) * Real.exp (-γ * Real.sin δ₁ ^ 2 / σ ^ 2) =
          Real.exp (-κ₁ / σ ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [κ₁]; ring
      have he2 : Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2) * Real.exp (-c₄ / σ ^ 2) =
          Real.exp (-κ₂ / σ ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [κ₂]; ring
      calc Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2) *
            ((B / (A * σ ^ 2)) *
              (Real.exp (-γ * Real.sin δ₁ ^ 2 / σ ^ 2) + c₃ * Real.exp (-c₄ / σ ^ 2)))
        _ = (B / A) * ((1 / σ ^ 2) *
              (Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2) * Real.exp (-γ * Real.sin δ₁ ^ 2 / σ ^ 2)) +
            c₃ * ((1 / σ ^ 2) *
              (Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2) * Real.exp (-c₄ / σ ^ 2)))) := by ring
        _ = _ := by rw [he1, he2]
    have hk1 := inv_sq_mul_exp_neg_le (c₂ := c₂) hκ₁_pos hσ
      ((min_le_right _ _).trans (min_le_left _ _))
    have hk2 := inv_sq_mul_exp_neg_le (c₂ := c₂) hκ₂_pos hσ
      ((min_le_right _ _).trans (min_le_right _ _))
    calc Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2) * (∫ p, S₁.indicator (fun q ↦ H q.2) p ∂ν)
      _ ≤ (B / A) * ((2 / κ₁) * Real.exp (-c₂ / σ ^ 2) +
            c₃ * ((2 / κ₂) * Real.exp (-c₂ / σ ^ 2))) :=
          hstep.trans (mul_le_mul_of_nonneg_left
            (add_le_add hk1 (mul_le_mul_of_nonneg_left hk2 hc₃_pos.le)) (by positivity))
      _ = (B / A) * ((2 / κ₁ + c₃ * (2 / κ₂)) * Real.exp (-c₂ / σ ^ 2)) := by ring
  have hc4_exp : Real.exp (-c₄ / σ ^ 2) ≤ Real.exp (-c₂ / σ ^ 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg σ))
  calc (∫ p in M₀ᶜ, (1 + p.1.1 ^ 2) ∂ν)
    _ ≤ c₃ * Real.exp (-c₂ / σ ^ 2) +
          (1 + s₂ ^ 2) * ((B / A) * ((2 / κ₁ + c₃ * (2 / κ₂)) * Real.exp (-c₂ / σ ^ 2))) := by
        have h1 := hR_out_bound.trans (mul_le_mul_of_nonneg_left hc4_exp hc₃_pos.le)
        have h2 : ((1 + s₂ ^ 2) * Real.exp (γ * Real.sin δ ^ 2 / σ ^ 2)) *
            (∫ p, S₁.indicator (fun q ↦ H q.2) p ∂ν) ≤
            (1 + s₂ ^ 2) * ((B / A) * ((2 / κ₁ + c₃ * (2 / κ₂)) * Real.exp (-c₂ / σ ^ 2))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hS₁_tot (by positivity)
        linarith [hM₀c_int]
    _ = c₁ * Real.exp (-c₂ / σ ^ 2) := by dsimp only [c₁]; ring

end Papers.arxiv_2312_03962

end
