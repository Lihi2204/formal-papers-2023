module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletPower
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.RiemannHypothesis.Lindelof
public import Mathlib.NumberTheory.LSeries.Convolution

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import PaperLib.NumberTheory.LFunctions.HardyLittlewoodZeta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta

/-!
# Definitions, Density Exponents, Lindelöf Exponent, and Pintz Sequences

Formalizes the foundational definitions and basic inequalities of János Pintz,
*"A remark on density theorems for Riemann's zeta-function"* (`arXiv:2310.04544v1`, Sections 1–2):

- Zero-counting function `zetaZeroCountBox` (`zetaZeroCountBox_def`, `zetaZeroCountBox_eq`,
  `zetaZeroCountBox_eq_zero_of_one_le`) and upper-half-plane count `zetaZeroCountUpper`
  (`\eqref{eq:1.1}`), together with the conjugate-symmetry comparison
  `zetaZeroCountBox_le_two_mul_upper` and equivalence `isUpperDensityExponentBound_iff`
  (`IsUpperDensityExponentBound`).
- Admissible density exponent predicates `IsDensityExponentBound` (`\eqref{eq:1.2}`) and
  `IsEtaDensityExponentBound` (`\eqref{eq:1.11}`), and the zero-density exponents
  `densityExponent` (`A(σ)`, `densityExponent_eq_zero_of_one_le`) and `densityExponentEta`
  (`B(η) = A(1 - η)`, `densityExponentEta_def`, `densityExponentEta_eq_zero_of_nonpos`).
- Trivial bound `B(η) ≤ 1 / η` for `0 < η ≤ 1` (`densityExponentEta_le_inv`, used in
  Section 3, line 507).
- Vertical-line growth exponent `IsZetaGrowthExponent` and `lindelofMu` (`μ(α)`, `\eqref{eq:1.10}`),
  the equivalence `lindelofHypothesis_iff_lindelofMu_half` with `LindelofHypothesis`, vanishing
  `lindelofMu_eq_zero_of_one_le` (`lindelofMu_one`), and the Weyl--Hardy--Littlewood bound
  `\eqref{eq:2.1}` (`lindelofMu_alphaSeq_le`).
- Pintz's sequences `alphaSeq` (`alphaSeq_def`), `uSeq` (`uSeq_def`), `vSeq` (`vSeq_def`) and
  explicit bounds (`\eqref{eq:2.3}`–`\eqref{eq:2.6}`).
- Truncated Möbius mollifier `mollifierPoly` (`mollifierPoly_def`, `norm_mollifierPoly_le_nat`,
  `differentiable_mollifierPoly_add`) and Dirichlet convolution coefficients `mollifierCoeff`
  (`mollifierCoeff_zero`, `mollifierCoeff_one`, `mollifierCoeff_eq_zero_of_le`,
  `norm_mollifierCoeff_le_iterDivCount`, `LSeries_mollifierCoeff_eq`) for `\eqref{eq:3.6}`.
-/

open scoped Real Topology ComplexConjugate ArithmeticFunction LSeries.notation
open Complex Filter Set

namespace Papers.arxiv_2310_04544

/-! ### Section 1: Logarithmic Growth Helper -/

/-- For every `k : ℕ` and `ε > 0`, there exists `C > 0` such that
`(Real.log (x + 2)) ^ k ≤ C * x ^ ε` for all `x ≥ 1`. -/
public theorem exists_log_add_two_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log (x + 2)) ^ k ≤ C * x ^ ε := by
  induction k generalizing ε with
  | zero =>
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    simp [Real.one_le_rpow hx hε.le]
  | succ k ih =>
    obtain ⟨C₀, hC₀, hih⟩ := ih (half_pos hε)
    have hε2 : 0 < ε / 2 := half_pos hε
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    set C₁ : ℝ := Real.log 3 + 1 / (ε / 2)
    refine ⟨C₀ * C₁, by positivity, fun x hx ↦ ?_⟩
    have hxpos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
    have hpow_ge1 : 1 ≤ x ^ (ε / 2) := Real.one_le_rpow hx hε2.le
    have hlog_step : Real.log (x + 2) ≤ C₁ * x ^ (ε / 2) := by
      have h1 : Real.log (x + 2) ≤ Real.log (3 * x) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
      have hlogx : Real.log x ≤ x ^ (ε / 2) / (ε / 2) := by
        have h2 : Real.log (x ^ (ε / 2)) ≤ x ^ (ε / 2) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
        rw [Real.log_rpow hxpos] at h2
        rw [le_div_iff₀ hε2]
        linarith
      have hlog3 : Real.log 3 ≤ Real.log 3 * x ^ (ε / 2) :=
        le_mul_of_one_le_right hlog3_pos.le hpow_ge1
      have hdiv : x ^ (ε / 2) / (ε / 2) = (1 / (ε / 2)) * x ^ (ε / 2) := by ring
      dsimp only [C₁]
      linarith
    calc (Real.log (x + 2)) ^ (k + 1)
        = (Real.log (x + 2)) ^ k * Real.log (x + 2) := pow_succ _ k
      _ ≤ (C₀ * x ^ (ε / 2)) * (C₁ * x ^ (ε / 2)) :=
          mul_le_mul (hih x hx) hlog_step hlog_nn (by positivity)
      _ = (C₀ * C₁) * (x ^ (ε / 2) * x ^ (ε / 2)) := by ring
      _ = (C₀ * C₁) * x ^ ε := by
          rw [← Real.rpow_add hxpos, add_halves]

/-! ### Section 2: Zero-Counting Functions and Density Exponents -/

/-- Zero-counting function `N(σ, T)` in the symmetric critical-strip box `[σ, 1] × [-T, T]`,
counting zeros of `riemannZeta` with multiplicity (`\eqref{eq:1.1}`). -/
public noncomputable def zetaZeroCountBox (σ T : ℝ) : ℕ :=
  ∑ ρ ∈ RiemannZeta.zetaZerosInBox σ T, RiemannZeta.zetaZeroOrder ρ

/-- Definitional expansion of `zetaZeroCountBox` over `RiemannZeta.zetaZerosInBox`. -/
public theorem zetaZeroCountBox_def (σ T : ℝ) :
    zetaZeroCountBox σ T = ∑ ρ ∈ RiemannZeta.zetaZerosInBox σ T, RiemannZeta.zetaZeroOrder ρ := by
  rfl

/-- Bridge identifying `zetaZeroCountBox` with `RiemannZeta.zetaZeroCount`. -/
public theorem zetaZeroCountBox_eq (σ T : ℝ) :
    zetaZeroCountBox σ T = RiemannZeta.zetaZeroCount σ T := by
  rfl

/-- For `σ ≥ 1`, `zetaZeroCountBox σ T = 0` since `riemannZeta` has no zeros with `Re s ≥ 1`. -/
public theorem zetaZeroCountBox_eq_zero_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) (T : ℝ) :
    zetaZeroCountBox σ T = 0 := by
  rw [zetaZeroCountBox_def]
  refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  obtain ⟨hζ, hlo, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
  exact absurd hζ (riemannZeta_ne_zero_of_one_le_re (hσ.trans hlo))

/-- Upper-half-plane zero-counting function `N⁺(σ, T)` in `[σ, 1] × [0, T]`, counting zeros of
`riemannZeta` with multiplicity (`\eqref{eq:1.1}`). -/
public noncomputable def zetaZeroCountUpper (σ T : ℝ) : ℕ :=
  ∑ ρ ∈ (RiemannZeta.zetaZerosInBox σ T).filter (fun ρ : ℂ ↦ 0 ≤ ρ.im),
    RiemannZeta.zetaZeroOrder ρ

/-- `zetaZeroCountUpper σ T ≤ zetaZeroCountBox σ T`. -/
public theorem zetaZeroCountUpper_le_box (σ T : ℝ) :
    zetaZeroCountUpper σ T ≤ zetaZeroCountBox σ T :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private lemma analyticAt_conj_conj {g : ℂ → ℂ} {ρ : ℂ} (hg : AnalyticAt ℂ g ρ) :
    AnalyticAt ℂ (fun z : ℂ ↦ conj (g (conj z))) (conj ρ) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hg ⊢
  have hcont : Tendsto (fun z : ℂ ↦ conj z) (𝓝 (conj ρ)) (𝓝 ρ) := by
    have h0 := (Complex.continuous_conj.continuousAt (x := conj ρ)).tendsto
    rwa [Complex.conj_conj] at h0
  filter_upwards [hcont.eventually hg] with z hz
  have hd : HasDerivAt g (deriv g (conj z)) (conj z) := hz.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  refine (hasDerivAt_iff_tendsto_slope_zero.mpr ?_).differentiableAt
    (f' := conj (deriv g (conj z)))
  have hmap0 : Tendsto (fun t : ℂ ↦ conj t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht h0 ↦
      ht (by simpa using congrArg conj h0)⟩
    have h0 := (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto
    rw [map_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h1 := (Complex.continuous_conj.continuousAt (x := deriv g (conj z))).tendsto.comp
    (hd.comp hmap0)
  refine h1.congr fun t ↦ ?_
  simp [Function.comp_apply, smul_eq_mul]

private lemma riemannZeta₁_conj_eq (z : ℂ) :
    riemannZeta₁ (conj z) = conj (riemannZeta₁ z) := by
  rcases eq_or_ne z 1 with rfl | hz1
  · simp [riemannZeta₁_one]
  · have hcz1 : conj z ≠ 1 := fun h ↦ hz1 (by simpa using congrArg conj h)
    have h1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]
    have h2 : riemannZeta₁ (conj z) = (conj z - 1) * riemannZeta (conj z) := by
      rw [riemannZeta_eq_inv_sub_mul hcz1]; field_simp [sub_ne_zero.mpr hcz1]
    rw [h2, riemannZeta_conj, h1, map_mul, map_sub, map_one]

private lemma zetaZeroOrder_conj (ρ : ℂ) :
    RiemannZeta.zetaZeroOrder (conj ρ) = RiemannZeta.zetaZeroOrder ρ := by
  have hle : ∀ z : ℂ, RiemannZeta.zetaZeroOrder (conj z) ≤ RiemannZeta.zetaZeroOrder z := by
    intro z
    set n : ℕ := RiemannZeta.zetaZeroOrder z
    have hmero_z : MeromorphicAt riemannZeta₁ z :=
      (RiemannZeta.analyticAt_riemannZeta₁ z).meromorphicAt
    have hmero_cz : MeromorphicAt riemannZeta₁ (conj z) :=
      (RiemannZeta.analyticAt_riemannZeta₁ (conj z)).meromorphicAt
    have hord_z := RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq z
    obtain ⟨g, hg_an, hg_ne, hgev⟩ := (meromorphicOrderAt_eq_int_iff hmero_z).mp hord_z
    have hord_cz : meromorphicOrderAt riemannZeta₁ (conj z) = ((n : ℤ) : WithTop ℤ) := by
      refine (meromorphicOrderAt_eq_int_iff hmero_cz).mpr
        ⟨fun w ↦ conj (g (conj w)), analyticAt_conj_conj hg_an, ?_, ?_⟩
      · dsimp only
        rw [Complex.conj_conj]
        exact map_ne_zero_iff _ (RingHom.injective _) |>.mpr hg_ne
      · have hmap : Tendsto (fun w : ℂ ↦ conj w) (𝓝[≠] (conj z)) (𝓝[≠] z) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, eventually_nhdsWithin_of_forall fun w hw h ↦
            hw (by simpa using congrArg conj h)⟩
          have ht := (Complex.continuous_conj.continuousAt (x := conj z)).tendsto
          rw [Complex.conj_conj] at ht
          exact ht.mono_left nhdsWithin_le_nhds
        filter_upwards [hmap.eventually hgev] with w hw
        have hcw := congrArg conj hw
        rw [← riemannZeta₁_conj_eq, Complex.conj_conj] at hcw
        rw [hcw]
        dsimp only [n]
        simp [smul_eq_mul, zpow_natCast]
    rw [RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq] at hord_cz
    have hinj : (RiemannZeta.zetaZeroOrder (conj z) : ℤ) = (n : ℤ) :=
      WithTop.coe_injective hord_cz
    exact (Int.ofNat_inj.mp hinj).le
  exact le_antisymm (hle ρ) (by simpa only [Complex.conj_conj] using hle (conj ρ))

/-- Conjugate symmetry of zeros of `riemannZeta` gives
`zetaZeroCountBox σ T ≤ 2 * zetaZeroCountUpper σ T` for all `σ, T : ℝ` (`\eqref{eq:1.1}`). -/
public theorem zetaZeroCountBox_le_two_mul_upper (σ T : ℝ) :
    zetaZeroCountBox σ T ≤ 2 * zetaZeroCountUpper σ T := by
  classical
  set Z : Finset ℂ := RiemannZeta.zetaZerosInBox σ T
  set Z_pos : Finset ℂ := Z.filter (fun ρ : ℂ ↦ 0 ≤ ρ.im)
  set Z_neg : Finset ℂ := Z.filter (fun ρ : ℂ ↦ ¬ 0 ≤ ρ.im)
  have hsplit : zetaZeroCountBox σ T =
      (∑ ρ ∈ Z_pos, RiemannZeta.zetaZeroOrder ρ) +
        (∑ ρ ∈ Z_neg, RiemannZeta.zetaZeroOrder ρ) := by
    rw [zetaZeroCountBox_def]
    exact (Finset.sum_filter_add_sum_filter_not Z (fun ρ : ℂ ↦ 0 ≤ ρ.im) _).symm
  have hneg_le : ∑ ρ ∈ Z_neg, RiemannZeta.zetaZeroOrder ρ ≤ zetaZeroCountUpper σ T := by
    have himg_sub : Z_neg.image conj ⊆ Z_pos := by
      intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ ⊢
      obtain ⟨⟨hζ, hlo, hhi, him⟩, hneg⟩ := hρ
      refine ⟨⟨?_, by simpa using hlo, by simpa using hhi, by simpa using him⟩, ?_⟩
      · rw [riemannZeta_conj, hζ, map_zero]
      · simp only [Complex.conj_im]; linarith
    have heq_img : ∑ w ∈ Z_neg.image conj, RiemannZeta.zetaZeroOrder w =
        ∑ ρ ∈ Z_neg, RiemannZeta.zetaZeroOrder ρ := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ RingHom.injective _ h]
      exact Finset.sum_congr rfl fun ρ _ ↦ zetaZeroOrder_conj ρ
    rw [← heq_img]
    exact Finset.sum_le_sum_of_subset himg_sub
  have hpos_eq : ∑ ρ ∈ Z_pos, RiemannZeta.zetaZeroOrder ρ = zetaZeroCountUpper σ T := rfl
  rw [hsplit, hpos_eq, two_mul]
  exact Nat.add_le_add_left hneg_le _

/-- Upper-half-plane admissible zero-density exponent predicate (`\eqref{eq:1.1}`–`\eqref{eq:1.2}`):
`N⁺(σ, T) ≪_ε T ^ (A * (1 - σ) + ε)` for all `ε > 0` and `T ≥ 2`. -/
@[expose] public def IsUpperDensityExponentBound (σ A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    (zetaZeroCountUpper σ T : ℝ) ≤ C * T ^ (A * (1 - σ) + ε)

/-- `zetaZeroCountBox σ T` is antitone in `σ`. -/
public theorem zetaZeroCountBox_anti_left {σ₁ σ₂ T : ℝ} (hσ : σ₁ ≤ σ₂) :
    zetaZeroCountBox σ₂ T ≤ zetaZeroCountBox σ₁ T :=
  RiemannZeta.zetaZeroCount_anti_left hσ

/-- `zetaZeroCountBox σ T` is monotone in `T`. -/
public theorem zetaZeroCountBox_mono_right {σ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zetaZeroCountBox σ T₁ ≤ zetaZeroCountBox σ T₂ :=
  RiemannZeta.zetaZeroCount_mono_right hT

/-- Admissible zero-density exponent predicate at abscissa `σ`:
`N(σ, T) ≪_ε T ^ (A * (1 - σ) + ε)` for all `ε > 0` and `T ≥ 2` (`\eqref{eq:1.2}`). -/
@[expose] public def IsDensityExponentBound (σ A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    (zetaZeroCountBox σ T : ℝ) ≤ C * T ^ (A * (1 - σ) + ε)

/-- Equivalence between Pintz's upper-half-plane density bound `IsUpperDensityExponentBound`
and the symmetric critical-strip bound `IsDensityExponentBound` (`\eqref{eq:1.1}`–`\eqref{eq:1.2}`).
-/
public theorem isUpperDensityExponentBound_iff (σ A : ℝ) :
    IsUpperDensityExponentBound σ A ↔ IsDensityExponentBound σ A := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨C, hC, hbd⟩ := h ε hε
    refine ⟨2 * C, by positivity, fun T hT ↦ ?_⟩
    have h2 : (zetaZeroCountBox σ T : ℝ) ≤ 2 * (zetaZeroCountUpper σ T : ℝ) := by
      exact_mod_cast zetaZeroCountBox_le_two_mul_upper σ T
    calc (zetaZeroCountBox σ T : ℝ) ≤ 2 * (zetaZeroCountUpper σ T : ℝ) := h2
      _ ≤ 2 * (C * T ^ (A * (1 - σ) + ε)) := mul_le_mul_of_nonneg_left (hbd T hT) zero_le_two
      _ = (2 * C) * T ^ (A * (1 - σ) + ε) := by ring
  · obtain ⟨C, hC, hbd⟩ := h ε hε
    refine ⟨C, hC, fun T hT ↦ ?_⟩
    have hle : (zetaZeroCountUpper σ T : ℝ) ≤ (zetaZeroCountBox σ T : ℝ) := by
      exact_mod_cast zetaZeroCountUpper_le_box σ T
    exact hle.trans (hbd T hT)

/-- Admissible zero-density exponent predicate parameterized by `η = 1 - σ`:
`N(1 - η, T) ≪_ε T ^ (B * η + ε)` for all `ε > 0` and `T ≥ 2` (`\eqref{eq:1.11}`). -/
@[expose] public def IsEtaDensityExponentBound (η B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    (zetaZeroCountBox (1 - η) T : ℝ) ≤ C * T ^ (B * η + ε)

/-- `IsEtaDensityExponentBound η B` is equivalent to `IsDensityExponentBound (1 - η) B`. -/
public theorem isEtaDensityExponentBound_iff (η B : ℝ) :
    IsEtaDensityExponentBound η B ↔ IsDensityExponentBound (1 - η) B := by
  have h1 : 1 - (1 - η) = η := by ring
  simp only [IsEtaDensityExponentBound, IsDensityExponentBound, h1]

/-- Monotonicity of `IsDensityExponentBound` in the exponent `A` when `σ ≤ 1`. -/
public theorem IsDensityExponentBound.mono {σ A₁ A₂ : ℝ} (hσ : σ ≤ 1) (hA : A₁ ≤ A₂)
    (h : IsDensityExponentBound σ A₁) : IsDensityExponentBound σ A₂ := by
  intro ε hε
  obtain ⟨C, hC, hbd⟩ := h ε hε
  refine ⟨C, hC, fun T hT ↦ (hbd T hT).trans ?_⟩
  have h1σ : 0 ≤ 1 - σ := by linarith
  have hexp : A₁ * (1 - σ) + ε ≤ A₂ * (1 - σ) + ε := by nlinarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) hC.le

/-- Monotonicity of `IsEtaDensityExponentBound` in the exponent `B` when `0 ≤ η`. -/
public theorem IsEtaDensityExponentBound.mono {η B₁ B₂ : ℝ} (hη : 0 ≤ η) (hB : B₁ ≤ B₂)
    (h : IsEtaDensityExponentBound η B₁) : IsEtaDensityExponentBound η B₂ :=
  (isEtaDensityExponentBound_iff η B₂).mpr
    (((isEtaDensityExponentBound_iff η B₁).mp h).mono (by linarith) hB)

/-- Zero-density exponent `A(σ)` (`\eqref{eq:1.2}`), defined as the infimum of admissible
nonnegative exponents `A ≥ 0` with `N(σ, T) ≪_ε T ^ (A * (1 - σ) + ε)`. -/
public noncomputable def densityExponent (σ : ℝ) : ℝ :=
  sInf {A : ℝ | 0 ≤ A ∧ IsDensityExponentBound σ A}

/-- Zero-density exponent `B(η) := A(1 - η)` (`\eqref{eq:1.11}`). -/
public noncomputable def densityExponentEta (η : ℝ) : ℝ :=
  densityExponent (1 - η)

/-- Definitional expansion of `densityExponentEta`. -/
public theorem densityExponentEta_def (η : ℝ) :
    densityExponentEta η = densityExponent (1 - η) := by
  rfl

/-- `0 ≤ densityExponent σ`. -/
public theorem densityExponent_nonneg (σ : ℝ) : 0 ≤ densityExponent σ :=
  Real.sInf_nonneg fun _ hA ↦ hA.1

/-- `0 ≤ densityExponentEta η`. -/
public theorem densityExponentEta_nonneg (η : ℝ) : 0 ≤ densityExponentEta η :=
  densityExponent_nonneg (1 - η)

/-- Any nonnegative admissible exponent `A` bounds `densityExponent σ` from above. -/
public theorem densityExponent_le_of_isDensityExponentBound {σ A : ℝ} (hA : 0 ≤ A)
    (h : IsDensityExponentBound σ A) : densityExponent σ ≤ A :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hA, h⟩

/-- Any nonnegative admissible exponent `B` bounds `densityExponentEta η` from above. -/
public theorem densityExponentEta_le_of_isEtaDensityExponentBound {η B : ℝ} (hB : 0 ≤ B)
    (h : IsEtaDensityExponentBound η B) : densityExponentEta η ≤ B :=
  densityExponent_le_of_isDensityExponentBound hB ((isEtaDensityExponentBound_iff η B).mp h)

/-- For `σ ≥ 1`, `N(σ, T) = 0` for all `T` since `riemannZeta` has no zeros with `Re s ≥ 1`,
hence `densityExponent σ = 0`. -/
public theorem densityExponent_eq_zero_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) :
    densityExponent σ = 0 := by
  refine le_antisymm ?_ (densityExponent_nonneg σ)
  refine densityExponent_le_of_isDensityExponentBound le_rfl fun _ε _hε ↦ ?_
  refine ⟨1, zero_lt_one, fun T _hT ↦ ?_⟩
  rw [zetaZeroCountBox_eq_zero_of_one_le hσ T, Nat.cast_zero]
  positivity

/-- Equivalently, `densityExponentEta η = 0` whenever `η ≤ 0`. -/
public theorem densityExponentEta_eq_zero_of_nonpos {η : ℝ} (hη : η ≤ 0) :
    densityExponentEta η = 0 :=
  densityExponent_eq_zero_of_one_le (by linarith)

/-- Trivial density exponent bound `IsDensityExponentBound σ (1 / (1 - σ))` for `0 ≤ σ < 1`,
deduced from `N(σ, T) ≤ N(0, T) ≪ T log T`. -/
public theorem isDensityExponentBound_trivial {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    IsDensityExponentBound σ (1 / (1 - σ)) := by
  obtain ⟨C₀, hC₀, hzero⟩ := RiemannZeta.exists_zetaZeroCount_zero_le
  intro ε hε
  obtain ⟨C₁, hC₁, hlog⟩ := exists_log_add_two_pow_le_rpow 1 hε
  refine ⟨C₀ * C₁, by positivity, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := by linarith
  have h1σ : 1 - σ ≠ 0 := by linarith
  have hexp : 1 / (1 - σ) * (1 - σ) + ε = 1 + ε := by field_simp [h1σ]
  have hcount : (zetaZeroCountBox σ T : ℝ) ≤ (zetaZeroCountBox 0 T : ℝ) := by
    exact_mod_cast zetaZeroCountBox_anti_left hσ0
  have hlogT : Real.log T ≤ C₁ * T ^ ε := by
    calc Real.log T ≤ (Real.log (T + 2)) ^ 1 := by
          rw [pow_one]; exact Real.log_le_log hTpos (by linarith)
      _ ≤ C₁ * T ^ ε := hlog T (by linarith)
  calc (zetaZeroCountBox σ T : ℝ)
      ≤ (zetaZeroCountBox 0 T : ℝ) := hcount
    _ = (RiemannZeta.zetaZeroCount 0 T : ℝ) := by rw [zetaZeroCountBox_eq]
    _ ≤ C₀ * T * Real.log T := hzero T hT
    _ ≤ C₀ * T * (C₁ * T ^ ε) := by gcongr
    _ = (C₀ * C₁) * (T ^ (1 : ℝ) * T ^ ε) := by rw [Real.rpow_one]; ring
    _ = (C₀ * C₁) * T ^ (1 / (1 - σ) * (1 - σ) + ε) := by
        rw [← Real.rpow_add hTpos, hexp]

/-- `IsDensityExponentBound σ (densityExponent σ)` holds for all `0 ≤ σ ≤ 1`. -/
public theorem isDensityExponentBound_densityExponent {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    IsDensityExponentBound σ (densityExponent σ) := by
  have hne : {A : ℝ | 0 ≤ A ∧ IsDensityExponentBound σ A}.Nonempty := by
    rcases eq_or_lt_of_le hσ1 with rfl | hlt
    · refine ⟨0, le_refl 0, fun ε _hε ↦ ⟨1, zero_lt_one, fun T _hT ↦ ?_⟩⟩
      rw [zetaZeroCountBox_eq_zero_of_one_le le_rfl T, Nat.cast_zero]
      positivity
    · exact ⟨1 / (1 - σ), one_div_nonneg.mpr (by linarith), isDensityExponentBound_trivial hσ0 hlt⟩
  intro ε hε
  rcases eq_or_lt_of_le hσ1 with rfl | hlt
  · have hA0 : densityExponent 1 = 0 :=
      le_antisymm (densityExponent_le_of_isDensityExponentBound (le_refl 0)
        (fun _ε' _hε' ↦ ⟨1, zero_lt_one, fun T _hT ↦ by
          rw [zetaZeroCountBox_eq_zero_of_one_le le_rfl T, Nat.cast_zero]; positivity⟩))
        (densityExponent_nonneg 1)
    obtain ⟨A, _, hA⟩ := hne
    have h1 : 1 - (1 : ℝ) = 0 := sub_self 1
    simpa [hA0, h1] using hA ε hε
  · have h1σ : 0 < 1 - σ := by linarith
    have hδ : 0 < ε / (2 * (1 - σ)) := by positivity
    obtain ⟨A, hA_mem, hAlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
    have hA_le : A ≤ densityExponent σ + ε / (2 * (1 - σ)) := hAlt.le
    obtain ⟨C, hC, hbd⟩ := hA_mem.2 (ε / 2) (half_pos hε)
    refine ⟨C, hC, fun T hT ↦ (hbd T hT).trans ?_⟩
    have hexp : A * (1 - σ) + ε / 2 ≤ densityExponent σ * (1 - σ) + ε := by
      have hmul : A * (1 - σ) ≤ (densityExponent σ + ε / (2 * (1 - σ))) * (1 - σ) :=
        mul_le_mul_of_nonneg_right hA_le h1σ.le
      have hcancel : (densityExponent σ + ε / (2 * (1 - σ))) * (1 - σ) =
          densityExponent σ * (1 - σ) + ε / 2 := by
        field_simp [h1σ.ne']
      linarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) hC.le

/-- `IsEtaDensityExponentBound η (densityExponentEta η)` holds for all `0 ≤ η ≤ 1`. -/
public theorem isEtaDensityExponentBound_densityExponentEta {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    IsEtaDensityExponentBound η (densityExponentEta η) :=
  (isEtaDensityExponentBound_iff η (densityExponentEta η)).mpr
    (isDensityExponentBound_densityExponent (by linarith) (by linarith))

/-- Trivial density bound `B(η) ≤ 1 / η` for `0 < η ≤ 1` (used in Section 3, line 507). -/
public theorem densityExponentEta_le_inv {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    densityExponentEta η ≤ 1 / η := by
  have htriv : IsEtaDensityExponentBound η (1 / η) := by
    rw [isEtaDensityExponentBound_iff]
    convert isDensityExponentBound_trivial (σ := 1 - η) (by linarith) (by linarith) using 2
    ring
  exact densityExponentEta_le_of_isEtaDensityExponentBound (by positivity) htriv

/-! ### Section 3: Lindelöf Vertical Growth Exponent `μ(α)` and Pintz Sequences -/

/-- Admissible vertical-line growth exponent `μ` at abscissa `α`:
`‖ζ(s)‖ ≪_ε |Im s| ^ (μ + ε)` for all `s` with `α ≤ s.re` and `1 ≤ |s.im|` (`\eqref{eq:1.10}`). -/
@[expose] public def IsZetaGrowthExponent (α μ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, α ≤ s.re → 1 ≤ |s.im| →
    ‖riemannZeta s‖ ≤ C * |s.im| ^ (μ + ε)

/-- Monotonicity of `IsZetaGrowthExponent` in the exponent `μ`. -/
public theorem IsZetaGrowthExponent.mono_mu {α μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    (h : IsZetaGrowthExponent α μ₁) : IsZetaGrowthExponent α μ₂ := by
  intro ε hε
  obtain ⟨C, hC, hbd⟩ := h ε hε
  refine ⟨C, hC, fun s hs him ↦ (hbd s hs him).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le him (by linarith)) hC.le

/-- Antitonicity of `IsZetaGrowthExponent` in the abscissa `α`. -/
public theorem IsZetaGrowthExponent.mono_alpha {α₁ α₂ μ : ℝ} (hα : α₁ ≤ α₂)
    (h : IsZetaGrowthExponent α₁ μ) : IsZetaGrowthExponent α₂ μ :=
  fun ε hε ↦ let ⟨C, hC, hbd⟩ := h ε hε; ⟨C, hC, fun s hs him ↦ hbd s (hα.trans hs) him⟩

/-- Vertical-line growth exponent `μ(α)` (`\eqref{eq:1.10}`), defined as the infimum of
admissible nonnegative exponents `μ ≥ 0` with `‖ζ(s)‖ ≪_ε |Im s| ^ (μ + ε)` for `Re s ≥ α`. -/
public noncomputable def lindelofMu (α : ℝ) : ℝ :=
  sInf {μ : ℝ | 0 ≤ μ ∧ IsZetaGrowthExponent α μ}

/-- `0 ≤ lindelofMu α`. -/
public theorem lindelofMu_nonneg (α : ℝ) : 0 ≤ lindelofMu α :=
  Real.sInf_nonneg fun _ hμ ↦ hμ.1

/-- Any nonnegative admissible growth exponent `μ` bounds `lindelofMu α` from above. -/
public theorem lindelofMu_le_of_isZetaGrowthExponent {α μ : ℝ} (hμ : 0 ≤ μ)
    (h : IsZetaGrowthExponent α μ) : lindelofMu α ≤ μ :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hμ, h⟩

/-- Pintz's dyadic abscissa sequence `α_ℓ := 1 - 2 ^ (-ℓ)` (`\eqref{eq:2.3}`). -/
public noncomputable def alphaSeq (ℓ : ℕ) : ℝ :=
  1 - (2 : ℝ) ^ (-(ℓ : ℤ))

/-- Definitional expansion of `alphaSeq`. -/
public theorem alphaSeq_def (ℓ : ℕ) : alphaSeq ℓ = 1 - (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  rfl

@[simp] public theorem alphaSeq_zero : alphaSeq 0 = 0 := by norm_num [alphaSeq]

@[simp] public theorem alphaSeq_one : alphaSeq 1 = 1 / 2 := by norm_num [alphaSeq]

@[simp] public theorem alphaSeq_two : alphaSeq 2 = 3 / 4 := by norm_num [alphaSeq]

/-- `0 ≤ alphaSeq ℓ` for every `ℓ : ℕ`. -/
public theorem alphaSeq_nonneg (ℓ : ℕ) : 0 ≤ alphaSeq ℓ := by
  dsimp only [alphaSeq]
  rw [zpow_neg, zpow_natCast]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
  have h2 : ((2 : ℝ) ^ ℓ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  linarith

/-- `alphaSeq ℓ < 1` for every `ℓ : ℕ`. -/
public theorem alphaSeq_lt_one (ℓ : ℕ) : alphaSeq ℓ < 1 := by
  dsimp only [alphaSeq]
  have : 0 < (2 : ℝ) ^ (-(ℓ : ℤ)) := by positivity
  linarith

/-- Weyl--Hardy--Littlewood growth exponent at `α_ℓ = 1 - 2 ^ (-ℓ)` (`\eqref{eq:2.1}`):
`IsZetaGrowthExponent (alphaSeq ℓ) (1 / ((ℓ + 2) * 2 ^ ℓ))` for every `ℓ : ℕ`. -/
public theorem isZetaGrowthExponent_alphaSeq (ℓ : ℕ) :
    IsZetaGrowthExponent (alphaSeq ℓ) (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) := by
  obtain ⟨C₀, hC₀, hhl⟩ := RiemannZeta.exists_norm_riemannZeta_weyl_hardy_littlewood ℓ
  intro ε hε
  obtain ⟨C₁, hC₁, hlog⟩ := exists_log_add_two_pow_le_rpow (ℓ + 1) hε
  refine ⟨C₀ * C₁, by positivity, fun s hs him ↦ ?_⟩
  have him_pos : 0 < |s.im| := by linarith
  have h1 := hhl s hs him
  have h2 := hlog |s.im| him
  calc ‖riemannZeta s‖
      ≤ C₀ * |s.im| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
          (Real.log (|s.im| + 2)) ^ (ℓ + 1) := h1
    _ ≤ C₀ * |s.im| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) * (C₁ * |s.im| ^ ε) := by
        gcongr
    _ = (C₀ * C₁) * (|s.im| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) * |s.im| ^ ε) := by ring
    _ = (C₀ * C₁) * |s.im| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ) + ε) := by
        rw [← Real.rpow_add him_pos]

/-- Weyl--Hardy--Littlewood bound `\eqref{eq:2.1}`:
`μ(1 - 2 ^ (-ℓ)) ≤ 1 / ((ℓ + 2) * 2 ^ ℓ)` for all `ℓ : ℕ`. -/
public theorem lindelofMu_alphaSeq_le (ℓ : ℕ) :
    lindelofMu (alphaSeq ℓ) ≤ 1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ) :=
  lindelofMu_le_of_isZetaGrowthExponent (by positivity) (isZetaGrowthExponent_alphaSeq ℓ)

/-- `μ(0) ≤ 1 / 2` (`\eqref{eq:2.1}` at `ℓ = 0`, Remark 5). -/
public theorem lindelofMu_zero_le_half : lindelofMu 0 ≤ 1 / 2 := by
  have h := lindelofMu_alphaSeq_le 0
  norm_num at h
  exact h

/-- `μ(1 / 2) ≤ 1 / 6` (`\eqref{eq:2.1}` at `ℓ = 1`, Hardy--Littlewood). -/
public theorem lindelofMu_half_le_sixth : lindelofMu (1 / 2) ≤ 1 / 6 := by
  have h := lindelofMu_alphaSeq_le 1
  norm_num at h
  exact h

/-- `IsZetaGrowthExponent α (lindelofMu α)` holds for every `α ≥ 0`. -/
public theorem isZetaGrowthExponent_lindelofMu {α : ℝ} (hα : 0 ≤ α) :
    IsZetaGrowthExponent α (lindelofMu α) := by
  have hne : {μ : ℝ | 0 ≤ μ ∧ IsZetaGrowthExponent α μ}.Nonempty := by
    refine ⟨1 / 2, by norm_num, (IsZetaGrowthExponent.mono_alpha hα ?_)⟩
    simpa using isZetaGrowthExponent_alphaSeq 0
  intro ε hε
  obtain ⟨μ, hμ_mem, hμlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨C, hC, hbd⟩ := hμ_mem.2 (ε / 2) (half_pos hε)
  refine ⟨C, hC, fun s hs him ↦ (hbd s hs him).trans ?_⟩
  have hle : μ + ε / 2 ≤ lindelofMu α + ε := by dsimp only [lindelofMu]; linarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le him hle) hC.le

/-- `lindelofMu` is antitone on `[0, ∞)`. -/
public theorem lindelofMu_anti {α₁ α₂ : ℝ} (hα0 : 0 ≤ α₁) (hα : α₁ ≤ α₂) :
    lindelofMu α₂ ≤ lindelofMu α₁ :=
  lindelofMu_le_of_isZetaGrowthExponent (lindelofMu_nonneg α₁)
    ((isZetaGrowthExponent_lindelofMu hα0).mono_alpha hα)

/-- Phragmén--Lindelöf strip propagation from `Re s = 1 / 2` to `1 / 2 ≤ Re s ≤ 2` under the
Lindelöf Hypothesis. -/
private lemma isZetaGrowthExponent_half_of_lindelofHypothesis (hLH : LindelofHypothesis) :
    IsZetaGrowthExponent (1 / 2) 0 := by
  intro ε hε
  obtain ⟨C_half, hC_half, h_half⟩ := lindelofHypothesis_iff_forall_abs.mp hLH ε hε
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip (1 / 2) 2
  have hcomp : IsCompact (Set.Icc (1 / 2 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  set M₁ : ℝ := max 1 M₀
  set C_zero : ℝ := max 2 (8 * Real.exp 4 * max 1 C_half * Real.exp (ε ^ 2 / 4) * (2 : ℝ) ^ ε)
  refine ⟨C_zero, by positivity, fun s hs_re hs_im ↦ ?_⟩
  set t : ℝ := s.im
  have ht : 1 ≤ |t| := hs_im
  have htpos : 0 < |t| := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ |t| ^ ε := Real.one_le_rpow ht hε.le
  by_cases hs2 : 2 ≤ s.re
  · have hz := RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < s.re)
    have hinv : 1 / (s.re - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc ‖riemannZeta s‖ ≤ 2 := by linarith
      _ ≤ C_zero := le_max_left _ _
      _ ≤ C_zero * |t| ^ (0 + ε) := by
          rw [zero_add]; exact le_mul_of_one_le_right (by positivity) hpow_ge1
  · push Not at hs2
    let h : ℂ → ℂ := fun w ↦
      Complex.exp ((w - s) ^ 2) * riemannZeta₁ w / (w + 2)
    have h_diff_strip : DifferentiableOn ℂ h (Complex.re ⁻¹' Set.Icc (1 / 2) 2) := by
      intro w hw
      have hne2 : ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re → z + 2 ≠ 0 := fun z hz h0 ↦ by
        have := congrArg Complex.re h0
        simp only [add_re, re_ofNat, zero_re] at this
        linarith
      have h1 : DifferentiableAt ℂ
          (fun z : ℂ ↦ Complex.exp ((z - s) ^ 2) * riemannZeta₁ z) w :=
        (Complex.differentiable_exp.comp
          ((differentiable_id.sub_const s).pow 2)).differentiableAt.mul
          (differentiable_riemannZeta₁ w)
      have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ z + 2) w :=
        (differentiable_id.add_const 2) w
      exact (h1.div h2 (hne2 w hw.1)).differentiableWithinAt
    have h_diffCont : DiffContOnCl ℂ h (Complex.re ⁻¹' Set.Ioo (1 / 2) 2) := by
      have hcl : closure (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) 2) ⊆
          Complex.re ⁻¹' Set.Icc (1 / 2) 2 := by
        refine closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self) ?_
        exact isClosed_Icc.preimage Complex.continuous_re
      exact ⟨h_diff_strip.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
        (h_diff_strip.continuousOn).mono hcl⟩
    have hrat_le : ∀ w : ℂ, 1 / 2 ≤ w.re → ‖(w - 1) / (w + 2)‖ ≤ 1 := by
      intro w hw
      rw [norm_div, div_le_one (by
        rw [norm_pos_iff]; intro h0; have := congrArg Complex.re h0; simp at this; linarith)]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, re_ofNat, add_im, im_ofNat,
        add_zero]
      nlinarith
    have h_growth : ∃ A B : ℝ,
        h =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (1 / 2) 2)]
          fun w : ℂ ↦ Real.exp (B * ‖w‖ ^ A) := by
      refine ⟨1, As, Asymptotics.IsBigO.of_bound (Real.exp 4 * (M₁ + Cs * 2 ^ As)) ?_⟩
      rw [Filter.eventually_inf_principal]
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)]
        with w hw_norm hw_mem
      have hexp_le : ‖Complex.exp ((w - s) ^ 2)‖ ≤ Real.exp 4 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - s) ^ 2).re = (w.re - s.re) ^ 2 - (w.im - t) ^ 2 := by
          simp only [sq, mul_re, sub_re, sub_im, t]
        rw [hsq]
        have : (w.re - s.re) ^ 2 ≤ 4 := by nlinarith [hw_mem.1, hw_mem.2]
        nlinarith [sq_nonneg (w.im - t)]
      have hz1_div : ‖riemannZeta₁ w / (w + 2)‖ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by
        by_cases him1 : |w.im| ≤ 1
        · have hw_box : w ∈ Set.Icc (1 / 2 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2 :=
            ⟨⟨hw_mem.1.le, hw_mem.2.le⟩, by have := abs_le.mp him1; constructor <;> linarith⟩
          have hw2 : (1 : ℝ) ≤ ‖w + 2‖ := by
            calc (1 : ℝ) ≤ w.re + 2 := by linarith [hw_mem.1]
              _ ≤ |w.re + 2| := le_abs_self _
              _ ≤ ‖w + 2‖ := by simpa using Complex.abs_re_le_norm (w + 2)
          rw [norm_div]
          have hM0_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ w hw_box)
          calc ‖riemannZeta₁ w‖ / ‖w + 2‖ ≤ M₀ / 1 :=
                  div_le_div₀ hM0_nn (hM₀ w hw_box) zero_lt_one hw2
            _ = M₀ := div_one _
            _ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by
                  have : 0 ≤ Cs * (1 + |w.im|) ^ As := by positivity
                  linarith [le_max_right 1 M₀]
        · push Not at him1
          have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_im, abs_zero] at him1; linarith
          have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
            rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
          rw [hz1, mul_div_right_comm, norm_mul]
          calc ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
              ≤ 1 * (Cs * (1 + |w.im|) ^ As) :=
                mul_le_mul (hrat_le w hw_mem.1.le) (hstrip w hw_mem.1.le hw_mem.2.le him1.le)
                  (norm_nonneg _) zero_le_one
            _ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by linarith [le_max_left 1 M₀]
      have hpow_le_exp : (1 + |w.im|) ^ As ≤ 2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by
        have h1 : 1 + |w.im| ≤ 2 * ‖w‖ := by linarith [Complex.abs_im_le_norm w]
        have h2 : ‖w‖ ^ As ≤ Real.exp (As * ‖w‖) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < ‖w‖)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log ‖w‖ ≤ ‖w‖ :=
            (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hlog hAs
        calc (1 + |w.im|) ^ As ≤ (2 * ‖w‖) ^ As := Real.rpow_le_rpow (by positivity) h1 hAs
          _ = 2 ^ As * ‖w‖ ^ As := Real.mul_rpow zero_le_two (by linarith)
          _ ≤ 2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; gcongr
      have hexp_ge1 : 1 ≤ Real.exp (As * ‖w‖ ^ (1 : ℝ)) :=
        Real.one_le_exp (by positivity)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp only [h]
      rw [mul_div_assoc, norm_mul]
      calc ‖Complex.exp ((w - s) ^ 2)‖ * ‖riemannZeta₁ w / (w + 2)‖
          ≤ Real.exp 4 * (M₁ + Cs * (1 + |w.im|) ^ As) := by gcongr
        _ ≤ Real.exp 4 * (M₁ * Real.exp (As * ‖w‖ ^ (1 : ℝ)) +
            Cs * (2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)))) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hexp_ge1
        _ = Real.exp 4 * (M₁ + Cs * 2 ^ As) * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by ring
    set C_edge : ℝ := 2 * Real.exp 4 * max 1 C_half * Real.exp (ε ^ 2 / 4) * (1 + |t|) ^ ε
    have h_right : ∀ w : ℂ, w.re = 2 → ‖h w‖ ≤ C_edge := by
      intro w hw
      have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_re] at hw; linarith
      have hzeta := RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < w.re)
      rw [hw] at hzeta
      have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
        rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
      have hexp_bd : ‖Complex.exp ((w - s) ^ 2)‖ ≤ Real.exp 4 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - s) ^ 2).re = (w.re - s.re) ^ 2 - (w.im - s.im) ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [hsq, hw]
        nlinarith [sq_nonneg (w.im - s.im)]
      dsimp only [h]
      rw [hz1, show Complex.exp ((w - s) ^ 2) * ((w - 1) * riemannZeta w) / (w + 2) =
          Complex.exp ((w - s) ^ 2) * ((w - 1) / (w + 2)) * riemannZeta w by ring,
        norm_mul, norm_mul]
      have hpow1 : 1 ≤ (1 + |t|) ^ ε :=
        Real.one_le_rpow (by linarith [abs_nonneg t]) hε.le
      have hexp1 : 1 ≤ Real.exp (ε ^ 2 / 4) := Real.one_le_exp (by positivity)
      calc ‖Complex.exp ((w - s) ^ 2)‖ * ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
          ≤ Real.exp 4 * 1 * 2 := by
            gcongr
            · exact hrat_le w (by linarith)
            · linarith
        _ = 2 * Real.exp 4 * 1 * 1 * 1 := by ring
        _ ≤ C_edge := by
            dsimp only [C_edge]
            gcongr
            exact le_max_left _ _
    have h_left : ∀ w : ℂ, w.re = 1 / 2 → ‖h w‖ ≤ C_edge := by
      intro w hw
      have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_re] at hw; linarith
      have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
        rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
      have hw_eq : w = (1 / 2 : ℂ) + (w.im : ℂ) * I := by
        have := Complex.re_add_im w
        have hw' : (w.re : ℂ) = (1 / 2 : ℂ) := by rw [hw]; push_cast; rfl
        rw [hw'] at this
        exact this.symm
      have hζw : ‖riemannZeta w‖ ≤ C_half * (1 + |w.im|) ^ ε := by
        rw [hw_eq]; simpa using h_half w.im
      have hexp_bd : ‖Complex.exp ((w - s) ^ 2)‖ ≤
          Real.exp 4 * Real.exp (-((w.im - t) ^ 2)) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - s) ^ 2).re = (w.re - s.re) ^ 2 - (w.im - t) ^ 2 := by
          simp [sq, Complex.mul_re, t]
        rw [hsq, hw]
        nlinarith
      have htri_im : |w.im| ≤ |t| + |w.im - t| := by
        calc |w.im| = |t + (w.im - t)| := by ring_nf
          _ ≤ |t| + |w.im - t| := abs_add_le _ _
      have him_split : (1 + |w.im|) ^ ε ≤
          (1 + |t|) ^ ε * (1 + |w.im - t|) ^ ε := by
        have h1 : 1 + |w.im| ≤ (1 + |t|) * (1 + |w.im - t|) := by
          nlinarith [abs_nonneg t, abs_nonneg (w.im - t)]
        calc (1 + |w.im|) ^ ε
            ≤ ((1 + |t|) * (1 + |w.im - t|)) ^ ε :=
              Real.rpow_le_rpow (by positivity) h1 hε.le
          _ = (1 + |t|) ^ ε * (1 + |w.im - t|) ^ ε :=
              Real.mul_rpow (by positivity) (by positivity)
      have hgauss_w :
          Real.exp (-((w.im - t) ^ 2)) * (1 + |w.im - t|) ^ ε ≤ Real.exp (ε ^ 2 / 4) := by
        set u : ℝ := |w.im - t|
        have hu : 0 ≤ u := abs_nonneg _
        have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have h2 : (1 + u) ^ ε ≤ Real.exp (ε * u) := by
          calc (1 + u) ^ ε ≤ (Real.exp u) ^ ε := Real.rpow_le_rpow (by positivity) h1 hε.le
            _ = Real.exp (u * ε) := (Real.exp_mul u ε).symm
            _ = Real.exp (ε * u) := by ring_nf
        have hquad : ε * u ≤ u ^ 2 + ε ^ 2 / 4 := by
          nlinarith [sq_nonneg (u - ε / 2)]
        have hexp_bound : Real.exp (ε * u) ≤ Real.exp (u ^ 2) * Real.exp (ε ^ 2 / 4) := by
          calc Real.exp (ε * u) ≤ Real.exp (u ^ 2 + ε ^ 2 / 4) := Real.exp_le_exp.mpr hquad
            _ = Real.exp (u ^ 2) * Real.exp (ε ^ 2 / 4) := Real.exp_add _ _
        rw [show (w.im - t) ^ 2 = u ^ 2 by simp [u, sq_abs], Real.exp_neg,
          inv_mul_le_iff₀ (Real.exp_pos _)]
        calc (1 + u) ^ ε ≤ Real.exp (ε * u) := h2
          _ ≤ Real.exp (u ^ 2) * Real.exp (ε ^ 2 / 4) := hexp_bound
      dsimp only [h]
      rw [hz1, show Complex.exp ((w - s) ^ 2) * ((w - 1) * riemannZeta w) / (w + 2) =
          Complex.exp ((w - s) ^ 2) * ((w - 1) / (w + 2)) * riemannZeta w by ring,
        norm_mul, norm_mul]
      calc ‖Complex.exp ((w - s) ^ 2)‖ * ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
          ≤ (Real.exp 4 * Real.exp (-((w.im - t) ^ 2))) * 1 *
              (C_half * ((1 + |t|) ^ ε * (1 + |w.im - t|) ^ ε)) := by
            gcongr
            · exact hrat_le w (by linarith)
            · exact hζw.trans (by gcongr)
        _ = (Real.exp (-((w.im - t) ^ 2)) * (1 + |w.im - t|) ^ ε) *
              Real.exp 4 * C_half * (1 + |t|) ^ ε := by ring
        _ ≤ Real.exp (ε ^ 2 / 4) * Real.exp 4 * max 1 C_half * (1 + |t|) ^ ε := by
            gcongr
            exact le_max_right _ _
        _ ≤ C_edge := by
            dsimp only [C_edge]
            have hhalf_eq : Real.exp (ε ^ 2 / 4) * Real.exp 4 * max 1 C_half * (1 + |t|) ^ ε =
                1 * (Real.exp 4 * max 1 C_half * Real.exp (ε ^ 2 / 4) * (1 + |t|) ^ ε) := by ring
            have hfull_eq : C_edge =
                2 * (Real.exp 4 * max 1 C_half * Real.exp (ε ^ 2 / 4) * (1 + |t|) ^ ε) := by
              dsimp only [C_edge]; ring
            linarith [show (0 : ℝ) ≤
              Real.exp 4 * max 1 C_half * Real.exp (ε ^ 2 / 4) * (1 + |t|) ^ ε by positivity]
    have h_mid := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow
      (by norm_num : (1 / 2 : ℝ) < 2) h_diffCont h_growth h_left h_right (z := s) ⟨hs_re, hs2.le⟩
    have hs_ne1 : s ≠ 1 := fun h0 ↦ by
      have : t = 0 := by simp [t, h0]
      rw [this, abs_zero] at ht; linarith
    have hz1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs_ne1]; field_simp [sub_ne_zero.mpr hs_ne1]
    have hrat_ge : (1 / 4 : ℝ) ≤ ‖(s - 1) / (s + 2)‖ := by
      rw [norm_div, div_le_div_iff₀ (by norm_num) (by
        rw [norm_pos_iff]; intro h0; have := congrArg Complex.re h0; simp at this; linarith)]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm,
        Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, re_ofNat, add_im, im_ofNat,
        add_zero]
      have ht_sq : 1 ≤ s.im ^ 2 := by
        have := (sq_le_sq₀ zero_le_one (by linarith : 0 ≤ |t|)).mpr ht
        simpa [t] using this
      nlinarith
    have h_mid' : ‖(s - 1) / (s + 2)‖ * ‖riemannZeta s‖ ≤ C_edge := by
      simpa [h, hz1, mul_div_assoc, norm_mul, div_mul_eq_mul_div] using h_mid
    have h1t_le : (1 + |t|) ^ ε ≤ (2 : ℝ) ^ ε * |t| ^ ε := by
      calc (1 + |t|) ^ ε ≤ (2 * |t|) ^ ε := Real.rpow_le_rpow (by positivity) (by linarith) hε.le
        _ = (2 : ℝ) ^ ε * |t| ^ ε := Real.mul_rpow zero_le_two htpos.le
    calc ‖riemannZeta s‖
        = 4 * ((1 / 4 : ℝ) * ‖riemannZeta s‖) := by ring
      _ ≤ 4 * (‖(s - 1) / (s + 2)‖ * ‖riemannZeta s‖) := by gcongr
      _ ≤ 4 * C_edge := by linarith
      _ = 8 * Real.exp 4 * max 1 C_half * Real.exp (ε ^ 2 / 4) * (1 + |t|) ^ ε := by
          dsimp only [C_edge]; ring
      _ ≤ 8 * Real.exp 4 * max 1 C_half * Real.exp (ε ^ 2 / 4) * ((2 : ℝ) ^ ε * |t| ^ ε) := by
          gcongr
      _ = (8 * Real.exp 4 * max 1 C_half * Real.exp (ε ^ 2 / 4) * (2 : ℝ) ^ ε) * |t| ^ (0 + ε) := by
          rw [zero_add]; ring
      _ ≤ C_zero * |t| ^ (0 + ε) := by
          gcongr
          exact le_max_right _ _

/-- Under the Lindelöf Hypothesis (`LindelofHypothesis`), `μ(α) = 0` for all `α ≥ 1 / 2`. -/
public theorem lindelofMu_eq_zero_of_lindelofHypothesis (hLH : LindelofHypothesis)
    {α : ℝ} (hα : 1 / 2 ≤ α) : lindelofMu α = 0 := by
  have hhalf : lindelofMu (1 / 2) = 0 :=
    le_antisymm (lindelofMu_le_of_isZetaGrowthExponent (le_refl 0)
      (isZetaGrowthExponent_half_of_lindelofHypothesis hLH)) (lindelofMu_nonneg _)
  exact le_antisymm ((lindelofMu_anti (by norm_num) hα).trans_eq hhalf) (lindelofMu_nonneg α)

/-- Equivalence `LindelofHypothesis ↔ lindelofMu (1 / 2) = 0` (`\eqref{eq:1.10}`). -/
public theorem lindelofHypothesis_iff_lindelofMu_half :
    LindelofHypothesis ↔ lindelofMu (1 / 2) = 0 := by
  refine ⟨fun hLH ↦ lindelofMu_eq_zero_of_lindelofHypothesis hLH le_rfl, fun h0 ↦ ?_⟩
  have hgrowth := isZetaGrowthExponent_lindelofMu (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [h0] at hgrowth
  rw [lindelofHypothesis_iff_forall_one_le]
  intro ε hε
  obtain ⟨C, hC, hbd⟩ := hgrowth ε hε
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have ht_pos : 0 ≤ t := by linarith
  have hs := hbd ((1 / 2 : ℂ) + (t : ℂ) * I) (by simp) (by simp [abs_of_nonneg ht_pos, ht])
  simpa [zero_add, abs_of_nonneg ht_pos] using hs

/-- Unconditional vanishing `μ(α) = 0` for all `α ≥ 1` (`main.tex`, line 221). -/
public theorem lindelofMu_eq_zero_of_one_le {α : ℝ} (hα : 1 ≤ α) : lindelofMu α = 0 := by
  refine le_antisymm ?_ (lindelofMu_nonneg α)
  by_contra hpos
  push Not at hpos
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (1 / lindelofMu α)
  have hα_le : alphaSeq ℓ ≤ α := (alphaSeq_lt_one ℓ).le.trans hα
  have hle1 : lindelofMu α ≤ lindelofMu (alphaSeq ℓ) :=
    lindelofMu_anti (alphaSeq_nonneg ℓ) hα_le
  have hle2 := lindelofMu_alphaSeq_le ℓ
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ one_le_two
  have hden : (ℓ : ℝ) < ((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ := by nlinarith
  have hlt : 1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ) < lindelofMu α := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hℓ
    nlinarith
  linarith

/-- Unconditional vanishing `μ(1) = 0` (`main.tex`, line 221). -/
@[simp] public theorem lindelofMu_one : lindelofMu 1 = 0 :=
  lindelofMu_eq_zero_of_one_le le_rfl

/-- Pintz's sequence `u_ℓ(η) := μ(α_ℓ) / (2 ^ (-ℓ) - η)` (`\eqref{eq:2.4}`). -/
public noncomputable def uSeq (ℓ : ℕ) (η : ℝ) : ℝ :=
  lindelofMu (alphaSeq ℓ) / ((2 : ℝ) ^ (-(ℓ : ℤ)) - η)

/-- Definitional expansion of `uSeq`. -/
public theorem uSeq_def (ℓ : ℕ) (η : ℝ) :
    uSeq ℓ η = lindelofMu (alphaSeq ℓ) / ((2 : ℝ) ^ (-(ℓ : ℤ)) - η) := by
  rfl

/-- Pintz's sequence `v_ℓ(η) := u_{ℓ - 1}(2η)` (`\eqref{eq:2.5}`). -/
public noncomputable def vSeq (ℓ : ℕ) (η : ℝ) : ℝ :=
  uSeq (ℓ - 1) (2 * η)

/-- Definitional expansion of `vSeq`. -/
public theorem vSeq_def (ℓ : ℕ) (η : ℝ) :
    vSeq ℓ η = uSeq (ℓ - 1) (2 * η) := by
  rfl

/-- `0 ≤ uSeq ℓ η` whenever `η < 2 ^ (-ℓ)`. -/
public theorem uSeq_nonneg {ℓ : ℕ} {η : ℝ} (hη : η < (2 : ℝ) ^ (-(ℓ : ℤ))) :
    0 ≤ uSeq ℓ η :=
  div_nonneg (lindelofMu_nonneg _) (by linarith)

/-- `0 ≤ vSeq ℓ η` whenever `1 ≤ ℓ` and `η < 2 ^ (-ℓ)`. -/
public theorem vSeq_nonneg {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {η : ℝ} (hη : η < (2 : ℝ) ^ (-(ℓ : ℤ))) :
    0 ≤ vSeq ℓ η := by
  refine uSeq_nonneg ?_
  have hpow : (2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have h2 : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ']
    rw [h2]
    field_simp
  linarith

/-- Explicit upper bound on `u_ℓ(η)` (`\eqref{eq:2.6}`):
`u_ℓ(η) ≤ 1 / ((ℓ + 2) * (1 - 2 ^ ℓ * η))` for `η < 2 ^ (-ℓ)`. -/
public theorem uSeq_le {ℓ : ℕ} {η : ℝ} (hη : η < (2 : ℝ) ^ (-(ℓ : ℤ))) :
    uSeq ℓ η ≤ 1 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η)) := by
  dsimp only [uSeq]
  have hden_pos : 0 < (2 : ℝ) ^ (-(ℓ : ℤ)) - η := by linarith
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hden_eq : (2 : ℝ) ^ (-(ℓ : ℤ)) - η = ((2 : ℝ) ^ ℓ)⁻¹ * (1 - (2 : ℝ) ^ ℓ * η) := by
    rw [zpow_neg, zpow_natCast]
    field_simp [h2pow_pos.ne']
  calc lindelofMu (alphaSeq ℓ) / ((2 : ℝ) ^ (-(ℓ : ℤ)) - η)
      ≤ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) / ((2 : ℝ) ^ (-(ℓ : ℤ)) - η) :=
        div_le_div_of_nonneg_right (lindelofMu_alphaSeq_le ℓ) hden_pos.le
    _ = 1 / (((ℓ : ℝ) + 2) * (1 - (2 : ℝ) ^ ℓ * η)) := by
        rw [hden_eq]
        field_simp [h2pow_pos.ne']

/-- Explicit upper bound on `v_ℓ(η)` (`\eqref{eq:2.6}`):
`v_ℓ(η) ≤ 1 / ((ℓ + 1) * (1 - 2 ^ ℓ * η))` for `1 ≤ ℓ` and `η < 2 ^ (-ℓ)`. -/
public theorem vSeq_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {η : ℝ} (hη : η < (2 : ℝ) ^ (-(ℓ : ℤ))) :
    vSeq ℓ η ≤ 1 / (((ℓ : ℝ) + 1) * (1 - (2 : ℝ) ^ ℓ * η)) := by
  dsimp only [vSeq]
  have hpow : (2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have h2 : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ']
    rw [h2]
    field_simp
  have hη' : 2 * η < (2 : ℝ) ^ (-((ℓ - 1 : ℕ) : ℤ)) := by linarith
  refine (uSeq_le hη').trans_eq ?_
  have hcast : ((ℓ - 1 : ℕ) : ℝ) + 2 = (ℓ : ℝ) + 1 := by
    rw [Nat.cast_sub hℓ]; push_cast; ring
  have hpow2 : (2 : ℝ) ^ (ℓ - 1) * (2 * η) = (2 : ℝ) ^ ℓ * η := by
    have h2 : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (ℓ - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ]
    rw [h2]; ring
  rw [hcast, hpow2]

/-! ### Section 4: Truncated Möbius Mollifier (`\eqref{eq:3.6}`) -/

/-- Truncated Möbius Dirichlet polynomial `M_X(s) := ∑_{1 ≤ m ≤ X} μ(m) m^{-s}`
(`\eqref{eq:3.6}`). -/
public noncomputable def mollifierPoly (X : ℕ) (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)

/-- Definitional expansion of `mollifierPoly`. -/
public theorem mollifierPoly_def (X : ℕ) (s : ℂ) :
    mollifierPoly X s =
      ∑ m ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s) := by
  rfl

/-- Trivial bound `‖M_X(z)‖ ≤ X` for `0 ≤ Re z`. -/
public lemma norm_mollifierPoly_le_nat (X : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖mollifierPoly X z‖ ≤ (X : ℝ) := by
  rw [mollifierPoly_def]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ Finset.Icc 1 X, ‖(ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-z)‖
      ≤ ∑ _m ∈ Finset.Icc 1 X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [norm_mul, Complex.norm_intCast, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, neg_re]
        have hμ : (|(ArithmeticFunction.moebius m : ℤ)| : ℝ) ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        have hpow : (m : ℝ) ^ (-z.re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hm.1) (by linarith)
        exact (mul_le_mul hμ hpow (by positivity) zero_le_one).trans_eq (mul_one _)
    _ = (X : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        have : X + 1 - 1 = X := by omega
        rw [this]

/-- Holomorphicity of the shifted truncated Möbius mollifier `s ↦ M_X(s + ρ)`. -/
public lemma differentiable_mollifierPoly_add (X : ℕ) (ρ : ℂ) :
    Differentiable ℂ (fun s : ℂ ↦ mollifierPoly X (s + ρ)) := by
  simp_rw [mollifierPoly_def]
  refine Differentiable.fun_sum fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (differentiable_const _).mul
    (((differentiable_id.add_const ρ).neg).const_cpow (Or.inl hm_ne))

/-- Dirichlet convolution coefficients `a_n = ∑_{d ∣ n, d ≤ X} μ(d)` of `ζ(s) M_X(s)`
(`\eqref{eq:3.6}`). -/
public noncomputable def mollifierCoeff (X : ℕ) : ℕ → ℂ :=
  (fun m ↦ if 1 ≤ m ∧ m ≤ X then (ArithmeticFunction.moebius m : ℂ) else 0) ⍟ (1 : ℕ → ℂ)

/-- `mollifierCoeff X 0 = 0`. -/
@[simp] public theorem mollifierCoeff_zero (X : ℕ) : mollifierCoeff X 0 = 0 := by
  simp [mollifierCoeff]

/-- For `1 ≤ X`, `mollifierCoeff X 1 = 1` (`\eqref{eq:3.6}`). -/
public theorem mollifierCoeff_one {X : ℕ} (hX : 1 ≤ X) : mollifierCoeff X 1 = 1 := by
  simp [mollifierCoeff, LSeries.convolution_def, hX]

/-- Möbius cancellation `mollifierCoeff X n = 0` for `2 ≤ n ≤ X` (`\eqref{eq:3.6}`). -/
public theorem mollifierCoeff_eq_zero_of_le {X n : ℕ} (h2 : 2 ≤ n) (hle : n ≤ X) :
    mollifierCoeff X n = 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [mollifierCoeff, LSeries.convolution_def]
  dsimp only
  have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, show n ≠ 1 by omega,
    ↓reduceIte] at h
  have hsum_int : ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℤ) = 0 := by
    convert h using 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≠ 0 := by
      have hm := (Nat.mem_divisorsAntidiagonal.mp hp).1
      intro h0; rw [h0, mul_zero] at hm; exact hn0 hm.symm
    simp [hp2]
  have heq : ∑ p ∈ n.divisorsAntidiagonal,
      (if 1 ≤ p.1 ∧ p.1 ≤ X then (ArithmeticFunction.moebius p.1 : ℂ) else 0) * (1 : ℕ → ℂ) p.2 =
      ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hm := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hp1_pos : 1 ≤ p.1 := by
      rcases eq_or_ne p.1 0 with h0 | hne
      · exfalso; rw [h0, zero_mul] at hm; exact hn0 hm.symm
      · omega
    have hp1_le : p.1 ≤ X := (Nat.le_of_dvd (by omega) ⟨p.2, hm.symm⟩).trans hle
    simp [hp1_pos, hp1_le]
  rw [heq]
  exact_mod_cast hsum_int

/-- Divisor bound `‖mollifierCoeff X n‖ ≤ d(n)` (`\eqref{eq:3.6}`). -/
public theorem norm_mollifierCoeff_le_iterDivCount (X n : ℕ) :
    ‖mollifierCoeff X n‖ ≤ (RiemannZeta.iterDivCount 2 n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [mollifierCoeff, LSeries.convolution_def, RiemannZeta.iterDivCount_two_eq_card_divisors]
    dsimp only
    have hcard : n.divisors.card = n.divisorsAntidiagonal.card := by
      have h1 := Nat.sum_divisorsAntidiagonal (f := fun _ _ ↦ (1 : ℕ)) (n := n)
      simpa using h1.symm
    rw [hcard]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ n.divisorsAntidiagonal,
          ‖(if 1 ≤ p.1 ∧ p.1 ≤ X then (ArithmeticFunction.moebius p.1 : ℂ) else 0) *
            (1 : ℕ → ℂ) p.2‖
        ≤ ∑ _p ∈ n.divisorsAntidiagonal, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [Pi.one_apply, mul_one]
          split_ifs
          · rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1)
          · simp
      _ = (n.divisorsAntidiagonal.card : ℝ) := by simp

/-- Dirichlet-series identity `LSeries (mollifierCoeff X) s = ζ(s) * M_X(s)` for `Re s > 1`
(`\eqref{eq:3.6}`). -/
public theorem LSeries_mollifierCoeff_eq (X : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (mollifierCoeff X) s ∧
      LSeries (mollifierCoeff X) s = riemannZeta s * mollifierPoly X s := by
  let g : ℕ → ℂ := fun m ↦ if 1 ≤ m ∧ m ≤ X then (ArithmeticFunction.moebius m : ℂ) else 0
  have hg_sum : LSeriesSummable g s := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 X) fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    simp [LSeries.term, g, hn]
  have h1_sum : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have hg_val : LSeries g s = mollifierPoly X s := by
    rw [LSeries, mollifierPoly_def, tsum_eq_sum (s := Finset.Icc 1 X) (fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; simp [LSeries.term, g, hn])]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    simp [LSeries.term, g, hm, hm0, Complex.cpow_neg, div_eq_mul_inv]
  exact ⟨hg_sum.convolution h1_sum,
    by rw [mollifierCoeff, LSeries_convolution' hg_sum h1_sum, LSeries_one_eq_riemannZeta hs,
      hg_val, mul_comm]⟩

end Papers.arxiv_2310_04544
