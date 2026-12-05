module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François-Marie Le Régent and Pierre Rouchon, "Heisenberg formulation of adiabatic elimination for
open quantum systems with two time-scales", arXiv:2303.17308 (v2),
https://arxiv.org/abs/2303.17308. Original paper copyright (c) 2023 François-Marie Le Régent and
Pierre Rouchon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17308.SlowPropagator

import PaperLib.Analysis.Matrix.ContinuumStrain
import Mathlib.Analysis.Normed.Operator.Completeness
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Second-Order CPTP Approximation and Qubit Non-Vacuity

Formalizes Section 5 lines 444–468 of `arXiv:2303.17308v2`: the explicit second-order generator
formula $F^{(2)}_{d',d} = \mathrm{Tr}(\mathcal{L}_1^*(\mathbf{J}_{d'})
\overline{\mathcal{R}}_0(\mathcal{L}_1(\mathbf{S}_d)))$, the second-order slow dynamics
$G^{(2)}_{\bar{T}/\epsilon} = \exp((\bar{T}/\epsilon)(\epsilon F^{(1)} + \epsilon^2 F^{(2)}))$,
Lemma 4 (`\label{lem:approx2}`) on slow timescales $\bar{T}/\epsilon$, its linear endomorphism form
on $\mathcal{D}_0$, and the concrete qubit two-time-scale GKSL joint non-vacuity witness, under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2303.17308».HermitianQuasiBasis.slowGenCoeff_two_coe`:
  $F^{(2)}_{d', d} = \mathrm{Tr}(\mathcal{L}_1^*(\mathbf{J}_{d'}) \overline{\mathcal{R}}_0
  (\mathcal{L}_1(\mathbf{S}_d)))$.
- `Papers.«arxiv-2303.17308».HermitianQuasiBasis.slowGen2`, `slowPropagator2`: second-order slow
  generator $\epsilon F^{(1)} + \epsilon^2 F^{(2)}$ and propagator.
- `Papers.«arxiv-2303.17308».HermitianQuasiBasis.lemma_approx2`, `approxSlowMap2`: Lemma 4
  ($O(\epsilon^2)$ approximation on $\bar{T}/\epsilon$ in matrix and endomorphism forms).
- `Papers.«arxiv-2303.17308».qubit_joint_slow_fast_nonvacuity`: joint non-vacuity witness on
  `qubitTwoScaleGKSL` and `qubitQuasiBasis`.

## Source correspondence & errata

Cites Section 5 (`\label{sec:slowPropa}`, lines 444–468, Lemma 4 `\label{lem:approx2}`) of
`main.tex` (`arXiv:2303.17308v2`). No errata in Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17308

open scoped Matrix ComplexOrder InnerProductSpace

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusTopologicalSpace Matrix.frobeniusCompleteSpace

namespace HermitianQuasiBasis

variable {G : TwoScaleGKSL} (B : HermitianQuasiBasis G)

/-! ### Explicit second-order generator and second-order slow propagator -/

/-- Explicit second-order reduced slow generator entry
$F^{(2)}_{d', d} = \mathrm{Tr}(\mathcal{L}_1^*(\mathbf{J}_{d'}) \,
\overline{\mathcal{R}}_0(\mathcal{L}_1(\mathbf{S}_d)))$ (`main.tex` lines 461–463). -/
theorem slowGenCoeff_two_coe (d' d : Fin B.dBar) :
    ((B.slowGenCoeff 2 d' d : ℝ) : ℂ) = (G.l1Adj (B.J d') * G.r0Bar (G.l1 (B.S d))).trace := by
  rw [B.slowGenCoeff_succ_coe 1 d' d, B.slowBasisCoeff_one d]
  have hadj := trace_conjTranspose_mul_frobeniusAdjoint G.l1 (B.J d') (G.r0Bar (G.l1 (B.S d)))
  rw [← TwoScaleGKSL.l1Adj_def, (B.isHermitian_J d').eq,
    (G.isHermitian_l1Adj (B.isHermitian_J d')).eq] at hadj
  exact hadj.symm

/-- Second-order truncated slow generator $\epsilon F^{(1)} + \epsilon^2 F^{(2)} \in
M_{\bar{d}}(\mathbb{R})$. -/
def slowGen2 (ε : ℝ) : Matrix (Fin B.dBar) (Fin B.dBar) ℝ :=
  ε • B.slowGenCoeff 1 + (ε ^ 2) • B.slowGenCoeff 2

theorem slowGen2_def (ε : ℝ) :
    B.slowGen2 ε = ε • B.slowGenCoeff 1 + (ε ^ 2) • B.slowGenCoeff 2 := by rfl

@[simp]
theorem slowGen2_apply (ε : ℝ) (d' d : Fin B.dBar) :
    B.slowGen2 ε d' d = ε * B.slowGenCoeff 1 d' d + ε ^ 2 * B.slowGenCoeff 2 d' d := by
  simp [slowGen2_def]

/-- Second-order reduced slow propagator $G^{(2)}_T(\epsilon) := \exp(T(\epsilon F^{(1)} +
\epsilon^2 F^{(2)}))$ on $\mathbb{R}^{\bar{d}}$. -/
def slowPropagator2 (ε T : ℝ) :
    EuclideanSpace ℝ (Fin B.dBar) →L[ℝ] EuclideanSpace ℝ (Fin B.dBar) :=
  NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε))

theorem slowPropagator2_def (ε T : ℝ) :
    B.slowPropagator2 ε T =
      NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε)) := by rfl

/-- Complexified linear endomorphism on $\mathcal{D}_0$ induced by the second-order slow
propagator $G^{(2)}_{\bar{T}/\epsilon} = \exp((\bar{T}/\epsilon)(\epsilon F^{(1)} + \epsilon^2
F^{(2)}))$ at slow timescale $T = \bar{T}/\epsilon$. -/
def approxSlowMap2 (ε Tbar : ℝ) : Module.End ℂ (LinearMap.range G.k0Bar) where
  toFun ρ₀ :=
    ⟨∑ d' : Fin B.dBar, ∑ d : Fin B.dBar,
        ((((B.slowPropagator2 ε (Tbar / ε) (EuclideanSpace.single d 1)) d' : ℝ) : ℂ) *
          (B.S d * (ρ₀ : Matrix G.n G.n ℂ)).trace) • B.S d',
      Submodule.sum_mem _ fun d' _ ↦ Submodule.sum_mem _ fun d _ ↦
        Submodule.smul_mem _ _ (B.mem_range d')⟩
  map_add' ρ₁ ρ₂ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Matrix.trace_add, mul_add, add_smul,
      Finset.sum_add_distrib]
  map_smul' c ρ₀ := by
    apply Subtype.ext
    simp only [SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_smul, smul_eq_mul]; ring_nf

theorem approxSlowMap2_apply_slowEmbed (ε Tbar : ℝ) (x : EuclideanSpace ℝ (Fin B.dBar)) :
    ((approxSlowMap2 B ε Tbar
        ⟨B.slowEmbed 0 x, by
          rw [B.slowEmbed_zero_left]
          exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (B.mem_range d)⟩ :
        LinearMap.range G.k0Bar) : Matrix G.n G.n ℂ) =
      B.slowEmbed 0 (B.slowPropagator2 ε (Tbar / ε) x) := by
  have hx_eq : x = ∑ d : Fin B.dBar, (x d) • EuclideanSpace.single d (1 : ℝ) := by
    ext d'
    simp [Finset.sum_apply, Pi.single_apply]
  have hS_tr (d : Fin B.dBar) : (B.S d * B.slowEmbed 0 x).trace = (x d : ℂ) := by
    rw [B.slowEmbed_zero_left]
    simp [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, B.trace_mul]
  have hmap : B.slowPropagator2 ε (Tbar / ε) x =
      ∑ d : Fin B.dBar,
        (x d) • B.slowPropagator2 ε (Tbar / ε) (EuclideanSpace.single d (1 : ℝ)) := by
    conv_lhs => rw [hx_eq]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ (B.slowPropagator2 ε (Tbar / ε)).map_smul (x d) _
  change ∑ d' : Fin B.dBar, ∑ d : Fin B.dBar,
      ((((B.slowPropagator2 ε (Tbar / ε) (EuclideanSpace.single d 1)) d' : ℝ) : ℂ) *
        (B.S d * B.slowEmbed 0 x).trace) • B.S d' =
    B.slowEmbed 0 (B.slowPropagator2 ε (Tbar / ε) x)
  simp only [hS_tr]
  rw [B.slowEmbed_zero_left]
  refine Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have happ :
      ((B.slowPropagator2 ε (Tbar / ε) x) d' : ℂ) =
        ∑ d : Fin B.dBar,
          ((B.slowPropagator2 ε (Tbar / ε) (EuclideanSpace.single d 1) d' : ℝ) : ℂ) *
            (x d : ℂ) := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin B.dBar) ↦ (v d' : ℂ)) hmap
    have h2 :
        (((∑ d : Fin B.dBar,
            x d • B.slowPropagator2 ε (Tbar / ε) (EuclideanSpace.single d 1)) d' : ℝ) : ℂ) =
          ∑ d : Fin B.dBar,
            (x d : ℂ) *
              ((B.slowPropagator2 ε (Tbar / ε) (EuclideanSpace.single d 1) d' : ℝ) : ℂ) := by
      simp [Finset.sum_apply]
    rw [h1, h2]
    exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
  exact happ.symm

/-! ### Lemma 4 (`\label{lem:approx2}`): second-order approximation on timescale $\bar{T}/\epsilon$
-/

/-- **Lemma 4 (`\label{lem:approx2}`, `main.tex` lines 446–467)**: for $|\epsilon| \le \epsilon_0$
and any slow timescale $\bar{T} > 0$, there exists $M_{\bar{T}} > 0$ such that for all $0 < \epsilon
\le \epsilon_0$ and all $x(0) \in \mathbb{R}^{\bar{d}}$,
$\|\mathcal{K}_{\epsilon, \bar{T}/\epsilon}(\rho_0) -
\sum_d (G^{(2)}_{\bar{T}/\epsilon} x(0))_d \mathbf{S}_d\|_F \le M_{\bar{T}} \epsilon^2 \|x(0)\|_2$,
where $\rho_0 = \sum_d x_d(0) \mathbf{S}_d$. -/
theorem lemma_approx2 :
    ∃ ε₀ > (0 : ℝ), ∀ {Tbar : ℝ}, 0 < Tbar → ∃ M_T > (0 : ℝ),
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ x₀ : EuclideanSpace ℝ (Fin B.dBar),
        ‖G.kEpsT ε (Tbar / ε) (B.slowEmbed 0 x₀) -
          B.slowEmbed 0 (B.slowPropagator2 ε (Tbar / ε) x₀)‖ ≤ M_T * ε ^ 2 * ‖x₀‖ := by
  obtain ⟨ε₁, hε₁, γ, hγ, M₁, hM₁, happrox⟩ := B.lemma_approx
  let ε₀ : ℝ := min (min ε₁ B.slowPropEpsThreshold) (2 * B.slowGrowthK)⁻¹
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hε₁ B.slowPropEpsThreshold_pos)
    (inv_pos.mpr (mul_pos zero_lt_two B.slowGrowthK_pos))
  refine ⟨ε₀, hε₀_pos, fun {Tbar} hTbar ↦ ?_⟩
  let +nondep : NormedAlgebra ℚ
      (EuclideanSpace ℝ (Fin B.dBar) →L[ℝ] EuclideanSpace ℝ (Fin B.dBar)) :=
    .restrictScalars ℚ ℝ _
  let F1 := Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGenCoeff 1)
  let F2 := Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGenCoeff 2)
  let C_F : ℝ := 2 * B.slowGenGrowthM * B.slowGrowthK ^ 3
  let C_E : ℝ := 2 * B.overlapCBound
  let B_gen : ℝ := Tbar * (‖F1‖ + ε₀ * ‖F2‖ + C_F * ε₀ ^ 2)
  let B_prop : ℝ := Real.exp (Tbar * (‖F1‖ + ε₀ * ‖F2‖))
  let C_T : ℝ := 2 * C_F * Tbar * Real.exp B_gen + C_E * B_prop
  let D_exp : ℝ := 2 * M₁ / (γ ^ 2 * Tbar ^ 2)
  have hCF_nn : 0 ≤ C_F := by
    have := B.slowGenGrowthM_pos; have := B.slowGrowthK_pos; positivity
  have hCE_nn : 0 ≤ C_E := by have := B.overlapCBound_pos; positivity
  have hCT_nn : 0 ≤ C_T := by positivity
  have hD_nn : 0 ≤ D_exp := by have := hM₁; positivity
  refine ⟨C_T + D_exp + 1, by positivity, fun {ε} hε_pos hε_le x₀ ↦ ?_⟩
  have hε₁_le : |ε| ≤ ε₁ :=
    (abs_of_pos hε_pos).symm ▸ hε_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_prop : |ε| ≤ B.slowPropEpsThreshold :=
    (abs_of_pos hε_pos).symm ▸ hε_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_two : |ε| ≤ (2 * B.slowGrowthK)⁻¹ :=
    (abs_of_pos hε_pos).symm ▸ hε_le.trans (min_le_right _ _)
  have hT_nonneg : 0 ≤ Tbar / ε := div_nonneg hTbar.le hε_pos.le
  let ρ₀ := B.slowEmbed 0 x₀
  let y := WithLp.toLp 2 fun d : Fin B.dBar ↦ ((B.S d * G.kEpsT ε (Tbar / ε) ρ₀).trace).re
  have hy_eq : G.kEpsT ε (Tbar / ε) ρ₀ = B.slowEmbed 0 y := by
    have hk_eq := B.eq_sum_trace_S_mul_of_mem_range (G.kEpsT_mem_range_k0Bar ε (Tbar / ε) ρ₀)
    have hHerm : (G.kEpsT ε (Tbar / ε) ρ₀).IsHermitian :=
      G.isHermitian_kEpsT ε (Tbar / ε) (B.isHermitian_slowEmbed 0 x₀)
    rw [B.slowEmbed_zero_left]
    conv_lhs => rw [hk_eq]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have him := trace_mul_im_eq_zero_of_isHermitian (B.isHermitian d) hHerm
    congr 1
    exact Complex.ext (Complex.ofReal_re _).symm (him.trans (Complex.ofReal_im _).symm)
  let z_T := B.slowShadowCoord ε (Tbar / ε) x₀
  let z2_T := B.slowPropagator2 ε (Tbar / ε) x₀
  have hρ₀_norm : ‖ρ₀‖ = ‖x₀‖ := by
    rw [show ρ₀ = B.slowEmbed 0 x₀ from rfl, B.slowEmbed_zero_left, B.norm_sum_real_smul_S_eq]
  have hdiff_embed (u v : EuclideanSpace ℝ (Fin B.dBar)) :
      ‖B.slowEmbed 0 u - B.slowEmbed 0 v‖ = ‖u - v‖ := by
    have hsub : B.slowEmbed 0 u - B.slowEmbed 0 v = B.slowEmbed 0 (u - v) := by
      rw [sub_eq_add_neg u v, ← neg_one_smul ℝ v, B.slowEmbed_add, B.slowEmbed_smul,
        neg_one_smul, ← sub_eq_add_neg]
    rw [hsub, B.slowEmbed_zero_left, B.norm_sum_real_smul_S_eq]
  have hy_z : ‖y - z_T‖ ≤ D_exp * ε ^ 2 * ‖x₀‖ := by
    have ha := happrox hε₁_le hT_nonneg x₀
    dsimp only at ha
    rw [← norm_eq_sqrt_re_trace_mul_self_of_isHermitian (B.isHermitian_slowEmbed 0 x₀),
      hρ₀_norm] at ha
    have hsum_pt : ‖y - z_T‖ ≤ ∑ d : Fin B.dBar,
        ‖(B.S d * G.kEpsT ε (Tbar / ε) ρ₀).trace - ((z_T d : ℝ) : ℂ)‖ := by
      have hsq_le : ‖y - z_T‖ ≤ ∑ d : Fin B.dBar, |y d - z_T d| := by
        have h1 : ‖y - z_T‖ ^ 2 = ∑ d : Fin B.dBar, |y d - z_T d| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, y, z_T]
        have h2 :
            ∑ d : Fin B.dBar, |y d - z_T d| ^ 2 ≤ (∑ d : Fin B.dBar, |y d - z_T d|) ^ 2 := by
          clear h1
          induction (Finset.univ : Finset (Fin B.dBar)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            nlinarith [abs_nonneg (y a - z_T a),
              Finset.sum_nonneg (s := s) fun i _ ↦ abs_nonneg (y i - z_T i)]
        nlinarith [norm_nonneg (y - z_T),
          Finset.sum_nonneg fun d (_ : d ∈ Finset.univ) ↦ abs_nonneg (y d - z_T d)]
      refine hsq_le.trans (Finset.sum_le_sum fun d _ ↦ ?_)
      have him := trace_mul_im_eq_zero_of_isHermitian (B.isHermitian d)
        (G.isHermitian_kEpsT ε (Tbar / ε) (B.isHermitian_slowEmbed 0 x₀))
      have hre : (B.S d * G.kEpsT ε (Tbar / ε) ρ₀).trace - ((z_T d : ℝ) : ℂ) =
          (((y d - z_T d : ℝ) : ℂ)) :=
        Complex.ext (by dsimp only [y]; rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re])
          (by rw [Complex.sub_im, him, Complex.ofReal_im, sub_zero, Complex.ofReal_im])
      rw [hre, Complex.norm_real, Real.norm_eq_abs]
    have hexp_decay : M₁ * Real.exp (-γ * (Tbar / ε)) * ‖x₀‖ ≤ D_exp * ε ^ 2 * ‖x₀‖ := by
      have hexp_bound : Real.exp (γ * Tbar / ε) ≥ (1 / 2 : ℝ) * (γ * Tbar / ε) ^ 2 := by
        have hu : 0 ≤ γ * Tbar / ε := by positivity
        have hs := Real.sum_le_exp_of_nonneg hu 3
        simp [Finset.sum_range_succ, Nat.factorial] at hs
        nlinarith [sq_nonneg (γ * Tbar / ε)]
      have hinv_exp : Real.exp (-γ * (Tbar / ε)) ≤ (2 / (γ ^ 2 * Tbar ^ 2)) * ε ^ 2 := by
        rw [show -γ * (Tbar / ε) = -(γ * Tbar / ε) by ring, Real.exp_neg]
        have hpos_sq : 0 < (1 / 2 : ℝ) * (γ * Tbar / ε) ^ 2 := by positivity
        calc (Real.exp (γ * Tbar / ε))⁻¹
            ≤ ((1 / 2 : ℝ) * (γ * Tbar / ε) ^ 2)⁻¹ := inv_anti₀ hpos_sq hexp_bound
          _ = (2 / (γ ^ 2 * Tbar ^ 2)) * ε ^ 2 := by
            field_simp [hγ.ne', hTbar.ne', hε_pos.ne']
      have hM₁_pos : 0 ≤ M₁ := hM₁.le
      calc M₁ * Real.exp (-γ * (Tbar / ε)) * ‖x₀‖
          ≤ M₁ * ((2 / (γ ^ 2 * Tbar ^ 2)) * ε ^ 2) * ‖x₀‖ := by gcongr
        _ = D_exp * ε ^ 2 * ‖x₀‖ := by dsimp [D_exp]; ring
    exact hsum_pt.trans (ha.trans hexp_decay)
  have hz_z2 : ‖z_T - z2_T‖ ≤ C_T * ε ^ 2 * ‖x₀‖ := by
    have hF_rem : ‖B.slowGen ε - B.slowGen2 ε‖ ≤ C_F * ε ^ 3 := by
      have h1 := norm_tsum_pow_smul_sub_quad_le B.slowGrowthK_pos B.norm_slowGenCoeff_le hε_two
      rw [← B.slowGen_def, B.slowGenCoeff_zero, zero_add] at h1
      simpa [slowGen2_def, abs_of_pos hε_pos, C_F] using h1
    have hA_op : ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε) -
        (Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε)‖ ≤ C_F * Tbar * ε ^ 2 := by
      rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hT_nonneg]
      have hle :=
        (Matrix.l2_opNorm_toEuclideanCLM_le_frobenius_norm (B.slowGen ε - B.slowGen2 ε)).trans
          hF_rem
      calc (Tbar / ε) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε - B.slowGen2 ε)‖
          ≤ (Tbar / ε) * (C_F * ε ^ 3) := by gcongr
        _ = C_F * Tbar * ε ^ 2 := by field_simp [hε_pos.ne']
    have hA2_norm : ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε)‖ ≤
        Tbar * (‖F1‖ + ε₀ * ‖F2‖) := by
      have hsm : (Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε) =
          Tbar • (F1 + ε • F2) := by
        rw [slowGen2_def, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
          div_mul_cancel₀ _ hε_pos.ne', pow_two, ← mul_assoc, div_mul_cancel₀ _ hε_pos.ne',
          ← smul_smul, ← smul_add]
      rw [hsm, norm_smul, Real.norm_of_nonneg hTbar.le]
      calc Tbar * ‖F1 + ε • F2‖ ≤ Tbar * (‖F1‖ + ‖ε • F2‖) := by gcongr; exact norm_add_le _ _
        _ = Tbar * (‖F1‖ + ε * ‖F2‖) := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
        _ ≤ Tbar * (‖F1‖ + ε₀ * ‖F2‖) := by gcongr
    have hA1_norm : ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε)‖ ≤ B_gen := by
      have htri : ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε)‖ ≤
          ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε) -
            (Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε)‖ +
          ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε)‖ := by
        simpa using norm_add_le
          ((Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε) -
            (Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε))
          ((Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε))
      calc ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε)‖
          ≤ ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε) -
              (Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε)‖ +
            ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε)‖ := htri
        _ ≤ C_F * Tbar * ε ^ 2 + Tbar * (‖F1‖ + ε₀ * ‖F2‖) := add_le_add hA_op hA2_norm
        _ ≤ C_F * Tbar * ε₀ ^ 2 + Tbar * (‖F1‖ + ε₀ * ‖F2‖) := by gcongr
        _ = B_gen := by dsimp [B_gen]; ring
    have hprop_diff : ‖B.slowPropagator ε (Tbar / ε) - B.slowPropagator2 ε (Tbar / ε)‖ ≤
        C_F * Tbar * Real.exp B_gen * ε ^ 2 := by
      rw [slowPropagator_def, slowPropagator2_def]
      refine (norm_exp_sub_exp_le _ _).trans ?_
      have hmax : max ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε)‖
          ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε)‖ ≤ B_gen := by
        refine max_le hA1_norm (hA2_norm.trans ?_)
        have hnn : 0 ≤ Tbar * (C_F * ε₀ ^ 2) := by positivity
        dsimp [B_gen]; linarith
      calc ‖(Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε) -
            (Tbar / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen2 ε)‖ *
            Real.exp (max _ _)
          ≤ (C_F * Tbar * ε ^ 2) * Real.exp B_gen := by gcongr
        _ = C_F * Tbar * Real.exp B_gen * ε ^ 2 := by ring
    have hprop2_norm : ‖B.slowPropagator2 ε (Tbar / ε)‖ ≤ B_prop := by
      rw [slowPropagator2_def]
      exact (TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le _).trans
        (Real.exp_le_exp.mpr hA2_norm)
    have hE_diff : ‖B.overlapInitCoord ε x₀ - x₀‖ ≤ C_E * ε ^ 2 * ‖x₀‖ := by
      have heq : B.overlapInitCoord ε x₀ - x₀ =
          Matrix.toEuclideanCLM (n := Fin B.dBar) (𝕜 := ℝ) ((B.overlapMatrix ε)⁻¹ - 1) x₀ := by
        rw [overlapInitCoord_def, map_sub, map_one]; rfl
      rw [heq]
      refine (ContinuousLinearMap.le_opNorm _ x₀).trans ?_
      exact mul_le_mul_of_nonneg_right
        (B.norm_toEuclideanCLM_overlapMatrix_inv_sub_one_le hε_prop) (norm_nonneg x₀)
    have hterm1 : ‖(B.slowPropagator ε (Tbar / ε) - B.slowPropagator2 ε (Tbar / ε))
        (B.overlapInitCoord ε x₀)‖ ≤ 2 * C_F * Tbar * Real.exp B_gen * ε ^ 2 * ‖x₀‖ := by
      have hz0 : ‖B.overlapInitCoord ε x₀‖ ≤ 2 * ‖x₀‖ := by
        rw [overlapInitCoord_def]
        exact (ContinuousLinearMap.le_opNorm _ x₀).trans
          (mul_le_mul_of_nonneg_right
            (B.norm_toEuclideanCLM_overlapMatrix_inv_le hε_prop) (norm_nonneg x₀))
      calc _ ≤ ‖B.slowPropagator ε (Tbar / ε) - B.slowPropagator2 ε (Tbar / ε)‖ *
            ‖B.overlapInitCoord ε x₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C_F * Tbar * Real.exp B_gen * ε ^ 2) * (2 * ‖x₀‖) := by gcongr
        _ = 2 * C_F * Tbar * Real.exp B_gen * ε ^ 2 * ‖x₀‖ := by ring
    have hterm2 : ‖B.slowPropagator2 ε (Tbar / ε) (B.overlapInitCoord ε x₀ - x₀)‖ ≤
        C_E * B_prop * ε ^ 2 * ‖x₀‖ := by
      calc _ ≤ ‖B.slowPropagator2 ε (Tbar / ε)‖ * ‖B.overlapInitCoord ε x₀ - x₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ B_prop * (C_E * ε ^ 2 * ‖x₀‖) := by gcongr
        _ = C_E * B_prop * ε ^ 2 * ‖x₀‖ := by ring
    have hsplit : z_T - z2_T =
        (B.slowPropagator ε (Tbar / ε) - B.slowPropagator2 ε (Tbar / ε))
          (B.overlapInitCoord ε x₀) +
        B.slowPropagator2 ε (Tbar / ε) (B.overlapInitCoord ε x₀ - x₀) := by
      simp only [z_T, z2_T, slowShadowCoord_def, sub_apply, map_sub]
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp [C_T]; ring))
  have hy_embed : G.kEpsT ε (Tbar / ε) ρ₀ = B.slowEmbed 0 y := hy_eq
  change ‖G.kEpsT ε (Tbar / ε) ρ₀ - B.slowEmbed 0 z2_T‖ ≤ (C_T + D_exp + 1) * ε ^ 2 * ‖x₀‖
  rw [hy_embed, hdiff_embed y z2_T]
  calc ‖y - z2_T‖
      ≤ ‖y - z_T‖ + ‖z_T - z2_T‖ := norm_sub_le_norm_sub_add_norm_sub y z_T z2_T
    _ ≤ D_exp * ε ^ 2 * ‖x₀‖ + C_T * ε ^ 2 * ‖x₀‖ := add_le_add hy_z hz_z2
    _ ≤ (C_T + D_exp + 1) * ε ^ 2 * ‖x₀‖ := by
      have hnn : 0 ≤ ε ^ 2 * ‖x₀‖ := by positivity
      nlinarith

end HermitianQuasiBasis

/-! ### Joint non-vacuity witness on the qubit two-time-scale GKSL system -/

private lemma qubit_k0BarAdj_eq : qubitTwoScaleGKSL.k0BarAdj = qubitTwoScaleGKSL.k0Bar := by
  symm
  rw [TwoScaleGKSL.k0BarAdj_def, eq_frobeniusAdjoint_iff]
  intro A B
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

private lemma qubit_J_eq (d : Fin 2) : qubitQuasiBasis.J d = Matrix.single d d (1 : ℂ) := by
  rw [HermitianQuasiBasis.J_def, qubit_k0BarAdj_eq, qubitQuasiBasis.k0Bar_S]

private lemma qubit_r0Bar_eq (W : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitTwoScaleGKSL.r0Bar W =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else (1 / 2 : ℂ) * W i j := by
  symm
  refine qubitQuasiBasis.r0Bar_unique ?_ ?_
  · rw [TwoScaleGKSL.l0_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.gklsGenerator_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro d
    rw [qubit_J_eq]
    fin_cases d <;> simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- Joint intended-domain non-vacuity witness: `qubitTwoScaleGKSL` and `qubitQuasiBasis`
have nontrivial two-dimensional slow dynamics (`dBar = 2`, `F^{(1)} ≠ 0`, `F^{(2)} ≠ 0`,
`k0Bar ≠ id`) and jointly satisfy Lemmas 1–4. -/
theorem qubit_joint_slow_fast_nonvacuity :
    qubitQuasiBasis.dBar = 2 ∧
    qubitTwoScaleGKSL.k0Bar ≠ LinearMap.id ∧
    qubitQuasiBasis.slowGenCoeff 1 0 1 = 1 ∧
    qubitQuasiBasis.slowGenCoeff 2 0 0 = -1 ∧
    (∃ ε₀ > (0 : ℝ), ∀ {Tbar : ℝ}, 0 < Tbar → ∃ M_T > (0 : ℝ),
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ x₀ : EuclideanSpace ℝ (Fin qubitQuasiBasis.dBar),
        ‖qubitTwoScaleGKSL.kEpsT ε (Tbar / ε) (qubitQuasiBasis.slowEmbed 0 x₀) -
          qubitQuasiBasis.slowEmbed 0 (qubitQuasiBasis.slowPropagator2 ε (Tbar / ε) x₀)‖ ≤
          M_T * ε ^ 2 * ‖x₀‖) := by
  have hne : qubitTwoScaleGKSL.k0Bar ≠ LinearMap.id := by
    intro h
    have h01 := congrArg (fun f : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) ↦
      f (Matrix.single 0 1 1) 0 1) h
    simp at h01
  have hF1 : qubitQuasiBasis.slowGenCoeff 1 0 1 = 1 := by
    rw [qubitQuasiBasis.slowGenCoeff_succ_apply, qubitQuasiBasis.slowBasisCoeff_zero, qubit_J_eq,
      TwoScaleGKSL.l1_def]
    simp [Matrix.gklsGenerator_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hF2 : qubitQuasiBasis.slowGenCoeff 2 0 0 = -1 := by
    have hcoe : ((qubitQuasiBasis.slowGenCoeff 2 0 0 : ℝ) : ℂ) = (-1 : ℂ) := by
      rw [qubitQuasiBasis.slowGenCoeff_two_coe 0 0, qubit_J_eq,
        qubitTwoScaleGKSL.l1Adj_eq_gklsAdjoint, qubit_r0Bar_eq, TwoScaleGKSL.l1_def]
      simp [gklsAdjoint_apply, Matrix.gklsGenerator_apply, Matrix.trace, Matrix.mul_apply,
        Fin.sum_univ_two]
      ring_nf
      simp [Complex.I_sq]
    exact Complex.ofReal_injective (by simpa using hcoe)
  exact ⟨rfl, hne, hF1, hF2, qubitQuasiBasis.lemma_approx2⟩

end Papers.arxiv_2303_17308
