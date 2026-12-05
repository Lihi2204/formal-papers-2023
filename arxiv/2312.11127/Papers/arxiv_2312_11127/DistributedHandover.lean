module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sovit Bhandari, Thang X. Vu, Symeon
   Chatzinotas, "User-centric Flexible Resource Management Framework for LEO Satellites with
   Fully Regenerative Payload", arXiv:2312.11127 (v1), https://arxiv.org/abs/2312.11127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2312_11127.SystemModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Distributed Collaboration Handover with Zero-Forcing Beamforming ($\mathcal{P}^{DC,ZF}$)

Formalization of the distributed collaboration handover (DC-HO) scheme with zero-forcing (ZF)
precoding, exact intra-beam interference cancellation and rate reduction (Eq. 28), Hessian
quadratic-form negativity and joint concavity of the ZF rate function (Proposition 1 and
Appendix A), the short-term DC-HO optimization problem $\mathcal{P}^{DC,ZF}$ (Eq. 29),
first-order square-root successive convex approximation (SCA) surrogates (Eq. 33 and the
missing factor-of-2 correction to Eq. 36), alternating LEO-satellite feasibility projection and
monotone latency descent across Algorithms 3 and 4, and a multi-beam non-vacuity witness under
standard Lean axioms.

## Main declarations

- `zfBeamformingMatrix`, `mul_zfBeamformingMatrix_eq_one`, `inner_col_zfBeamformingMatrix_eq_ite`:
  zero-forcing beamforming matrix $\boldsymbol{W}_{i,a,m} = \boldsymbol{H}_{i,a,m}^H
  (\boldsymbol{H}_{i,a,m}\boldsymbol{H}_{i,a,m}^H)^{-1}$ and right-inverse Kronecker-delta
  orthogonality.
- `IsZeroForcingPrecoder`, `zfPrecoder`, `norm_sq_zfPrecoder`, `dcZfUserSinr`, `dcZfGroupRate`,
  `dcZf_sinr_eq`, `dcZf_rate_eq`: ZF precoder power scaling and exact intra-beam interference
  cancellation reducing the multi-user handover rate to Eq. (28).
- `perspectiveLogOnePlus`, `perspectiveLogHessian`, `perspectiveLogHessian_quadForm_eq`,
  `perspectiveLogHessian_quadForm_nonpos`, `concaveOn_perspectiveLogOnePlus`, `concaveOn_dcZfRate`:
  Appendix A's explicit $2 \times 2$ Hessian quadratic form and Proposition 1's joint concavity of
  the ZF handover rate in bandwidth and auxiliary signal power.
- `sqrt_le_linearization`, `sqrt_linearization_self`, `sca_dcZf_surrogate_implies_sqrt`,
  `exists_eq36_self_infeasible`: first-order convex upper bound on $\sqrt{x}$ (Eq. 33), SCA
  inner-approximation soundness, and counterexample showing that omitting the factor of $2$ in
  Eq. (36) violates self-feasibility at the expansion point.
- `DcZfAllocation`, `IsDcZfFeasible`, `dcZfTripleLatency`, `dcZfWorstCaseLatency`,
  `IsDcZfLeo1SubproblemFeasible`, `IsDcZfLeo2SubproblemFeasible`, `dcZfSurrogateWorstCaseLatency`,
  `dcHo_alternating_descent`, `exists_nontrivial_dcZfFeasible`: Problem $\mathcal{P}^{DC,ZF}$,
  decoupled LEO 1 and LEO 2 SCA subproblems (Eqs. 30–34 and repaired Eq. 36), alternating
  feasibility preservation and monotone latency descent across Algorithms 3 and 4, and a concrete
  2-beam, 2-stream, 3-group witness.

## Source correspondence

Corresponds to `Final_version_Dec17.tex` (arXiv:2312.11127v1):
- Section V-B (lines 667–684, Eq. 28): `zfBeamformingMatrix`, `IsZeroForcingPrecoder`,
  `zfPrecoder`, `norm_sq_zfPrecoder`, `dcZfUserSinr`, `dcZfGroupRate`, `dcZf_sinr_eq`,
  `dcZf_rate_eq`.
- Section V-B (Proposition 1, lines 725–728) & Appendix A (lines 1133–1149):
  `perspectiveLogOnePlus`, `perspectiveLogHessian`, `perspectiveLogHessian_quadForm_eq`,
  `perspectiveLogHessian_quadForm_nonpos`, `concaveOn_perspectiveLogOnePlus`, `concaveOn_dcZfRate`.
- Section V-B (Eqs. 29–34, repaired Eq. 36, Algorithms 3–4, lines 684–854):
  `sqrt_le_linearization`, `sca_dcZf_surrogate_implies_sqrt`, `exists_eq36_self_infeasible`,
  `DcZfAllocation`, `IsDcZfFeasible`, `dcZfWorstCaseLatency`, `IsDcZfLeo1SubproblemFeasible`,
  `IsDcZfLeo2SubproblemFeasible`, `dcHo_alternating_descent`, `exists_nontrivial_dcZfFeasible`.

## Formalization Notes

- Appendix A (line 1147 of `Final_version_Dec17.tex`): the displayed Hessian quadratic form
  writes $\mathbf{x}^T \mathcal{H}_{\mathrm{g}} \mathbf{x} = -(pv - qu)^2 / (u^2 (u+v)^2)$;
  direct expansion of Eq. (37) yields denominator $u (u+v)^2$ (`perspectiveLogHessian_quadForm_eq`),
  which preserves nonpositivity for $u > 0, v \ge 0$ (`perspectiveLogHessian_quadForm_nonpos`).
- Section V-B (Eq. 36, line 782 of `Final_version_Dec17.tex`): the LEO 2 SCA constraint omits the
  factor of $2$ in the denominator of $x_{2,\mathtt{X}} / \sqrt{\bar{x}_{2,\mathtt{X}}} +
  \sqrt{\bar{x}_{2,\mathtt{X}}}/2$ (cf. Eq. 33 at line 731). At $x = \bar{x} = 1, p_1 = 0, p_2 = 1$,
  this makes the expansion point itself infeasible (`exists_eq36_self_infeasible`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open Matrix

namespace Papers.arxiv_2312_11127

/-! ### Section V-B: Zero-Forcing Beamforming and Exact Handover Rate Reduction -/

section ZeroForcingBeamforming

/-- Zero-forcing (ZF) beamforming matrix $\boldsymbol{W}_{i,a,m} = \boldsymbol{H}_{i,a,m}^H
(\boldsymbol{H}_{i,a,m} \boldsymbol{H}_{i,a,m}^H)^{-1}$. -/
noncomputable def zfBeamformingMatrix {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℂ) :
    Matrix (Fin N) (Fin K) ℂ :=
  Hᴴ * (H * Hᴴ)⁻¹

/-- Definitional unfolding of `zfBeamformingMatrix`. -/
@[simp, grind =] lemma zfBeamformingMatrix_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) ℂ) :
    zfBeamformingMatrix H = Hᴴ * (H * Hᴴ)⁻¹ := rfl

/-- Right-inverse identity $\boldsymbol{H} \boldsymbol{W}_{ZF} = \boldsymbol{I}_K$ whenever
$\boldsymbol{H} \boldsymbol{H}^H$ has unit determinant. -/
theorem mul_zfBeamformingMatrix_eq_one {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℂ}
    (hDet : IsUnit (H * Hᴴ).det) : H * zfBeamformingMatrix H = 1 := by
  rw [zfBeamformingMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDet]

/-- Columns of `zfBeamformingMatrix H` satisfy the Kronecker-delta orthogonality condition
$\boldsymbol{h}_k^H \tilde{\boldsymbol{w}}_{k'} = \delta_{k,k'}$ against the conjugated rows of
`H`. -/
theorem inner_col_zfBeamformingMatrix_eq_ite {K N : ℕ} {H : Matrix (Fin K) (Fin N) ℂ}
    (hDet : IsUnit (H * Hᴴ).det) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (hRow : ∀ k j, H k j = star (h k j)) (k k' : Fin K) :
    ⟪h k, WithLp.toLp 2 (fun j ↦ zfBeamformingMatrix H j k')⟫_ℂ = if k' = k then 1 else 0 := by
  have hEntry : (H * zfBeamformingMatrix H) k k' = if k' = k then 1 else 0 := by
    rw [mul_zfBeamformingMatrix_eq_one hDet, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  rw [← hEntry, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [hRow k j, mul_comm]

/-- Zero-forcing precoder condition $\boldsymbol{h}_{u}^H \tilde{\boldsymbol{w}}_{k'} =
\delta_{k,k'}$ for every UE $u$ in group $k$ and every group $k' \in \mathcal{K}_{a,m}$. -/
def IsZeroForcingPrecoder {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (groups : Finset κ) (k : κ)
    (h : ι → EuclideanSpace ℂ (Fin N)) (wTilde : κ → EuclideanSpace ℂ (Fin N)) : Prop :=
  ∀ u ∈ users, ∀ k' ∈ groups, ⟪h u, wTilde k'⟫_ℂ = if k' = k then 1 else 0

/-- Characterization of `IsZeroForcingPrecoder`. -/
@[simp, grind =] lemma isZeroForcingPrecoder_iff {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    (users : Finset ι) (groups : Finset κ) (k : κ)
    (h : ι → EuclideanSpace ℂ (Fin N)) (wTilde : κ → EuclideanSpace ℂ (Fin N)) :
    IsZeroForcingPrecoder users groups k h wTilde ↔
      ∀ u ∈ users, ∀ k' ∈ groups, ⟪h u, wTilde k'⟫_ℂ = if k' = k then 1 else 0 := Iff.rfl

/-- Power-scaled ZF precoding vector $\boldsymbol{w}_{i,\mathtt{X}}^{ZF} = \sqrt{p_{i,\mathtt{X}}}
\tilde{\boldsymbol{w}}_{i,\mathtt{X}}$. -/
noncomputable def zfPrecoder {N : ℕ} (p : ℝ) (wTilde : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  (Real.sqrt p : ℂ) • wTilde

/-- Definitional unfolding of `zfPrecoder`. -/
@[simp, grind =] lemma zfPrecoder_def {N : ℕ} (p : ℝ) (wTilde : EuclideanSpace ℂ (Fin N)) :
    zfPrecoder p wTilde = (Real.sqrt p : ℂ) • wTilde := rfl

/-- Transmit power identity $\|\boldsymbol{w}_{i,\mathtt{X}}^{ZF}\|^2 =
\|\tilde{\boldsymbol{w}}_{i,\mathtt{X}}\|^2 p_{i,\mathtt{X}}$ for $p_{i,\mathtt{X}} \ge 0$. -/
theorem norm_sq_zfPrecoder {N : ℕ} {p : ℝ} (hp : 0 ≤ p) (wTilde : EuclideanSpace ℂ (Fin N)) :
    ‖zfPrecoder p wTilde‖ ^ 2 = ‖wTilde‖ ^ 2 * p := by
  rw [zfPrecoder_def, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt hp]
  ring

/-- Coherent dual-satellite handover SINR $\gamma_{u,k,a,m}^{DC,ZF}$ in Eq. (28). -/
noncomputable def dcZfUserSinr {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (iAggHO b : ℝ) : ℝ :=
  ‖⟪h₁, w₁ k⟫_ℂ + ⟪h₂, w₂ k⟫_ℂ‖ ^ 2 /
    ((∑ k' ∈ groups.erase k, ‖⟪h₁, w₁ k'⟫_ℂ + ⟪h₂, w₂ k'⟫_ℂ‖ ^ 2) + iAggHO * b)

/-- Definitional unfolding of `dcZfUserSinr`. -/
@[simp, grind =] lemma dcZfUserSinr_def {κ : Type*} [DecidableEq κ] {N : ℕ}
    (groups : Finset κ) (k : κ) (h₁ h₂ : EuclideanSpace ℂ (Fin N))
    (w₁ w₂ : κ → EuclideanSpace ℂ (Fin N)) (iAggHO b : ℝ) :
    dcZfUserSinr groups k h₁ h₂ w₁ w₂ iAggHO b = ‖⟪h₁, w₁ k⟫_ℂ + ⟪h₂, w₂ k⟫_ℂ‖ ^ 2 /
      ((∑ k' ∈ groups.erase k, ‖⟪h₁, w₁ k'⟫_ℂ + ⟪h₂, w₂ k'⟫_ℂ‖ ^ 2) + iAggHO * b) := rfl

/-- Closed-form effective handover rate $R_{\mathtt{X}}^{DC,ZF} = b_{a,m}^{ZF} \Phi
\log_2(1 + (\sqrt{p_{1,\mathtt{X}}} + \sqrt{p_{2,\mathtt{X}}})^2 / (\hat{I}_{agg}^{HO}
b_{a,m}^{ZF}))$ from Eq. (28). -/
noncomputable def dcZfGroupRate (p₁ p₂ b phi iAggHO : ℝ) : ℝ :=
  b * phi * Real.logb 2 (1 + (Real.sqrt p₁ + Real.sqrt p₂) ^ 2 / (iAggHO * b))

/-- Definitional unfolding of `dcZfGroupRate`. -/
@[simp, grind =] lemma dcZfGroupRate_def (p₁ p₂ b phi iAggHO : ℝ) :
    dcZfGroupRate p₁ p₂ b phi iAggHO =
      b * phi * Real.logb 2 (1 + (Real.sqrt p₁ + Real.sqrt p₂) ^ 2 / (iAggHO * b)) := rfl

/-- Exact ZF SINR reduction: when both LEO satellites apply zero-forcing precoders on `groups`,
intra-AUG interference cancels identically and every user $u \in \mathcal{U}_{k,a,m}$ attains
SINR $(\sqrt{p_{1,\mathtt{X}}} + \sqrt{p_{2,\mathtt{X}}})^2 / (\hat{I}_{agg}^{HO} b_{a,m}^{ZF})$.
-/
theorem dcZf_sinr_eq {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    {users : Finset ι} {groups : Finset κ} {k : κ} (hk : k ∈ groups)
    {h₁ h₂ : ι → EuclideanSpace ℂ (Fin N)} {wTilde₁ wTilde₂ : κ → EuclideanSpace ℂ (Fin N)}
    (hZf₁ : IsZeroForcingPrecoder users groups k h₁ wTilde₁)
    (hZf₂ : IsZeroForcingPrecoder users groups k h₂ wTilde₂)
    (p₁ p₂ : κ → ℝ) (iAggHO b : ℝ) {u : ι} (hu : u ∈ users) :
    dcZfUserSinr groups k (h₁ u) (h₂ u)
      (fun k' ↦ zfPrecoder (p₁ k') (wTilde₁ k')) (fun k' ↦ zfPrecoder (p₂ k') (wTilde₂ k'))
      iAggHO b = (Real.sqrt (p₁ k) + Real.sqrt (p₂ k)) ^ 2 / (iAggHO * b) := by
  rw [dcZfUserSinr_def]
  have hInter : ∑ k' ∈ groups.erase k, ‖⟪h₁ u, zfPrecoder (p₁ k') (wTilde₁ k')⟫_ℂ +
      ⟪h₂ u, zfPrecoder (p₂ k') (wTilde₂ k')⟫_ℂ‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k' hk' ↦ ?_
    have hkMem : k' ∈ groups := Finset.mem_of_mem_erase hk'
    have hne : k' ≠ k := Finset.ne_of_mem_erase hk'
    rw [zfPrecoder_def, zfPrecoder_def, inner_smul_right, inner_smul_right,
      hZf₁ u hu k' hkMem, hZf₂ u hu k' hkMem]
    simp [hne]
  have hSig : ‖⟪h₁ u, zfPrecoder (p₁ k) (wTilde₁ k)⟫_ℂ +
      ⟪h₂ u, zfPrecoder (p₂ k) (wTilde₂ k)⟫_ℂ‖ ^ 2 =
      (Real.sqrt (p₁ k) + Real.sqrt (p₂ k)) ^ 2 := by
    have hsum : ⟪h₁ u, zfPrecoder (p₁ k) (wTilde₁ k)⟫_ℂ +
        ⟪h₂ u, zfPrecoder (p₂ k) (wTilde₂ k)⟫_ℂ =
        ((Real.sqrt (p₁ k) + Real.sqrt (p₂ k) : ℝ) : ℂ) := by
      rw [zfPrecoder_def, zfPrecoder_def, inner_smul_right, inner_smul_right,
        hZf₁ u hu k hk, hZf₂ u hu k hk]
      simp
    have hnonneg : 0 ≤ Real.sqrt (p₁ k) + Real.sqrt (p₂ k) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  rw [hInter, zero_add, hSig]

/-- Exact ZF rate reduction (Eq. 28): under zero-forcing precoding at both LEO satellites, the
worst-user multicast handover rate equals `dcZfGroupRate (p₁ k) (p₂ k) b phi iAggHO`. -/
theorem dcZf_rate_eq {ι κ : Type*} [DecidableEq κ] {N : ℕ}
    {users : Finset ι} (hu : users.Nonempty) {groups : Finset κ} {k : κ} (hk : k ∈ groups)
    {h₁ h₂ : ι → EuclideanSpace ℂ (Fin N)} {wTilde₁ wTilde₂ : κ → EuclideanSpace ℂ (Fin N)}
    (hZf₁ : IsZeroForcingPrecoder users groups k h₁ wTilde₁)
    (hZf₂ : IsZeroForcingPrecoder users groups k h₂ wTilde₂)
    (p₁ p₂ : κ → ℝ) (b phi iAggHO : ℝ) :
    b * phi * Real.logb 2 (1 + users.inf' hu fun u ↦ dcZfUserSinr groups k (h₁ u) (h₂ u)
      (fun k' ↦ zfPrecoder (p₁ k') (wTilde₁ k')) (fun k' ↦ zfPrecoder (p₂ k') (wTilde₂ k'))
      iAggHO b) = dcZfGroupRate (p₁ k) (p₂ k) b phi iAggHO := by
  have hEq : ∀ u ∈ users, dcZfUserSinr groups k (h₁ u) (h₂ u)
      (fun k' ↦ zfPrecoder (p₁ k') (wTilde₁ k')) (fun k' ↦ zfPrecoder (p₂ k') (wTilde₂ k'))
      iAggHO b = (Real.sqrt (p₁ k) + Real.sqrt (p₂ k)) ^ 2 / (iAggHO * b) :=
    fun u hmem ↦ dcZf_sinr_eq hk hZf₁ hZf₂ p₁ p₂ iAggHO b hmem
  have hInf : (users.inf' hu fun u ↦ dcZfUserSinr groups k (h₁ u) (h₂ u)
      (fun k' ↦ zfPrecoder (p₁ k') (wTilde₁ k')) (fun k' ↦ zfPrecoder (p₂ k') (wTilde₂ k'))
      iAggHO b) = (Real.sqrt (p₁ k) + Real.sqrt (p₂ k)) ^ 2 / (iAggHO * b) := by
    refine le_antisymm ?_ ((Finset.le_inf'_iff hu _).mpr fun u hmem ↦ (hEq u hmem).ge)
    rcases hu with ⟨u₀, hu₀⟩
    exact (Finset.inf'_le _ hu₀).trans (hEq u₀ hu₀).le
  rw [hInf, dcZfGroupRate_def]

end ZeroForcingBeamforming

/-! ### Proposition 1 and Appendix A: Hessian Quadratic Form and Joint Concavity -/

section PropositionOneConcavity

/-- Perspective logarithm function $\mathrm{g}(u, v) = u \log(1 + v / u)$ from Appendix A. -/
noncomputable def perspectiveLogOnePlus (u v : ℝ) : ℝ := u * Real.log (1 + v / u)

/-- Definitional unfolding of `perspectiveLogOnePlus`. -/
@[simp, grind =] lemma perspectiveLogOnePlus_def (u v : ℝ) :
    perspectiveLogOnePlus u v = u * Real.log (1 + v / u) := rfl

/-- Explicit $2 \times 2$ Hessian matrix $\mathcal{H}_{\mathrm{g}}$ of
$\mathrm{g}(u, v) = u \log(1 + v / u)$ from Appendix A. -/
noncomputable def perspectiveLogHessian (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -v ^ 2 / (u * (u + v) ^ 2)
    | 0, 1 => v / (u + v) ^ 2
    | 1, 0 => v / (u + v) ^ 2
    | 1, 1 => -u / (u + v) ^ 2

/-- Definitional entry evaluation of `perspectiveLogHessian`. -/
@[simp, grind =] lemma perspectiveLogHessian_apply (u v : ℝ) (i j : Fin 2) :
    perspectiveLogHessian u v i j = match i, j with
      | 0, 0 => -v ^ 2 / (u * (u + v) ^ 2)
      | 0, 1 => v / (u + v) ^ 2
      | 1, 0 => v / (u + v) ^ 2
      | 1, 1 => -u / (u + v) ^ 2 := rfl

/-- Exact quadratic form identity $\mathbf{x}^T \mathcal{H}_{\mathrm{g}} \mathbf{x} =
-(x_0 v - x_1 u)^2 / (u (u + v)^2)$ for Appendix A's Hessian matrix. -/
theorem perspectiveLogHessian_quadForm_eq {u v : ℝ} (hu : u ≠ 0) (huv : u + v ≠ 0)
    (x : Fin 2 → ℝ) :
    dotProduct x (perspectiveLogHessian u v *ᵥ x) =
      -((x 0 * v - x 1 * u) ^ 2) / (u * (u + v) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, perspectiveLogHessian_apply]
  have hden : u * (u + v) ^ 2 ≠ 0 := mul_ne_zero hu (pow_ne_zero 2 huv)
  field_simp [hu, huv, hden]
  ring

/-- Negative semidefiniteness $\mathbf{x}^T \mathcal{H}_{\mathrm{g}} \mathbf{x} \le 0$ of
Appendix A's Hessian on $\{(u, v) \mid u > 0,\ v \ge 0\}$. -/
theorem perspectiveLogHessian_quadForm_nonpos {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (x : Fin 2 → ℝ) :
    dotProduct x (perspectiveLogHessian u v *ᵥ x) ≤ 0 := by
  have huv : 0 < u + v := by linarith
  rw [perspectiveLogHessian_quadForm_eq hu.ne' huv.ne']
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma hasDerivAt_perspectiveLog_line {u₀ v₀ du dv t : ℝ}
    (hu : 0 < u₀ + t * du) (huv : 0 < u₀ + t * du + (v₀ + t * dv)) :
    HasDerivAt (fun s ↦ perspectiveLogOnePlus (u₀ + s * du) (v₀ + s * dv))
      (du * Real.log (1 + (v₀ + t * dv) / (u₀ + t * du)) +
        (dv * u₀ - du * v₀) / (u₀ + t * du + (v₀ + t * dv))) t := by
  have huLine : HasDerivAt (fun s ↦ u₀ + s * du) du t := by
    simpa using ((hasDerivAt_id t).mul_const du).const_add u₀
  have hvLine : HasDerivAt (fun s ↦ v₀ + s * dv) dv t := by
    simpa using ((hasDerivAt_id t).mul_const dv).const_add v₀
  have hOnePlus : HasDerivAt (fun s ↦ 1 + (v₀ + s * dv) / (u₀ + s * du))
      ((dv * (u₀ + t * du) - (v₀ + t * dv) * du) / (u₀ + t * du) ^ 2) t := by
    simpa using (hvLine.div huLine hu.ne').const_add 1
  have heq : 1 + (v₀ + t * dv) / (u₀ + t * du) =
      (u₀ + t * du + (v₀ + t * dv)) / (u₀ + t * du) := by field_simp [hu.ne']
  have hArgPos : 0 < 1 + (v₀ + t * dv) / (u₀ + t * du) := by rw [heq]; exact div_pos huv hu
  have hProd := huLine.mul (hOnePlus.log hArgPos.ne')
  convert hProd using 1
  · ext s; simp [perspectiveLogOnePlus_def]
  · rw [heq]
    set u : ℝ := u₀ + t * du
    set v : ℝ := v₀ + t * dv
    set w : ℝ := u + v
    have huNe : u ≠ 0 := hu.ne'
    have hwNe : w ≠ 0 := huv.ne'
    have hvw : v = w - u := by dsimp [w]; ring
    rw [hvw]
    field_simp [huNe, hwNe]
    ring

private lemma hasDerivAt_perspectiveLog_line_deriv {u₀ v₀ du dv t : ℝ}
    (hu : 0 < u₀ + t * du) (huv : 0 < u₀ + t * du + (v₀ + t * dv)) :
    HasDerivAt (fun s ↦ du * Real.log (1 + (v₀ + s * dv) / (u₀ + s * du)) +
        (dv * u₀ - du * v₀) / (u₀ + s * du + (v₀ + s * dv)))
      (-((dv * u₀ - du * v₀) ^ 2) / ((u₀ + t * du) * (u₀ + t * du + (v₀ + t * dv)) ^ 2)) t := by
  have huLine : HasDerivAt (fun s ↦ u₀ + s * du) du t := by
    simpa using ((hasDerivAt_id t).mul_const du).const_add u₀
  have hvLine : HasDerivAt (fun s ↦ v₀ + s * dv) dv t := by
    simpa using ((hasDerivAt_id t).mul_const dv).const_add v₀
  have hOnePlus : HasDerivAt (fun s ↦ 1 + (v₀ + s * dv) / (u₀ + s * du))
      ((dv * (u₀ + t * du) - (v₀ + t * dv) * du) / (u₀ + t * du) ^ 2) t := by
    simpa using (hvLine.div huLine hu.ne').const_add 1
  have heq : 1 + (v₀ + t * dv) / (u₀ + t * du) =
      (u₀ + t * du + (v₀ + t * dv)) / (u₀ + t * du) := by field_simp [hu.ne']
  have hArgPos : 0 < 1 + (v₀ + t * dv) / (u₀ + t * du) := by rw [heq]; exact div_pos huv hu
  have hLogTerm := (hOnePlus.log hArgPos.ne').const_mul du
  have hRecip := (huLine.add hvLine).inv huv.ne'
  have hTot := hLogTerm.add (hRecip.const_mul (dv * u₀ - du * v₀))
  convert hTot using 1
  · ext s; simp [div_eq_mul_inv]
  · rw [heq]; simp only [Pi.add_apply]
    set u : ℝ := u₀ + t * du
    set v : ℝ := v₀ + t * dv
    set w : ℝ := u + v
    have huNe : u ≠ 0 := hu.ne'
    have hwNe : w ≠ 0 := huv.ne'
    have hvw : v = w - u := by dsimp [w]; ring
    rw [hvw]
    field_simp [huNe, hwNe]
    ring

private lemma convex_comb_pos {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : 0 < a * x + b * y := by
  rcases eq_or_lt_of_le ha with rfl | haPos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos haPos hx) (mul_nonneg hb hy.le)

/-- Joint concavity of $\mathrm{g}(u, v) = u \log(1 + v / u)$ on $\{(u, v) \in \mathbb{R}^2 \mid
0 < u,\ 0 \le v\}$ (Appendix A). -/
theorem concaveOn_perspectiveLogOnePlus :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2}
      (fun p ↦ perspectiveLogOnePlus p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hu₁ hv₁ hu₂ hv₂ ⊢
    exact ⟨convex_comb_pos hu₁ hu₂ ha hb hab,
      add_nonneg (mul_nonneg ha hv₁) (mul_nonneg hb hv₂)⟩
  · rintro ⟨u₀, v₀⟩ ⟨hu₀, hv₀⟩ ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ a b ha hb hab
    simp only at hu₀ hv₀ hu₁ hv₁
    set du : ℝ := u₁ - u₀
    set dv : ℝ := v₁ - v₀
    let f : ℝ → ℝ := fun t ↦ perspectiveLogOnePlus (u₀ + t * du) (v₀ + t * dv)
    let f' : ℝ → ℝ := fun t ↦ du * Real.log (1 + (v₀ + t * dv) / (u₀ + t * du)) +
      (dv * u₀ - du * v₀) / (u₀ + t * du + (v₀ + t * dv))
    let f'' : ℝ → ℝ := fun t ↦
      -((dv * u₀ - du * v₀) ^ 2) / ((u₀ + t * du) * (u₀ + t * du + (v₀ + t * dv)) ^ 2)
    have hPos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < u₀ + t * du ∧ 0 < u₀ + t * du + (v₀ + t * dv) := by
      rintro t ⟨ht0, ht1⟩
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have huT : 0 < u₀ + t * du := by
        have hlin : u₀ + t * du = (1 - t) * u₀ + t * u₁ := by dsimp [du]; ring
        rw [hlin]; exact convex_comb_pos hu₀ hu₁ h1t ht0 (by ring)
      have hvT : 0 ≤ v₀ + t * dv := by
        have hlin : v₀ + t * dv = (1 - t) * v₀ + t * v₁ := by dsimp [dv]; ring
        rw [hlin]; exact add_nonneg (mul_nonneg h1t hv₀) (mul_nonneg ht0 hv₁)
      exact ⟨huT, by linarith⟩
    have hfConcave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f := by
      refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hasDerivAt_perspectiveLog_line (hPos t ht).1
          (hPos t ht).2).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hasDerivAt_perspectiveLog_line
          (hPos t (interior_subset ht)).1 (hPos t (interior_subset ht)).2).hasDerivWithinAt)
        (fun t ht ↦ (hasDerivAt_perspectiveLog_line_deriv
          (hPos t (interior_subset ht)).1 (hPos t (interior_subset ht)).2).hasDerivWithinAt)
        (fun t ht ↦ ?_)
      obtain ⟨huT, huvT⟩ := hPos t (interior_subset ht)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hSeg := hfConcave.2 (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) ha hb hab
    have hf0 : f 0 = perspectiveLogOnePlus u₀ v₀ := by simp [f]
    have hf1 : f 1 = perspectiveLogOnePlus u₁ v₁ := by simp [f, du, dv]
    have hfb : f (a * 0 + b * 1) =
        perspectiveLogOnePlus (a * u₀ + b * u₁) (a * v₀ + b * v₁) := by
      have huB : u₀ + (a * 0 + b * 1) * du = a * u₀ + b * u₁ := by
        calc u₀ + (a * 0 + b * 1) * du = (a + b) * u₀ + b * (u₁ - u₀) := by
              rw [hab]; dsimp [du]; ring
          _ = a * u₀ + b * u₁ := by ring
      have hvB : v₀ + (a * 0 + b * 1) * dv = a * v₀ + b * v₁ := by
        calc v₀ + (a * 0 + b * 1) * dv = (a + b) * v₀ + b * (v₁ - v₀) := by
              rw [hab]; dsimp [dv]; ring
          _ = a * v₀ + b * v₁ := by ring
      dsimp only [f]; rw [huB, hvB]
    simpa only [hf0, hf1, hfb, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hSeg

/-- Algebraic identity expressing $b \Phi \log_2(1 + x / (\hat{I}_{agg}^{HO} b))$ as a positive
scalar multiple of `perspectiveLogOnePlus (iAggHO * b) x`. -/
theorem dcZfRate_eq_perspectiveLog {phi iAggHO b x : ℝ} (hi : iAggHO ≠ 0) :
    b * phi * Real.logb 2 (1 + x / (iAggHO * b)) =
      (phi / (iAggHO * Real.log 2)) * perspectiveLogOnePlus (iAggHO * b) x := by
  rw [Real.logb, perspectiveLogOnePlus_def]
  field_simp [hi, (Real.log_pos one_lt_two).ne']

/-- Proposition 1: the ZF handover rate function $(b, x) \mapsto b \Phi \log_2(1 + x /
(\hat{I}_{agg}^{HO} b))$ is jointly concave in $(b, x)$ on $\{(b, x) \mid 0 < b,\ 0 \le x\}$
whenever $\Phi \ge 0$ and $\hat{I}_{agg}^{HO} > 0$. -/
theorem concaveOn_dcZfRate {phi iAggHO : ℝ} (hphi : 0 ≤ phi) (hi : 0 < iAggHO) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2}
      (fun p ↦ p.1 * phi * Real.logb 2 (1 + p.2 / (iAggHO * p.1))) := by
  have hcNonneg : 0 ≤ phi / (iAggHO * Real.log 2) :=
    div_nonneg hphi (mul_nonneg hi.le (Real.log_nonneg one_le_two))
  have hEq : (fun p : ℝ × ℝ ↦ p.1 * phi * Real.logb 2 (1 + p.2 / (iAggHO * p.1))) =
      fun p ↦ (phi / (iAggHO * Real.log 2)) *
        perspectiveLogOnePlus (iAggHO * p.1) p.2 := by
    ext p; exact dcZfRate_eq_perspectiveLog hi.ne'
  rw [hEq]
  refine ⟨concaveOn_perspectiveLogOnePlus.1, ?_⟩
  rintro ⟨b₁, x₁⟩ ⟨hb₁, hx₁⟩ ⟨b₂, x₂⟩ ⟨hb₂, hx₂⟩ a b ha hb hab
  have hStep := concaveOn_perspectiveLogOnePlus.2
    (x := (iAggHO * b₁, x₁)) ⟨mul_pos hi hb₁, hx₁⟩
    (y := (iAggHO * b₂, x₂)) ⟨mul_pos hi hb₂, hx₂⟩ ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hStep ⊢
  have hArg : a * (iAggHO * b₁) + b * (iAggHO * b₂) = iAggHO * (a * b₁ + b * b₂) := by ring
  rw [hArg] at hStep
  have hMul := mul_le_mul_of_nonneg_left hStep hcNonneg
  linarith

end PropositionOneConcavity

/-! ### Sqrt SCA Linearization (Eq. 33), Eq. (36) Erratum, and Alternating Descent -/

section ScaAndAlternatingDescent

/-- First-order concave upper bound $\sqrt{x} \le \frac{x}{2\sqrt{\bar{x}}} +
\frac{\sqrt{\bar{x}}}{2}$ for $0 \le x$ and $0 < \bar{x}$ (Eq. 33). -/
theorem sqrt_le_linearization {x xBar : ℝ} (hx : 0 ≤ x) (hxBar : 0 < xBar) :
    Real.sqrt x ≤ x / (2 * Real.sqrt xBar) + Real.sqrt xBar / 2 := by
  have hsBar : 0 < Real.sqrt xBar := Real.sqrt_pos.mpr hxBar
  have hSq : 0 ≤ (Real.sqrt x - Real.sqrt xBar) ^ 2 := sq_nonneg _
  have hDiff : x / (2 * Real.sqrt xBar) + Real.sqrt xBar / 2 - Real.sqrt x =
      (Real.sqrt x - Real.sqrt xBar) ^ 2 / (2 * Real.sqrt xBar) := by
    have hxSq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have hxBarSq : Real.sqrt xBar ^ 2 = xBar := Real.sq_sqrt hxBar.le
    field_simp [hsBar.ne']
    nlinarith [hxSq, hxBarSq]
  have hNonneg : 0 ≤ x / (2 * Real.sqrt xBar) + Real.sqrt xBar / 2 - Real.sqrt x := by
    rw [hDiff]; exact div_nonneg hSq (by positivity)
  linarith

/-- Tightness of the first-order square-root linearization at the expansion point $x = \bar{x}$.
-/
@[simp] theorem sqrt_linearization_self {xBar : ℝ} (hxBar : 0 ≤ xBar) :
    xBar / (2 * Real.sqrt xBar) + Real.sqrt xBar / 2 = Real.sqrt xBar := by
  rcases eq_or_lt_of_le hxBar with rfl | hpos
  · simp
  · have hsBar : 0 < Real.sqrt xBar := Real.sqrt_pos.mpr hpos
    have hxBarSq : Real.sqrt xBar ^ 2 = xBar := Real.sq_sqrt hxBar
    field_simp [hsBar.ne']
    nlinarith [hxBarSq]

/-- Inner-approximation soundness of the SCA surrogate constraint (Eq. 33 → Eq. 32): satisfying
the linearized surrogate implies $\sqrt{x} \le \sqrt{p_1} + \sqrt{\bar{p}_2}$ and
$x \le (\sqrt{p_1} + \sqrt{\bar{p}_2})^2$. -/
theorem sca_dcZf_surrogate_implies_sqrt {p₁ p₂Bar x xBar : ℝ} (hx : 0 ≤ x) (hxBar : 0 < xBar)
    (hSurr : x / (2 * Real.sqrt xBar) + Real.sqrt xBar / 2 ≤ Real.sqrt p₁ + Real.sqrt p₂Bar) :
    Real.sqrt x ≤ Real.sqrt p₁ + Real.sqrt p₂Bar ∧ x ≤ (Real.sqrt p₁ + Real.sqrt p₂Bar) ^ 2 := by
  have hSqrt : Real.sqrt x ≤ Real.sqrt p₁ + Real.sqrt p₂Bar :=
    (sqrt_le_linearization hx hxBar).trans hSurr
  have hSq : x ≤ (Real.sqrt p₁ + Real.sqrt p₂Bar) ^ 2 := by
    calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx).symm
      _ ≤ (Real.sqrt p₁ + Real.sqrt p₂Bar) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg x),
          abs_of_nonneg (add_nonneg (Real.sqrt_nonneg p₁) (Real.sqrt_nonneg p₂Bar))]; exact hSqrt)
  exact ⟨hSqrt, hSq⟩

/-- Counterexample to the missing factor of $2$ in Eq. (36) (line 782 of `Final_version_Dec17.tex`):
at $x = \bar{x} = 1$ with $p_1 = 0$ and $p_2 = 1$, the expansion point satisfies Eq. (32) with
equality ($\sqrt{0} + \sqrt{1} = 1 = \sqrt{1}$) yet violates the unhalved expression
$x / \sqrt{\bar{x}} + \sqrt{\bar{x}} / 2 = 3 / 2 > 1$. -/
theorem exists_eq36_self_infeasible :
    ∃ (p₁ p₂ x xBar : ℝ), 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 < xBar ∧ x = xBar ∧
      Real.sqrt xBar ≤ Real.sqrt p₁ + Real.sqrt p₂ ∧
      ¬ (x / Real.sqrt xBar + Real.sqrt xBar / 2 ≤ Real.sqrt p₁ + Real.sqrt p₂) := by
  refine ⟨0, 1, 1, 1, le_rfl, zero_le_one, zero_lt_one, rfl, ?_, ?_⟩ <;> norm_num

/-- Decision variables $(\boldsymbol{p}_1, \boldsymbol{p}_2, \boldsymbol{b})$ of the distributed
collaboration zero-forcing problem $\mathcal{P}^{DC,ZF}$ (Eq. 29). -/
structure DcZfAllocation (β α κ : Type*) where
  /-- Power scaling factors $p_{1,k,a,m}$ at LEO satellite 1. -/
  power₁ : β → α → κ → ℝ
  /-- Power scaling factors $p_{2,k,a,m}$ at LEO satellite 2. -/
  power₂ : β → α → κ → ℝ
  /-- Frequency bandwidth allocation $b_{a,m}^{ZF}$ per AUG. -/
  bandwidth : β → α → ℝ

/-- Feasibility predicate for Problem $\mathcal{P}^{DC,ZF}$ (Eqs. 29b–29e). -/
def IsDcZfFeasible {β α κ ι : Type*} {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (alpha₁ alpha₂ : β → α → κ → ℝ) (iAggHO : β → ℝ)
    (alloc : DcZfAllocation β α κ) : Prop :=
  (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < alloc.bandwidth m a) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      0 ≤ alloc.power₁ m a k ∧ 0 ≤ alloc.power₂ m a k) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      link.minRateReq ≤ dcZfGroupRate (alloc.power₁ m a k) (alloc.power₂ m a k)
        (alloc.bandwidth m a) link.phi (iAggHO m)) ∧
    (∀ m ∈ cfg.beams,
      (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, alpha₁ m a k * alloc.power₁ m a k) ≤
        link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
    (∀ m ∈ cfg.beams,
      (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, alpha₂ m a k * alloc.power₂ m a k) ≤
        link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
    (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, alloc.bandwidth m a) ≤ link.totalBandwidth)

/-- Characterization of `IsDcZfFeasible`. -/
@[simp, grind =] lemma isDcZfFeasible_iff {β α κ ι : Type*} {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (alpha₁ alpha₂ : β → α → κ → ℝ) (iAggHO : β → ℝ)
    (alloc : DcZfAllocation β α κ) :
    IsDcZfFeasible cfg link alpha₁ alpha₂ iAggHO alloc ↔
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < alloc.bandwidth m a) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        0 ≤ alloc.power₁ m a k ∧ 0 ≤ alloc.power₂ m a k) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        link.minRateReq ≤ dcZfGroupRate (alloc.power₁ m a k) (alloc.power₂ m a k)
          (alloc.bandwidth m a) link.phi (iAggHO m)) ∧
      (∀ m ∈ cfg.beams,
        (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, alpha₁ m a k * alloc.power₁ m a k) ≤
          link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
      (∀ m ∈ cfg.beams,
        (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, alpha₂ m a k * alloc.power₂ m a k) ≤
          link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
      (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, alloc.bandwidth m a) ≤ link.totalBandwidth) :=
  Iff.rfl

/-- Every active multicast group in a feasible regular DC-ZF allocation achieves strictly positive
effective rate and strictly positive combined power $(\sqrt{p_1} + \sqrt{p_2})^2 > 0$. -/
lemma IsDcZfFeasible.rate_and_combinedPower_pos {β α κ ι : Type*} {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {alpha₁ alpha₂ : β → α → κ → ℝ} {iAggHO : β → ℝ} {alloc : DcZfAllocation β α κ}
    (hLink : IsRegularLinkConfig cfg link)
    (hFeas : IsDcZfFeasible cfg link alpha₁ alpha₂ iAggHO alloc)
    {m : β} (hm : m ∈ cfg.beams) {a : α} (ha : a ∈ cfg.augs m)
    {k : κ} (hk : k ∈ cfg.augGroups m a) :
    0 < dcZfGroupRate (alloc.power₁ m a k) (alloc.power₂ m a k)
      (alloc.bandwidth m a) link.phi (iAggHO m) ∧
      0 < (Real.sqrt (alloc.power₁ m a k) + Real.sqrt (alloc.power₂ m a k)) ^ 2 := by
  have hRatePos : 0 < dcZfGroupRate (alloc.power₁ m a k) (alloc.power₂ m a k)
      (alloc.bandwidth m a) link.phi (iAggHO m) :=
    lt_of_lt_of_le hLink.2.2.2.2.2.2 (hFeas.2.2.1 m hm a ha k hk)
  refine ⟨hRatePos, ?_⟩
  by_contra hLe
  push Not at hLe
  have hZero : (Real.sqrt (alloc.power₁ m a k) + Real.sqrt (alloc.power₂ m a k)) ^ 2 = 0 :=
    le_antisymm hLe (sq_nonneg _)
  have hRateZero : dcZfGroupRate (alloc.power₁ m a k) (alloc.power₂ m a k)
      (alloc.bandwidth m a) link.phi (iAggHO m) = 0 := by
    simp [dcZfGroupRate_def, hZero]
  linarith

/-- End-to-end delivery latency of active group `(m, a, k)` under DC-ZF beamforming. -/
noncomputable def dcZfTripleLatency {β α κ ι : Type*} {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N) (bh : BackhaulConfig κ ι)
    (iAggHO : β → ℝ) (alloc : DcZfAllocation β α κ) (m : β) (a : α) (k : κ)
    (hu : (cfg.groupUsers m a k).Nonempty) : ℝ :=
  groupDeliveryLatency (bh.fileSize k)
    (dcZfGroupRate (alloc.power₁ m a k) (alloc.power₂ m a k) (alloc.bandwidth m a)
      link.phi (iAggHO m))
    (groupSlantDistance (cfg.groupUsers m a k) hu bh.userSlantDist) bh.speedOfLight
    (backhaulDelay (bh.cacheFraction k) (bh.fileSize k)
      bh.backhaulRate bh.gwSlantDist bh.speedOfLight)

/-- Worst-case delivery latency objective (Eq. 29a) of Problem $\mathcal{P}^{DC,ZF}$. -/
noncomputable def dcZfWorstCaseLatency {β α κ ι : Type*} [DecidableEq β] [DecidableEq α]
    [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (bh : BackhaulConfig κ ι) (iAggHO : β → ℝ) (alloc : DcZfAllocation β α κ)
    (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      (cfg.groupUsers m a k).Nonempty) : ℝ :=
  (activeGroupTriples cfg).sup' hActive fun x ↦
    if hmem : x.1 ∈ cfg.beams ∧ x.2.1 ∈ cfg.augs x.1 ∧ x.2.2 ∈ cfg.augGroups x.1 x.2.1 then
      dcZfTripleLatency cfg link bh iAggHO alloc x.1 x.2.1 x.2.2
        (hUsers x.1 hmem.1 x.2.1 hmem.2.1 x.2.2 hmem.2.2) else 0

/-- Surrogate worst-case delivery latency objective of the convex SCA subproblems
$\mathcal{P}_{LEO1}^{DC,ZF'}$ (Eq. 34a) and $\mathcal{P}_{LEO2}^{DC,ZF'}$ (Eq. 36a). -/
noncomputable def dcZfSurrogateWorstCaseLatency {β α κ ι : Type*} [DecidableEq β] [DecidableEq α]
    [DecidableEq κ] {N : ℕ} (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (bh : BackhaulConfig κ ι) (iAggHO : β → ℝ)
    (b : β → α → ℝ) (x : β → α → κ → ℝ)
    (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      (cfg.groupUsers m a k).Nonempty) : ℝ :=
  (activeGroupTriples cfg).sup' hActive fun t ↦
    if hmem : t.1 ∈ cfg.beams ∧ t.2.1 ∈ cfg.augs t.1 ∧ t.2.2 ∈ cfg.augGroups t.1 t.2.1 then
      groupDeliveryLatency (bh.fileSize t.2.2)
        (b t.1 t.2.1 * link.phi * Real.logb 2 (1 + x t.1 t.2.1 t.2.2 / (iAggHO t.1 * b t.1 t.2.1)))
        (groupSlantDistance (cfg.groupUsers t.1 t.2.1 t.2.2)
          (hUsers t.1 hmem.1 t.2.1 hmem.2.1 t.2.2 hmem.2.2) bh.userSlantDist) bh.speedOfLight
        (backhaulDelay (bh.cacheFraction t.2.2) (bh.fileSize t.2.2)
          bh.backhaulRate bh.gwSlantDist bh.speedOfLight)
    else 0

/-- Feasibility predicate for LEO 1's convex SCA subproblem $\mathcal{P}_{LEO1}^{DC,ZF'}
(\bar{\boldsymbol{p}}_2, \bar{\boldsymbol{x}}_1)$ (Eq. 34). -/
def IsDcZfLeo1SubproblemFeasible {β α κ ι : Type*} {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (alpha₁ : β → α → κ → ℝ) (iAggHO : β → ℝ)
    (p₂Bar x₁Bar : β → α → κ → ℝ)
    (p₁ : β → α → κ → ℝ) (b₁ : β → α → ℝ) (x₁ : β → α → κ → ℝ) : Prop :=
  (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < b₁ m a) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      0 ≤ p₁ m a k ∧ 0 ≤ x₁ m a k) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      link.minRateReq ≤ b₁ m a * link.phi * Real.logb 2 (1 + x₁ m a k / (iAggHO m * b₁ m a))) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      x₁ m a k / (2 * Real.sqrt (x₁Bar m a k)) + Real.sqrt (x₁Bar m a k) / 2 ≤
        Real.sqrt (p₁ m a k) + Real.sqrt (p₂Bar m a k)) ∧
    (∀ m ∈ cfg.beams,
      (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, alpha₁ m a k * p₁ m a k) ≤
        link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
    (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, b₁ m a) ≤ link.totalBandwidth)

/-- Characterization of `IsDcZfLeo1SubproblemFeasible`. -/
@[simp, grind =] lemma isDcZfLeo1SubproblemFeasible_iff {β α κ ι : Type*} {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (alpha₁ : β → α → κ → ℝ) (iAggHO : β → ℝ)
    (p₂Bar x₁Bar : β → α → κ → ℝ)
    (p₁ : β → α → κ → ℝ) (b₁ : β → α → ℝ) (x₁ : β → α → κ → ℝ) :
    IsDcZfLeo1SubproblemFeasible cfg link alpha₁ iAggHO p₂Bar x₁Bar p₁ b₁ x₁ ↔
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < b₁ m a) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        0 ≤ p₁ m a k ∧ 0 ≤ x₁ m a k) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        link.minRateReq ≤ b₁ m a * link.phi * Real.logb 2 (1 + x₁ m a k / (iAggHO m * b₁ m a))) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        x₁ m a k / (2 * Real.sqrt (x₁Bar m a k)) + Real.sqrt (x₁Bar m a k) / 2 ≤
          Real.sqrt (p₁ m a k) + Real.sqrt (p₂Bar m a k)) ∧
      (∀ m ∈ cfg.beams,
        (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, alpha₁ m a k * p₁ m a k) ≤
          link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
      (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, b₁ m a) ≤ link.totalBandwidth) := Iff.rfl

/-- Feasibility predicate for LEO 2's convex SCA subproblem $\mathcal{P}_{LEO2}^{DC,ZF'}
(\bar{\boldsymbol{p}}_1, \bar{\boldsymbol{x}}_2)$ (Eq. 36 with repaired factor of $2$). -/
def IsDcZfLeo2SubproblemFeasible {β α κ ι : Type*} {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (alpha₂ : β → α → κ → ℝ) (iAggHO : β → ℝ)
    (p₁Bar x₂Bar : β → α → κ → ℝ)
    (p₂ : β → α → κ → ℝ) (b₂ : β → α → ℝ) (x₂ : β → α → κ → ℝ) : Prop :=
  (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < b₂ m a) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      0 ≤ p₂ m a k ∧ 0 ≤ x₂ m a k) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      link.minRateReq ≤ b₂ m a * link.phi * Real.logb 2 (1 + x₂ m a k / (iAggHO m * b₂ m a))) ∧
    (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      x₂ m a k / (2 * Real.sqrt (x₂Bar m a k)) + Real.sqrt (x₂Bar m a k) / 2 ≤
        Real.sqrt (p₁Bar m a k) + Real.sqrt (p₂ m a k)) ∧
    (∀ m ∈ cfg.beams,
      (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, alpha₂ m a k * p₂ m a k) ≤
        link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
    (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, b₂ m a) ≤ link.totalBandwidth)

/-- Characterization of `IsDcZfLeo2SubproblemFeasible`. -/
@[simp, grind =] lemma isDcZfLeo2SubproblemFeasible_iff {β α κ ι : Type*} {N : ℕ}
    (cfg : AugAssignment β α κ ι) (link : LinkConfig β α κ ι N)
    (alpha₂ : β → α → κ → ℝ) (iAggHO : β → ℝ)
    (p₁Bar x₂Bar : β → α → κ → ℝ)
    (p₂ : β → α → κ → ℝ) (b₂ : β → α → ℝ) (x₂ : β → α → κ → ℝ) :
    IsDcZfLeo2SubproblemFeasible cfg link alpha₂ iAggHO p₁Bar x₂Bar p₂ b₂ x₂ ↔
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, 0 < b₂ m a) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        0 ≤ p₂ m a k ∧ 0 ≤ x₂ m a k) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        link.minRateReq ≤ b₂ m a * link.phi * Real.logb 2 (1 + x₂ m a k / (iAggHO m * b₂ m a))) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        x₂ m a k / (2 * Real.sqrt (x₂Bar m a k)) + Real.sqrt (x₂Bar m a k) / 2 ≤
          Real.sqrt (p₁Bar m a k) + Real.sqrt (p₂ m a k)) ∧
      (∀ m ∈ cfg.beams,
        (∑ a ∈ cfg.augs m, ∑ k ∈ cfg.augGroups m a, alpha₂ m a k * p₂ m a k) ≤
          link.totalPower * ((cfg.beamGroups m).card : ℝ) / (totalBeamGroupCount cfg : ℝ)) ∧
      (∀ m ∈ cfg.beams, (∑ a ∈ cfg.augs m, b₂ m a) ≤ link.totalBandwidth) := Iff.rfl

/-- Self-feasibility of any regular DC-ZF allocation at its induced expansion point
$\bar{x}_{1,\mathtt{X}} = (\sqrt{p_{1,\mathtt{X}}} + \sqrt{p_{2,\mathtt{X}}})^2$ in LEO 1's
subproblem (Algorithm 3). -/
theorem IsDcZfFeasible.self_feasible_leo1 {β α κ ι : Type*} {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {alpha₁ alpha₂ : β → α → κ → ℝ} {iAggHO : β → ℝ} {alloc : DcZfAllocation β α κ}
    (hFeas : IsDcZfFeasible cfg link alpha₁ alpha₂ iAggHO alloc) :
    let x₁Bar : β → α → κ → ℝ := fun m a k ↦
      (Real.sqrt (alloc.power₁ m a k) + Real.sqrt (alloc.power₂ m a k)) ^ 2
    IsDcZfLeo1SubproblemFeasible cfg link alpha₁ iAggHO alloc.power₂ x₁Bar
      alloc.power₁ alloc.bandwidth x₁Bar := by
  dsimp only
  refine ⟨hFeas.1, fun m hm a ha k hk ↦ ⟨(hFeas.2.1 m hm a ha k hk).1, sq_nonneg _⟩,
    fun m hm a ha k hk ↦ hFeas.2.2.1 m hm a ha k hk, fun m hm a ha k hk ↦ ?_,
    hFeas.2.2.2.1, hFeas.2.2.2.2.2⟩
  have hNonneg : 0 ≤ Real.sqrt (alloc.power₁ m a k) + Real.sqrt (alloc.power₂ m a k) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [sqrt_linearization_self (sq_nonneg _), Real.sqrt_sq hNonneg]

/-- Projection of any LEO 1 SCA iterate `(p₁*, b₁*, x₁*)` back to a feasible joint allocation
`⟨p₁*, alloc.power₂, b₁*⟩` of Problem $\mathcal{P}^{DC,ZF}$ with non-increasing worst-case
delivery latency. -/
theorem IsDcZfLeo1SubproblemFeasible.toDcZfFeasible {β α κ ι : Type*} [DecidableEq β]
    [DecidableEq α] [DecidableEq κ] {N : ℕ} {cfg : AugAssignment β α κ ι}
    {link : LinkConfig β α κ ι N} {bh : BackhaulConfig κ ι}
    {alpha₁ alpha₂ : β → α → κ → ℝ} {iAggHO : β → ℝ} {alloc : DcZfAllocation β α κ}
    {x₁Bar p₁ x₁ : β → α → κ → ℝ} {b₁Band : β → α → ℝ}
    (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      (cfg.groupUsers m a k).Nonempty)
    (hLink : IsRegularLinkConfig cfg link) (hBh : IsRegularBackhaulConfig cfg bh)
    (hiHO : ∀ m ∈ cfg.beams, 0 < iAggHO m)
    (hxBar : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, 0 < x₁Bar m a k)
    (hBase : IsDcZfFeasible cfg link alpha₁ alpha₂ iAggHO alloc)
    (hSub : IsDcZfLeo1SubproblemFeasible cfg link alpha₁ iAggHO alloc.power₂ x₁Bar p₁ b₁Band x₁) :
    let allocNext : DcZfAllocation β α κ := ⟨p₁, alloc.power₂, b₁Band⟩
    IsDcZfFeasible cfg link alpha₁ alpha₂ iAggHO allocNext ∧
      dcZfWorstCaseLatency cfg link bh iAggHO allocNext hActive hUsers ≤
        dcZfSurrogateWorstCaseLatency cfg link bh iAggHO b₁Band x₁ hActive hUsers := by
  have hRateLe : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      b₁Band m a * link.phi * Real.logb 2 (1 + x₁ m a k / (iAggHO m * b₁Band m a)) ≤
        dcZfGroupRate (p₁ m a k) (alloc.power₂ m a k) (b₁Band m a) link.phi (iAggHO m) := by
    intro m hm a ha k hk
    have hSq := (sca_dcZf_surrogate_implies_sqrt (hSub.2.1 m hm a ha k hk).2
      (hxBar m hm a ha k hk) (hSub.2.2.2.1 m hm a ha k hk)).2
    have hDen : 0 < iAggHO m * b₁Band m a := mul_pos (hiHO m hm) (hSub.1 m hm a ha)
    have hArg1 : 0 < 1 + x₁ m a k / (iAggHO m * b₁Band m a) := by
      have hdiv : 0 ≤ x₁ m a k / (iAggHO m * b₁Band m a) :=
        div_nonneg (hSub.2.1 m hm a ha k hk).2 hDen.le
      linarith
    have hArgLe : 1 + x₁ m a k / (iAggHO m * b₁Band m a) ≤
        1 + (Real.sqrt (p₁ m a k) + Real.sqrt (alloc.power₂ m a k)) ^ 2 /
          (iAggHO m * b₁Band m a) := by gcongr
    rw [dcZfGroupRate_def]
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le one_lt_two hArg1 hArgLe)
      (mul_nonneg (hSub.1 m hm a ha).le hLink.2.1.le)
  refine ⟨⟨hSub.1, fun m hm a ha k hk ↦ ⟨(hSub.2.1 m hm a ha k hk).1,
      (hBase.2.1 m hm a ha k hk).2⟩, fun m hm a ha k hk ↦
      (hSub.2.2.1 m hm a ha k hk).trans (hRateLe m hm a ha k hk),
      hSub.2.2.2.2.1, hBase.2.2.2.2.1, hSub.2.2.2.2.2⟩, ?_⟩
  rw [dcZfWorstCaseLatency, dcZfSurrogateWorstCaseLatency]
  refine Finset.sup'_le _ _ fun t ht ↦ ?_
  have hmem := (mem_activeGroupTriples_iff cfg t).mp ht
  split_ifs
  refine le_trans ?_ (Finset.le_sup' (f := fun s ↦
      if hmemS : s.1 ∈ cfg.beams ∧ s.2.1 ∈ cfg.augs s.1 ∧ s.2.2 ∈ cfg.augGroups s.1 s.2.1 then
        groupDeliveryLatency (bh.fileSize s.2.2)
          (b₁Band s.1 s.2.1 * link.phi *
            Real.logb 2 (1 + x₁ s.1 s.2.1 s.2.2 / (iAggHO s.1 * b₁Band s.1 s.2.1)))
          (groupSlantDistance (cfg.groupUsers s.1 s.2.1 s.2.2)
            (hUsers s.1 hmemS.1 s.2.1 hmemS.2.1 s.2.2 hmemS.2.2) bh.userSlantDist)
          bh.speedOfLight
          (backhaulDelay (bh.cacheFraction s.2.2) (bh.fileSize s.2.2)
            bh.backhaulRate bh.gwSlantDist bh.speedOfLight)
      else 0) ht)
  simp only [hmem]
  exact groupDeliveryLatency_antitone_rate
    (hBh.1 t.1 hmem.1 t.2.1 hmem.2.1 t.2.2 hmem.2.2).le
    (lt_of_lt_of_le hLink.2.2.2.2.2.2 (hSub.2.2.1 t.1 hmem.1 t.2.1 hmem.2.1 t.2.2 hmem.2.2))
    (hRateLe t.1 hmem.1 t.2.1 hmem.2.1 t.2.2 hmem.2.2)

/-- Self-feasibility of any regular DC-ZF allocation at its induced expansion point
$\bar{x}_{2,\mathtt{X}} = (\sqrt{p_{1,\mathtt{X}}} + \sqrt{p_{2,\mathtt{X}}})^2$ in LEO 2's
subproblem (Algorithm 4). -/
theorem IsDcZfFeasible.self_feasible_leo2 {β α κ ι : Type*} {N : ℕ}
    {cfg : AugAssignment β α κ ι} {link : LinkConfig β α κ ι N}
    {alpha₁ alpha₂ : β → α → κ → ℝ} {iAggHO : β → ℝ} {alloc : DcZfAllocation β α κ}
    (hFeas : IsDcZfFeasible cfg link alpha₁ alpha₂ iAggHO alloc) :
    let x₂Bar : β → α → κ → ℝ := fun m a k ↦
      (Real.sqrt (alloc.power₁ m a k) + Real.sqrt (alloc.power₂ m a k)) ^ 2
    IsDcZfLeo2SubproblemFeasible cfg link alpha₂ iAggHO alloc.power₁ x₂Bar
      alloc.power₂ alloc.bandwidth x₂Bar := by
  dsimp only
  refine ⟨hFeas.1, fun m hm a ha k hk ↦ ⟨(hFeas.2.1 m hm a ha k hk).2, sq_nonneg _⟩,
    fun m hm a ha k hk ↦ hFeas.2.2.1 m hm a ha k hk, fun m hm a ha k hk ↦ ?_,
    hFeas.2.2.2.2.1, hFeas.2.2.2.2.2⟩
  have hNonneg : 0 ≤ Real.sqrt (alloc.power₁ m a k) + Real.sqrt (alloc.power₂ m a k) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [sqrt_linearization_self (sq_nonneg _), Real.sqrt_sq hNonneg]

/-- Projection of any LEO 2 SCA iterate `(p₂*, b₂*, x₂*)` back to a feasible joint allocation
`⟨alloc.power₁, p₂*, b₂*⟩` of Problem $\mathcal{P}^{DC,ZF}$ with non-increasing worst-case
delivery latency. -/
theorem IsDcZfLeo2SubproblemFeasible.toDcZfFeasible {β α κ ι : Type*} [DecidableEq β]
    [DecidableEq α] [DecidableEq κ] {N : ℕ} {cfg : AugAssignment β α κ ι}
    {link : LinkConfig β α κ ι N} {bh : BackhaulConfig κ ι}
    {alpha₁ alpha₂ : β → α → κ → ℝ} {iAggHO : β → ℝ} {alloc : DcZfAllocation β α κ}
    {x₂Bar p₂ x₂ : β → α → κ → ℝ} {b₂Band : β → α → ℝ}
    (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      (cfg.groupUsers m a k).Nonempty)
    (hLink : IsRegularLinkConfig cfg link) (hBh : IsRegularBackhaulConfig cfg bh)
    (hiHO : ∀ m ∈ cfg.beams, 0 < iAggHO m)
    (hxBar : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a, 0 < x₂Bar m a k)
    (hBase : IsDcZfFeasible cfg link alpha₁ alpha₂ iAggHO alloc)
    (hSub : IsDcZfLeo2SubproblemFeasible cfg link alpha₂ iAggHO alloc.power₁ x₂Bar p₂ b₂Band x₂) :
    let allocNext : DcZfAllocation β α κ := ⟨alloc.power₁, p₂, b₂Band⟩
    IsDcZfFeasible cfg link alpha₁ alpha₂ iAggHO allocNext ∧
      dcZfWorstCaseLatency cfg link bh iAggHO allocNext hActive hUsers ≤
        dcZfSurrogateWorstCaseLatency cfg link bh iAggHO b₂Band x₂ hActive hUsers := by
  have hRateLe : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      b₂Band m a * link.phi * Real.logb 2 (1 + x₂ m a k / (iAggHO m * b₂Band m a)) ≤
        dcZfGroupRate (alloc.power₁ m a k) (p₂ m a k) (b₂Band m a) link.phi (iAggHO m) := by
    intro m hm a ha k hk
    have hSq := (sca_dcZf_surrogate_implies_sqrt (hSub.2.1 m hm a ha k hk).2
      (hxBar m hm a ha k hk) (hSub.2.2.2.1 m hm a ha k hk)).2
    have hDen : 0 < iAggHO m * b₂Band m a := mul_pos (hiHO m hm) (hSub.1 m hm a ha)
    have hArg1 : 0 < 1 + x₂ m a k / (iAggHO m * b₂Band m a) := by
      have hdiv : 0 ≤ x₂ m a k / (iAggHO m * b₂Band m a) :=
        div_nonneg (hSub.2.1 m hm a ha k hk).2 hDen.le
      linarith
    have hArgLe : 1 + x₂ m a k / (iAggHO m * b₂Band m a) ≤
        1 + (Real.sqrt (alloc.power₁ m a k) + Real.sqrt (p₂ m a k)) ^ 2 /
          (iAggHO m * b₂Band m a) := by gcongr
    rw [dcZfGroupRate_def]
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le one_lt_two hArg1 hArgLe)
      (mul_nonneg (hSub.1 m hm a ha).le hLink.2.1.le)
  refine ⟨⟨hSub.1, fun m hm a ha k hk ↦ ⟨(hBase.2.1 m hm a ha k hk).1,
      (hSub.2.1 m hm a ha k hk).1⟩, fun m hm a ha k hk ↦
      (hSub.2.2.1 m hm a ha k hk).trans (hRateLe m hm a ha k hk),
      hBase.2.2.2.1, hSub.2.2.2.2.1, hSub.2.2.2.2.2⟩, ?_⟩
  rw [dcZfWorstCaseLatency, dcZfSurrogateWorstCaseLatency]
  refine Finset.sup'_le _ _ fun t ht ↦ ?_
  have hmem := (mem_activeGroupTriples_iff cfg t).mp ht
  split_ifs
  refine le_trans ?_ (Finset.le_sup' (f := fun s ↦
      if hmemS : s.1 ∈ cfg.beams ∧ s.2.1 ∈ cfg.augs s.1 ∧ s.2.2 ∈ cfg.augGroups s.1 s.2.1 then
        groupDeliveryLatency (bh.fileSize s.2.2)
          (b₂Band s.1 s.2.1 * link.phi *
            Real.logb 2 (1 + x₂ s.1 s.2.1 s.2.2 / (iAggHO s.1 * b₂Band s.1 s.2.1)))
          (groupSlantDistance (cfg.groupUsers s.1 s.2.1 s.2.2)
            (hUsers s.1 hmemS.1 s.2.1 hmemS.2.1 s.2.2 hmemS.2.2) bh.userSlantDist)
          bh.speedOfLight
          (backhaulDelay (bh.cacheFraction s.2.2) (bh.fileSize s.2.2)
            bh.backhaulRate bh.gwSlantDist bh.speedOfLight)
      else 0) ht)
  simp only [hmem]
  exact groupDeliveryLatency_antitone_rate
    (hBh.1 t.1 hmem.1 t.2.1 hmem.2.1 t.2.2 hmem.2.2).le
    (lt_of_lt_of_le hLink.2.2.2.2.2.2 (hSub.2.2.1 t.1 hmem.1 t.2.1 hmem.2.1 t.2.2 hmem.2.2))
    (hRateLe t.1 hmem.1 t.2.1 hmem.2.1 t.2.2 hmem.2.2)

/-- Alternating descent across Algorithms 3 and 4: starting from any feasible DC-ZF allocation
`alloc₀`, one SCA-improving step `(p₁*, b₁*, x₁*)` at LEO 1 followed by one SCA-improving step
`(p₂*, b₂*, x₂*)` at LEO 2 yields feasible joint allocations `alloc₁ = ⟨p₁*, alloc₀.power₂, b₁*⟩`
and `alloc₂ = ⟨p₁*, p₂*, b₂*⟩` whose worst-case delivery latencies satisfy
$t(\mathrm{alloc}_2) \le t(\mathrm{alloc}_1) \le t(\mathrm{alloc}_0)$. -/
theorem dcHo_alternating_descent {β α κ ι : Type*} [DecidableEq β] [DecidableEq α]
    [DecidableEq κ] {N : ℕ} {cfg : AugAssignment β α κ ι}
    {link : LinkConfig β α κ ι N} {bh : BackhaulConfig κ ι}
    {alpha₁ alpha₂ : β → α → κ → ℝ} {iAggHO : β → ℝ} {alloc₀ : DcZfAllocation β α κ}
    {p₁Star p₂Star x₁Star x₂Star : β → α → κ → ℝ} {b₁Star b₂Star : β → α → ℝ}
    (hActive : (activeGroupTriples cfg).Nonempty)
    (hUsers : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      (cfg.groupUsers m a k).Nonempty)
    (hLink : IsRegularLinkConfig cfg link) (hBh : IsRegularBackhaulConfig cfg bh)
    (hiHO : ∀ m ∈ cfg.beams, 0 < iAggHO m)
    (hFeas₀ : IsDcZfFeasible cfg link alpha₁ alpha₂ iAggHO alloc₀)
    (hLeo1 : IsDcZfLeo1SubproblemFeasible cfg link alpha₁ iAggHO alloc₀.power₂
      (fun m a k ↦ (Real.sqrt (alloc₀.power₁ m a k) + Real.sqrt (alloc₀.power₂ m a k)) ^ 2)
      p₁Star b₁Star x₁Star)
    (hDec1 : dcZfSurrogateWorstCaseLatency cfg link bh iAggHO b₁Star x₁Star hActive hUsers ≤
      dcZfWorstCaseLatency cfg link bh iAggHO alloc₀ hActive hUsers)
    (hLeo2 : IsDcZfLeo2SubproblemFeasible cfg link alpha₂ iAggHO p₁Star
      (fun m a k ↦ (Real.sqrt (p₁Star m a k) + Real.sqrt (alloc₀.power₂ m a k)) ^ 2)
      p₂Star b₂Star x₂Star)
    (hDec2 : dcZfSurrogateWorstCaseLatency cfg link bh iAggHO b₂Star x₂Star hActive hUsers ≤
      dcZfWorstCaseLatency cfg link bh iAggHO ⟨p₁Star, alloc₀.power₂, b₁Star⟩ hActive hUsers) :
    let alloc₁ : DcZfAllocation β α κ := ⟨p₁Star, alloc₀.power₂, b₁Star⟩
    let alloc₂ : DcZfAllocation β α κ := ⟨p₁Star, p₂Star, b₂Star⟩
    IsDcZfFeasible cfg link alpha₁ alpha₂ iAggHO alloc₁ ∧
      IsDcZfFeasible cfg link alpha₁ alpha₂ iAggHO alloc₂ ∧
      dcZfWorstCaseLatency cfg link bh iAggHO alloc₂ hActive hUsers ≤
        dcZfWorstCaseLatency cfg link bh iAggHO alloc₁ hActive hUsers ∧
      dcZfWorstCaseLatency cfg link bh iAggHO alloc₁ hActive hUsers ≤
        dcZfWorstCaseLatency cfg link bh iAggHO alloc₀ hActive hUsers := by
  have hx₁Pos : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      0 < (Real.sqrt (alloc₀.power₁ m a k) + Real.sqrt (alloc₀.power₂ m a k)) ^ 2 :=
    fun m hm a ha k hk ↦ (hFeas₀.rate_and_combinedPower_pos hLink hm ha hk).2
  obtain ⟨hFeas₁, hLat₁⟩ := hLeo1.toDcZfFeasible hActive hUsers hLink hBh hiHO hx₁Pos hFeas₀
  have hChain₁ : dcZfWorstCaseLatency cfg link bh iAggHO
      ⟨p₁Star, alloc₀.power₂, b₁Star⟩ hActive hUsers ≤
      dcZfWorstCaseLatency cfg link bh iAggHO alloc₀ hActive hUsers := hLat₁.trans hDec1
  have hx₂Pos : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      0 < (Real.sqrt (p₁Star m a k) + Real.sqrt (alloc₀.power₂ m a k)) ^ 2 :=
    fun m hm a ha k hk ↦ (hFeas₁.rate_and_combinedPower_pos hLink hm ha hk).2
  obtain ⟨hFeas₂, hLat₂⟩ := hLeo2.toDcZfFeasible hActive hUsers hLink hBh hiHO hx₂Pos hFeas₁
  exact ⟨hFeas₁, hFeas₂, hLat₂.trans hDec2, hChain₁⟩

/-- Non-vacuity witness: a concrete 2-beam, 2-stream, 3-group, multi-user handover scenario
jointly satisfying `IsAugAssignment`, `IsRegularLinkConfig`, `IsRegularBackhaulConfig`,
unit-norm `IsZeroForcingPrecoder` at both LEO satellites, and `IsDcZfFeasible`. -/
theorem exists_nontrivial_dcZfFeasible :
    ∃ (cfg : AugAssignment (Fin 2) (Fin 1) (Fin 3) (Fin 4))
      (link : LinkConfig (Fin 2) (Fin 1) (Fin 3) (Fin 4) 2)
      (bh : BackhaulConfig (Fin 3) (Fin 4))
      (h₁ h₂ : Fin 2 → Fin 1 → Fin 3 → Fin 4 → EuclideanSpace ℂ (Fin 2))
      (wTilde₁ wTilde₂ : Fin 2 → Fin 1 → Fin 3 → EuclideanSpace ℂ (Fin 2))
      (iAggHO : Fin 2 → ℝ) (alloc : DcZfAllocation (Fin 2) (Fin 1) (Fin 3)),
      IsAugAssignment 2 cfg ∧ IsRegularLinkConfig cfg link ∧ IsRegularBackhaulConfig cfg bh ∧
      (∀ m ∈ cfg.beams, 0 < iAggHO m) ∧
      (∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
        IsZeroForcingPrecoder (cfg.groupUsers m a k) (cfg.augGroups m a) k
          (h₁ m a k) (wTilde₁ m a) ∧
        IsZeroForcingPrecoder (cfg.groupUsers m a k) (cfg.augGroups m a) k
          (h₂ m a k) (wTilde₂ m a) ∧
        ‖wTilde₁ m a k‖ ^ 2 = 1 ∧ ‖wTilde₂ m a k‖ ^ 2 = 1) ∧
      IsDcZfFeasible cfg link (fun m a k ↦ ‖wTilde₁ m a k‖ ^ 2)
        (fun m a k ↦ ‖wTilde₂ m a k‖ ^ 2) iAggHO alloc := by
  let cfg : AugAssignment (Fin 2) (Fin 1) (Fin 3) (Fin 4) :=
    { beams := Finset.univ, beamGroups := fun m ↦ if m = 0 then {0, 1} else {2},
      augs := fun _ ↦ {0}, augGroups := fun m _ ↦ if m = 0 then {0, 1} else {2},
      groupUsers := fun _ _ k ↦ if k = 0 then {0, 1} else if k = 1 then {2} else {3} }
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let vec : Fin 3 → EuclideanSpace ℂ (Fin 2) := fun k ↦ if k = 1 then b 1 else b 0
  let link : LinkConfig (Fin 2) (Fin 1) (Fin 3) (Fin 4) 2 :=
    { channel := fun _ _ k _ ↦ vec k, iAgg := fun _ ↦ 1, phi := 1,
      totalBandwidth := 4, totalPower := 9, totalArea := 100, minRateReq := 1 }
  let bh : BackhaulConfig (Fin 3) (Fin 4) :=
    { fileSize := fun _ ↦ 10, cacheFraction := fun _ ↦ 1 / 2,
      userSlantDist := fun _ ↦ 600, gwSlantDist := 700, backhaulRate := 5, speedOfLight := 300 }
  let alloc : DcZfAllocation (Fin 2) (Fin 1) (Fin 3) :=
    { power₁ := fun _ _ _ ↦ 1, power₂ := fun _ _ _ ↦ 1, bandwidth := fun _ _ ↦ 2 }
  have hb_orth := orthonormal_iff_ite.mp b.orthonormal
  have hvec_norm : ∀ k : Fin 3, ‖vec k‖ ^ 2 = 1 := fun k ↦ by
    fin_cases k <;> simp [vec, b.orthonormal.1]
  have hvec_inner : ∀ k k' : Fin 3,
      (k = 0 ∧ k' = 0 ∨ k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0 ∨ k = 1 ∧ k' = 1 ∨ k = 2 ∧ k' = 2) →
      ⟪vec k, vec k'⟫_ℂ = if k' = k then 1 else 0 := by
    intro k k' hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [vec, hb_orth]
  have hAssign : IsAugAssignment 2 cfg := by
    refine ⟨by decide, Finset.univ_nonempty, ⟨0, Finset.mem_univ 0, ⟨0, by decide⟩⟩, ?_, ?_⟩
    · intro m _; fin_cases m
      · refine ⟨by ext k; simp [cfg], fun a₁ ha₁ a₂ ha₂ hne ↦ ?_, fun a ha ↦ ?_⟩
        · have h1 : a₁ = 0 := by simpa [cfg] using ha₁
          have h2 : a₂ = 0 := by simpa [cfg] using ha₂
          exact absurd (h1.trans h2.symm) hne
        · have ha0 : a = 0 := by simpa [cfg] using ha
          subst ha0; simp [cfg]
      · refine ⟨by ext k; simp [cfg], fun a₁ ha₁ a₂ ha₂ hne ↦ ?_, fun a ha ↦ ?_⟩
        · have h1 : a₁ = 0 := by simpa [cfg] using ha₁
          have h2 : a₂ = 0 := by simpa [cfg] using ha₂
          exact absurd (h1.trans h2.symm) hne
        · have ha0 : a = 0 := by simpa [cfg] using ha
          subst ha0; simp [cfg]
    · intro m _ a _ k _; fin_cases k <;> simp [cfg]
  have hRegLink : IsRegularLinkConfig cfg link := by
    refine ⟨fun _ _ ↦ by norm_num [link], by norm_num [link], by norm_num [link],
      by norm_num [link], by norm_num [link], by norm_num [link], by norm_num [link]⟩
  have hRegBh : IsRegularBackhaulConfig cfg bh := by
    refine ⟨fun _ _ _ _ _ _ ↦ by norm_num [bh], fun _ _ _ _ _ _ ↦ by norm_num [bh],
      fun _ _ _ _ _ _ _ _ ↦ by norm_num [bh], by norm_num [bh], by norm_num [bh],
      by norm_num [bh]⟩
  have hZfAll : ∀ m ∈ cfg.beams, ∀ a ∈ cfg.augs m, ∀ k ∈ cfg.augGroups m a,
      IsZeroForcingPrecoder (cfg.groupUsers m a k) (cfg.augGroups m a) k
        (fun _ ↦ vec k) (fun k' ↦ vec k') ∧
      IsZeroForcingPrecoder (cfg.groupUsers m a k) (cfg.augGroups m a) k
        (fun _ ↦ vec k) (fun k' ↦ vec k') ∧
      ‖vec k‖ ^ 2 = 1 ∧ ‖vec k‖ ^ 2 = 1 := by
    intro m _ a _ k hk
    have hZf : IsZeroForcingPrecoder (cfg.groupUsers m a k) (cfg.augGroups m a) k
        (fun _ ↦ vec k) (fun k' ↦ vec k') := by
      intro u _ k' hk'
      apply hvec_inner k k'
      fin_cases m <;> fin_cases k <;> fin_cases k' <;> simp [cfg] at hk hk' ⊢
    exact ⟨hZf, hZf, hvec_norm k, hvec_norm k⟩
  have hFeas : IsDcZfFeasible cfg link (fun _ _ k ↦ ‖vec k‖ ^ 2)
      (fun _ _ k ↦ ‖vec k‖ ^ 2) (fun _ ↦ 1) alloc := by
    refine ⟨fun _ _ _ _ ↦ by norm_num [alloc], fun _ _ _ _ _ _ ↦ by norm_num [alloc],
      ?_, ?_, ?_, ?_⟩
    · intro m _ a _ k _
      have hrate : dcZfGroupRate (alloc.power₁ m a k) (alloc.power₂ m a k)
          (alloc.bandwidth m a) link.phi 1 = 2 * Real.logb 2 3 := by
        simp only [dcZfGroupRate_def, alloc, link, Real.sqrt_one]; norm_num
      have hlog : (1 : ℝ) ≤ Real.logb 2 3 := by
        rw [← Real.logb_self_eq_one one_lt_two]
        exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by norm_num)
      dsimp only [link]; rw [hrate]; linarith
    · intro m _; fin_cases m
      · simp [cfg, alloc, link, hvec_norm, totalBeamGroupCount_def]; norm_num
      · simp [cfg, alloc, link, hvec_norm, totalBeamGroupCount_def]; norm_num
    · intro m _; fin_cases m
      · simp [cfg, alloc, link, hvec_norm, totalBeamGroupCount_def]; norm_num
      · simp [cfg, alloc, link, hvec_norm, totalBeamGroupCount_def]; norm_num
    · intro m _; simp [cfg, alloc, link]; norm_num
  exact ⟨cfg, link, bh, fun _ _ k _ ↦ vec k, fun _ _ k _ ↦ vec k,
    fun _ _ k ↦ vec k, fun _ _ k ↦ vec k, fun _ ↦ 1, alloc,
    hAssign, hRegLink, hRegBh, fun _ _ ↦ zero_lt_one, hZfAll, hFeas⟩

end ScaAndAlternatingDescent

end Papers.arxiv_2312_11127
