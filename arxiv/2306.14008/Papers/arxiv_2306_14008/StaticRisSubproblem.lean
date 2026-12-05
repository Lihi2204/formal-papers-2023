module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu
   Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, Markku Juntti, "Fairness
   Enhancement of UAV Systems with Hybrid Active-Passive RIS", arXiv:2306.14008 (v1),
   https://arxiv.org/abs/2306.14008. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SuccessiveConvex.Majorants
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2306_14008.ApproximationLemma
public import Papers.arxiv_2306_14008.ProblemFormulation
public import Papers.arxiv_2306_14008.StaticBeamformingSubproblem
public import Papers.arxiv_2306_14008.StaticLocationSlacks
public import Papers.arxiv_2306_14008.SystemModel
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Static-UAV Hybrid RIS Beamforming SCA Subproblem

Formalization of Section III-C (`\label{subprob_ris_loc}`, lines
426–490 of `arXiv:2306.14008v1`) from Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu Van Nguyen,
Qingqing Wu, Antti Tolli, Symeon Chatzinotas, and Markku Juntti, *"Fairness Enhancement of UAV
Systems with Hybrid Active-Passive RIS"*:

1. **Hermitian Quadratic Reformulation**: cascaded link vector `risLinkVec`, desired-signal
   Hermitian matrix `risNumMatrix`, linear vector `risNumVec`, constant `risNumConst`,
   interference-plus-noise Hermitian matrix `risDenMatrix`, vector `risDenVec`, constant
   `risDenConst`, total matrix `risTotalMatrix`, diagonal active RIS power matrix `risPowerMatrix`,
   positive semidefiniteness (`posSemidef_risNumMatrix`, `posSemidef_risDenMatrix`,
   `posSemidef_risTotalMatrix`, `posSemidef_risPowerMatrix`), and quadratic expansions
   `staticSinr_num_eq_quad`, `staticSinr_den_eq_quad`, `staticRisPower_eq_quad`, and
   `norm_sqrt_risTotalMatrix_sq`.
2. **RIS Beamforming SCA Subproblem**: canonical denominator slack `canonicalStaticRisSlacks`,
   convexified feasible set `IsStaticRisApproxFeasible` anchored at `(α₀, ϑ₀)`, feasibility and
   objective soundness `staticRisApprox_sound`, anchor tightness `staticRisApprox_tight`, and
   convexity `convex_staticRisApproxFeasible`.

## Main declarations

- `Papers.arxiv_2306_14008.risLinkOuterMatrix`,
  `Papers.arxiv_2306_14008.risLinkVec`,
  `Papers.arxiv_2306_14008.risNumMatrix`, `Papers.arxiv_2306_14008.risNumVec`,
  `Papers.arxiv_2306_14008.risNumConst`,
  `Papers.arxiv_2306_14008.risDenMatrix`, `Papers.arxiv_2306_14008.risDenVec`,
  `Papers.arxiv_2306_14008.risDenConst`,
  `Papers.arxiv_2306_14008.risTotalMatrix`, `Papers.arxiv_2306_14008.risPowerMatrix`,
  `Papers.arxiv_2306_14008.posSemidef_risNumMatrix`,
  `Papers.arxiv_2306_14008.posSemidef_risDenMatrix`,
  `Papers.arxiv_2306_14008.posSemidef_risTotalMatrix`,
  `Papers.arxiv_2306_14008.posSemidef_risPowerMatrix`,
  `Papers.arxiv_2306_14008.staticSinr_num_eq_quad`,
  `Papers.arxiv_2306_14008.staticSinr_den_eq_quad`,
  `Papers.arxiv_2306_14008.staticRisPower_eq_quad`,
  `Papers.arxiv_2306_14008.norm_sqrt_risTotalMatrix_sq`.
- `Papers.arxiv_2306_14008.canonicalStaticRisSlacks`,
  `Papers.arxiv_2306_14008.IsStaticRisApproxFeasible`,
  `Papers.arxiv_2306_14008.staticRisApprox_sound`,
  `Papers.arxiv_2306_14008.staticRisApprox_tight`,
  `Papers.arxiv_2306_14008.convex_staticRisApproxFeasible`.

## Source correspondence

Corresponds to Section III-C (`\label{subprob_ris_loc}`, lines
426–490) of `main.tex` (`arXiv:2306.14008v1`).

## Formalization Notes

1. **Complex transpose in `F_qua` (`\label{approx_norm_square}`, invoked at line 474 of
   `arXiv:2306.14008v1`)**: `\eqref{approx_norm_square}` writes
   `(\mathbf{c} - \mathbf{x}_0)^\mathsf{T}(\mathbf{x} - \mathbf{x}_0)` instead of
   `2\mathrm{Re}\{(\mathbf{c} - \mathbf{x}_0)^\mathsf{H}(\mathbf{x} - \mathbf{x}_0)\} -
   \|\mathbf{x}_0 - \mathbf{c}\|^2`, evaluated on complex vectors
   `\bar{\mathbf{Q}}_k^{1/2}\boldsymbol{\alpha}` in Section III-C. `IsStaticRisApproxFeasible` uses
   the repaired Hermitian real-part majorant `FQua`.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2306_14008

private lemma norm_sqrt_psd_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin (CFC.sqrt M) x‖ ^ 2 = (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re := by
  have hsq : CFC.sqrt M * 1 * CFC.sqrt M = M := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self M hM.nonneg]
  have hinner : ⟪Matrix.toEuclideanLin (CFC.sqrt M) x,
      Matrix.toEuclideanLin (CFC.sqrt M) x⟫_ℂ = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
    have h1 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (𝕜 := ℂ) M 1 x
    have hone : (1 : Matrix (Fin n) (Fin n) ℂ).toEuclideanLin
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt M) x) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt M) x := by ext i; simp [Matrix.toLpLin_apply]
    rw [hone, Matrix.toEuclideanCLM_apply, hsq] at h1; rw [h1]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct,
      Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hnorm : ((‖Matrix.toEuclideanLin (CFC.sqrt M) x‖ ^ 2 : ℝ) : ℂ) =
      ⟪Matrix.toEuclideanLin (CFC.sqrt M) x, Matrix.toEuclideanLin (CFC.sqrt M) x⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin n)) _).symm
  have hre := congrArg Complex.re hnorm; rw [Complex.ofReal_re, hinner] at hre; exact hre

private lemma convexOn_norm_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (a • x) (b • y)).trans
    (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])) 2
  have ha2 : a ^ 2 = a - a * b := by linear_combination a * hab
  have hb2 : b ^ 2 = b - a * b := by linear_combination b * hab
  have hid : (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * (‖x‖ - ‖y‖) ^ 2 := by
    rw [show (a * ‖x‖ + b * ‖y‖) ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ‖x‖ * ‖y‖ + b ^ 2 * ‖y‖ ^ 2
      by ring, ha2, hb2]; ring
  have hrem : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
  simp only [smul_eq_mul]; linarith

private lemma convex_le_of_convexOn_univ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (c : ℝ) : Convex ℝ {x : E | f x ≤ c} := by
  simpa using hf.convex_le c

private lemma convexOn_re_quadForm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℂ (Fin n) ↦ (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re) :=
  (convexOn_norm_sq.comp_linearMap
    ((Matrix.toEuclideanLin (CFC.sqrt M)).restrictScalars ℝ)).congr fun x _ ↦
    norm_sqrt_psd_sq hM x

private lemma convex_affine_Ioi {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {x : E | 0 < L x + c} := by
  have h : {x : E | 0 < L x + c} = L ⁻¹' Set.Ioi (-c) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  exact h ▸ (convex_Ioi (-c)).linear_preimage L

private lemma convex_affine_le_log_affine {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L₁ L₂ : E →ₗ[ℝ] ℝ) (c₁ c₂ : ℝ) :
    Convex ℝ {x : E | 0 < L₁ x + c₁ ∧ L₂ x + c₂ ≤ Real.log (L₁ x + c₁)} := by
  rintro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ a b ha hb hab
  have hcomb : 0 < L₁ (a • x + b • y) + c₁ := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [show a * L₁ x + b * L₁ y + c₁ = a * (L₁ x + c₁) + b * (L₁ y + c₁) by
      linear_combination -c₁ * hab]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy₁
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx₁) (mul_nonneg hb hy₁.le)
  refine ⟨hcomb, ?_⟩
  let u := L₁ x + c₁; let v := L₁ y + c₁; let m := L₁ (a • x + b • y) + c₁
  have hm_eq : a * u + b * v = m := by
    calc a * u + b * v = a * (L₁ x + c₁) + b * (L₁ y + c₁) := rfl
      _ = a * L₁ x + b * L₁ y + (a + b) * c₁ := by ring
      _ = m := by
        rw [hab, one_mul]; dsimp [m]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hlu := Optimization.log_le_logLinearMajorant hx₁ hcomb
  have hlv := Optimization.log_le_logLinearMajorant hy₁ hcomb
  rw [Optimization.logLinearMajorant_apply] at hlu hlv
  have hlog : a * Real.log u + b * Real.log v ≤ Real.log m := by
    calc a * Real.log u + b * Real.log v
        ≤ a * (Real.log m + (u - m) / m) + b * (Real.log m + (v - m) / m) :=
          add_le_add (mul_le_mul_of_nonneg_left hlu ha) (mul_le_mul_of_nonneg_left hlv hb)
      _ = (a + b) * Real.log m + ((a * u + b * v) - (a + b) * m) / m := by ring
      _ = Real.log m := by rw [hab, one_mul, one_mul, hm_eq, sub_self, zero_div, add_zero]
  have haff : L₂ (a • x + b • y) + c₂ = a * (L₂ x + c₂) + b * (L₂ y + c₂) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; linear_combination -c₂ * hab
  rw [haff]; exact (add_le_add (mul_le_mul_of_nonneg_left hx₂ ha)
    (mul_le_mul_of_nonneg_left hy₂ hb)).trans hlog

private lemma convex_forall {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {p : ι → E → Prop}
    (hp : ∀ i, Convex ℝ {x | p i x}) : Convex ℝ {x | ∀ i, p i x} := by
  rw [Set.ofPred_forall]; exact convex_iInter hp

/-- Outer product matrix `u uᴴ` for a vector `u ∈ ℂ^N`. -/
def risLinkOuterMatrix {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b ↦ u a * star (u b)

/-- Definitional equality for `risLinkOuterMatrix`. -/
theorem risLinkOuterMatrix_def {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) :
    risLinkOuterMatrix u = Matrix.of fun a b ↦ u a * star (u b) := rfl

private lemma posSemidef_risLinkOuterMatrix {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) :
    (risLinkOuterMatrix u).PosSemidef := by
  let col : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun a _ ↦ u a
  have heq : risLinkOuterMatrix u = col * colᴴ := by
    ext a b; simp [risLinkOuterMatrix, Matrix.mul_apply, col, RCLike.star_def]
  rw [heq]; exact Matrix.posSemidef_self_mul_conjTranspose col

private lemma quadForm_risLinkOuterMatrix {N : ℕ} (u x : EuclideanSpace ℂ (Fin N)) :
    (star x.ofLp ⬝ᵥ (risLinkOuterMatrix u *ᵥ x.ofLp)).re = ‖⟪u, x⟫_ℂ‖ ^ 2 := by
  have hsum : star x.ofLp ⬝ᵥ (risLinkOuterMatrix u *ᵥ x.ofLp) =
      ⟪u, x⟫_ℂ * (starRingEnd ℂ) ⟪u, x⟫_ℂ := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, risLinkOuterMatrix, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply', map_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, RCLike.star_def, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma norm_sq_add_inner_eq {N : ℕ} (z₀ : ℂ) (u x : EuclideanSpace ℂ (Fin N)) :
    ‖z₀ + ⟪u, x⟫_ℂ‖ ^ 2 =
      (star x.ofLp ⬝ᵥ (risLinkOuterMatrix u *ᵥ x.ofLp)).re + 2 * (⟪z₀ • u, x⟫_ℂ).re + ‖z₀‖ ^ 2 := by
  have hcross : (z₀ * (starRingEnd ℂ) ⟪u, x⟫_ℂ).re = (⟪z₀ • u, x⟫_ℂ).re := by
    rw [← Complex.conj_re, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, inner_smul_left]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, quadForm_risLinkOuterMatrix, hcross]; ring

private lemma posSemidef_diagonal_ofReal {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosSemidef := by
  let u : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (d i) : ℝ) : ℂ)
  have heq : Matrix.diagonal (fun i ↦ (d i : ℂ)) = u * uᴴ := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [u, ← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
    · simp [u, hij]
  rw [heq]; exact Matrix.posSemidef_self_mul_conjTranspose u

private lemma quadForm_diagonal_ofReal {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    (star x.ofLp ⬝ᵥ (Matrix.diagonal (fun i ↦ (d i : ℂ)) *ᵥ x.ofLp)).re =
      ∑ i, d i * ‖x i‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (starRingEnd ℂ) (x.ofLp i) * ((d i : ℂ) * x.ofLp i) =
      ((d i : ℝ) : ℂ) * (x.ofLp i * (starRingEnd ℂ) (x.ofLp i)) := by ring
  rw [h, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Cascaded UAV--RIS--UE link vector `v_{kj} ∈ ℂ^N` for RIS beamforming optimization. -/
noncomputable def risLinkVec (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) :
    EuclideanSpace ℂ (Fin net.N) :=
  WithLp.toLp 2 fun n ↦
    risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n *
      (starRingEnd ℂ) (∑ i, uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1 n i * w j i)

/-- Definitional equality for `risLinkVec`. -/
theorem risLinkVec_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) :
    risLinkVec net v w k j = WithLp.toLp 2 fun n ↦
      risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n *
        (starRingEnd ℂ) (∑ i, uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1 n i * w j i) :=
  rfl

/-- Coordinate evaluation of `risLinkVec`. -/
@[simp, grind =]
theorem risLinkVec_apply (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) (n : Fin net.N) :
    risLinkVec net v w k j n =
      risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n *
        (starRingEnd ℂ) (∑ i, uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1 n i * w j i) :=
  rfl

private lemma inner_staticEffChannel_eq_ris (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ) (k j : Fin net.K) :
    ⟪staticEffChannel net v α k, w j⟫_ℂ =
      ⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w j⟫_ℂ +
        ⟪risLinkVec net v w k j, WithLp.toLp 2 α⟫_ℂ := by
  rw [staticEffChannel_def, inner_effectiveChannel_eq_linear_ris]; congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply', risLinkVec_apply, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Desired-signal Hermitian matrix `Q_k ∈ ℂ^{N × N}` in `\label{subprob_ris_loc}`. -/
noncomputable def risNumMatrix (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    Matrix (Fin net.N) (Fin net.N) ℂ := risLinkOuterMatrix (risLinkVec net v w k k)

/-- Definitional equality for `risNumMatrix`. -/
theorem risNumMatrix_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    risNumMatrix net v w k = risLinkOuterMatrix (risLinkVec net v w k k) := rfl

/-- Desired-signal cross-term vector `q_k ∈ ℂ^N` in `\label{subprob_ris_loc}`. -/
noncomputable def risNumVec (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    EuclideanSpace ℂ (Fin net.N) :=
  ⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w k⟫_ℂ • risLinkVec net v w k k

/-- Definitional equality for `risNumVec`. -/
theorem risNumVec_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    risNumVec net v w k = ⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w k⟫_ℂ •
      risLinkVec net v w k k := rfl

/-- Desired-signal constant `e_k = ‖⟪h_{0,k}, w_k⟫‖^2` in `\label{subprob_ris_loc}`. -/
noncomputable def risNumConst (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) : ℝ :=
  ‖⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w k⟫_ℂ‖ ^ 2

/-- Definitional equality for `risNumConst`. -/
theorem risNumConst_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    risNumConst net v w k =
      ‖⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w k⟫_ℂ‖ ^ 2 := rfl

/-- Interference-plus-noise Hermitian matrix `Q̃_k ∈ ℂ^{N × N}` in `\label{subprob_ris_loc}`. -/
noncomputable def risDenMatrix (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    Matrix (Fin net.N) (Fin net.N) ℂ :=
  (∑ j ∈ Finset.univ.erase k, risLinkOuterMatrix (risLinkVec net v w k j)) +
    Matrix.diagonal fun n ↦ ((if n ∈ net.activeSet then net.sigmaR2 *
      ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2
      else 0 : ℝ) : ℂ)

/-- Definitional equality for `risDenMatrix`. -/
theorem risDenMatrix_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    risDenMatrix net v w k =
      (∑ j ∈ Finset.univ.erase k, risLinkOuterMatrix (risLinkVec net v w k j)) +
        Matrix.diagonal fun n ↦ ((if n ∈ net.activeSet then net.sigmaR2 *
          ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2
          else 0 : ℝ) : ℂ) := rfl

/-- Interference cross-term vector `q̃_k ∈ ℂ^N` in `\label{subprob_ris_loc}`. -/
noncomputable def risDenVec (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    EuclideanSpace ℂ (Fin net.N) :=
  ∑ j ∈ Finset.univ.erase k,
    ⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w j⟫_ℂ • risLinkVec net v w k j

/-- Definitional equality for `risDenVec`. -/
theorem risDenVec_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    risDenVec net v w k = ∑ j ∈ Finset.univ.erase k,
      ⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w j⟫_ℂ •
        risLinkVec net v w k j := rfl

/-- Interference-plus-noise constant `ẽ_k` in `\label{subprob_ris_loc}`. -/
noncomputable def risDenConst (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) : ℝ :=
  (∑ j ∈ Finset.univ.erase k,
    ‖⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w j⟫_ℂ‖ ^ 2) + net.sigmaU2

/-- Definitional equality for `risDenConst`. -/
theorem risDenConst_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    risDenConst net v w k = (∑ j ∈ Finset.univ.erase k,
      ‖⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w j⟫_ℂ‖ ^ 2) +
      net.sigmaU2 := rfl

/-- Total channel-plus-noise Hermitian matrix `Q̄_k = Q_k + Q̃_k` in `\label{subprob_ris_loc}`. -/
noncomputable def risTotalMatrix (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    Matrix (Fin net.N) (Fin net.N) ℂ := risNumMatrix net v w k + risDenMatrix net v w k

/-- Definitional equality for `risTotalMatrix`. -/
theorem risTotalMatrix_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    risTotalMatrix net v w k = risNumMatrix net v w k + risDenMatrix net v w k := rfl

/-- Diagonal active-RIS power matrix `Ξ` in `\eqref{cons_pris_loc2}`. -/
noncomputable def risPowerMatrix (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) : Matrix (Fin net.N) (Fin net.N) ℂ :=
  Matrix.diagonal fun n ↦ ((if n ∈ net.activeSet then net.sigmaR2 +
    net.zeta0 * ‖v - net.risLoc‖ ^ (-net.eps1) * (∑ j, ‖net.G1 n j‖ ^ 2) * ∑ k, ‖w k‖ ^ 2
    else 0 : ℝ) : ℂ)

/-- Definitional equality for `risPowerMatrix`. -/
theorem risPowerMatrix_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) :
    risPowerMatrix net v w = Matrix.diagonal fun n ↦ ((if n ∈ net.activeSet then net.sigmaR2 +
      net.zeta0 * ‖v - net.risLoc‖ ^ (-net.eps1) * (∑ j, ‖net.G1 n j‖ ^ 2) * ∑ k, ‖w k‖ ^ 2
      else 0 : ℝ) : ℂ) := rfl

/-- Positive semidefiniteness of `risNumMatrix net v w k`. -/
theorem posSemidef_risNumMatrix (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) :
    (risNumMatrix net v w k).PosSemidef := posSemidef_risLinkOuterMatrix (risLinkVec net v w k k)

/-- Positive semidefiniteness of `risDenMatrix net v w k`. -/
theorem posSemidef_risDenMatrix (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) (hR : 0 ≤ net.sigmaR2) :
    (risDenMatrix net v w k).PosSemidef := by
  rw [risDenMatrix_def]; refine Matrix.PosSemidef.add ?_ (posSemidef_diagonal_ofReal _ fun n ↦ ?_)
  · exact Finset.sum_induction _ (fun M : Matrix (Fin net.N) (Fin net.N) ℂ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦
      posSemidef_risLinkOuterMatrix (risLinkVec net v w k j)
  · split_ifs
    · exact mul_nonneg hR (sq_nonneg _)
    · exact le_rfl

/-- Positive semidefiniteness of `risTotalMatrix net v w k`. -/
theorem posSemidef_risTotalMatrix (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) (hR : 0 ≤ net.sigmaR2) :
    (risTotalMatrix net v w k).PosSemidef :=
  (posSemidef_risNumMatrix net v w k).add (posSemidef_risDenMatrix net v w k hR)

/-- Positive semidefiniteness of `risPowerMatrix net v w`. -/
theorem posSemidef_risPowerMatrix (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (hZeta : 0 ≤ net.zeta0)
    (hR : 0 ≤ net.sigmaR2) : (risPowerMatrix net v w).PosSemidef := by
  rw [risPowerMatrix_def]; refine posSemidef_diagonal_ofReal _ fun n ↦ ?_; split_ifs
  · exact add_nonneg hR (mul_nonneg (mul_nonneg (mul_nonneg hZeta
      (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · exact le_rfl

/-- Quadratic expansion of the SINR numerator `‖⟪h_k(v, α), w_k⟫‖^2` in `α`. -/
theorem staticSinr_num_eq_quad (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ) (k : Fin net.K) :
    ‖⟪staticEffChannel net v α k, w k⟫_ℂ‖ ^ 2 =
      (star (WithLp.toLp 2 α).ofLp ⬝ᵥ (risNumMatrix net v w k *ᵥ (WithLp.toLp 2 α).ofLp)).re +
        2 * (⟪risNumVec net v w k, WithLp.toLp 2 α⟫_ℂ).re + risNumConst net v w k := by
  rw [inner_staticEffChannel_eq_ris, norm_sq_add_inner_eq, risNumMatrix_def, risNumVec_def,
    risNumConst_def]

/-- Quadratic expansion of the SINR denominator `∑_{j ≠ k} ‖⟪h_k(v, α), w_j⟫‖^2 + σ_k^2`. -/
theorem staticSinr_den_eq_quad (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ) (k : Fin net.K) :
    (∑ j ∈ Finset.univ.erase k, ‖⟪staticEffChannel net v α k, w j⟫_ℂ‖ ^ 2) +
        staticNoiseVar net ⟨v, w, α⟩ k =
      (star (WithLp.toLp 2 α).ofLp ⬝ᵥ (risDenMatrix net v w k *ᵥ (WithLp.toLp 2 α).ofLp)).re +
        2 * (⟪risDenVec net v w k, WithLp.toLp 2 α⟫_ℂ).re + risDenConst net v w k := by
  let x := WithLp.toLp 2 α
  have hterm : ∀ j ∈ Finset.univ.erase k, ‖⟪staticEffChannel net v α k, w j⟫_ℂ‖ ^ 2 =
      (star x.ofLp ⬝ᵥ (risLinkOuterMatrix (risLinkVec net v w k j) *ᵥ x.ofLp)).re +
        2 * (⟪⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w j⟫_ℂ •
          risLinkVec net v w k j, x⟫_ℂ).re +
        ‖⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w j⟫_ℂ‖ ^ 2 := fun j _ ↦ by
    rw [inner_staticEffChannel_eq_ris, norm_sq_add_inner_eq]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← dotProduct_sum,
    ← Matrix.sum_mulVec]
  have hnoise : staticNoiseVar net ⟨v, w, α⟩ k =
      (star x.ofLp ⬝ᵥ ((Matrix.diagonal fun n ↦ ((if n ∈ net.activeSet then net.sigmaR2 *
        ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2
        else 0 : ℝ) : ℂ)) *ᵥ x.ofLp)).re + net.sigmaU2 := by
    rw [quadForm_diagonal_ofReal, staticNoiseVar_def, Finset.mul_sum]
    have hite : ∀ n : Fin net.N, (if n ∈ net.activeSet then net.sigmaR2 *
        ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2
        else 0) * ‖x.ofLp n‖ ^ 2 = if n ∈ net.activeSet then net.sigmaR2 * (‖α n‖ ^ 2 *
        ‖risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k) n‖ ^ 2)
        else 0 := fun n ↦ by
      split_ifs
      · change net.sigmaR2 * _ * ‖α n‖ ^ 2 = _; ring
      · rw [zero_mul]
    rw [Finset.sum_congr rfl fun n _ ↦ hite n]; simp
  rw [← sum_inner, ← risDenVec_def, hnoise, risDenMatrix_def, risDenConst_def, Matrix.add_mulVec,
    dotProduct_add, Complex.add_re]; ring

/-- Quadratic identity `staticRisPower net ⟨v, w, α⟩ = (αᴴ Ξ α).re` in `\eqref{cons_pris_loc2}`. -/
theorem staticRisPower_eq_quad (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (hZeta : 0 ≤ net.zeta0) :
    staticRisPower net ⟨v, w, α⟩ =
      (star (WithLp.toLp 2 α).ofLp ⬝ᵥ
        (risPowerMatrix net v w *ᵥ (WithLp.toLp 2 α).ofLp)).re := by
  rw [risPowerMatrix_def, quadForm_diagonal_ofReal, staticRisPower_eq_locPowerCoeff net v α w hZeta]
  have hsum1 : ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 * (net.sigmaR2 + locPowerCoeff net w n *
      (‖v - net.risLoc‖ ^ (-net.eps1 / 2)) ^ 2) = ∑ n : Fin net.N, if n ∈ net.activeSet then
      ‖α n‖ ^ 2 * (net.sigmaR2 + locPowerCoeff net w n * (‖v - net.risLoc‖ ^ (-net.eps1 / 2)) ^ 2)
      else 0 := by simp
  rw [hsum1]; refine Finset.sum_congr rfl fun n _ ↦ ?_; split_ifs
  · have hsq : (‖v - net.risLoc‖ ^ (-net.eps1 / 2 : ℝ)) ^ 2 = ‖v - net.risLoc‖ ^ (-net.eps1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; simp
    rw [hsq, locPowerCoeff_apply]
    change ‖α n‖ ^ 2 * (net.sigmaR2 + _) = (net.sigmaR2 + _) * ‖α n‖ ^ 2; ring
  · rw [zero_mul]

/-- Matrix square-root identity `‖Q̄_k^{1/2} α‖^2 = (αᴴ Q̄_k α).re` for
`\label{subprob_ris_loc_1}`. -/
theorem norm_sqrt_risTotalMatrix_sq (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K) (hR : 0 ≤ net.sigmaR2)
    (α : EuclideanSpace ℂ (Fin net.N)) :
    ‖Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) α‖ ^ 2 =
      (star α.ofLp ⬝ᵥ (risTotalMatrix net v w k *ᵥ α.ofLp)).re :=
  norm_sqrt_psd_sq (posSemidef_risTotalMatrix net v w k hR) α

/-- Canonical quadratic denominator slack `ϑ₀` at `(v, w, α₀)` achieving equality in
`\label{subprob_ris_loc_1}`. -/
noncomputable def canonicalStaticRisSlacks (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α₀ : Fin net.N → ℂ) (k : Fin net.K) : ℝ :=
  (star (WithLp.toLp 2 α₀).ofLp ⬝ᵥ (risDenMatrix net v w k *ᵥ (WithLp.toLp 2 α₀).ofLp)).re +
    2 * (⟪risDenVec net v w k, WithLp.toLp 2 α₀⟫_ℂ).re

/-- Definitional equality for `canonicalStaticRisSlacks`. -/
theorem canonicalStaticRisSlacks_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α₀ : Fin net.N → ℂ) (k : Fin net.K) :
    canonicalStaticRisSlacks net v w α₀ k =
      (star (WithLp.toLp 2 α₀).ofLp ⬝ᵥ (risDenMatrix net v w k *ᵥ (WithLp.toLp 2 α₀).ofLp)).re +
        2 * (⟪risDenVec net v w k, WithLp.toLp 2 α₀⟫_ℂ).re := rfl

/-- Feasibility predicate for the convex RIS beamforming SCA subproblem `\label{subprob_ris_loc_1}`
with repaired Hermitian real-part quadratic majorant `FQua`. -/
def IsStaticRisApproxFeasible (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α₀ : Fin net.N → ℂ)
    (ϑ₀ : Fin net.K → ℝ) (τ : ℝ) (α : Fin net.N → ℂ) (ϑ : Fin net.K → ℝ) : Prop :=
  (∀ n, n ∉ net.activeSet → ‖α n‖ ≤ 1) ∧ (∀ n, n ∈ net.activeSet → ‖α n‖ ≤ net.aMax) ∧
    (∀ k, 0 < ϑ k + risDenConst net v w k) ∧
    (∀ k, 0 < 2 * (⟪risNumVec net v w k + risDenVec net v w k, WithLp.toLp 2 α⟫_ℂ).re -
      FQua (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α)) 0
        (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α₀)) +
      (risNumConst net v w k + risDenConst net v w k)) ∧
    (∀ k, τ + Optimization.logLinearMajorant
        (ϑ k + risDenConst net v w k) (ϑ₀ k + risDenConst net v w k) ≤
      Real.log (2 * (⟪risNumVec net v w k + risDenVec net v w k, WithLp.toLp 2 α⟫_ℂ).re -
        FQua (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α)) 0
          (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α₀)) +
        (risNumConst net v w k + risDenConst net v w k))) ∧
    (∀ k, (star (WithLp.toLp 2 α).ofLp ⬝ᵥ (risDenMatrix net v w k *ᵥ (WithLp.toLp 2 α).ofLp)).re +
      2 * (⟪risDenVec net v w k, WithLp.toLp 2 α⟫_ℂ).re ≤ ϑ k) ∧
    (star (WithLp.toLp 2 α).ofLp ⬝ᵥ (risPowerMatrix net v w *ᵥ (WithLp.toLp 2 α).ofLp)).re ≤
      net.pMaxRis

/-- Definitional equality for `IsStaticRisApproxFeasible`. -/
theorem isStaticRisApproxFeasible_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α₀ : Fin net.N → ℂ)
    (ϑ₀ : Fin net.K → ℝ) (τ : ℝ) (α : Fin net.N → ℂ) (ϑ : Fin net.K → ℝ) :
    IsStaticRisApproxFeasible net v w α₀ ϑ₀ τ α ϑ =
      ((∀ n, n ∉ net.activeSet → ‖α n‖ ≤ 1) ∧ (∀ n, n ∈ net.activeSet → ‖α n‖ ≤ net.aMax) ∧
        (∀ k, 0 < ϑ k + risDenConst net v w k) ∧
        (∀ k, 0 < 2 * (⟪risNumVec net v w k + risDenVec net v w k, WithLp.toLp 2 α⟫_ℂ).re -
          FQua (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α)) 0
            (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α₀)) +
          (risNumConst net v w k + risDenConst net v w k)) ∧
        (∀ k, τ + Optimization.logLinearMajorant
            (ϑ k + risDenConst net v w k) (ϑ₀ k + risDenConst net v w k) ≤
          Real.log (2 * (⟪risNumVec net v w k + risDenVec net v w k, WithLp.toLp 2 α⟫_ℂ).re -
            FQua (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α)) 0
              (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α₀)) +
            (risNumConst net v w k + risDenConst net v w k))) ∧
        (∀ k, (star (WithLp.toLp 2 α).ofLp ⬝ᵥ
            (risDenMatrix net v w k *ᵥ (WithLp.toLp 2 α).ofLp)).re +
          2 * (⟪risDenVec net v w k, WithLp.toLp 2 α⟫_ℂ).re ≤ ϑ k) ∧
        (star (WithLp.toLp 2 α).ofLp ⬝ᵥ (risPowerMatrix net v w *ᵥ (WithLp.toLp 2 α).ofLp)).re ≤
          net.pMaxRis) := rfl

/-- Unfolding characterization of `IsStaticRisApproxFeasible`. -/
@[simp, grind =]
theorem isStaticRisApproxFeasible_iff (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α₀ : Fin net.N → ℂ)
    (ϑ₀ : Fin net.K → ℝ) (τ : ℝ) (α : Fin net.N → ℂ) (ϑ : Fin net.K → ℝ) :
    IsStaticRisApproxFeasible net v w α₀ ϑ₀ τ α ϑ ↔
      (∀ n, n ∉ net.activeSet → ‖α n‖ ≤ 1) ∧ (∀ n, n ∈ net.activeSet → ‖α n‖ ≤ net.aMax) ∧
        (∀ k, 0 < ϑ k + risDenConst net v w k) ∧
        (∀ k, 0 < 2 * (⟪risNumVec net v w k + risDenVec net v w k, WithLp.toLp 2 α⟫_ℂ).re -
          FQua (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α)) 0
            (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α₀)) +
          (risNumConst net v w k + risDenConst net v w k)) ∧
        (∀ k, τ + Optimization.logLinearMajorant
            (ϑ k + risDenConst net v w k) (ϑ₀ k + risDenConst net v w k) ≤
          Real.log (2 * (⟪risNumVec net v w k + risDenVec net v w k, WithLp.toLp 2 α⟫_ℂ).re -
            FQua (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α)) 0
              (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α₀)) +
            (risNumConst net v w k + risDenConst net v w k))) ∧
        (∀ k, (star (WithLp.toLp 2 α).ofLp ⬝ᵥ
            (risDenMatrix net v w k *ᵥ (WithLp.toLp 2 α).ofLp)).re +
          2 * (⟪risDenVec net v w k, WithLp.toLp 2 α⟫_ℂ).re ≤ ϑ k) ∧
        (star (WithLp.toLp 2 α).ofLp ⬝ᵥ (risPowerMatrix net v w *ᵥ (WithLp.toLp 2 α).ofLp)).re ≤
          net.pMaxRis := Iff.rfl

private lemma risTotal_quad_split (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k : Fin net.K)
    (x : EuclideanSpace ℂ (Fin net.N)) :
    (star x.ofLp ⬝ᵥ (risTotalMatrix net v w k *ᵥ x.ofLp)).re =
      (star x.ofLp ⬝ᵥ (risNumMatrix net v w k *ᵥ x.ofLp)).re +
        (star x.ofLp ⬝ᵥ (risDenMatrix net v w k *ᵥ x.ofLp)).re ∧
    (⟪risNumVec net v w k + risDenVec net v w k, x⟫_ℂ).re =
      (⟪risNumVec net v w k, x⟫_ℂ).re + (⟪risDenVec net v w k, x⟫_ℂ).re :=
  ⟨by rw [risTotalMatrix_def, Matrix.add_mulVec, dotProduct_add, Complex.add_re],
   by rw [inner_add_left, Complex.add_re]⟩

/-- Soundness of the RIS beamforming SCA subproblem for `(P_loc)`. -/
theorem staticRisApprox_sound {net : StaticNetwork} {v : EuclideanSpace ℝ (Fin 3)}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α₀ : Fin net.N → ℂ}
    {ϑ₀ : Fin net.K → ℝ} {τ : ℝ} {α : Fin net.N → ℂ} {ϑ : Fin net.K → ℝ}
    (hWell : IsStaticWellPosed net) (hSep : IsStaticSeparated net v)
    (hUav : ∑ k, ‖w k‖ ^ 2 ≤ net.pMaxUav)
    (hϑ₀ : ∀ k, canonicalStaticRisSlacks net v w α₀ k ≤ ϑ₀ k)
    (hFeas : IsStaticRisApproxFeasible net v w α₀ ϑ₀ τ α ϑ) :
    IsStaticFeasible net ⟨v, w, α⟩ ∧ ∀ k, τ ≤ staticRate net ⟨v, w, α⟩ k := by
  rw [isStaticWellPosed_iff] at hWell
  rcases hWell with ⟨_, _, _, hZeta, _, _, _, _, _, _, hU, hR, _⟩
  rw [isStaticRisApproxFeasible_iff] at hFeas
  rcases hFeas with ⟨hPass, hAct, hϑPos, hNumLbPos, hRate, hDenUb, hPower⟩
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [isStaticFeasible_iff]; refine ⟨hSep, hUav, hPass, hAct, ?_⟩
    rw [staticRisPower_eq_quad net v w α hZeta.le]; exact hPower
  · let x := WithLp.toLp 2 α; let x₀ := WithLp.toLp 2 α₀
    let N := ‖⟪staticEffChannel net v α k, w k⟫_ℂ‖ ^ 2
    let D := (∑ j ∈ Finset.univ.erase k, ‖⟪staticEffChannel net v α k, w j⟫_ℂ‖ ^ 2) +
      staticNoiseVar net ⟨v, w, α⟩ k
    have hDPos : 0 < D := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (staticNoiseVar_pos net ⟨v, w, α⟩ hU hR k)
    have hNQuad := staticSinr_num_eq_quad net v w α k
    have hDQuad := staticSinr_den_eq_quad net v w α k
    have hDLe : D ≤ ϑ k + risDenConst net v w k := by linarith [hDenUb k]
    have hD₀Pos : 0 < ϑ₀ k + risDenConst net v w k := by
      have h0 := add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg (s := Finset.univ.erase k) fun j _ ↦
          sq_nonneg ‖⟪staticEffChannel net v α₀ k, w j⟫_ℂ‖)
        (staticNoiseVar_pos net ⟨v, w, α₀⟩ hU hR k)
      rw [staticSinr_den_eq_quad net v w α₀ k, ← canonicalStaticRisSlacks_def] at h0
      linarith [hϑ₀ k]
    have hFQua := lemma_approx_norm_square
      (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) x) 0
      (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) x₀)
    rw [fQua_apply, sub_zero, norm_sqrt_risTotalMatrix_sq net v w k hR x] at hFQua
    obtain ⟨hTotQuad, hInnerSum⟩ := risTotal_quad_split net v w k x
    have hNumGe : 2 * (⟪risNumVec net v w k + risDenVec net v w k, x⟫_ℂ).re -
        FQua (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) x) 0
          (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) x₀) +
        (risNumConst net v w k + risDenConst net v w k) ≤ N + D := by
      linarith [hNQuad, hDQuad, hFQua, hTotQuad, hInnerSum]
    have hLogNum := Real.log_le_log (hNumLbPos k) hNumGe
    have hLogDen := (Real.log_le_log hDPos hDLe).trans
      (Optimization.log_le_logLinearMajorant (hϑPos k) hD₀Pos)
    have hSinrRate : staticRate net ⟨v, w, α⟩ k = Real.log (N + D) - Real.log D := by
      rw [staticRate_def, staticSinr_def]
      change Real.log (1 + N / D) = Real.log (N + D) - Real.log D
      have h1 : 1 + N / D = (N + D) / D := by rw [add_div, div_self hDPos.ne']; ring
      have hNDPos : 0 < N + D := by linarith [sq_nonneg ‖⟪staticEffChannel net v α k, w k⟫_ℂ‖]
      rw [h1, Real.log_div hNDPos.ne' hDPos.ne']
    linarith [hRate k]

/-- Anchor tightness of `IsStaticRisApproxFeasible` at
`(α₀, canonicalStaticRisSlacks net v w α₀)`. -/
theorem staticRisApprox_tight {net : StaticNetwork} {v : EuclideanSpace ℝ (Fin 3)}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α₀ : Fin net.N → ℂ} {τ : ℝ}
    (hWell : IsStaticWellPosed net) (hAnchor : IsStaticFeasible net ⟨v, w, α₀⟩)
    (hτ : ∀ k, τ ≤ staticRate net ⟨v, w, α₀⟩ k) :
    IsStaticRisApproxFeasible net v w α₀ (canonicalStaticRisSlacks net v w α₀) τ
      α₀ (canonicalStaticRisSlacks net v w α₀) := by
  set ϑ₀ := canonicalStaticRisSlacks net v w α₀
  rw [isStaticWellPosed_iff] at hWell
  rcases hWell with ⟨_, _, _, hZeta, _, _, _, _, _, _, hU, hR, _⟩
  rw [isStaticFeasible_iff] at hAnchor; rcases hAnchor with ⟨_, _, hPass, hAct, hRis⟩
  let x₀ := WithLp.toLp 2 α₀
  have hDEq : ∀ k, ϑ₀ k + risDenConst net v w k = (∑ j ∈ Finset.univ.erase k,
      ‖⟪staticEffChannel net v α₀ k, w j⟫_ℂ‖ ^ 2) + staticNoiseVar net ⟨v, w, α₀⟩ k := fun k ↦
    (staticSinr_den_eq_quad net v w α₀ k).symm
  have hDPos : ∀ k, 0 < ϑ₀ k + risDenConst net v w k := fun k ↦ by
    rw [hDEq k]; exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (staticNoiseVar_pos net ⟨v, w, α₀⟩ hU hR k)
  have hNumEq : ∀ k, 2 * (⟪risNumVec net v w k + risDenVec net v w k, x₀⟫_ℂ).re -
      FQua (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) x₀) 0
        (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) x₀) +
      (risNumConst net v w k + risDenConst net v w k) =
      ‖⟪staticEffChannel net v α₀ k, w k⟫_ℂ‖ ^ 2 + (ϑ₀ k + risDenConst net v w k) := fun k ↦ by
    rw [FQua_self, fQua_apply, sub_zero, norm_sqrt_risTotalMatrix_sq net v w k hR x₀]
    obtain ⟨hTot, hInner⟩ := risTotal_quad_split net v w k x₀
    have hNQ := staticSinr_num_eq_quad net v w α₀ k
    have hDQ := staticSinr_den_eq_quad net v w α₀ k
    dsimp only [ϑ₀, x₀] at hTot hInner hNQ hDQ hDEq ⊢
    rw [sub_neg_eq_add, hTot, hInner, hNQ, hDEq k, hDQ]; ring
  rw [isStaticRisApproxFeasible_iff]
  refine ⟨hPass, hAct, hDPos, fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ le_rfl, ?_⟩
  · rw [hNumEq k]; linarith [hDPos k, sq_nonneg ‖⟪staticEffChannel net v α₀ k, w k⟫_ℂ‖]
  · rw [hNumEq k, Optimization.logLinearMajorant_self (hDPos k).ne']
    have hτk := hτ k; rw [staticRate_def, staticSinr_def] at hτk
    change τ ≤ Real.log (1 + ‖⟪staticEffChannel net v α₀ k, w k⟫_ℂ‖ ^ 2 /
      ((∑ j ∈ Finset.univ.erase k, ‖⟪staticEffChannel net v α₀ k, w j⟫_ℂ‖ ^ 2) +
        staticNoiseVar net ⟨v, w, α₀⟩ k)) at hτk
    rw [← hDEq k] at hτk
    have hdiv : 1 + ‖⟪staticEffChannel net v α₀ k, w k⟫_ℂ‖ ^ 2 / (ϑ₀ k + risDenConst net v w k) =
        (‖⟪staticEffChannel net v α₀ k, w k⟫_ℂ‖ ^ 2 + (ϑ₀ k + risDenConst net v w k)) /
          (ϑ₀ k + risDenConst net v w k) := by rw [add_div, div_self (hDPos k).ne']; ring
    have hnumPos : 0 < ‖⟪staticEffChannel net v α₀ k, w k⟫_ℂ‖ ^ 2 +
        (ϑ₀ k + risDenConst net v w k) := by
      linarith [hDPos k, sq_nonneg ‖⟪staticEffChannel net v α₀ k, w k⟫_ℂ‖]
    rw [hdiv, Real.log_div hnumPos.ne' (hDPos k).ne'] at hτk; linarith
  · rw [← staticRisPower_eq_quad net v w α₀ hZeta.le]; exact hRis

/-- Convexity of the feasible set of `(α, ϑ)` for `IsStaticRisApproxFeasible`. -/
theorem convex_staticRisApproxFeasible (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α₀ : Fin net.N → ℂ)
    (ϑ₀ : Fin net.K → ℝ) (τ : ℝ) (hR : 0 ≤ net.sigmaR2) (hZeta : 0 ≤ net.zeta0)
    (hϑ₀ : ∀ k, 0 < ϑ₀ k + risDenConst net v w k) :
    Convex ℝ {r : (Fin net.N → ℂ) × (Fin net.K → ℝ) |
      IsStaticRisApproxFeasible net v w α₀ ϑ₀ τ r.1 r.2} := by
  let R := (Fin net.N → ℂ) × (Fin net.K → ℝ)
  have hInnerSmul : ∀ (c : ℝ) (u x : EuclideanSpace ℂ (Fin net.N)),
      (⟪u, c • x⟫_ℂ).re = c * (⟪u, x⟫_ℂ).re := fun c u x ↦ by
    change (⟪u, (c : ℂ) • x⟫_ℂ).re = _; rw [inner_smul_right, Complex.re_ofReal_mul]
  have hSndSmul : ∀ (c : ℝ) (r : R) (k : Fin net.K), (c • r).2 k = c * r.2 k := fun _ _ _ ↦ rfl
  have hSndAdd : ∀ (r₁ r₂ : R) (k : Fin net.K), (r₁ + r₂).2 k = r₁.2 k + r₂.2 k := fun _ _ _ ↦ rfl
  let toLpL : R →ₗ[ℝ] EuclideanSpace ℂ (Fin net.N) :=
    { toFun := fun r ↦ WithLp.toLp 2 r.1, map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
  let sqrtL : Fin net.K → R →ₗ[ℝ] EuclideanSpace ℂ (Fin net.N) := fun k ↦
    ((Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k))).restrictScalars ℝ).comp toLpL
  let numLin : Fin net.K → R →ₗ[ℝ] ℝ := fun k ↦
    { toFun := fun r ↦ 2 * (⟪risNumVec net v w k + risDenVec net v w k, toLpL r⟫_ℂ).re +
        2 * (⟪sqrtL k (α₀, ϑ₀), sqrtL k r⟫_ℂ).re
      map_add' := fun r₁ r₂ ↦ by
        rw [map_add, map_add, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re]
        ring
      map_smul' := fun c r ↦ by rw [map_smul, map_smul, hInnerSmul, hInnerSmul]; dsimp; ring }
  let numConst : Fin net.K → ℝ := fun k ↦
    risNumConst net v w k + risDenConst net v w k - ‖sqrtL k (α₀, ϑ₀)‖ ^ 2
  have hNumId : ∀ k (r : R),
      2 * (⟪risNumVec net v w k + risDenVec net v w k, WithLp.toLp 2 r.1⟫_ℂ).re -
        FQua (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 r.1)) 0
          (Matrix.toEuclideanLin (CFC.sqrt (risTotalMatrix net v w k)) (WithLp.toLp 2 α₀)) +
        (risNumConst net v w k + risDenConst net v w k) = numLin k r + numConst k := fun k r ↦ by
    change 2 * (⟪risNumVec net v w k + risDenVec net v w k, toLpL r⟫_ℂ).re -
      FQua (sqrtL k r) 0 (sqrtL k (α₀, ϑ₀)) + (risNumConst net v w k + risDenConst net v w k) = _
    have hself : (⟪sqrtL k (α₀, ϑ₀), sqrtL k (α₀, ϑ₀)⟫_ℂ).re = ‖sqrtL k (α₀, ϑ₀)‖ ^ 2 := by
      rw [← Complex.ofReal_re (‖sqrtL k (α₀, ϑ₀)‖ ^ 2), Complex.ofReal_pow]
      exact congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (sqrtL k (α₀, ϑ₀)))
    have hsub : sqrtL k r - sqrtL k (α₀, ϑ₀) = sqrtL k r + -sqrtL k (α₀, ϑ₀) := sub_eq_add_neg _ _
    rw [FQua_apply, Optimization.negNormSqMajorant_apply, zero_sub, sub_zero, hsub,
      inner_add_right, inner_neg_left, inner_neg_left, inner_neg_right, neg_neg]
    change 2 * (⟪risNumVec net v w k + risDenVec net v w k, toLpL r⟫_ℂ).re -
      (2 * (-(⟪sqrtL k (α₀, ϑ₀), sqrtL k r⟫_ℂ).re +
        (⟪sqrtL k (α₀, ϑ₀), sqrtL k (α₀, ϑ₀)⟫_ℂ).re) - ‖sqrtL k (α₀, ϑ₀)‖ ^ 2) +
      (risNumConst net v w k + risDenConst net v w k) = _
    rw [hself]; dsimp [numLin, numConst]; ring
  have hNormBound : ∀ (n : Fin net.N) (c : ℝ), Convex ℝ {r : R | ‖r.1 n‖ ≤ c} := by
    intro n c r₁ hr₁ r₂ hr₂ a b ha hb hab; simp only [Set.mem_ofPred_eq] at hr₁ hr₂ ⊢
    change ‖(a : ℂ) * r₁.1 n + (b : ℂ) * r₂.1 n‖ ≤ c
    calc ‖(a : ℂ) * r₁.1 n + (b : ℂ) * r₂.1 n‖
        ≤ ‖(a : ℂ) * r₁.1 n‖ + ‖(b : ℂ) * r₂.1 n‖ := norm_add_le _ _
      _ = a * ‖r₁.1 n‖ + b * ‖r₂.1 n‖ := by
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb]
      _ ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hr₁ ha)
          (mul_le_mul_of_nonneg_left hr₂ hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  have hS1 : Convex ℝ {r : R | ∀ n, n ∉ net.activeSet → ‖r.1 n‖ ≤ 1} := convex_forall fun n ↦ by
    by_cases hn : n ∈ net.activeSet
    · exact (by ext; simp [hn] : {r : R | n ∉ net.activeSet → ‖r.1 n‖ ≤ 1} = Set.univ) ▸ convex_univ
    · exact (by ext; simp [hn] : {r : R | n ∉ net.activeSet → ‖r.1 n‖ ≤ 1} =
        {r : R | ‖r.1 n‖ ≤ 1}) ▸ hNormBound n 1
  have hS2 : Convex ℝ {r : R | ∀ n, n ∈ net.activeSet → ‖r.1 n‖ ≤ net.aMax} :=
    convex_forall fun n ↦ by
      by_cases hn : n ∈ net.activeSet
      · exact (by ext; simp [hn] : {r : R | n ∈ net.activeSet → ‖r.1 n‖ ≤ net.aMax} =
          {r : R | ‖r.1 n‖ ≤ net.aMax}) ▸ hNormBound n net.aMax
      · exact (by ext; simp [hn] : {r : R | n ∈ net.activeSet → ‖r.1 n‖ ≤ net.aMax} =
          Set.univ) ▸ convex_univ
  let coordL : Fin net.K → R →ₗ[ℝ] ℝ := fun k ↦
    { toFun := fun r ↦ r.2 k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hS3 : Convex ℝ {r : R | ∀ k, 0 < r.2 k + risDenConst net v w k} :=
    convex_forall fun k ↦ convex_affine_Ioi (coordL k) (risDenConst net v w k)
  have hS45 : Convex ℝ {r : R | ∀ k, 0 < numLin k r + numConst k ∧
      τ + Optimization.logLinearMajorant (r.2 k + risDenConst net v w k)
        (ϑ₀ k + risDenConst net v w k) ≤ Real.log (numLin k r + numConst k)} :=
    convex_forall fun k ↦ by
      let u₀ := ϑ₀ k + risDenConst net v w k; have hu₀ : u₀ ≠ 0 := (hϑ₀ k).ne'
      let ϑL : R →ₗ[ℝ] ℝ :=
        { toFun := fun r ↦ u₀⁻¹ * r.2 k
          map_add' := fun r₁ r₂ ↦ by rw [hSndAdd]; ring
          map_smul' := fun c r ↦ by rw [hSndSmul]; dsimp; ring }
      let c₂ : ℝ := τ + Real.log u₀ + (risDenConst net v w k - u₀) / u₀
      have hEq : {r : R | 0 < numLin k r + numConst k ∧
          τ + Optimization.logLinearMajorant (r.2 k + risDenConst net v w k) u₀ ≤
            Real.log (numLin k r + numConst k)} =
          {r : R | 0 < numLin k r + numConst k ∧
            ϑL r + c₂ ≤ Real.log (numLin k r + numConst k)} := by
        ext r; simp only [Set.mem_ofPred_eq, Optimization.logLinearMajorant_apply, ϑL, c₂,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hid : τ + (Real.log u₀ + (r.2 k + risDenConst net v w k - u₀) / u₀) =
            u₀⁻¹ * r.2 k + (τ + Real.log u₀ + (risDenConst net v w k - u₀) / u₀) := by
          field_simp [hu₀]; ring
        rw [hid]
      exact hEq ▸ convex_affine_le_log_affine (numLin k) ϑL (numConst k) c₂
  have hS6 : Convex ℝ {r : R | ∀ k, (star (toLpL r).ofLp ⬝ᵥ
      (risDenMatrix net v w k *ᵥ (toLpL r).ofLp)).re +
      2 * (⟪risDenVec net v w k, toLpL r⟫_ℂ).re - r.2 k ≤ 0} := convex_forall fun k ↦ by
    have hQuad := (convexOn_re_quadForm (posSemidef_risDenMatrix net v w k hR)).comp_linearMap toLpL
    let denL : R →ₗ[ℝ] ℝ :=
      { toFun := fun r ↦ 2 * (⟪risDenVec net v w k, toLpL r⟫_ℂ).re - r.2 k
        map_add' := fun r₁ r₂ ↦ by rw [map_add, inner_add_right, Complex.add_re, hSndAdd]; ring
        map_smul' := fun c r ↦ by rw [map_smul, hInnerSmul, hSndSmul]; dsimp; ring }
    have hLin := (convexOn_id convex_univ).comp_linearMap denL
    have hEq : {r : R | (star (toLpL r).ofLp ⬝ᵥ (risDenMatrix net v w k *ᵥ (toLpL r).ofLp)).re +
        2 * (⟪risDenVec net v w k, toLpL r⟫_ℂ).re - r.2 k ≤ 0} =
        {r : R | ((fun x : R ↦ (star (toLpL x).ofLp ⬝ᵥ
          (risDenMatrix net v w k *ᵥ (toLpL x).ofLp)).re) + id ∘ ⇑denL) r ≤ 0} := by
      ext r; simp only [Set.mem_ofPred_eq, Pi.add_apply, Function.comp_apply, id_eq, denL,
        LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg, add_assoc]
    exact hEq ▸ convex_le_of_convexOn_univ (hQuad.add hLin) 0
  have hS7 : Convex ℝ {r : R | (star (toLpL r).ofLp ⬝ᵥ
      (risPowerMatrix net v w *ᵥ (toLpL r).ofLp)).re ≤ net.pMaxRis} :=
    convex_le_of_convexOn_univ
      ((convexOn_re_quadForm (posSemidef_risPowerMatrix net v w hZeta hR)).comp_linearMap toLpL)
      net.pMaxRis
  have hEq : {r : R | IsStaticRisApproxFeasible net v w α₀ ϑ₀ τ r.1 r.2} =
      {r : R | ∀ n, n ∉ net.activeSet → ‖r.1 n‖ ≤ 1} ∩
      ({r : R | ∀ n, n ∈ net.activeSet → ‖r.1 n‖ ≤ net.aMax} ∩
      ({r : R | ∀ k, 0 < r.2 k + risDenConst net v w k} ∩
      ({r : R | ∀ k, 0 < numLin k r + numConst k ∧
        τ + Optimization.logLinearMajorant (r.2 k + risDenConst net v w k)
          (ϑ₀ k + risDenConst net v w k) ≤ Real.log (numLin k r + numConst k)} ∩
      ({r : R | ∀ k, (star (toLpL r).ofLp ⬝ᵥ
        (risDenMatrix net v w k *ᵥ (toLpL r).ofLp)).re +
        2 * (⟪risDenVec net v w k, toLpL r⟫_ℂ).re - r.2 k ≤ 0} ∩
      {r : R | (star (toLpL r).ofLp ⬝ᵥ
        (risPowerMatrix net v w *ᵥ (toLpL r).ofLp)).re ≤ net.pMaxRis})))) := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isStaticRisApproxFeasible_iff]
    simp_rw [hNumId, toLpL, LinearMap.coe_mk, AddHom.coe_mk, sub_nonpos, forall_and]
    tauto
  rw [hEq]
  exact hS1.inter (hS2.inter (hS3.inter (hS45.inter (hS6.inter hS7))))

end Papers.arxiv_2306_14008

end
