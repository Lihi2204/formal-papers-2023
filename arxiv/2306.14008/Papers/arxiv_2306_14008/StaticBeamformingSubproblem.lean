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
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2306_14008.ApproximationLemma
public import Papers.arxiv_2306_14008.ProblemFormulation
public import Papers.arxiv_2306_14008.SystemModel
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Static-UAV Transmit Beamforming SCA Subproblem

Formalization of Section III-A (`\label{subprob_BF_loc}`, lines
233–319 of `arXiv:2306.14008v1`) from Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu Van Nguyen,
Qingqing Wu, Antti Tolli, Symeon Chatzinotas, and Markku Juntti, *"Fairness Enhancement of UAV
Systems with Hybrid Active-Passive RIS"*:

1. **Stacked Beamformer and Block-Diagonal Channel Matrices**: `staticEffChannel`, linear
   equivalence `stackBeamformers` with norm identity `norm_sq_stackBeamformers`, block outer-product
   matrix `blockOuterMatrix`, desired-signal matrix `hatChannelMatrix`, and interference matrix
   `barChannelMatrix` with positive semidefiniteness (`posSemidef_hatChannelMatrix`,
   `posSemidef_barChannelMatrix`) and quadratic-form identities (`quadForm_hatChannelMatrix`,
   `quadForm_barChannelMatrix`).
2. **Transmit Beamforming SCA Subproblem**: feasible set `IsStaticBfApproxFeasible` anchored at
   `(w₀, γ₀)`, feasibility/objective soundness `staticBfApprox_sound`, anchor tightness
   `staticBfApprox_tight`, and convexity `convex_staticBfApproxFeasible`.

## Main declarations

- `Papers.arxiv_2306_14008.staticEffChannel`,
  `Papers.arxiv_2306_14008.stackBeamformers`,
  `Papers.arxiv_2306_14008.norm_sq_stackBeamformers`,
  `Papers.arxiv_2306_14008.blockOuterMatrix`,
  `Papers.arxiv_2306_14008.hatChannelMatrix`,
  `Papers.arxiv_2306_14008.barChannelMatrix`,
  `Papers.arxiv_2306_14008.posSemidef_hatChannelMatrix`,
  `Papers.arxiv_2306_14008.posSemidef_barChannelMatrix`,
  `Papers.arxiv_2306_14008.quadForm_hatChannelMatrix`,
  `Papers.arxiv_2306_14008.quadForm_barChannelMatrix`.
- `Papers.arxiv_2306_14008.IsStaticBfApproxFeasible`,
  `Papers.arxiv_2306_14008.staticBfApprox_sound`,
  `Papers.arxiv_2306_14008.staticBfApprox_tight`,
  `Papers.arxiv_2306_14008.convex_staticBfApproxFeasible`.

## Source correspondence

Corresponds to Section III-A (`\label{subprob_BF_loc}`, lines
233–319) of `main.tex` (`arXiv:2306.14008v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2306_14008

/-- Effective channel vector `h_k(v, α)` for UE `k` in the static-UAV network. -/
noncomputable def staticEffChannel (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (α : Fin net.N → ℂ) (k : Fin net.K) : EuclideanSpace ℂ (Fin net.Nt) :=
  effectiveChannel (directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k))
    (uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1)
    (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k)) α

/-- Definitional equality for `staticEffChannel`. -/
theorem staticEffChannel_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (α : Fin net.N → ℂ) (k : Fin net.K) :
    staticEffChannel net v α k =
      effectiveChannel (directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k))
        (uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1)
        (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k)) α := rfl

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

private lemma convex_ris_power_sq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {N : ℕ} (xSq : E → ℝ) (hxSq : ConvexOn ℝ Set.univ xSq) (α : Fin N → ℂ)
    (activeSet : Finset (Fin N)) (sigmaR2 : ℝ) (c3 : Fin N → ℝ) (hc3 : ∀ n, 0 ≤ c3 n)
    (pMax : ℝ) :
    Convex ℝ {q : E | ∑ n ∈ activeSet, ‖α n‖ ^ 2 * (sigmaR2 + c3 n * xSq q) ≤ pMax} := by
  refine convex_le_of_convexOn_univ ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩ pMax
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hn := hxSq.2 (by simp : p ∈ _) (by simp : q ∈ _) ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hn
  have h1 : 0 ≤ ‖α n‖ ^ 2 := sq_nonneg _; have h2 : 0 ≤ c3 n := hc3 n
  calc ‖α n‖ ^ 2 * (sigmaR2 + c3 n * xSq (a • p + b • q))
      ≤ ‖α n‖ ^ 2 * (sigmaR2 + c3 n * (a * xSq p + b * xSq q)) := by gcongr
    _ = (a + b) * (‖α n‖ ^ 2 * sigmaR2) + ‖α n‖ ^ 2 * c3 n * (a * xSq p + b * xSq q) := by
        rw [hab, one_mul]; ring
    _ = a * (‖α n‖ ^ 2 * (sigmaR2 + c3 n * xSq p)) +
          b * (‖α n‖ ^ 2 * (sigmaR2 + c3 n * xSq q)) := by ring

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

private lemma convex_log_one_add_ge (τ : ℝ) :
    Convex ℝ {x : ℝ | 0 < x ∧ τ ≤ Real.log (1 + x)} := by
  have hAff := convex_affine_le_log_affine (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 0 1 τ
  have hEq : {x : ℝ | 0 < x ∧ τ ≤ Real.log (1 + x)} =
      Set.Ioi (0 : ℝ) ∩ {x : ℝ | 0 < (LinearMap.id : ℝ →ₗ[ℝ] ℝ) x + 1 ∧
        (0 : ℝ →ₗ[ℝ] ℝ) x + τ ≤ Real.log ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) x + 1)} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, LinearMap.id_coe, id_eq,
      LinearMap.zero_apply, zero_add, add_comm 1 x]
    exact ⟨fun h ↦ ⟨h.1, by linarith, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  exact hEq ▸ (convex_Ioi (0 : ℝ)).inter hAff

private lemma convex_forall {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {p : ι → E → Prop}
    (hp : ∀ i, Convex ℝ {x | p i x}) : Convex ℝ {x | ∀ i, p i x} := by
  rw [Set.ofPred_forall]; exact convex_iInter hp

/-- Linear equivalence stacking `K` transmit beamformers `w_k ∈ ℂ^{Nt}` into `ℂ^{K * Nt}`. -/
noncomputable def stackBeamformers (K Nt : ℕ) :
    (Fin K → EuclideanSpace ℂ (Fin Nt)) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (K * Nt)) where
  toFun w := WithLp.toLp 2 fun idx : Fin (K * Nt) ↦
    w (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun v k := WithLp.toLp 2 fun j : Fin Nt ↦ v (finProdFinEquiv (k, j))
  left_inv w := by ext k j; simp
  right_inv v := by
    ext idx; change v (finProdFinEquiv (finProdFinEquiv.symm idx)) = v idx
    rw [finProdFinEquiv.apply_symm_apply]
  map_add' w₁ w₂ := by ext idx; simp
  map_smul' c w := by ext idx; simp

/-- Coordinate evaluation of `stackBeamformers`. -/
@[simp, grind =]
theorem stackBeamformers_apply (K Nt : ℕ) (w : Fin K → EuclideanSpace ℂ (Fin Nt))
    (idx : Fin (K * Nt)) :
    stackBeamformers K Nt w idx = w (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl

/-- Coordinate evaluation of `(stackBeamformers K Nt).symm`. -/
@[simp, grind =]
theorem stackBeamformers_symm_apply (K Nt : ℕ) (v : EuclideanSpace ℂ (Fin (K * Nt)))
    (k : Fin K) (j : Fin Nt) :
    (stackBeamformers K Nt).symm v k j = v (finProdFinEquiv (k, j)) := rfl

/-- Squared Euclidean norm identity `‖stackBeamformers K Nt w‖ ^ 2 = ∑ k, ‖w k‖ ^ 2`. -/
theorem norm_sq_stackBeamformers (K Nt : ℕ) (w : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    ‖stackBeamformers K Nt w‖ ^ 2 = ∑ k, ‖w k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp_rw [stackBeamformers_apply]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin K × Fin Nt ↦ ‖w p.1 p.2‖ ^ 2)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ (EuclideanSpace.norm_sq_eq (w k)).symm

/-- Rank-1 block-diagonal matrix placing `h hᴴ` in diagonal block `j` of `Fin (K * Nt)`. -/
def blockOuterMatrix {K Nt : ℕ} (h : EuclideanSpace ℂ (Fin Nt)) (j : Fin K) :
    Matrix (Fin (K * Nt)) (Fin (K * Nt)) ℂ :=
  Matrix.of fun a b ↦
    let pa := finProdFinEquiv.symm a; let pb := finProdFinEquiv.symm b
    if pa.1 = j ∧ pb.1 = j then h pa.2 * star (h pb.2) else 0

/-- Definitional equality for `blockOuterMatrix`. -/
theorem blockOuterMatrix_def {K Nt : ℕ} (h : EuclideanSpace ℂ (Fin Nt)) (j : Fin K) :
    blockOuterMatrix h j = Matrix.of fun a b ↦
      let pa := finProdFinEquiv.symm a; let pb := finProdFinEquiv.symm b
      if pa.1 = j ∧ pb.1 = j then h pa.2 * star (h pb.2) else 0 := rfl

private lemma posSemidef_blockOuterMatrix {K Nt : ℕ} (h : EuclideanSpace ℂ (Fin Nt)) (j : Fin K) :
    (blockOuterMatrix h j).PosSemidef := by
  let u : Matrix (Fin (K * Nt)) (Fin 1) ℂ :=
    Matrix.of fun a _ ↦ if (finProdFinEquiv.symm a).1 = j then h (finProdFinEquiv.symm a).2 else 0
  have heq : blockOuterMatrix h j = u * uᴴ := by
    ext a b; simp only [blockOuterMatrix, Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.conjTranspose_apply, RCLike.star_def, u]
    split_ifs <;> simp_all
  rw [heq]; exact Matrix.posSemidef_self_mul_conjTranspose u

private lemma quadForm_blockOuterMatrix {K Nt : ℕ} (h : EuclideanSpace ℂ (Fin Nt)) (j : Fin K)
    (w : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    (star (stackBeamformers K Nt w).ofLp ⬝ᵥ
      (blockOuterMatrix h j *ᵥ (stackBeamformers K Nt w).ofLp)).re = ‖⟪h, w j⟫_ℂ‖ ^ 2 := by
  let wS := (stackBeamformers K Nt w).ofLp
  have hwS : ∀ p : Fin K × Fin Nt, wS (finProdFinEquiv p) = w p.1 p.2 := fun p ↦ by
    change (stackBeamformers K Nt w) (finProdFinEquiv p) = w p.1 p.2; simp
  have hsum : star wS ⬝ᵥ (blockOuterMatrix h j *ᵥ wS) =
      (∑ i₁ : Fin Nt, star (w j i₁) * h i₁) * (∑ i₂ : Fin Nt, star (h i₂) * w j i₂) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, blockOuterMatrix, Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]; simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j (fun k _ hk ↦ Finset.sum_eq_zero fun i₁ _ ↦
      by
        have hz : ∑ b : Fin (K * Nt), (if k = j ∧ (finProdFinEquiv.symm b).1 = j then
            h i₁ * star (h (finProdFinEquiv.symm b).2) else 0) * wS b = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [hk]
        rw [hz, mul_zero]) (fun hmem ↦ absurd (Finset.mem_univ j) hmem), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [hwS (j, i₁), mul_assoc]; congr 1
    rw [Finset.mul_sum, ← Equiv.sum_comp (M := ℂ) finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j
      (fun k _ hk ↦ Finset.sum_eq_zero fun i₂ _ ↦ by simp [hk])
      (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_; simp only [↓reduceIte, and_self, hwS (j, i₂)]; ring
  have hinner : (∑ i₁ : Fin Nt, star (w j i₁) * h i₁) * (∑ i₂ : Fin Nt, star (h i₂) * w j i₂) =
      ⟪h, w j⟫_ℂ * (starRingEnd ℂ) ⟪h, w j⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, RCLike.star_def]
    rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun i₁ _ ↦ mul_comm _ _
  change (star wS ⬝ᵥ (blockOuterMatrix h j *ᵥ wS)).re = ‖⟪h, w j⟫_ℂ‖ ^ 2
  rw [hsum, hinner, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Block-diagonal desired-signal matrix `Ĥ_k = blkdiag(0, ..., h_k h_kᴴ, ..., 0)`. -/
def hatChannelMatrix {K Nt : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) :
    Matrix (Fin (K * Nt)) (Fin (K * Nt)) ℂ := blockOuterMatrix (h k) k

/-- Definitional equality for `hatChannelMatrix`. -/
theorem hatChannelMatrix_def {K Nt : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) :
    hatChannelMatrix h k = blockOuterMatrix (h k) k := rfl

/-- Entrywise evaluation of `hatChannelMatrix`. -/
@[simp, grind =]
theorem hatChannelMatrix_apply {K Nt : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K)
    (a b : Fin (K * Nt)) :
    hatChannelMatrix h k a b =
      if (finProdFinEquiv.symm a).1 = k ∧ (finProdFinEquiv.symm b).1 = k then
        h k (finProdFinEquiv.symm a).2 * star (h k (finProdFinEquiv.symm b).2)
      else 0 := by rw [hatChannelMatrix_def, blockOuterMatrix]; simp

/-- Block-diagonal interference matrix `H̄_k` on `ℂ^{K * Nt}` with zero block at `k`. -/
def barChannelMatrix {K Nt : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) :
    Matrix (Fin (K * Nt)) (Fin (K * Nt)) ℂ :=
  ∑ j ∈ Finset.univ.erase k, blockOuterMatrix (h k) j

/-- Definitional equality for `barChannelMatrix`. -/
theorem barChannelMatrix_def {K Nt : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin Nt)) (k : Fin K) :
    barChannelMatrix h k = ∑ j ∈ Finset.univ.erase k, blockOuterMatrix (h k) j := rfl

/-- Positive semidefiniteness of `hatChannelMatrix h k`. -/
theorem posSemidef_hatChannelMatrix {K Nt : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) : (hatChannelMatrix h k).PosSemidef := posSemidef_blockOuterMatrix (h k) k

/-- Positive semidefiniteness of `barChannelMatrix h k`. -/
theorem posSemidef_barChannelMatrix {K Nt : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) : (barChannelMatrix h k).PosSemidef := by
  rw [barChannelMatrix_def]
  exact Finset.sum_induction _ (fun M : Matrix (Fin (K * Nt)) (Fin (K * Nt)) ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦ posSemidef_blockOuterMatrix (h k) j

/-- Quadratic form identity `(wᴴ Ĥ_k w).re = ‖⟪h_k, w_k⟫_ℂ‖ ^ 2`. -/
theorem quadForm_hatChannelMatrix {K Nt : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) (w : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    (star (stackBeamformers K Nt w).ofLp ⬝ᵥ
      (hatChannelMatrix h k *ᵥ (stackBeamformers K Nt w).ofLp)).re = ‖⟪h k, w k⟫_ℂ‖ ^ 2 :=
  quadForm_blockOuterMatrix (h k) k w

/-- Quadratic form identity `(wᴴ H̄_k w).re = ∑ j ∈ Finset.univ.erase k, ‖⟪h_k, w_j⟫_ℂ‖ ^ 2`. -/
theorem quadForm_barChannelMatrix {K Nt : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin Nt))
    (k : Fin K) (w : Fin K → EuclideanSpace ℂ (Fin Nt)) :
    (star (stackBeamformers K Nt w).ofLp ⬝ᵥ
      (barChannelMatrix h k *ᵥ (stackBeamformers K Nt w).ofLp)).re =
      ∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2 := by
  rw [barChannelMatrix_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ quadForm_blockOuterMatrix (h k) j w

/-- Feasibility predicate for `\label{subprob_BF_loc_1}` anchored at `(w₀, γ₀)`. -/
def IsStaticBfApproxFeasible (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (α : Fin net.N → ℂ) (w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (γ₀ : Fin net.K → ℝ) (τ : ℝ) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (γ : Fin net.K → ℝ) : Prop :=
  (∀ k, 0 < γ k ∧ τ ≤ Real.log (1 + γ k)) ∧
    (∀ k, (star (stackBeamformers net.K net.Nt w).ofLp ⬝ᵥ
      (barChannelMatrix (staticEffChannel net v α) k *ᵥ
        (stackBeamformers net.K net.Nt w).ofLp)).re + staticNoiseVar net ⟨v, w₀, α⟩ k +
      FQol (stackBeamformers net.K net.Nt w) (γ k) (hatChannelMatrix (staticEffChannel net v α) k)
        (stackBeamformers net.K net.Nt w₀) (γ₀ k) ≤ 0) ∧
    ‖stackBeamformers net.K net.Nt w‖ ^ 2 ≤ net.pMaxUav ∧
    ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 * (net.sigmaR2 +
      (∑ j, ‖uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1 n j‖ ^ 2) *
        ‖stackBeamformers net.K net.Nt w‖ ^ 2) ≤ net.pMaxRis

/-- Definitional equality for `IsStaticBfApproxFeasible`. -/
theorem isStaticBfApproxFeasible_def (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (α : Fin net.N → ℂ) (w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (γ₀ : Fin net.K → ℝ) (τ : ℝ) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (γ : Fin net.K → ℝ) :
    IsStaticBfApproxFeasible net v α w₀ γ₀ τ w γ =
      ((∀ k, 0 < γ k ∧ τ ≤ Real.log (1 + γ k)) ∧
        (∀ k, (star (stackBeamformers net.K net.Nt w).ofLp ⬝ᵥ
          (barChannelMatrix (staticEffChannel net v α) k *ᵥ
            (stackBeamformers net.K net.Nt w).ofLp)).re + staticNoiseVar net ⟨v, w₀, α⟩ k +
          FQol (stackBeamformers net.K net.Nt w) (γ k)
            (hatChannelMatrix (staticEffChannel net v α) k)
            (stackBeamformers net.K net.Nt w₀) (γ₀ k) ≤ 0) ∧
        ‖stackBeamformers net.K net.Nt w‖ ^ 2 ≤ net.pMaxUav ∧
        ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 * (net.sigmaR2 +
          (∑ j, ‖uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1 n j‖ ^ 2) *
            ‖stackBeamformers net.K net.Nt w‖ ^ 2) ≤ net.pMaxRis) := rfl

/-- Unfolding characterization of `IsStaticBfApproxFeasible`. -/
@[simp, grind =]
theorem isStaticBfApproxFeasible_iff (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (α : Fin net.N → ℂ) (w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (γ₀ : Fin net.K → ℝ) (τ : ℝ) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (γ : Fin net.K → ℝ) :
    IsStaticBfApproxFeasible net v α w₀ γ₀ τ w γ ↔
      (∀ k, 0 < γ k ∧ τ ≤ Real.log (1 + γ k)) ∧
        (∀ k, (star (stackBeamformers net.K net.Nt w).ofLp ⬝ᵥ
          (barChannelMatrix (staticEffChannel net v α) k *ᵥ
            (stackBeamformers net.K net.Nt w).ofLp)).re + staticNoiseVar net ⟨v, w₀, α⟩ k +
          FQol (stackBeamformers net.K net.Nt w) (γ k)
            (hatChannelMatrix (staticEffChannel net v α) k)
            (stackBeamformers net.K net.Nt w₀) (γ₀ k) ≤ 0) ∧
        ‖stackBeamformers net.K net.Nt w‖ ^ 2 ≤ net.pMaxUav ∧
        ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 * (net.sigmaR2 +
          (∑ j, ‖uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1 n j‖ ^ 2) *
            ‖stackBeamformers net.K net.Nt w‖ ^ 2) ≤ net.pMaxRis := Iff.rfl

/-- Soundness of the UAV transmit beamforming SCA subproblem for `(P_loc)`. -/
theorem staticBfApprox_sound {net : StaticNetwork} {v : EuclideanSpace ℝ (Fin 3)}
    {α : Fin net.N → ℂ} {w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)}
    {γ₀ : Fin net.K → ℝ} {τ : ℝ} {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)}
    {γ : Fin net.K → ℝ} (hWell : IsStaticWellPosed net) (hAnchor : IsStaticFeasible net ⟨v, w₀, α⟩)
    (hγ₀ : ∀ k, 0 < γ₀ k) (hFeas : IsStaticBfApproxFeasible net v α w₀ γ₀ τ w γ) :
    IsStaticFeasible net ⟨v, w, α⟩ ∧ ∀ k, τ ≤ staticRate net ⟨v, w, α⟩ k := by
  rw [isStaticWellPosed_iff] at hWell; rcases hWell with ⟨_, _, _, _, _, _, _, _, _, _, hU, hR, _⟩
  rw [isStaticFeasible_iff] at hAnchor; rcases hAnchor with ⟨hSep, _, hPass, hAct, _⟩
  rw [isStaticBfApproxFeasible_iff] at hFeas; rcases hFeas with ⟨hRate, hQol, hUav, hRis⟩
  have hwNorm := (norm_sq_stackBeamformers net.K net.Nt w).symm
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [isStaticFeasible_iff]; refine ⟨hSep, hwNorm ▸ hUav, hPass, hAct, ?_⟩
    rw [staticRisPower_def, hwNorm]; exact hRis
  · obtain ⟨hγk, hτk⟩ := hRate k; let h := staticEffChannel net v α
    let wS := stackBeamformers net.K net.Nt w; let w₀S := stackBeamformers net.K net.Nt w₀
    have hMaj := lemma_approx_qol (posSemidef_hatChannelMatrix h k) wS w₀S hγk (hγ₀ k)
    rw [fQol_apply, quadForm_hatChannelMatrix h k w] at hMaj
    have hQolK := hQol k
    change (star wS.ofLp ⬝ᵥ (barChannelMatrix h k *ᵥ wS.ofLp)).re +
      staticNoiseVar net ⟨v, w₀, α⟩ k +
      FQol wS (γ k) (hatChannelMatrix h k) w₀S (γ₀ k) ≤ 0 at hQolK
    rw [quadForm_barChannelMatrix h k w, show staticNoiseVar net ⟨v, w₀, α⟩ k =
      staticNoiseVar net ⟨v, w, α⟩ k by rw [staticNoiseVar_def, staticNoiseVar_def]] at hQolK
    let den : ℝ := (∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) +
      staticNoiseVar net ⟨v, w, α⟩ k
    have hdenPos : 0 < den := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (staticNoiseVar_pos net ⟨v, w, α⟩ hU hR k)
    have hdenLe : den ≤ ‖⟪h k, w k⟫_ℂ‖ ^ 2 / γ k := by
      change den + FQol wS (γ k) (hatChannelMatrix h k) w₀S (γ₀ k) ≤ 0 at hQolK; linarith
    have hSinrGe : γ k ≤ staticSinr net ⟨v, w, α⟩ k := by
      rw [staticSinr_def]; change γ k ≤ ‖⟪h k, w k⟫_ℂ‖ ^ 2 / den
      rw [le_div_iff₀ hdenPos, mul_comm, ← le_div_iff₀ hγk]; exact hdenLe
    exact hτk.trans (by rw [staticRate_def]; exact Real.log_le_log (by linarith) (by linarith))

/-- Anchor tightness of `IsStaticBfApproxFeasible` at `(w₀, γ₀)`. -/
theorem staticBfApprox_tight {net : StaticNetwork} {v : EuclideanSpace ℝ (Fin 3)}
    {α : Fin net.N → ℂ} {w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)}
    {γ₀ : Fin net.K → ℝ} {τ : ℝ} (hAnchor : IsStaticFeasible net ⟨v, w₀, α⟩)
    (hγ₀ : ∀ k, γ₀ k = staticSinr net ⟨v, w₀, α⟩ k) (hγ₀_pos : ∀ k, 0 < γ₀ k)
    (hτ : ∀ k, τ ≤ staticRate net ⟨v, w₀, α⟩ k) :
    IsStaticBfApproxFeasible net v α w₀ γ₀ τ w₀ γ₀ := by
  rw [isStaticFeasible_iff] at hAnchor; rcases hAnchor with ⟨_, hUav, _, _, hRis⟩
  rw [isStaticBfApproxFeasible_iff]; have hwNorm := norm_sq_stackBeamformers net.K net.Nt w₀
  refine ⟨fun k ↦ ⟨hγ₀_pos k, ?_⟩, fun k ↦ ?_, hwNorm ▸ hUav, ?_⟩
  · have hτk := hτ k; rw [staticRate_def, ← hγ₀ k] at hτk; exact hτk
  · let h := staticEffChannel net v α; let w₀S := stackBeamformers net.K net.Nt w₀
    have hSelf := FQol_self w₀S (hγ₀_pos k).ne' (hatChannelMatrix h k)
    rw [fQol_apply, quadForm_hatChannelMatrix h k w₀] at hSelf
    change (star w₀S.ofLp ⬝ᵥ (barChannelMatrix h k *ᵥ w₀S.ofLp)).re +
      staticNoiseVar net ⟨v, w₀, α⟩ k +
      FQol w₀S (γ₀ k) (hatChannelMatrix h k) w₀S (γ₀ k) ≤ 0
    rw [quadForm_barChannelMatrix h k w₀, hSelf]
    let den : ℝ := (∑ j ∈ Finset.univ.erase k, ‖⟪h k, w₀ j⟫_ℂ‖ ^ 2) +
      staticNoiseVar net ⟨v, w₀, α⟩ k
    have hγeq : γ₀ k = ‖⟪h k, w₀ k⟫_ℂ‖ ^ 2 / den := by rw [hγ₀ k, staticSinr_def]; rfl
    have hnumNe : ‖⟪h k, w₀ k⟫_ℂ‖ ^ 2 ≠ 0 := fun hz ↦
      lt_irrefl (0 : ℝ) (by have hp := hγ₀_pos k; rwa [hγeq, hz, zero_div] at hp)
    have hdiv : ‖⟪h k, w₀ k⟫_ℂ‖ ^ 2 / γ₀ k = den := by
      rw [hγeq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hnumNe]
    change den + -(‖⟪h k, w₀ k⟫_ℂ‖ ^ 2 / γ₀ k) ≤ 0; rw [hdiv, add_neg_cancel]
  · rw [staticRisPower_def] at hRis; rw [hwNorm]; exact hRis

/-- Convexity of the feasible set of `(w, γ)` for `IsStaticBfApproxFeasible`. -/
theorem convex_staticBfApproxFeasible (net : StaticNetwork) (v : EuclideanSpace ℝ (Fin 3))
    (α : Fin net.N → ℂ) (w₀ : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (γ₀ : Fin net.K → ℝ) (τ : ℝ) (hγ₀ : ∀ k, 0 < γ₀ k) :
    Convex ℝ {p : (Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) × (Fin net.K → ℝ) |
      IsStaticBfApproxFeasible net v α w₀ γ₀ τ p.1 p.2} := by
  let P := (Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) × (Fin net.K → ℝ)
  let h := staticEffChannel net v α; let w₀S := stackBeamformers net.K net.Nt w₀
  let stackL : P →ₗ[ℝ] EuclideanSpace ℂ (Fin (net.K * net.Nt)) :=
    { toFun := fun p ↦ stackBeamformers net.K net.Nt p.1
      map_add' := fun p q ↦ (stackBeamformers net.K net.Nt).map_add p.1 q.1
      map_smul' := fun r p ↦ (stackBeamformers net.K net.Nt).map_smul (r : ℂ) p.1 }
  have hS1 : Convex ℝ {p : P | ∀ k, 0 < p.2 k ∧ τ ≤ Real.log (1 + p.2 k)} :=
    convex_forall fun k ↦ (convex_log_one_add_ge τ).linear_preimage
      { toFun := fun p : P ↦ p.2 k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hS2 : Convex ℝ {p : P | ∀ k,
      (star (stackL p).ofLp ⬝ᵥ (barChannelMatrix h k *ᵥ (stackL p).ofLp)).re +
        staticNoiseVar net ⟨v, w₀, α⟩ k +
        FQol (stackL p) (p.2 k) (hatChannelMatrix h k) w₀S (γ₀ k) ≤ 0} := convex_forall fun k ↦ by
    have hBar := (convexOn_re_quadForm (posSemidef_barChannelMatrix h k)).comp_linearMap stackL
    let qolMap : P →ₗ[ℝ] EuclideanSpace ℂ (Fin (net.K * net.Nt)) × ℝ :=
      { toFun := fun p ↦ (stackL p, p.2 k)
        map_add' := fun p q ↦ Prod.ext (stackL.map_add p q) rfl
        map_smul' := fun r p ↦ Prod.ext (stackL.map_smul r p) rfl }
    have hQol := (convexOn_FQol (hatChannelMatrix h k) w₀S (hγ₀ k)).comp_linearMap qolMap
    exact convex_le_of_convexOn_univ ((hBar.add_const (staticNoiseVar net ⟨v, w₀, α⟩ k)).add hQol) 0
  have hNormConv := convexOn_norm_sq.comp_linearMap stackL
  have hS3 := convex_le_of_convexOn_univ hNormConv net.pMaxUav
  have hS4 := convex_ris_power_sq (fun p : P ↦ ‖stackL p‖ ^ 2) hNormConv α net.activeSet net.sigmaR2
    (fun n ↦ ∑ j, ‖uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1 n j‖ ^ 2)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) net.pMaxRis
  have hEq : {p : P | IsStaticBfApproxFeasible net v α w₀ γ₀ τ p.1 p.2} =
      {p : P | ∀ k, 0 < p.2 k ∧ τ ≤ Real.log (1 + p.2 k)} ∩
      ({p : P | ∀ k, (star (stackL p).ofLp ⬝ᵥ (barChannelMatrix h k *ᵥ (stackL p).ofLp)).re +
        staticNoiseVar net ⟨v, w₀, α⟩ k +
        FQol (stackL p) (p.2 k) (hatChannelMatrix h k) w₀S (γ₀ k) ≤ 0} ∩
      ({p : P | ‖stackL p‖ ^ 2 ≤ net.pMaxUav} ∩
      {p : P | ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 * (net.sigmaR2 +
        (∑ j, ‖uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1 n j‖ ^ 2) *
          ‖stackL p‖ ^ 2) ≤ net.pMaxRis})) := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isStaticBfApproxFeasible_iff]; rfl
  rw [hEq]; exact hS1.inter (hS2.inter (hS3.inter hS4))

end Papers.arxiv_2306_14008

end
