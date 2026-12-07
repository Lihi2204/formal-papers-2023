module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v2, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05156.DAEReduction
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.Controllability.Hautus
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Algebraic Characterizations of Controllability for Descriptor Systems

This module proves Proposition 2.1 (`Def-Prop:Contr`) and the port-Hamiltonian controllability
intersection identities (`eq:Hcontr`, `eq:dHcontr`) of `arXiv:2302.05156v2` (Subsection 2.2),
establishing algebraic rank equivalences over `[RCLike 𝕜]` for free initializability, impulse
controllability, behavioural controllability, complete controllability, and strong controllability.
-/

public section
namespace Papers.arxiv_2302_05156
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ENNReal Matrix.Norms.L2Operator
/-! ### 1. Block Pencil Reductions, ODE Hautus Criterion, and Smooth Steering -/
private lemma mulVec_cancel_left {R : Type*} [Semiring R] {ℓ₁ ℓ₂ : ℕ}
    {P : Matrix (Fin ℓ₁) (Fin ℓ₂) R} {P' : Matrix (Fin ℓ₂) (Fin ℓ₁) R}
    (hP'P : P' * P = 1) {u v : Fin ℓ₂ → R} (h : P *ᵥ u = P *ᵥ v) : u = v := by
  simpa [mulVec_mulVec, hP'P] using congrArg (P' *ᵥ ·) h
private lemma transpose_blockCols2_mulVec {R : Type*} [CommSemiring R] {ℓ n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin ℓ) (Fin n₁) R) (M₂ : Matrix (Fin ℓ) (Fin n₂) R) (v : Fin ℓ → R) :
    (blockCols2 M₁ M₂)ᵀ *ᵥ v = appendVec (M₁ᵀ *ᵥ v) (M₂ᵀ *ᵥ v) := by
  ext j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s <;> simp [blockCols2_def, Matrix.mulVec, dotProduct]
/-- Pointwise PBH rank test for `(daePencilComplex 1 K G z).rank = r`. -/
theorem daePencilComplex_one_rank_eq_iff {𝕜 : Type*} [RCLike 𝕜] {r p : ℕ}
    (K : Matrix (Fin r) (Fin r) 𝕜) (G : Matrix (Fin r) (Fin p) 𝕜) (z : ℂ) :
    (daePencilComplex 1 K G z).rank = r ↔
      ∀ v : Fin r → ℂ, v ≠ 0 →
        (K.map (rclikeToComplex 𝕜))ᵀ *ᵥ v = z • v → (G.map (rclikeToComplex 𝕜))ᵀ *ᵥ v ≠ 0 := by
  have hcard := Matrix.rank_eq_card_iff_mulVec_injective (daePencilComplex 1 K G z)ᵀ
  rw [Fintype.card_fin] at hcard; rw [← Matrix.rank_transpose, hcard]
  have hinj : Function.Injective (daePencilComplex 1 K G z)ᵀ.mulVec ↔
      ∀ v : Fin r → ℂ, v ≠ 0 → (daePencilComplex 1 K G z)ᵀ *ᵥ v ≠ 0 := by
    change Function.Injective (daePencilComplex 1 K G z)ᵀ.mulVecLin ↔ _
    rw [injective_iff_map_eq_zero]
    exact ⟨fun h v hv h0 ↦ hv (h v h0), fun h v h0 ↦ by_contra fun hv ↦ h v hv h0⟩
  rw [hinj]; refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  have hone : (1 : Matrix (Fin r) (Fin r) 𝕜).map (rclikeToComplex 𝕜) = 1 := by
    ext; simp [Matrix.one_apply]
  have hmul : (daePencilComplex 1 K G z)ᵀ *ᵥ v =
      appendVec (z • v - (K.map (rclikeToComplex 𝕜))ᵀ *ᵥ v)
        ((G.map (rclikeToComplex 𝕜))ᵀ *ᵥ v) := by
    rw [daePencilComplex_def, hone, transpose_blockCols2_mulVec, transpose_sub, transpose_smul,
      transpose_one, sub_mulVec, smul_mulVec, one_mulVec]
  rw [hmul, ne_eq, show appendVec (z • v - (K.map (rclikeToComplex 𝕜))ᵀ *ᵥ v)
      ((G.map (rclikeToComplex 𝕜))ᵀ *ᵥ v) = 0 ↔
      z • v - (K.map (rclikeToComplex 𝕜))ᵀ *ᵥ v = 0 ∧ (G.map (rclikeToComplex 𝕜))ᵀ *ᵥ v = 0 from
    ⟨fun h ↦ ⟨by simpa using congrArg fstVec h, by simpa using congrArg sndVec h⟩,
     fun ⟨h1, h2⟩ ↦ by rw [h1, h2, appendVec_zero_zero]⟩, not_and, sub_eq_zero, eq_comm]
/-- Hautus criterion over `[RCLike 𝕜]` connecting `daePencilComplex 1 K G` to `IsControllable`. -/
theorem daePencilComplex_one_rank_iff_isControllable {𝕜 : Type*} [RCLike 𝕜] {r p : ℕ}
    (K : Matrix (Fin r) (Fin r) 𝕜) (G : Matrix (Fin r) (Fin p) 𝕜) :
    (∀ z : ℂ, (daePencilComplex 1 K G z).rank = r) ↔ Matrix.IsControllable K G := by
  simp only [daePencilComplex_one_rank_eq_iff]
  rw [← Matrix.isControllable_map_iff (rclikeToComplex 𝕜).toRingHom K G,
    Matrix.isControllable_iff_pbh]
  rfl
private lemma exp_smul_mul_exp_neg_smul_real {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp (-(t • A)) = 1 := by
  rw [← neg_smul, ← Matrix.exp_add_of_commute (t • A) ((-t) • A)
    (((Commute.refl A).smul_left t).smul_right (-t)), ← add_smul, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]
private lemma hasDerivAt_mulVec_real {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M' : Matrix (Fin d) (Fin d) ℝ} {v : ℝ → Fin d → ℝ} {v' : Fin d → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v t + M t *ᵥ v') t := by
  rw [hasDerivAt_pi]; intro i
  rw [show (fun s ↦ (M s *ᵥ v s) i) = fun s ↦ ∑ j : Fin d, M s i j * v s j by
    ext s; simp [Matrix.mulVec, dotProduct]]
  have hsum : HasDerivAt (∑ j ∈ Finset.univ, fun s ↦ M s i j * v s j)
      (∑ j ∈ Finset.univ, (M' i j * v t j + M t i j * v' j)) t := HasDerivAt.sum fun j _ ↦ by
    let pM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let pv : (Fin d → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ w j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (pM.hasFDerivAt.comp_hasDerivAt t hM).mul (pv.hasFDerivAt.comp_hasDerivAt t hv)
  rw [Finset.sum_fn] at hsum
  exact hsum.congr_deriv (by simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib])
private lemma exists_real_ode_solution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {f : ℝ → Fin d → ℝ} (hf : Continuous f) (t₀ : ℝ) (x₀ : Fin d → ℝ) :
    ∃ x : ℝ → Fin d → ℝ, Continuous x ∧ x t₀ = x₀ ∧
      (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + f t) t) ∧
      ∀ t : ℝ, x t = NormedSpace.exp (t • A) *ᵥ
        (NormedSpace.exp ((-t₀) • A) *ᵥ x₀ + ∫ s in t₀..t, NormedSpace.exp ((-s) • A) *ᵥ f s) := by
  let g : ℝ → Fin d → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ f s
  have hM_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const A s).continuousAt).comp
      continuous_neg
  have hg : Continuous g := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun s ↦ ∑ j : Fin d, NormedSpace.exp ((-s) • A) i j * f s j; fun_prop
  let F : ℝ → Fin d → ℝ := fun t ↦ NormedSpace.exp ((-t₀) • A) *ᵥ x₀ + ∫ s in t₀..t, g s
  let x : ℝ → Fin d → ℝ := fun t ↦ NormedSpace.exp (t • A) *ᵥ F t
  have hderiv : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + f t) t := fun t ↦ by
    have hdF : HasDerivAt F (g t) t := ((hasDerivAt_const t _).add
      (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t₀ t)
        (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt)).congr_deriv (zero_add _)
    refine (hasDerivAt_mulVec_real (hasDerivAt_exp_smul_const' A t) hdF).congr_deriv ?_
    change (A * NormedSpace.exp (t • A)) *ᵥ F t +
      NormedSpace.exp (t • A) *ᵥ (NormedSpace.exp ((-t) • A) *ᵥ f t) = A *ᵥ x t + f t
    rw [← mulVec_mulVec (F t) A, mulVec_mulVec (f t), neg_smul,
      exp_smul_mul_exp_neg_smul_real, one_mulVec]
  exact ⟨x, continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt,
    by simp [x, F, mulVec_mulVec, exp_smul_mul_exp_neg_smul_real], hderiv, fun _ ↦ rfl⟩
private lemma exists_real_ode_perturbation {d q : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin q) ℝ} (hctrl : Matrix.IsControllable A B) {T : ℝ} (hT : 0 < T)
    (y_T : Fin d → ℝ) :
    ∃ (x : ℝ → Fin d → ℝ) (u : ℝ → Fin q → ℝ),
      Continuous x ∧ Continuous u ∧ x 0 = 0 ∧ x T = y_T ∧ u 0 = 0 ∧ u T = 0 ∧
      ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t := by
  let S : ℝ → ℝ := fun s ↦ max 0 (s * (T - s))
  have hS_cont : Continuous S :=
    continuous_const.max (continuous_id.mul (continuous_const.sub continuous_id))
  let W := Matrix.weightedControllabilityGramian A B S 0 T
  have hWdet := (Matrix.isUnit_iff_isUnit_det W).mp
    (Matrix.isUnit_weightedControllabilityGramian_of_isControllable hctrl hT hS_cont.continuousOn
      (fun _ _ ↦ le_max_left 0 _) ⟨T / 2, ⟨by linarith, by linarith⟩,
        lt_max_of_lt_right (by nlinarith)⟩)
  let η : Fin d → ℝ := W⁻¹ *ᵥ (NormedSpace.exp ((-T) • A) *ᵥ y_T)
  let u : ℝ → Fin q → ℝ := fun s ↦ S s • (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η))
  have hExpT_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • Aᵀ)) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const Aᵀ s).continuousAt).comp
      continuous_neg
  have hu_cont : Continuous u := by
    refine hS_cont.smul (Bᵀ.mulVecLin.toContinuousLinearMap.continuous.comp
      (continuous_pi fun i ↦ ?_))
    change Continuous fun s ↦ ∑ j : Fin d, NormedSpace.exp ((-s) • Aᵀ) i j * η j; fun_prop
  have hBu_cont : Continuous (fun s ↦ B *ᵥ u s) :=
    B.mulVecLin.toContinuousLinearMap.continuous.comp hu_cont
  obtain ⟨x, hx_cont, hx0, hderiv, hx_eq⟩ := exists_real_ode_solution A hBu_cont 0 0
  refine ⟨x, u, hx_cont, hu_cont, hx0, ?_, by simp [u, S], by simp [u, S], hderiv⟩
  let evη : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
    ((LinearMap.mk₂ ℝ (fun (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) ↦ M *ᵥ w)
      (fun _ _ _ ↦ add_mulVec _ _ _) (fun _ _ _ ↦ smul_mulVec _ _ _)
      (fun _ _ _ ↦ mulVec_add _ _ _) (fun _ _ _ ↦ mulVec_smul _ _ _)).flip η).toContinuousLinearMap
  let M_int : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun s ↦ S s • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))
  have hM_int_cont : Continuous M_int := by
    have h1 : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • A)) :=
      (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const A s).continuousAt).comp
        continuous_neg
    refine hS_cont.smul (continuous_matrix fun i j ↦ ?_); simp only [Matrix.mul_apply]; fun_prop
  have hint_eq : (∫ s in (0 : ℝ)..T, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) = W *ᵥ η := by
    have hcongr : ∀ s : ℝ, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s) = evη (M_int s) := fun s ↦ by
      dsimp only [u, evη, M_int]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply, LinearMap.mk₂_apply,
        mulVec_smul, smul_mulVec]; congr 1; simp [mulVec_mulVec, Matrix.mul_assoc]
    simp_rw [hcongr]
    exact (evη.intervalIntegral_comp_comm (hM_int_cont.intervalIntegrable 0 T)).trans rfl
  rw [hx_eq T, mulVec_zero, zero_add, hint_eq]; dsimp only [η]
  rw [mulVec_mulVec _ W W⁻¹, Matrix.mul_nonsing_inv W hWdet, one_mulVec,
    mulVec_mulVec, neg_smul, exp_smul_mul_exp_neg_smul_real, one_mulVec]
/-- Global `C¹` solution of `x'(t) = K *ᵥ x(t) + f(t)` over `[RCLike 𝕜]` with `x(t₀) = x₀`. -/
theorem exists_ode_solution {𝕜 : Type*} [RCLike 𝕜] {r : ℕ} (K : Matrix (Fin r) (Fin r) 𝕜)
    {f : ℝ → Fin r → 𝕜} (hf : Continuous f) (t₀ : ℝ) (x₀ : Fin r → 𝕜) :
    ∃ x : ℝ → Fin r → 𝕜, Continuous x ∧ x t₀ = x₀ ∧
      ∀ t : ℝ, HasDerivAt x (K *ᵥ x t + f t) t := by
  let bX := Module.finBasis ℝ (Fin r → 𝕜); let eX := bX.equivFun.toContinuousLinearEquiv
  let K_ℝ := LinearMap.toMatrix bX bX (K.mulVecLin.restrictScalars ℝ)
  have hK_inter : ∀ y : Fin r → 𝕜, K_ℝ *ᵥ eX y = eX (K *ᵥ y) := fun y ↦ by
    simpa [eX, K_ℝ] using LinearMap.toMatrix_mulVec_repr bX bX (K.mulVecLin.restrictScalars ℝ) y
  obtain ⟨x_ℝ, hx_cont, hx0, hderiv, _⟩ :=
    exists_real_ode_solution K_ℝ (eX.continuous.comp hf) t₀ (eX x₀)
  refine ⟨fun t ↦ eX.symm (x_ℝ t), eX.symm.continuous.comp hx_cont, by simp [hx0], fun t ↦ ?_⟩
  refine (eX.symm.hasFDerivAt.comp_hasDerivAt t (hderiv t)).congr_deriv ?_
  have heq : K_ℝ *ᵥ x_ℝ t + eX (f t) = eX (K *ᵥ eX.symm (x_ℝ t) + f t) := by
    rw [map_add eX, ← hK_inter, eX.apply_symm_apply]
  change eX.symm.toContinuousLinearMap (K_ℝ *ᵥ x_ℝ t + eX (f t)) = K *ᵥ eX.symm (x_ℝ t) + f t
  simp [heq]
/-- Boundary-preserving smooth steering for controllable `(K, G)` over `[RCLike 𝕜]` on `[0, T]`
with prescribed endpoint states `x₀, x_T` and endpoint inputs `g₀, g_T`. -/
theorem exists_ode_steering {𝕜 : Type*} [RCLike 𝕜] {r p : ℕ} {K : Matrix (Fin r) (Fin r) 𝕜}
    {G : Matrix (Fin r) (Fin p) 𝕜} (hctrl : Matrix.IsControllable K G) {T : ℝ} (hT : 0 < T)
    (x₀ x_T : Fin r → 𝕜) (g₀ g_T : Fin p → 𝕜) :
    ∃ (x : ℝ → Fin r → 𝕜) (g : ℝ → Fin p → 𝕜),
      Continuous x ∧ Continuous g ∧ x 0 = x₀ ∧ x T = x_T ∧ g 0 = g₀ ∧ g T = g_T ∧
      ∀ t : ℝ, HasDerivAt x (K *ᵥ x t + G *ᵥ g t) t := by
  let bX := Module.finBasis ℝ (Fin r → 𝕜); let bU := Module.finBasis ℝ (Fin p → 𝕜)
  let eX := bX.equivFun.toContinuousLinearEquiv; let eU := bU.equivFun.toContinuousLinearEquiv
  let K_ℝ := LinearMap.toMatrix bX bX (K.mulVecLin.restrictScalars ℝ)
  let G_ℝ := LinearMap.toMatrix bU bX (G.mulVecLin.restrictScalars ℝ)
  have hK_inter : ∀ y : Fin r → 𝕜, K_ℝ *ᵥ eX y = eX (K *ᵥ y) := fun y ↦ by
    simpa [eX, K_ℝ] using LinearMap.toMatrix_mulVec_repr bX bX (K.mulVecLin.restrictScalars ℝ) y
  have hG_inter : ∀ v : Fin p → 𝕜, G_ℝ *ᵥ eU v = eX (G *ᵥ v) := fun v ↦ by
    simpa [eX, eU, G_ℝ] using LinearMap.toMatrix_mulVec_repr bU bX (G.mulVecLin.restrictScalars ℝ) v
  have hpow_inter : ∀ (k : ℕ) (v : Fin p → 𝕜),
      (K_ℝ ^ k * G_ℝ) *ᵥ eU v = eX ((K ^ k * G) *ᵥ v) := by
    intro k; induction k with
    | zero => intro v; simp [hG_inter]
    | succ k ih =>
      intro v; rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec _ K_ℝ, ih, hK_inter,
        mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
  have hctrl_ℝ : Matrix.IsControllable K_ℝ G_ℝ := by
    rw [Matrix.isControllable_iff, eq_top_iff]; intro w _
    have hmem : eX.symm w ∈ Matrix.reachableSubmodule K G := by
      rw [Matrix.isControllable_iff.mp hctrl]; trivial
    rw [Matrix.reachableSubmodule_def] at hmem
    simpa using Submodule.iSup_induction (fun k : ℕ ↦ LinearMap.range ((K ^ k * G).mulVecLin))
      (motive := fun y ↦ eX y ∈ Matrix.reachableSubmodule K_ℝ G_ℝ) hmem
      (fun k _ hy ↦ by
        obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy; change eX ((K ^ k * G) *ᵥ v) ∈ _
        rw [← hpow_inter]; exact Matrix.pow_mul_mulVec_mem_reachableSubmodule K_ℝ G_ℝ k (eU v))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
  let φ : ℝ → ℝ := fun t ↦ max 0 (min 1 (t / T))
  have hφ : Continuous φ :=
    continuous_const.max (continuous_const.min (continuous_id.div_const T))
  let gb : ℝ → Fin p → 𝕜 := fun t ↦ (1 - φ t) • g₀ + φ t • g_T
  have hgb : Continuous gb :=
    ((continuous_const.sub hφ).smul continuous_const).add (hφ.smul continuous_const)
  have hGgb : Continuous (fun t ↦ G *ᵥ gb t) :=
    (G.mulVecLin.restrictScalars ℝ).toContinuousLinearMap.continuous.comp hgb
  obtain ⟨xb, hxb_cont, hxb0, hxb_deriv⟩ := exists_ode_solution K hGgb 0 x₀
  obtain ⟨xp, up, hxp_cont, hup_cont, hxp0, hxpT, hup0, hupT, hxp_deriv⟩ :=
    exists_real_ode_perturbation hctrl_ℝ hT (eX (x_T - xb T))
  refine ⟨fun t ↦ xb t + eX.symm (xp t), fun t ↦ gb t + eU.symm (up t),
    hxb_cont.add (eX.symm.continuous.comp hxp_cont),
    hgb.add (eU.symm.continuous.comp hup_cont),
    by simp [hxb0, hxp0], by simp [hxpT], by simp [gb, φ, hup0],
    by simp [gb, φ, div_self hT.ne', hupT], fun t ↦ ?_⟩
  have hdp : HasDerivAt (fun s ↦ eX.symm (xp s)) (K *ᵥ eX.symm (xp t) + G *ᵥ eU.symm (up t)) t := by
    refine (eX.symm.hasFDerivAt.comp_hasDerivAt t (hxp_deriv t)).congr_deriv ?_
    have heq : K_ℝ *ᵥ xp t + G_ℝ *ᵥ up t = eX (K *ᵥ eX.symm (xp t) + G *ᵥ eU.symm (up t)) := by
      rw [map_add eX, ← hK_inter, ← hG_inter, eX.apply_symm_apply, eU.apply_symm_apply]
    change eX.symm.toContinuousLinearMap (K_ℝ *ᵥ xp t + G_ℝ *ᵥ up t) = _
    simp [heq]
  refine ((hxb_deriv t).add hdp).congr_deriv ?_
  dsimp only [gb]; simp only [mulVec_add]; abel
/-! ### 2. Algebraic State Constraint Reduction -/
private lemma exists_generalized_inverse {K : Type*} [Field K] {r n : ℕ}
    (E' : Matrix (Fin r) (Fin n) K) : ∃ L : Matrix (Fin n) (Fin r) K, E' * L * E' = E' := by
  obtain ⟨P, P', Q, Q', _, hP'P, hQQ', _, hPEQ⟩ := exists_rank_normal_form E'
  let J : Matrix (Fin (E'.rank + (n - E'.rank))) (Fin (E'.rank + (r - E'.rank))) K :=
    blockMat2x2 (1 : Matrix (Fin E'.rank) (Fin E'.rank) K) 0 0 0
  refine ⟨Q * J * P, ?_⟩
  have hmid : P * (E' * (Q * J * P) * E') * Q = P * E' * Q := by
    calc P * (E' * (Q * J * P) * E') * Q
        = (P * E' * Q) * J * (P * E' * Q) := by simp [Matrix.mul_assoc]
      _ = P * E' * Q := by rw [hPEQ]; simp [J]
  have hcancel (X : Matrix (Fin r) (Fin n) K) : P' * (P * X * Q) * Q' = X := by
    calc P' * (P * X * Q) * Q' = ((P' * P) * X) * (Q * Q') := by simp [Matrix.mul_assoc]
      _ = X := by rw [hP'P, hQQ', Matrix.one_mul, Matrix.mul_one]
  rw [← hcancel (E' * (Q * J * P) * E'), hmid, hcancel E']
private lemma pencil_rank_algebraic_reduction {𝕜 S H : Type*} [Field 𝕜] [Field S] [FunLike H 𝕜 S]
    [RingHomClass H 𝕜 S] {ℓ r₁ d₁ n n' r₂ m : ℕ} (φ : H) (s : S)
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜}
    {P₁ : Matrix (Fin (r₁ + d₁)) (Fin ℓ) 𝕜} {P₁' : Matrix (Fin ℓ) (Fin (r₁ + d₁)) 𝕜}
    (hP₁'P₁ : P₁' * P₁ = 1)
    {Q₁ : Matrix (Fin n) (Fin n') 𝕜} {Q_z : Matrix (Fin n) (Fin r₂) 𝕜}
    {R₁ : Matrix (Fin n') (Fin n) 𝕜} {R_z : Matrix (Fin r₂) (Fin n) 𝕜}
    (hQR : Q₁ * R₁ + Q_z * R_z = 1)
    {E₁ A₁ : Matrix (Fin r₁) (Fin n) 𝕜} {B₁ : Matrix (Fin r₁) (Fin m) 𝕜}
    {A₂ : Matrix (Fin d₁) (Fin n) 𝕜} {M_inv : Matrix (Fin r₂) (Fin d₁) 𝕜}
    (hPE : P₁ * E = blockRows2 E₁ 0) (hPB : P₁ * B = blockRows2 B₁ 0)
    (hPA : P₁ * A = blockRows2 A₁ A₂) (hA₂Q₁ : A₂ * Q₁ = 0)
    (hMinv : M_inv * (A₂ * Q_z) = 1) :
    (blockCols2 (s • E.map φ - A.map φ) (B.map φ)).rank =
      (blockCols2 (s • (E₁ * Q₁).map φ - (A₁ * Q₁).map φ) (B₁.map φ)).rank + r₂ := by
  have hP_map : P₁'.map φ * P₁.map φ = 1 := by
    rw [← Matrix.map_mul, hP₁'P₁]; ext; simp [Matrix.one_apply]
  let Qs : Matrix (Fin n) (Fin (n' + r₂)) 𝕜 := blockCols2 Q₁ Q_z
  let Rs : Matrix (Fin (n' + r₂)) (Fin n) 𝕜 := blockRows2 R₁ R_z
  have hQsRs : Qs.map φ * Rs.map φ = 1 := by
    rw [← Matrix.map_mul, show Qs * Rs = 1 by simpa [Qs, Rs] using hQR]
    ext; simp [Matrix.one_apply]
  have hQ_map : blockMat2x2 (Qs.map φ) 0 0 (1 : Matrix (Fin m) (Fin m) S) *
      blockMat2x2 (Rs.map φ) 0 0 (1 : Matrix (Fin m) (Fin m) S) = 1 := by simp [hQsRs]
  let G₁₁ := s • (E₁ * Q₁).map φ - (A₁ * Q₁).map φ
  let M₁₂ := s • (E₁ * Q_z).map φ - (A₁ * Q_z).map φ
  let M₂₂ := -((A₂ * Q_z).map φ)
  have h0_map : ∀ {a b : ℕ}, (0 : Matrix (Fin a) (Fin b) 𝕜).map φ = 0 := fun {_ _} ↦ by ext; simp
  have htrans : P₁.map φ * blockCols2 (s • E.map φ - A.map φ) (B.map φ) *
      blockMat2x2 (Qs.map φ) 0 0 (1 : Matrix (Fin m) (Fin m) S) =
      blockCols2 (blockMat2x2 G₁₁ M₁₂ 0 M₂₂)
        (blockRows2 (B₁.map φ) (0 : Matrix (Fin d₁) (Fin m) S)) := by
    have hPEs : P₁.map φ * E.map φ * Qs.map φ =
        blockMat2x2 ((E₁ * Q₁).map φ) ((E₁ * Q_z).map φ) 0 0 := by
      rw [← Matrix.map_mul, hPE, ← Matrix.map_mul, blockRows2_mul]
      simp [Qs, blockMat2x2_eq_blockRows2, mul_blockCols2, h0_map]
    have hPAs : P₁.map φ * A.map φ * Qs.map φ =
        blockMat2x2 ((A₁ * Q₁).map φ) ((A₁ * Q_z).map φ) 0 ((A₂ * Q_z).map φ) := by
      rw [← Matrix.map_mul, hPA, ← Matrix.map_mul, blockRows2_mul]
      simp [Qs, hA₂Q₁, blockMat2x2_eq_blockRows2, mul_blockCols2, h0_map]
    rw [mul_blockCols2, blockCols2_mul_blockMat2x2]; congr 1
    · rw [Matrix.mul_zero, add_zero, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, hPEs, hPAs]
      refine ext_of_mulVec fun v ↦ ?_
      rw [sub_mulVec, smul_mulVec, blockMat2x2_mulVec, blockMat2x2_mulVec, blockMat2x2_mulVec]
      dsimp only [G₁₁, M₁₂, M₂₂]
      simp only [zero_mulVec, add_zero, zero_add, sub_mulVec, smul_mulVec, neg_mulVec]
      ext i; obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
      cases si <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        appendVec_castAdd, appendVec_natAdd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.neg_apply, Pi.zero_apply, smul_eq_mul] <;> ring
    · rw [Matrix.mul_zero, zero_add, ← Matrix.map_mul, hPB, blockRows2_map, h0_map, Matrix.mul_one]
  rw [← rank_mul_left_of_inv hP_map, ← rank_mul_right_of_inv hQ_map, htrans,
    rank_blockCols2_blockMat2x2_blockRows2]
  have hMinv_map : (-M_inv.map φ) * M₂₂ = 1 := by
    dsimp only [M₂₂]; rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.map_mul, hMinv]
    ext; simp [Matrix.one_apply]
  let N_ker := blockRows2 (0 : Matrix (Fin r₂) (Fin m) S) (1 : Matrix (Fin m) (Fin m) S)
  have hker : LinearMap.range N_ker.mulVecLin =
      LinearMap.ker (blockCols2 M₂₂ (0 : Matrix (Fin d₁) (Fin m) S)).mulVecLin := by
    ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨w, hw⟩ ↦ by rw [← hw]; simp [N_ker], fun hv ↦ ⟨sndVec v, ?_⟩⟩
    rw [← appendVec_fstVec_sndVec v, blockCols2_mulVec_appendVec, zero_mulVec, add_zero] at hv
    have h1 := congrArg ((-M_inv.map φ) *ᵥ ·) hv
    rw [mulVec_mulVec, hMinv_map, one_mulVec, mulVec_zero] at h1
    dsimp only [N_ker]
    rw [blockRows2_mulVec, zero_mulVec, one_mulVec, ← h1, appendVec_fstVec_sndVec]
  have hr₂ : (blockCols2 M₂₂ (0 : Matrix (Fin d₁) (Fin m) S)).rank = r₂ := by
    have h1 : (blockCols2 M₂₂ (0 : Matrix (Fin d₁) (Fin m) S)).rank = M₂₂.rank := by
      refine congrArg (fun W : Submodule S (Fin d₁ → S) ↦ Module.finrank S W) ?_
      rw [range_blockCols2, show LinearMap.range (0 : Matrix (Fin d₁) (Fin m) S).mulVecLin = ⊥ by
        ext v; simp, sup_bot_eq]
    exact h1.trans (by simpa using rank_mul_left_of_inv hMinv_map (1 : Matrix (Fin r₂) (Fin r₂) S))
  rw [block_pencil_rank_eq_add_rank _ _ _ hker, hr₂]
  simp only [N_ker, blockCols2_mul_blockRows2, Matrix.mul_zero, Matrix.mul_one, zero_add]; rfl
/-- Algebraic state constraint reduction when `(blockCols2 E B).rank < (blockCols3 E A B).rank`,
producing a strictly lower-dimensional DAE `(E', A', B')` (`n' < n`) with equivalent trajectories
and constant pencil rank shift `+ r₂`. -/
theorem exists_algebraic_state_reduction {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜}
    (hlt : (blockCols2 E B).rank < (blockCols3 E A B).rank) :
    ∃ (r₁ n' r₂ : ℕ) (E' A' : Matrix (Fin r₁) (Fin n') 𝕜) (B' : Matrix (Fin r₁) (Fin m) 𝕜)
      (Q₁ : Matrix (Fin n) (Fin n') 𝕜) (P_proj : Matrix (Fin n') (Fin n) 𝕜),
      n' < n ∧ P_proj * Q₁ = 1 ∧
      (∀ z : ℂ, (daePencilComplex E A B z).rank = (daePencilComplex E' A' B' z).rank + r₂) ∧
      (daePencilRatFunc E A B).rank = (daePencilRatFunc E' A' B').rank + r₂ ∧
      (∀ y u, (y, u) ∈ daeBehavior E' A' B' →
        (fun t ↦ Q₁ *ᵥ y t, u) ∈ daeBehavior E A B) ∧
      (∀ x u, (x, u) ∈ daeBehavior E A B →
        (fun t ↦ P_proj *ᵥ x t, u) ∈ daeBehavior E' A' B' ∧
        (∀ t : ℝ, E *ᵥ (Q₁ *ᵥ (P_proj *ᵥ x t)) = E *ᵥ x t) ∧
        (∀ᵐ t ∂volume, Q₁ *ᵥ (P_proj *ᵥ x t) = x t)) := by
  let r₁ := (blockCols2 E B).rank; let d₁ := ℓ - r₁
  obtain ⟨P₁, P₁', Q_EB, Q_EB', _, hP₁'P₁, hQ_EB, _, hPEB⟩ :=
    exists_rank_normal_form (blockCols2 E B)
  let P_top : Matrix (Fin r₁) (Fin ℓ) 𝕜 := blockCols2 1 0 * P₁
  let P_bot : Matrix (Fin d₁) (Fin ℓ) 𝕜 := blockCols2 0 1 * P₁
  have hP_split : blockRows2 P_top P_bot = P₁ := blockRows2_proj_id P₁
  have hP_bot_EB : P_bot * blockCols2 E B = 0 := by
    calc P_bot * blockCols2 E B
        = blockCols2 0 1 * (P₁ * blockCols2 E B * Q_EB) * Q_EB' := by
            simp [P_bot, Matrix.mul_assoc, hQ_EB]
      _ = 0 := by rw [hPEB]; simp
  have hP_bot_E : P_bot * E = 0 := by
    ext i j; simpa [mul_blockCols2] using congrFun (congrFun hP_bot_EB i) (Fin.castAdd m j)
  have hP_bot_B : P_bot * B = 0 := by
    ext i j; simpa [mul_blockCols2] using congrFun (congrFun hP_bot_EB i) (Fin.natAdd n j)
  let E₁ := P_top * E; let B₁ := P_top * B; let A₁ := P_top * A; let A₂ := P_bot * A
  have hPE : P₁ * E = blockRows2 E₁ 0 := by rw [← hP_split, blockRows2_mul, hP_bot_E]
  have hPB : P₁ * B = blockRows2 B₁ 0 := by rw [← hP_split, blockRows2_mul, hP_bot_B]
  have hPA : P₁ * A = blockRows2 A₁ A₂ := by rw [← hP_split, blockRows2_mul]
  have hA₂_ne : A₂.rank ≠ 0 := fun h0 ↦ by
    have hbot := Submodule.finrank_eq_zero.mp h0
    have hA₂_zero : A₂ = 0 := ext_of_mulVec fun v ↦ by
      rw [zero_mulVec]; exact (Submodule.eq_bot_iff _).mp hbot _ (LinearMap.mem_range_self _ v)
    have heq : P₁ * blockCols3 E A B =
        blockRows2 (1 : Matrix (Fin r₁) (Fin r₁) 𝕜) (0 : Matrix (Fin d₁) (Fin r₁) 𝕜) *
          blockCols3 E₁ A₁ B₁ := ext_of_mulVec fun u ↦ by
      rw [← mulVec_mulVec u (blockRows2 1 0), ← mulVec_mulVec u P₁]
      have hu : blockCols3 E A B *ᵥ u = E *ᵥ fstVec (fstVec u) + A *ᵥ sndVec (fstVec u) +
          B *ᵥ sndVec u := by
        nth_rw 1 [← appendVec_fstVec_sndVec u]; rw [blockCols3_def, blockCols2_mulVec_appendVec]
        nth_rw 1 [← appendVec_fstVec_sndVec (fstVec u)]; rw [blockCols2_mulVec_appendVec]
      have hu1 : blockCols3 E₁ A₁ B₁ *ᵥ u = E₁ *ᵥ fstVec (fstVec u) + A₁ *ᵥ sndVec (fstVec u) +
          B₁ *ᵥ sndVec u := by
        nth_rw 1 [← appendVec_fstVec_sndVec u]; rw [blockCols3_def, blockCols2_mulVec_appendVec]
        nth_rw 1 [← appendVec_fstVec_sndVec (fstVec u)]; rw [blockCols2_mulVec_appendVec]
      rw [hu, hu1, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        hPE, hPA, hPB, hA₂_zero]
      simp only [blockRows2_mulVec, zero_mulVec, one_mulVec, ← appendVec_add, add_zero]
    have hr_le : (P₁ * blockCols3 E A B).rank ≤ r₁ := by
      rw [heq]; exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin r₁))
    rw [rank_mul_left_of_inv hP₁'P₁] at hr_le; omega
  let r₂ := A₂.rank; let n' := n - r₂
  have hr₂_le : r₂ ≤ n := (Matrix.rank_le_card_width A₂).trans_eq (Fintype.card_fin n)
  obtain ⟨P₂, P₂', Q₂, Q₂', _, hP₂'P₂, hQ₂Q₂', hQ₂'Q₂, hPA₂Q⟩ := exists_rank_normal_form A₂
  let Q_z : Matrix (Fin n) (Fin r₂) 𝕜 := Q₂ * blockRows2 1 0
  let Q₁ : Matrix (Fin n) (Fin n') 𝕜 := Q₂ * blockRows2 0 1
  let R_z : Matrix (Fin r₂) (Fin n) 𝕜 := blockCols2 1 0 * Q₂'
  let R₁ : Matrix (Fin n') (Fin n) 𝕜 := blockCols2 0 1 * Q₂'
  have hQ_split : blockCols2 Q_z Q₁ = Q₂ := by
    dsimp only [Q_z, Q₁]
    rw [← mul_blockCols2, blockCols2_blockRows2_eq, ← blockMat2x2_eq_blockRows2, blockMat2x2_one,
      Matrix.mul_one]
  have hR_split : blockRows2 R_z R₁ = Q₂' := blockRows2_proj_id Q₂'
  have hQR : Q₁ * R₁ + Q_z * R_z = 1 := by
    rw [add_comm, ← blockCols2_mul_blockRows2, hQ_split, hR_split, hQ₂Q₂']
  have hR₁Q₁ : R₁ * Q₁ = 1 := by
    dsimp only [R₁, Q₁]; rw [Matrix.mul_assoc _ Q₂', ← Matrix.mul_assoc Q₂' Q₂, hQ₂'Q₂,
      Matrix.one_mul, blockCols2_mul_blockRows2]; simp
  let M_inv : Matrix (Fin r₂) (Fin d₁) 𝕜 := blockCols2 1 0 * P₂
  have hA₂Q₁ : A₂ * Q₁ = 0 := by
    calc A₂ * Q₁ = P₂' * ((P₂ * A₂ * Q₂) * blockRows2 0 1) := by
            simp [Q₁, ← Matrix.mul_assoc, hP₂'P₂]
      _ = 0 := by rw [hPA₂Q]; simp
  have hMinv : M_inv * (A₂ * Q_z) = 1 := by
    calc M_inv * (A₂ * Q_z) = blockCols2 1 0 * (P₂ * A₂ * Q₂) * blockRows2 1 0 := by
            simp [M_inv, Q_z, Matrix.mul_assoc]
      _ = 1 := by rw [hPA₂Q]; simp
  have hMinvA₂ : M_inv * A₂ = R_z := by
    calc M_inv * A₂ = blockCols2 1 0 * (P₂ * A₂ * Q₂) * Q₂' := by
            simp [M_inv, Matrix.mul_assoc, hQ₂Q₂']
      _ = R_z := by rw [hPA₂Q, ← hR_split]; simp
  let E' := E₁ * Q₁; let A' := A₁ * Q₁; let B' := B₁
  obtain ⟨L, hL⟩ := exists_generalized_inverse E'
  let P_proj : Matrix (Fin n') (Fin n) 𝕜 := R₁ + L * (E₁ - E' * R₁)
  have hPQ₁ : P_proj * Q₁ = 1 := by
    dsimp only [P_proj, E']; rw [Matrix.add_mul, Matrix.mul_assoc L, Matrix.sub_mul,
      Matrix.mul_assoc (E₁ * Q₁) R₁ Q₁, hR₁Q₁, Matrix.mul_one, sub_self, Matrix.mul_zero, add_zero]
  have hpencilC : ∀ z : ℂ, (daePencilComplex E A B z).rank =
      (daePencilComplex E' A' B' z).rank + r₂ := fun z ↦ by
    simpa only [daePencilComplex_def] using
      pencil_rank_algebraic_reduction (rclikeToComplex 𝕜) z hP₁'P₁ hQR hPE hPB hPA hA₂Q₁ hMinv
  have hpencilR : (daePencilRatFunc E A B).rank = (daePencilRatFunc E' A' B').rank + r₂ := by
    rw [daePencilRatFunc_eq_blockCols2_map, daePencilRatFunc_eq_blockCols2_map]
    exact pencil_rank_algebraic_reduction _ _ hP₁'P₁ hQR hPE hPB hPA hA₂Q₁ hMinv
  refine ⟨r₁, n', r₂, E', A', B', Q₁, P_proj, by omega, hPQ₁, hpencilC, hpencilR, ?_, ?_⟩
  · intro y u hyu
    have hEQ₁ : E * Q₁ = P₁' * blockRows2 1 0 * E' := by
      calc E * Q₁ = P₁' * ((P₁ * E) * Q₁) := by simp [← Matrix.mul_assoc, hP₁'P₁]
        _ = P₁' * blockRows2 1 0 * E' := by rw [hPE]; simp [E', Matrix.mul_assoc]
    have hAQ₁ : A * Q₁ = P₁' * blockRows2 1 0 * A' := by
      calc A * Q₁ = P₁' * ((P₁ * A) * Q₁) := by simp [← Matrix.mul_assoc, hP₁'P₁]
        _ = P₁' * blockRows2 1 0 * A' := by rw [hPA]; simp [A', hA₂Q₁, Matrix.mul_assoc]
    have hB_lift : B = P₁' * blockRows2 1 0 * B' := by
      calc B = P₁' * (P₁ * B) := by simp [← Matrix.mul_assoc, hP₁'P₁]
        _ = P₁' * blockRows2 1 0 * B' := by rw [hPB]; simp [B', Matrix.mul_assoc]
    simpa [one_mulVec, zero_mulVec] using daeBehavior_map_linear (E' := E) (A' := A) (B' := B)
      (P₁' * blockRows2 1 0) Q₁ 1 0 hyu
      (fun s ↦ by rw [mulVec_mulVec, hEQ₁, ← mulVec_mulVec])
      (Eventually.of_forall fun t ↦ by
        rw [one_mulVec, zero_mulVec, add_zero, mulVec_add, mulVec_mulVec, mulVec_mulVec,
          ← hAQ₁, ← hB_lift, ← mulVec_mulVec])
  · intro x u hxu
    have hEx_cont : Continuous (fun s ↦ E *ᵥ x s) := continuous_mulVec_of_mem_daeBehavior hxu
    obtain ⟨_, _, _, hd⟩ := (mem_daeBehavior_iff (x := x) (u := u)).mp hxu
    have hRz_ae : ∀ᵐ t ∂volume, R_z *ᵥ x t = 0 := by
      let zCLM := ((M_inv * P_bot).mulVecLin.restrictScalars ℝ).toContinuousLinearMap
      have hzE : zCLM ∘ (fun s ↦ E *ᵥ x s) = fun _ ↦ 0 := funext fun s ↦ by
        change (M_inv * P_bot) *ᵥ (E *ᵥ x s) = 0
        rw [mulVec_mulVec, Matrix.mul_assoc, hP_bot_E, Matrix.mul_zero, zero_mulVec]
      filter_upwards [hd] with t ht
      have hd1 := (zCLM.hasFDerivAt (x := E *ᵥ x t)).comp_hasDerivAt t ht
      rw [hzE] at hd1
      have heq0 := (hasDerivAt_const t (0 : Fin r₂ → 𝕜)).unique hd1
      change 0 = (M_inv * P_bot) *ᵥ (A *ᵥ x t + B *ᵥ u t) at heq0
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc M_inv P_bot B, hP_bot_B,
        Matrix.mul_zero, zero_mulVec, add_zero, Matrix.mul_assoc M_inv P_bot A, hMinvA₂] at heq0
      exact heq0.symm
    have hQP_ae : ∀ᵐ t ∂volume, Q₁ *ᵥ (P_proj *ᵥ x t) = x t := by
      filter_upwards [hRz_ae] with t hzt
      have hxt : Q₁ *ᵥ (R₁ *ᵥ x t) = x t := by
        have h := congrArg (· *ᵥ x t) hQR
        rw [add_mulVec, one_mulVec, ← mulVec_mulVec (x t) Q₁ R₁,
          ← mulVec_mulVec (x t) Q_z R_z, hzt, mulVec_zero, add_zero] at h; exact h
      have hPt : P_proj *ᵥ x t = R₁ *ᵥ x t := by
        dsimp only [P_proj, E']; rw [add_mulVec, ← mulVec_mulVec _ L, sub_mulVec]
        have hE₁t : E₁ *ᵥ x t = (E₁ * Q₁ * R₁) *ᵥ x t := by
          rw [Matrix.mul_assoc E₁ Q₁ R₁, ← mulVec_mulVec (x t) E₁, ← mulVec_mulVec (x t) Q₁ R₁, hxt]
        rw [← hE₁t, sub_self, mulVec_zero, add_zero]
      rw [hPt, hxt]
    have hproj_all : ∀ t : ℝ, (E' * L) *ᵥ (E₁ *ᵥ x t) = E₁ *ᵥ x t := fun t ↦ by
      let g : ℝ → Fin r₁ → 𝕜 := fun s ↦ ((1 - E' * L) * P_top) *ᵥ (E *ᵥ x s)
      have hg_cont : Continuous g :=
        (((1 - E' * L) * P_top).mulVecLin.restrictScalars ℝ).toContinuousLinearMap.continuous.comp
          hEx_cont
      have hg_ae : ∀ᵐ s ∂volume, g s = 0 := by
        filter_upwards [hQP_ae] with s hs
        dsimp only [g]; rw [← mulVec_mulVec _ (1 - E' * L) P_top, mulVec_mulVec (x s) P_top E]
        change (1 - E' * L) *ᵥ (E₁ *ᵥ x s) = 0
        rw [← hs, mulVec_mulVec _ E₁ Q₁, mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hL,
          sub_self, zero_mulVec]
      have h0 := eq_zero_of_continuousAt_of_ae_eq_zero (t₀ := t) hg_cont.continuousAt hg_ae
      dsimp only [g] at h0
      rw [← mulVec_mulVec _ (1 - E' * L) P_top, mulVec_mulVec (x t) P_top E, sub_mulVec,
        one_mulVec, sub_eq_zero] at h0; exact h0.symm
    have hE'P_all : ∀ t : ℝ, E' *ᵥ (P_proj *ᵥ x t) = E₁ *ᵥ x t := fun t ↦ by
      dsimp only [P_proj]
      rw [add_mulVec, mulVec_add, ← mulVec_mulVec _ L, mulVec_mulVec _ E' L, sub_mulVec,
        mulVec_sub, hproj_all t, mulVec_mulVec _ (E' * L) (E' * R₁),
        ← Matrix.mul_assoc (E' * L) E' R₁, hL, ← mulVec_mulVec (x t) E' R₁]; abel
    have hEQ₁P_all : ∀ t : ℝ, E *ᵥ (Q₁ *ᵥ (P_proj *ᵥ x t)) = E *ᵥ x t := fun t ↦ by
      have hP : P₁ *ᵥ (E *ᵥ (Q₁ *ᵥ (P_proj *ᵥ x t))) = P₁ *ᵥ (E *ᵥ x t) := by
        rw [mulVec_mulVec _ P₁ E, mulVec_mulVec (x t) P₁ E, hPE, blockRows2_mulVec,
          blockRows2_mulVec, mulVec_mulVec _ E₁ Q₁, hE'P_all t, zero_mulVec, zero_mulVec]
      exact mulVec_cancel_left hP₁'P₁ hP
    refine ⟨?_, hEQ₁P_all, hQP_ae⟩
    simpa [one_mulVec, zero_mulVec] using daeBehavior_map_linear (E' := E') (A' := A') (B' := B')
      P_top P_proj 1 0 hxu
      (fun s ↦ by rw [hE'P_all s, mulVec_mulVec (x s) P_top E])
      (hQP_ae.mono fun t hxt ↦ by
        rw [one_mulVec, zero_mulVec, add_zero, mulVec_add, mulVec_mulVec (x t) P_top A,
          mulVec_mulVec (u t) P_top B]; dsimp only [A', B']
        rw [← mulVec_mulVec (P_proj *ᵥ x t) A₁ Q₁, hxt])
/-! ### 3. Proposition 2.1 (`Def-Prop:Contr`) and Port-Hamiltonian Intersection Identities -/
section Prop21
variable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
private lemma isImpulseControllable_of_equiv {ℓ' n' : ℕ} {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} {P : Matrix (Fin ℓ') (Fin ℓ) 𝕜}
    {P' : Matrix (Fin ℓ) (Fin ℓ') 𝕜} (hP'P : P' * P = 1) {Q : Matrix (Fin n) (Fin n') 𝕜}
    {Q' : Matrix (Fin n') (Fin n) 𝕜} (hQQ' : Q * Q' = 1) (hQ'Q : Q' * Q = 1)
    (F : Matrix (Fin m) (Fin n') 𝕜)
    (h : IsImpulseControllable (P * E * Q) (P * A * Q + P * B * F) (P * B)) :
    IsImpulseControllable E A B := by
  rw [isImpulseControllable_iff] at h ⊢; intro x₀; obtain ⟨yu, hyu, hy0⟩ := h (Q' *ᵥ x₀)
  refine ⟨(fun t ↦ Q *ᵥ yu.1 t, fun t ↦ yu.2 t + F *ᵥ yu.1 t),
    (daeBehavior_equiv_iff hP'P hQQ' hQ'Q F yu.1 yu.2).mp hyu, ?_⟩
  have h1 : (E * Q) *ᵥ (Q' *ᵥ x₀) = (E * Q) *ᵥ yu.1 0 :=
    mulVec_cancel_left hP'P (by simpa only [mulVec_mulVec _ P (E * Q), Matrix.mul_assoc] using hy0)
  rwa [mulVec_mulVec x₀ (E * Q) Q', Matrix.mul_assoc E Q Q', hQQ', Matrix.mul_one,
    ← mulVec_mulVec (yu.1 0) E Q] at h1
private lemma isCompletelyControllable_of_equiv {ℓ' n' : ℕ} {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} {P : Matrix (Fin ℓ') (Fin ℓ) 𝕜}
    {P' : Matrix (Fin ℓ) (Fin ℓ') 𝕜} (hP'P : P' * P = 1) {Q : Matrix (Fin n) (Fin n') 𝕜}
    {Q' : Matrix (Fin n') (Fin n) 𝕜} (hQQ' : Q * Q' = 1) (hQ'Q : Q' * Q = 1)
    (F : Matrix (Fin m) (Fin n') 𝕜)
    (h : IsCompletelyControllable (P * E * Q) (P * A * Q + P * B * F) (P * B)) :
    IsCompletelyControllable E A B := by
  rw [isCompletelyControllable_iff] at h ⊢; obtain ⟨T, hT, h⟩ := h; refine ⟨T, hT, fun x₀ x_T ↦ ?_⟩
  obtain ⟨yu, hyu, hc0, hcT, hy0, hyT⟩ := h (Q' *ᵥ x₀) (Q' *ᵥ x_T)
  let qCLM := (Q.mulVecLin.restrictScalars ℝ).toContinuousLinearMap
  exact ⟨(fun t ↦ Q *ᵥ yu.1 t, fun t ↦ yu.2 t + F *ᵥ yu.1 t),
    (daeBehavior_equiv_iff hP'P hQQ' hQ'Q F yu.1 yu.2).mp hyu,
    qCLM.continuous.continuousAt.comp hc0, qCLM.continuous.continuousAt.comp hcT,
    by simp [hy0, mulVec_mulVec, hQQ'], by simp [hyT, mulVec_mulVec, hQQ']⟩
private lemma isStronglyControllable_of_equiv {ℓ' n' : ℕ} {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} {P : Matrix (Fin ℓ') (Fin ℓ) 𝕜}
    {P' : Matrix (Fin ℓ) (Fin ℓ') 𝕜} (hP'P : P' * P = 1) {Q : Matrix (Fin n) (Fin n') 𝕜}
    {Q' : Matrix (Fin n') (Fin n) 𝕜} (hQQ' : Q * Q' = 1) (hQ'Q : Q' * Q = 1)
    (F : Matrix (Fin m) (Fin n') 𝕜)
    (h : IsStronglyControllable (P * E * Q) (P * A * Q + P * B * F) (P * B)) :
    IsStronglyControllable E A B := by
  rw [isStronglyControllable_iff] at h ⊢; obtain ⟨T, hT, h⟩ := h; refine ⟨T, hT, fun x₀ x_T ↦ ?_⟩
  obtain ⟨yu, hyu, hy0, hyT⟩ := h (Q' *ᵥ x₀) (Q' *ᵥ x_T)
  have hmul (w : Fin n → 𝕜) (y : Fin n' → 𝕜) (h0 : (P * E * Q) *ᵥ y = (P * E * Q) *ᵥ (Q' *ᵥ w)) :
      E *ᵥ (Q *ᵥ y) = E *ᵥ w := by
    have h1 : (E * Q) *ᵥ y = (E * Q) *ᵥ (Q' *ᵥ w) :=
      mulVec_cancel_left hP'P (by simpa only [mulVec_mulVec _ P (E * Q), Matrix.mul_assoc] using h0)
    rwa [mulVec_mulVec w (E * Q) Q', Matrix.mul_assoc E Q Q', hQQ', Matrix.mul_one,
      ← mulVec_mulVec y E Q] at h1
  exact ⟨(fun t ↦ Q *ᵥ yu.1 t, fun t ↦ yu.2 t + F *ᵥ yu.1 t),
    (daeBehavior_equiv_iff hP'P hQQ' hQ'Q F yu.1 yu.2).mp hyu, hmul x₀ _ hy0, hmul x_T _ hyT⟩
/-- Construct a continuous trajectory `(y, u) ∈ daeBehavior` for the impulse-reduced normal form
from a `C¹` ODE state `x₁` and continuous free input `g` driving the kernel `N₀` of `[A₂₂, B₂]`. -/
theorem normal_form_trajectory {r d q k : ℕ} (K₁₁ : Matrix (Fin r) (Fin r) 𝕜)
    (A₁₂ : Matrix (Fin r) (Fin q) 𝕜) (A₂₂ : Matrix (Fin d) (Fin q) 𝕜)
    (B₁ : Matrix (Fin r) (Fin m) 𝕜) (B₂ : Matrix (Fin d) (Fin m) 𝕜)
    {N₀ : Matrix (Fin (q + m)) (Fin k) 𝕜}
    (hN₀ : LinearMap.range N₀.mulVecLin = LinearMap.ker (blockCols2 A₂₂ B₂).mulVecLin)
    {x₁ : ℝ → Fin r → 𝕜} {g : ℝ → Fin k → 𝕜} (hx₁ : Continuous x₁) (hg : Continuous g)
    (hderiv : ∀ t : ℝ, HasDerivAt x₁ (K₁₁ *ᵥ x₁ t + (blockCols2 A₁₂ B₁ * N₀) *ᵥ g t) t) :
    Continuous (fun t ↦ appendVec (x₁ t) (fstVec (N₀ *ᵥ g t))) ∧
    (fun t ↦ appendVec (x₁ t) (fstVec (N₀ *ᵥ g t)), fun t ↦ sndVec (N₀ *ᵥ g t)) ∈
      daeBehavior (blockMat2x2 (1 : Matrix (Fin r) (Fin r) 𝕜) 0 0 (0 : Matrix (Fin d) (Fin q) 𝕜))
        (blockMat2x2 K₁₁ A₁₂ 0 A₂₂) (blockRows2 B₁ B₂) := by
  have hNg : Continuous (fun t ↦ N₀ *ᵥ g t) :=
    (N₀.mulVecLin.restrictScalars ℝ).toContinuousLinearMap.continuous.comp hg
  have hy := continuous_appendVec hx₁ (continuous_fstVec hNg)
  refine ⟨hy, mem_daeBehavior_of_continuous_hasDerivAt hy (continuous_sndVec hNg) fun t ↦ ?_⟩
  let incCLM := ((blockRows2 (1 : Matrix (Fin r) (Fin r) 𝕜)
    (0 : Matrix (Fin d) (Fin r) 𝕜)).mulVecLin.restrictScalars ℝ).toContinuousLinearMap
  have hE₀y : (fun s ↦ blockMat2x2 (1 : Matrix (Fin r) (Fin r) 𝕜) 0 0
      (0 : Matrix (Fin d) (Fin q) 𝕜) *ᵥ appendVec (x₁ s) (fstVec (N₀ *ᵥ g s))) =
      incCLM ∘ x₁ := by ext s i; simp [incCLM]
  rw [hE₀y]; refine (incCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t)).congr_deriv ?_
  have hbot : A₂₂ *ᵥ fstVec (N₀ *ᵥ g t) + B₂ *ᵥ sndVec (N₀ *ᵥ g t) = 0 := by
    rw [← blockCols2_mulVec_appendVec, appendVec_fstVec_sndVec]
    change N₀ *ᵥ g t ∈ LinearMap.ker (blockCols2 A₂₂ B₂).mulVecLin
    rw [← hN₀]; exact LinearMap.mem_range_self N₀.mulVecLin (g t)
  change blockRows2 1 0 *ᵥ (K₁₁ *ᵥ x₁ t + (blockCols2 A₁₂ B₁ * N₀) *ᵥ g t) =
    blockMat2x2 K₁₁ A₁₂ 0 A₂₂ *ᵥ appendVec (x₁ t) (fstVec (N₀ *ᵥ g t)) +
      blockRows2 B₁ B₂ *ᵥ sndVec (N₀ *ᵥ g t)
  rw [blockRows2_mulVec, one_mulVec, zero_mulVec, ← mulVec_mulVec (g t) (blockCols2 A₁₂ B₁),
    blockCols2_mulVec, blockMat2x2_mulVec_appendVec, blockRows2_mulVec, zero_mulVec, zero_add,
    ← appendVec_add, hbot, add_assoc]
/-- **Proposition 2.1(i)** (`Def-Prop:Contr`, `arXiv:2302.05156v2`): `(E, A, B)` is freely
initializable if and only if `rk [E, B] = rk [E, A, B]`. -/
theorem isFreelyInitializable_iff_rank (E A : Matrix (Fin ℓ) (Fin n) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsFreelyInitializable E A B ↔ (blockCols2 E B).rank = (blockCols3 E A B).rank := by
  rw [isFreelyInitializable_iff]; refine ⟨fun h ↦ ?_, fun h x₀ ↦ ?_⟩
  · have hle : (blockCols2 E B).rank ≤ (blockCols3 E A B).rank := by
      change Module.finrank 𝕜 (LinearMap.range (blockCols2 E B).mulVecLin) ≤
        Module.finrank 𝕜 (LinearMap.range (blockCols3 E A B).mulVecLin)
      rw [blockCols3_def, range_blockCols2, range_blockCols2, range_blockCols2, sup_right_comm]
      exact Submodule.finrank_mono le_sup_left
    by_contra hne
    obtain ⟨_, n', _, _, _, _, Q₁, P_proj, hn'_lt, _, _, _, _, hproj⟩ :=
      exists_algebraic_state_reduction (lt_of_le_of_ne hle hne)
    have hnot_surj : ¬ Function.Surjective (Q₁ * P_proj).mulVec := fun hsurj ↦ by
      have hr : (Q₁ * P_proj).rank = n := by
        change Module.finrank 𝕜 (LinearMap.range (Q₁ * P_proj).mulVecLin) = n
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
      have hle' := (Matrix.rank_mul_le_left Q₁ P_proj).trans (Matrix.rank_le_card_width Q₁)
      rw [hr, Fintype.card_fin] at hle'; omega
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n → 𝕜, ∀ y, (Q₁ * P_proj) *ᵥ y ≠ x₀ := by
      simpa [Function.Surjective] using hnot_surj
    obtain ⟨xu, hxu, hcont, hx0⟩ := h x₀
    obtain ⟨_, _, hae⟩ := hproj xu.1 xu.2 hxu
    let g : ℝ → Fin n → 𝕜 := fun t ↦ Q₁ *ᵥ (P_proj *ᵥ xu.1 t) - xu.1 t
    have hg_cont : ContinuousAt g 0 :=
      ((((Q₁ * P_proj).mulVecLin.restrictScalars ℝ).toContinuousLinearMap.continuous.continuousAt
        ).comp hcont).sub hcont |>.congr (Eventually.of_forall fun t ↦ by simp [g, mulVec_mulVec])
    have h0 := eq_zero_of_continuousAt_of_ae_eq_zero hg_cont
      (hae.mono fun _ ht ↦ sub_eq_zero.mpr ht)
    exact hx₀ x₀ (by simpa [g, hx0, mulVec_mulVec, sub_eq_zero] using h0)
  · obtain ⟨K, F, rfl⟩ := exists_add_eq_of_blockCols2_rank_eq h
    obtain ⟨x, hx_cont, hx0, hderiv⟩ := exists_ode_solution K (f := fun _ ↦ 0) continuous_const 0 x₀
    refine ⟨(x, fun t ↦ -(F *ᵥ x t)), ?_, hx_cont.continuousAt, hx0⟩
    refine mem_daeBehavior_of_continuous_hasDerivAt hx_cont
      (((-F).mulVecLin.restrictScalars ℝ).toContinuousLinearMap.continuous.comp hx_cont |>.congr
        fun t ↦ by simp) fun t ↦ ?_
    let eCLM := (E.mulVecLin.restrictScalars ℝ).toContinuousLinearMap
    refine (eCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t)).congr_deriv ?_
    change E *ᵥ (K *ᵥ x t + 0) = (E * K + B * F) *ᵥ x t + B *ᵥ (-(F *ᵥ x t))
    rw [add_zero, add_mulVec, mulVec_neg, ← mulVec_mulVec (x t) E K,
      ← mulVec_mulVec (x t) B F, add_neg_cancel_right]
/-- **Proposition 2.1(ii)** (`Def-Prop:Contr`, `arXiv:2302.05156v2`): `(E, A, B)` is impulse
controllable if and only if `rk [E, A Z, B] = rk [E, A, B]` for every kernel basis matrix `Z`. -/
theorem isImpulseControllable_iff_rank (E A : Matrix (Fin ℓ) (Fin n) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜) : IsImpulseControllable E A B ↔
      ∀ Z : Matrix (Fin n) (Fin (n - E.rank)) 𝕜,
        IsKernelBasisMatrix E Z → (blockCols3 E (A * Z) B).rank = (blockCols3 E A B).rank := by
  refine ⟨fun himp Z hZ ↦ ?_, fun hZ_all ↦ ?_⟩
  · let r := E.rank; let d := ℓ - r; let q := n - r
    obtain ⟨P, P', Q, Q', hPP', hP'P, hQQ', hQ'Q, hPEQ⟩ := exists_rank_normal_form E
    let E₀ : Matrix (Fin (r + d)) (Fin (r + q)) 𝕜 := blockMat2x2 1 0 0 0
    let A₀ := P * A * Q; let B₀ := P * B
    have himp₀ : IsImpulseControllable E₀ A₀ B₀ := by
      have h0 : IsImpulseControllable (P * E * Q) (P * A * Q) (P * B) :=
        isImpulseControllable_of_equiv hPP' hQ'Q hQQ' (0 : Matrix (Fin m) (Fin n) 𝕜) (by
          simpa [← Matrix.mul_assoc, hP'P, Matrix.mul_assoc E, Matrix.mul_assoc A, hQQ'] using himp)
      rwa [hPEQ] at h0
    let A₁₁ : Matrix (Fin r) (Fin r) 𝕜 := blockCols2 1 0 * A₀ * blockRows2 1 0
    let A₁₂ : Matrix (Fin r) (Fin q) 𝕜 := blockCols2 1 0 * A₀ * blockRows2 0 1
    let A₂₁ : Matrix (Fin d) (Fin r) 𝕜 := blockCols2 0 1 * A₀ * blockRows2 1 0
    let A₂₂ : Matrix (Fin d) (Fin q) 𝕜 := blockCols2 0 1 * A₀ * blockRows2 0 1
    let B₁ : Matrix (Fin r) (Fin m) 𝕜 := blockCols2 1 0 * B₀
    let B₂ : Matrix (Fin d) (Fin m) 𝕜 := blockCols2 0 1 * B₀
    have hA₀_eq : A₀ = blockMat2x2 A₁₁ A₁₂ A₂₁ A₂₂ := split_blockMat2x2 A₀
    have hB₀_eq : B₀ = blockRows2 B₁ B₂ := (blockRows2_proj_id B₀).symm
    obtain ⟨hrZ, hr3⟩ := normal_form_impulse_ranks hPP' hP'P hQQ' hPEQ hA₀_eq hB₀_eq
    rw [hrZ Z hZ, hr3]; congr 1
    have hle : (blockCols2 A₂₂ B₂).rank ≤ (blockCols2 (blockCols2 A₂₂ B₂) A₂₁).rank := by
      change Module.finrank 𝕜 (LinearMap.range (blockCols2 A₂₂ B₂).mulVecLin) ≤
        Module.finrank 𝕜 (LinearMap.range (blockCols2 (blockCols2 A₂₂ B₂) A₂₁).mulVecLin)
      rw [range_blockCols2 (blockCols2 A₂₂ B₂) A₂₁]; exact Submodule.finrank_mono le_sup_left
    symm; by_contra hne
    have hn_le : ¬ LinearMap.range A₂₁.mulVecLin ≤ LinearMap.range (blockCols2 A₂₂ B₂).mulVecLin :=
      fun hsub ↦ hne (by
        change Module.finrank 𝕜 (LinearMap.range (blockCols2 (blockCols2 A₂₂ B₂) A₂₁).mulVecLin) = _
        rw [range_blockCols2 (blockCols2 A₂₂ B₂) A₂₁, sup_eq_left.mpr hsub]; rfl)
    obtain ⟨_, ⟨z₁, rfl⟩, hz₁⟩ := Set.not_subset.mp hn_le
    let r_ab := (blockCols2 A₂₂ B₂).rank
    obtain ⟨P_ab, P_ab', Q_ab, Q_ab', _, hP_ab, hQ_ab, _, hPAB⟩ :=
      exists_rank_normal_form (blockCols2 A₂₂ B₂)
    let P_top : Matrix (Fin r_ab) (Fin d) 𝕜 := blockCols2 1 0 * P_ab
    let P_bot : Matrix (Fin (d - r_ab)) (Fin d) 𝕜 := blockCols2 0 1 * P_ab
    have hP_bot_AB : P_bot * blockCols2 A₂₂ B₂ = 0 := by
      calc P_bot * blockCols2 A₂₂ B₂
          = blockCols2 0 1 * (P_ab * blockCols2 A₂₂ B₂ * Q_ab) * Q_ab' := by
              simp [P_bot, Matrix.mul_assoc, hQ_ab]
        _ = 0 := by rw [hPAB]; simp
    have hP_bot_A₂₂ : P_bot * A₂₂ = 0 := by
      ext i j; simpa [mul_blockCols2] using congrFun (congrFun hP_bot_AB i) (Fin.castAdd m j)
    have hP_bot_B₂ : P_bot * B₂ = 0 := by
      ext i j; simpa [mul_blockCols2] using congrFun (congrFun hP_bot_AB i) (Fin.natAdd q j)
    have hP_bot_z₁ : (P_bot * A₂₁) *ᵥ z₁ ≠ 0 := fun h0 ↦ hz₁ ⟨Q_ab *ᵥ appendVec
        (P_top *ᵥ (A₂₁ *ᵥ z₁)) 0, by
      change blockCols2 A₂₂ B₂ *ᵥ _ = A₂₁ *ᵥ z₁
      have hPeq : P_ab *ᵥ (blockCols2 A₂₂ B₂ *ᵥ (Q_ab *ᵥ appendVec (P_top *ᵥ (A₂₁ *ᵥ z₁)) 0)) =
          P_ab *ᵥ (A₂₁ *ᵥ z₁) := by
        rw [mulVec_mulVec _ P_ab, mulVec_mulVec _ _ Q_ab, hPAB, blockMat2x2_mulVec_appendVec]
        simp only [one_mulVec, zero_mulVec, add_zero]
        rw [← blockRows2_proj_id P_ab, blockRows2_mulVec]
        change appendVec (P_top *ᵥ (A₂₁ *ᵥ z₁)) 0 =
          appendVec (P_top *ᵥ (A₂₁ *ᵥ z₁)) (P_bot *ᵥ (A₂₁ *ᵥ z₁))
        rw [mulVec_mulVec z₁ P_bot A₂₁, h0]
      exact mulVec_cancel_left hP_ab hPeq⟩
    obtain ⟨yu, hyu, hy0⟩ := isImpulseControllable_iff.mp himp₀ (appendVec z₁ 0)
    have hE₀_cont := continuous_mulVec_of_mem_daeBehavior hyu
    obtain ⟨_, _, _, hd⟩ := (mem_daeBehavior_iff (x := yu.1) (u := yu.2)).mp hyu
    let M_bot : Matrix (Fin (d - r_ab)) (Fin (r + d)) 𝕜 := P_bot * blockCols2 0 1
    let M_top : Matrix (Fin (d - r_ab)) (Fin (r + d)) 𝕜 := P_bot * A₂₁ * blockCols2 1 0
    let bCLM := (M_bot.mulVecLin.restrictScalars ℝ).toContinuousLinearMap
    have hbE₀ : bCLM ∘ (fun s ↦ E₀ *ᵥ yu.1 s) = fun _ ↦ 0 := funext fun s ↦ by
      change M_bot *ᵥ (E₀ *ᵥ yu.1 s) = 0
      nth_rw 1 [← appendVec_fstVec_sndVec (yu.1 s)]
      simp [M_bot, E₀, mulVec_mulVec]
    have hae0 : ∀ᵐ t ∂volume, M_top *ᵥ (E₀ *ᵥ yu.1 t) = 0 := by
      filter_upwards [hd] with t ht
      have hd1 := (bCLM.hasFDerivAt (x := E₀ *ᵥ yu.1 t)).comp_hasDerivAt t ht
      rw [hbE₀] at hd1
      have hzero := (hasDerivAt_const t (0 : Fin (d - r_ab) → 𝕜)).unique hd1
      change 0 = M_bot *ᵥ (A₀ *ᵥ yu.1 t + B₀ *ᵥ yu.2 t) at hzero
      dsimp only [M_bot] at hzero
      nth_rw 1 [← appendVec_fstVec_sndVec (yu.1 t)] at hzero
      rw [hA₀_eq, hB₀_eq, blockMat2x2_mulVec_appendVec, blockRows2_mulVec, ← appendVec_add,
        ← mulVec_mulVec _ P_bot, blockCols2_mulVec_appendVec, zero_mulVec, one_mulVec, zero_add,
        mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hP_bot_A₂₂,
        hP_bot_B₂, zero_mulVec, zero_mulVec, add_zero, add_zero] at hzero
      simpa [M_top, E₀, mulVec_mulVec, blockMat2x2_mulVec, blockCols2_mulVec] using hzero.symm
    let g_cont := ((M_top.mulVecLin.restrictScalars ℝ
      ).toContinuousLinearMap.continuous.comp hE₀_cont)
    have h0 := eq_zero_of_continuousAt_of_ae_eq_zero (t₀ := 0) g_cont.continuousAt hae0
    change M_top *ᵥ (E₀ *ᵥ yu.1 0) = 0 at h0
    rw [← hy0] at h0
    exact hP_bot_z₁ (by simpa [M_top, E₀, mulVec_mulVec] using h0)
  · obtain ⟨P, P', Q, Q', F, K₁₁, A₁₂, A₂₂, B₁, B₂, _, hP'P, hQQ', hQ'Q, hPEQ, hPAQ, hPB, _⟩ :=
      exists_impulse_reduced_form hZ_all
    refine isImpulseControllable_of_equiv hP'P hQQ' hQ'Q F ?_
    rw [hPEQ, hPAQ, hPB, isImpulseControllable_iff]; intro y₀
    obtain ⟨N₀, hN₀, _⟩ := exists_isKernelBasisMatrix (blockCols2 A₂₂ B₂)
    obtain ⟨x₁, hx₁_cont, hx₁0, hderiv⟩ :=
      exists_ode_solution K₁₁ (f := fun _ ↦ 0) continuous_const 0 (fstVec y₀)
    have htr := normal_form_trajectory K₁₁ A₁₂ A₂₂ B₁ B₂ ((isKernelBasisMatrix_iff _ _).mp hN₀)
      hx₁_cont (continuous_const (y := (0 : Fin _ → 𝕜)))
      (fun t ↦ (hderiv t).congr_deriv (by simp))
    refine ⟨(_, _), htr.2, ?_⟩
    dsimp only; rw [blockMat2x2_mulVec, blockMat2x2_mulVec, fstVec_appendVec, hx₁0]; simp
/-- Existential kernel-basis formulation of **Proposition 2.1(ii)** (`Def-Prop:Contr`). -/
theorem isImpulseControllable_iff_exists_rank (E A : Matrix (Fin ℓ) (Fin n) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜) : IsImpulseControllable E A B ↔
      ∃ Z : Matrix (Fin n) (Fin (n - E.rank)) 𝕜,
        IsKernelBasisMatrix E Z ∧ (blockCols3 E (A * Z) B).rank = (blockCols3 E A B).rank := by
  rw [isImpulseControllable_iff_rank]; obtain ⟨Z₀, hZ₀, _⟩ := exists_isKernelBasisMatrix E
  exact ⟨fun h ↦ ⟨Z₀, hZ₀, h Z₀ hZ₀⟩, fun ⟨Z, hZ, hrk⟩ Z' hZ' ↦ by
    rw [blockCols3_isKernelBasisMatrix_rank_congr E A B hZ' hZ, hrk]⟩
/-- When `(E, A, B)` is impulse controllable, `rk_{𝕜(X)} [X E - A, B] = rk [E, A, B]`. -/
theorem daePencilRatFunc_rank_eq_of_impulse {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} (himp : IsImpulseControllable E A B) :
    (daePencilRatFunc E A B).rank = (blockCols3 E A B).rank := by
  obtain ⟨P, P', Q, _, F, K₁₁, A₁₂, A₂₂, B₁, B₂, _, hP'P, hQQ', _, hPEQ, hPAQ, hPB, hr3⟩ :=
    exists_impulse_reduced_form ((isImpulseControllable_iff_rank E A B).mp himp)
  have hinv := (rank_invariants_equiv E A B hP'P hQQ' F).2.2.2
  rw [hPEQ, hPAQ, hPB] at hinv; rw [← hinv, hr3]
  obtain ⟨N₀, hN₀, hinj₀⟩ := exists_isKernelBasisMatrix (blockCols2 A₂₂ B₂)
  let ψ : 𝕜 →+* RatFunc 𝕜 := (algebraMap 𝕜[X] (RatFunc 𝕜)).comp Polynomial.C
  let Xr : RatFunc 𝕜 := algebraMap 𝕜[X] (RatFunc 𝕜) Polynomial.X
  rw [daePencilRatFunc_eq_blockCols2_map, normal_form_pencil_map_rank ψ Xr K₁₁ A₁₂ A₂₂ B₁ B₂
    ((isKernelBasisMatrix_iff _ _).mp hN₀) hinj₀]
  let C_mat : Matrix (Fin E.rank) (Fin E.rank) (RatFunc 𝕜) := Xr • 1 - K₁₁.map ψ
  have hX : (Polynomial.X : 𝕜[X]) • (1 : RatFunc 𝕜) = Xr := by rw [Algebra.smul_def, mul_one]
  have hchar : C_mat = (algebraMap 𝕜[X] (RatFunc 𝕜)).mapMatrix K₁₁.charmatrix := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [C_mat, ψ, Xr, hX]
    · simp [C_mat, hij, ψ]
  have hdet_ne : C_mat.det ≠ 0 := by
    rw [hchar, ← (algebraMap 𝕜[X] (RatFunc 𝕜)).map_det]
    exact fun h0 ↦ (Matrix.charpoly_monic K₁₁).ne_zero
      (IsFractionRing.injective 𝕜[X] (RatFunc 𝕜) (by rwa [map_zero]))
  have hr_one : C_mat.rank = E.rank := by
    simpa using rank_mul_right_of_inv (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne))
      (1 : Matrix (Fin E.rank) (Fin E.rank) (RatFunc 𝕜))
  congr 1; refine le_antisymm ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin _)) ?_
  let R₀ : Matrix (Fin (E.rank + (n - E.rank + m - (blockCols2 A₂₂ B₂).rank)))
      (Fin E.rank) (RatFunc 𝕜) := blockRows2 1 0
  have hmul : blockCols2 C_mat ((blockCols2 A₁₂ B₁ * N₀).map ψ) * R₀ = C_mat := by simp [R₀]
  have hle := Matrix.rank_mul_le_left (blockCols2 C_mat ((blockCols2 A₁₂ B₁ * N₀).map ψ)) R₀
  rw [hmul, hr_one] at hle; exact hle
/-- When `(E, A, B)` is freely initializable, `rk_{𝕜(X)} [X E - A, B] = rk [E, A, B]`. -/
theorem daePencilRatFunc_rank_eq_of_freelyInitializable {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} (hfi : IsFreelyInitializable E A B) :
    (daePencilRatFunc E A B).rank = (blockCols3 E A B).rank :=
  daePencilRatFunc_rank_eq_of_impulse (isImpulseControllable_iff.mpr fun x₀ ↦ by
    obtain ⟨xu, hxu, _, hx0⟩ := isFreelyInitializable_iff.mp hfi x₀; exact ⟨xu, hxu, by rw [hx0]⟩)
private lemma hautus_of_isStronglyControllable {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} (hstr : IsStronglyControllable E A B) (z : ℂ) :
    (daePencilComplex E A B z).rank = (blockCols3 E A B).rank := by
  have hle := daePencilComplex_rank_le_blockCols3 E A B z; by_contra hne
  obtain ⟨w, j, hw, hj⟩ :=
    exists_left_nullvector_of_daePencilComplex_rank_lt (lt_of_le_of_ne hle hne)
  obtain ⟨T, _, hT⟩ := isStronglyControllable_iff.mp hstr
  obtain ⟨xu, hxu, hx0, hxT⟩ := hT 0 (Pi.single j 1)
  have hexp := daePencilComplex_dotProduct_mulVec_eq_exp_mul hw hxu T
  rw [hx0, mulVec_zero, hxT, show (fun i : Fin ℓ ↦ rclikeToComplex 𝕜 ((0 : Fin ℓ → 𝕜) i)) = 0 by
    ext; simp, dotProduct_zero, mul_zero] at hexp
  exact hj hexp
private lemma isControllable_of_normal_form_pbh {r d q k : ℕ} (K₁₁ : Matrix (Fin r) (Fin r) 𝕜)
    (A₁₂ : Matrix (Fin r) (Fin q) 𝕜) (A₂₂ : Matrix (Fin d) (Fin q) 𝕜)
    (B₁ : Matrix (Fin r) (Fin m) 𝕜) (B₂ : Matrix (Fin d) (Fin m) 𝕜)
    {N₀ : Matrix (Fin (q + m)) (Fin k) 𝕜}
    (hN₀_ker : LinearMap.range N₀.mulVecLin = LinearMap.ker (blockCols2 A₂₂ B₂).mulVecLin)
    (hinj₀ : Function.Injective N₀.mulVecLin)
    (hz : ∀ z : ℂ, (daePencilComplex
      (blockMat2x2 (1 : Matrix (Fin r) (Fin r) 𝕜) 0 0 (0 : Matrix (Fin d) (Fin q) 𝕜))
      (blockMat2x2 K₁₁ A₁₂ 0 A₂₂) (blockRows2 B₁ B₂) z).rank = r + (blockCols2 A₂₂ B₂).rank) :
    Matrix.IsControllable K₁₁ (blockCols2 A₁₂ B₁ * N₀) := by
  rw [← daePencilComplex_one_rank_iff_isControllable]; intro z
  have h1 := hz z
  have h2 := normal_form_pencil_map_rank (rclikeToComplex 𝕜) z K₁₁ A₁₂ A₂₂ B₁ B₂ hN₀_ker hinj₀
  have hone : (1 : Matrix (Fin r) (Fin r) 𝕜).map (rclikeToComplex 𝕜) = 1 := by
    ext; simp [Matrix.one_apply]
  simp only [daePencilComplex_def, hone] at h1 h2 ⊢; omega
/-- **Proposition 2.1(v)** (`Def-Prop:Contr`, `arXiv:2302.05156v2`): `(E, A, B)` is strongly
controllable if and only if `rk [E, A Z, B] = rk [E, A, B]` for every kernel basis matrix `Z` and
`rk [z E - A, B] = rk [E, A, B]` for all `z ∈ ℂ`. -/
theorem isStronglyControllable_iff_rank (E A : Matrix (Fin ℓ) (Fin n) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜) : IsStronglyControllable E A B ↔
      (∀ Z : Matrix (Fin n) (Fin (n - E.rank)) 𝕜,
        IsKernelBasisMatrix E Z → (blockCols3 E (A * Z) B).rank = (blockCols3 E A B).rank) ∧
      ∀ z : ℂ, (daePencilComplex E A B z).rank = (blockCols3 E A B).rank := by
  refine ⟨fun h ↦ ⟨(isImpulseControllable_iff_rank E A B).mp (isImpulseControllable_iff.mpr
    fun x₀ ↦ by
      obtain ⟨_, _, hT⟩ := isStronglyControllable_iff.mp h
      obtain ⟨xu, hxu, hx0, _⟩ := hT x₀ 0; exact ⟨xu, hxu, hx0.symm⟩),
    hautus_of_isStronglyControllable h⟩, fun ⟨hZ_all, hpbh⟩ ↦ ?_⟩
  obtain ⟨P, P', Q, Q', F, K₁₁, A₁₂, A₂₂, B₁, B₂, _, hP'P, hQQ', hQ'Q, hPEQ, hPAQ, hPB, hr3⟩ :=
    exists_impulse_reduced_form hZ_all
  refine isStronglyControllable_of_equiv hP'P hQQ' hQ'Q F ?_
  rw [hPEQ, hPAQ, hPB, isStronglyControllable_iff]
  obtain ⟨N₀, hN₀, hinj₀⟩ := exists_isKernelBasisMatrix (blockCols2 A₂₂ B₂)
  have hN₀_ker := (isKernelBasisMatrix_iff _ _).mp hN₀
  have hctrl := isControllable_of_normal_form_pbh K₁₁ A₁₂ A₂₂ B₁ B₂ hN₀_ker hinj₀ fun z ↦ by
    have hinv := (rank_invariants_equiv E A B hP'P hQQ' F).2.2.1 z
    rwa [hPEQ, hPAQ, hPB, hpbh z, hr3] at hinv
  refine ⟨1, zero_lt_one, fun y₀ y_T ↦ ?_⟩
  obtain ⟨x₁, g, hx₁_cont, hg_cont, hx₁0, hx₁1, _, _, hderiv⟩ :=
    exists_ode_steering hctrl zero_lt_one (fstVec y₀) (fstVec y_T) 0 0
  obtain ⟨_, hbeh⟩ := normal_form_trajectory K₁₁ A₁₂ A₂₂ B₁ B₂ hN₀_ker hx₁_cont hg_cont hderiv
  refine ⟨(_, _), hbeh, ?_, ?_⟩
  · dsimp only; rw [blockMat2x2_mulVec, blockMat2x2_mulVec, fstVec_appendVec, hx₁0]; simp
  · dsimp only; rw [blockMat2x2_mulVec, blockMat2x2_mulVec, fstVec_appendVec, hx₁1]; simp
/-- Existential kernel-basis formulation of **Proposition 2.1(v)** (`Def-Prop:Contr`). -/
theorem isStronglyControllable_iff_exists_rank (E A : Matrix (Fin ℓ) (Fin n) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜) : IsStronglyControllable E A B ↔
      (∃ Z : Matrix (Fin n) (Fin (n - E.rank)) 𝕜,
        IsKernelBasisMatrix E Z ∧ (blockCols3 E (A * Z) B).rank = (blockCols3 E A B).rank) ∧
      ∀ z : ℂ, (daePencilComplex E A B z).rank = (blockCols3 E A B).rank := by
  rw [isStronglyControllable_iff_rank, ← isImpulseControllable_iff_rank,
    isImpulseControllable_iff_exists_rank]
/-- **Proposition 2.1(iv)** (`Def-Prop:Contr`, `arXiv:2302.05156v2`): `(E, A, B)` is completely
controllable if and only if `rk [E, B] = rk [E, A, B]` and `rk [z E - A, B] = rk [E, A, B]` for
all `z ∈ ℂ`. -/
theorem isCompletelyControllable_iff_rank (E A : Matrix (Fin ℓ) (Fin n) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜) : IsCompletelyControllable E A B ↔
      (blockCols2 E B).rank = (blockCols3 E A B).rank ∧
      ∀ z : ℂ, (daePencilComplex E A B z).rank = (blockCols3 E A B).rank := by
  refine ⟨fun h ↦ ⟨(isFreelyInitializable_iff_rank E A B).mp (isFreelyInitializable_iff.mpr
    fun x₀ ↦ by
      obtain ⟨_, _, hT⟩ := isCompletelyControllable_iff.mp h
      obtain ⟨xu, hxu, hc0, _, hx0, _⟩ := hT x₀ 0; exact ⟨xu, hxu, hc0, hx0⟩),
    hautus_of_isStronglyControllable (isStronglyControllable_iff.mpr <| by
      obtain ⟨T, hT_pos, hT⟩ := isCompletelyControllable_iff.mp h
      refine ⟨T, hT_pos, fun x₀ x_T ↦ ?_⟩
      obtain ⟨xu, hxu, _, _, hx0, hxT⟩ := hT x₀ x_T
      exact ⟨xu, hxu, by rw [hx0], by rw [hxT]⟩)⟩, fun ⟨hrkEB, hpbh⟩ ↦ ?_⟩
  let r := E.rank; let d := ℓ - r; let q := n - r
  obtain ⟨K₀, F₀, hA_fb⟩ := exists_add_eq_of_blockCols2_rank_eq hrkEB
  obtain ⟨P, P', Q, Q', _, hP'P, hQQ', hQ'Q, hPEQ⟩ := exists_rank_normal_form E
  let E₀ : Matrix (Fin (r + d)) (Fin (r + q)) 𝕜 := blockMat2x2 1 0 0 0
  let B₁ : Matrix (Fin r) (Fin m) 𝕜 := blockCols2 1 0 * (P * B)
  let B₂ : Matrix (Fin d) (Fin m) 𝕜 := blockCols2 0 1 * (P * B)
  have hPB : P * B = blockRows2 B₁ B₂ := (blockRows2_proj_id (P * B)).symm
  let K₁₁ : Matrix (Fin r) (Fin r) 𝕜 := blockCols2 1 0 * (E₀ * (Q' * K₀ * Q)) * blockRows2 1 0
  let K₁₂ : Matrix (Fin r) (Fin q) 𝕜 := blockCols2 1 0 * (E₀ * (Q' * K₀ * Q)) * blockRows2 0 1
  have hPAQ : P * A * Q + P * B * (-(F₀ * Q)) = blockMat2x2 K₁₁ K₁₂ 0 0 := by
    have heq1 : P * A * Q + P * B * (-(F₀ * Q)) = E₀ * (Q' * K₀ * Q) := by
      rw [hA_fb, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
        show P * (B * F₀) * Q = P * B * (F₀ * Q) by simp [Matrix.mul_assoc],
        add_neg_cancel_right]; dsimp only [E₀]; rw [← hPEQ]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q Q', hQQ', Matrix.one_mul]
    rw [heq1]
    have hbot : blockCols2 (0 : Matrix (Fin d) (Fin r) 𝕜) (1 : Matrix (Fin d) (Fin d) 𝕜) *
        (E₀ * (Q' * K₀ * Q)) = 0 := by rw [← Matrix.mul_assoc]; simp [E₀]
    simpa [K₁₁, K₁₂, hbot] using split_blockMat2x2 (E₀ * (Q' * K₀ * Q))
  refine isCompletelyControllable_of_equiv hP'P hQQ' hQ'Q (-(F₀ * Q)) ?_
  rw [hPEQ, hPAQ, hPB, isCompletelyControllable_iff]
  let ZB := blockCols2 (0 : Matrix (Fin d) (Fin q) 𝕜) B₂
  obtain ⟨N₀, hN₀, hinj₀⟩ := exists_isKernelBasisMatrix ZB
  have hN₀_ker := (isKernelBasisMatrix_iff _ _).mp hN₀
  have hctrl := isControllable_of_normal_form_pbh K₁₁ K₁₂ 0 B₁ B₂ hN₀_ker hinj₀ fun z ↦ by
    have hinv := rank_invariants_equiv E A B hP'P hQQ' (-(F₀ * Q))
    have h1 := hinv.2.2.1 z
    rw [hPEQ, hPAQ, hPB, hpbh z, ← hrkEB, ← hinv.1, hPEQ, hPB] at h1; rw [h1]
    change Module.finrank 𝕜 (LinearMap.range (blockCols2 E₀ _).mulVecLin) = _
    rw [range_blockCols2, finrank_range_diag_one_sup]; congr 1
    refine congrArg (fun W : Submodule 𝕜 (Fin d → 𝕜) ↦ Module.finrank 𝕜 W) ?_
    rw [range_blockCols2, show LinearMap.range (0 : Matrix (Fin d) (Fin q) 𝕜).mulVecLin = ⊥ by
      ext v; simp, bot_sup_eq]
  refine ⟨1, zero_lt_one, fun y₀ y_T ↦ ?_⟩
  have hmem_ker (w : Fin q → 𝕜) : ∃ c, N₀ *ᵥ c = appendVec w (0 : Fin m → 𝕜) :=
    LinearMap.mem_range.mp (by rw [hN₀_ker]; change ZB *ᵥ appendVec w 0 = 0; simp [ZB])
  obtain ⟨g₀, hg₀⟩ := hmem_ker (sndVec y₀); obtain ⟨g_T, hg_T⟩ := hmem_ker (sndVec y_T)
  obtain ⟨x₁, g, hx₁_cont, hg_cont, hx₁0, hx₁1, hg0, hg1, hderiv⟩ :=
    exists_ode_steering hctrl zero_lt_one (fstVec y₀) (fstVec y_T) g₀ g_T
  obtain ⟨hy_cont, hbeh⟩ :=
    normal_form_trajectory K₁₁ K₁₂ 0 B₁ B₂ hN₀_ker hx₁_cont hg_cont hderiv
  exact ⟨(_, _), hbeh, hy_cont.continuousAt, hy_cont.continuousAt,
    by dsimp only; rw [hx₁0, hg0, hg₀, fstVec_appendVec, appendVec_fstVec_sndVec],
    by dsimp only; rw [hx₁1, hg1, hg_T, fstVec_appendVec, appendVec_fstVec_sndVec]⟩
private lemma isBehaviourallyControllable_iff_rank_aux :
    ∀ n : ℕ, ∀ {ℓ m : ℕ} (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜),
      IsBehaviourallyControllable E A B ↔
        ∀ z : ℂ, (daePencilComplex E A B z).rank = (daePencilRatFunc E A B).rank :=
  fun n ↦ Nat.strongRecOn (motive := fun k ↦ ∀ {ℓ m : ℕ} (E A : Matrix (Fin ℓ) (Fin k) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜), IsBehaviourallyControllable E A B ↔
      ∀ z : ℂ, (daePencilComplex E A B z).rank = (daePencilRatFunc E A B).rank) n
    fun n ih {ℓ m} E A B ↦ by
      have hle : (blockCols2 E B).rank ≤ (blockCols3 E A B).rank := by
        change Module.finrank 𝕜 (LinearMap.range (blockCols2 E B).mulVecLin) ≤
          Module.finrank 𝕜 (LinearMap.range (blockCols3 E A B).mulVecLin)
        rw [blockCols3_def, range_blockCols2, range_blockCols2, range_blockCols2, sup_right_comm]
        exact Submodule.finrank_mono le_sup_left
      rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨_, n', r₂, E', A', B', Q₁, P_proj, hn'_lt, hPQ₁, hpC, hpR, hlift, hproj⟩ :=
          exists_algebraic_state_reduction hlt
        have hbeh_iff :
            IsBehaviourallyControllable E A B ↔ IsBehaviourallyControllable E' A' B' := by
          rw [isBehaviourallyControllable_iff, isBehaviourallyControllable_iff]
          refine ⟨fun hbeh yu₁ hyu₁ yu₂ hyu₂ ↦ ?_, fun hbeh' xu₁ hxu₁ xu₂ hxu₂ ↦ ?_⟩
          · obtain ⟨T, hT, xu, hxu, h0, hT_gt⟩ :=
              hbeh _ (hlift yu₁.1 yu₁.2 hyu₁) _ (hlift yu₂.1 yu₂.2 hyu₂)
            exact ⟨T, hT, (fun t ↦ P_proj *ᵥ xu.1 t, xu.2), (hproj xu.1 xu.2 hxu).1,
              fun t ht ↦ ⟨by dsimp only; rw [(h0 t ht).1, mulVec_mulVec, hPQ₁, one_mulVec],
                (h0 t ht).2⟩,
              fun t ht ↦ ⟨by dsimp only; rw [(hT_gt t ht).1, mulVec_mulVec, hPQ₁, one_mulVec],
                (hT_gt t ht).2⟩⟩
          · obtain ⟨T, hT, yu, hyu, h0, hT_gt⟩ := hbeh' _ (hproj xu₁.1 xu₁.2 hxu₁).1 _
              (hproj xu₂.1 xu₂.2 hxu₂).1
            let xu_mid := (fun t ↦ Q₁ *ᵥ yu.1 t, yu.2)
            have hmid : xu_mid ∈ daeBehavior E A B := hlift yu.1 yu.2 hyu
            have hm0 : E *ᵥ xu₁.1 0 = E *ᵥ xu_mid.1 0 :=
              eq_of_continuousAt_of_lt (continuous_mulVec_of_mem_daeBehavior hxu₁).continuousAt
                (continuous_mulVec_of_mem_daeBehavior hmid).continuousAt fun t ht ↦ by
                dsimp only [xu_mid]; rw [(h0 t ht).1, (hproj xu₁.1 xu₁.2 hxu₁).2.1 t]
            have hmT : E *ᵥ xu_mid.1 T = E *ᵥ xu₂.1 T :=
              eq_of_continuousAt_of_gt (continuous_mulVec_of_mem_daeBehavior hmid).continuousAt
                (continuous_mulVec_of_mem_daeBehavior hxu₂).continuousAt fun t ht ↦ by
                dsimp only [xu_mid]; rw [(hT_gt t ht).1, (hproj xu₂.1 xu₂.2 hxu₂).2.1 t]
            exact ⟨T, hT, daeBehavior_piecewise_Ioo hT hxu₁ hmid hxu₂ hm0 hmT⟩
        rw [hbeh_iff, ih n' hn'_lt E' A' B']
        exact forall_congr' fun z ↦ by rw [hpC z, hpR, Nat.add_right_cancel_iff]
      · have hfi : IsFreelyInitializable E A B := (isFreelyInitializable_iff_rank E A B).mpr heq
        simp_rw [daePencilRatFunc_rank_eq_of_freelyInitializable hfi]
        rw [isBehaviourallyControllable_iff]
        refine ⟨fun hbeh z ↦ ?_, fun hpbh xu₁ hxu₁ xu₂ hxu₂ ↦ ?_⟩
        · have hle_z := daePencilComplex_rank_le_blockCols3 E A B z; by_contra hne
          obtain ⟨w, j, hw, hj⟩ :=
            exists_left_nullvector_of_daePencilComplex_rank_lt (lt_of_le_of_ne hle_z hne)
          obtain ⟨xu₂, hxu₂, _, hx₂0⟩ := isFreelyInitializable_iff.mp hfi (Pi.single j 1)
          have h0_mem : ((fun _ : ℝ ↦ (0 : Fin n → 𝕜)), (fun _ : ℝ ↦ (0 : Fin m → 𝕜))) ∈
              daeBehavior E A B :=
            mem_daeBehavior_of_continuous_hasDerivAt continuous_const continuous_const fun t ↦ by
              simpa using hasDerivAt_const t (0 : Fin ℓ → 𝕜)
          obtain ⟨T, _, xu, hxu, h0, hT_gt⟩ := hbeh _ h0_mem xu₂ hxu₂
          have hm0 : E *ᵥ xu.1 0 = 0 :=
            eq_of_continuousAt_of_lt (continuous_mulVec_of_mem_daeBehavior hxu).continuousAt
              continuousAt_const fun t ht ↦ by rw [(h0 t ht).1, mulVec_zero]
          have hmT : E *ᵥ xu.1 T = E *ᵥ xu₂.1 T :=
            eq_of_continuousAt_of_gt (continuous_mulVec_of_mem_daeBehavior hxu).continuousAt
              (continuous_mulVec_of_mem_daeBehavior hxu₂).continuousAt fun t ht ↦ by
              rw [(hT_gt t ht).1]
          have hexp1 := daePencilComplex_dotProduct_mulVec_eq_exp_mul hw hxu T
          have hexp2 := daePencilComplex_dotProduct_mulVec_eq_exp_mul hw hxu₂ T
          rw [hm0, hmT, show (fun i : Fin ℓ ↦ rclikeToComplex 𝕜 ((0 : Fin ℓ → 𝕜) i)) = 0 by
            ext; simp, dotProduct_zero, mul_zero] at hexp1
          rw [hexp1, hx₂0] at hexp2
          exact (mul_ne_zero (Complex.exp_ne_zero _) hj) hexp2.symm
        · obtain ⟨T, hT, hsteer⟩ := isCompletelyControllable_iff.mp
            ((isCompletelyControllable_iff_rank E A B).mpr ⟨heq, hpbh⟩)
          obtain ⟨xu_mid, hmid, _, _, hx0, hxT⟩ := hsteer (xu₁.1 0) (xu₂.1 T)
          exact ⟨T, hT, daeBehavior_piecewise_Ioo hT hxu₁ hmid hxu₂ (by rw [hx0]) (by rw [hxT])⟩
/-- **Proposition 2.1(iii)** (`Def-Prop:Contr`, `arXiv:2302.05156v2`): `(E, A, B)` is behaviourally
controllable if and only if `rk [z E - A, B] = rk_{𝕜(X)} [X E - A, B]` for all `z ∈ ℂ`. -/
theorem isBehaviourallyControllable_iff_rank (E A : Matrix (Fin ℓ) (Fin n) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜) : IsBehaviourallyControllable E A B ↔
      ∀ z : ℂ, (daePencilComplex E A B z).rank = (daePencilRatFunc E A B).rank :=
  isBehaviourallyControllable_iff_rank_aux n E A B
/-- Complete controllability is equivalent to free initializability and behavioural
controllability (`arXiv:2302.05156v2`, Proposition 2.1). -/
theorem isCompletelyControllable_iff_freelyInitializable_and_behaviourallyControllable
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsCompletelyControllable E A B ↔
      IsFreelyInitializable E A B ∧ IsBehaviourallyControllable E A B := by
  refine ⟨fun h ↦ ?_, fun ⟨hfi, hbeh⟩ ↦ ?_⟩
  · have hfi := (isFreelyInitializable_iff_rank E A B).mpr
      ((isCompletelyControllable_iff_rank E A B).mp h).1
    refine ⟨hfi, (isBehaviourallyControllable_iff_rank E A B).mpr fun z ↦ ?_⟩
    rw [daePencilRatFunc_rank_eq_of_freelyInitializable hfi]
    exact ((isCompletelyControllable_iff_rank E A B).mp h).2 z
  · rw [isCompletelyControllable_iff_rank]
    refine ⟨(isFreelyInitializable_iff_rank E A B).mp hfi, fun z ↦ ?_⟩
    rw [((isBehaviourallyControllable_iff_rank E A B).mp hbeh) z,
      daePencilRatFunc_rank_eq_of_freelyInitializable hfi]
/-- Strong controllability is equivalent to impulse controllability and behavioural
controllability (`arXiv:2302.05156v2`, Proposition 2.1). -/
theorem isStronglyControllable_iff_impulseControllable_and_behaviourallyControllable
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    IsStronglyControllable E A B ↔
      IsImpulseControllable E A B ∧ IsBehaviourallyControllable E A B := by
  refine ⟨fun h ↦ ?_, fun ⟨himp, hbeh⟩ ↦ ?_⟩
  · have himp := (isImpulseControllable_iff_rank E A B).mpr
      ((isStronglyControllable_iff_rank E A B).mp h).1
    refine ⟨himp, (isBehaviourallyControllable_iff_rank E A B).mpr fun z ↦ ?_⟩
    rw [daePencilRatFunc_rank_eq_of_impulse himp]
    exact ((isStronglyControllable_iff_rank E A B).mp h).2 z
  · rw [isStronglyControllable_iff_rank]
    refine ⟨(isImpulseControllable_iff_rank E A B).mp himp, fun z ↦ ?_⟩
    rw [((isBehaviourallyControllable_iff_rank E A B).mp hbeh) z,
      daePencilRatFunc_rank_eq_of_impulse himp]
end Prop21
/-- `S_{completely controllable} = S_{freely initializable} ∩ S_{behaviourally controllable}`. -/
theorem controllableSet_complete_eq_inter (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    controllableSet 𝕜 ℓ n m .complete =
      controllableSet 𝕜 ℓ n m .freelyInitializable ∩ controllableSet 𝕜 ℓ n m .behavioural := by
  ext S; simp only [mem_controllableSet_iff, Set.mem_inter_iff, isDAEControllable_complete,
    isDAEControllable_freelyInitializable, isDAEControllable_behavioural,
    isCompletelyControllable_iff_freelyInitializable_and_behaviourallyControllable]
/-- `S_{strongly controllable} = S_{impulse controllable} ∩ S_{behaviourally controllable}`. -/
theorem controllableSet_strong_eq_inter (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    controllableSet 𝕜 ℓ n m .strong =
      controllableSet 𝕜 ℓ n m .impulse ∩ controllableSet 𝕜 ℓ n m .behavioural := by
  ext S; simp only [mem_controllableSet_iff, Set.mem_inter_iff, isDAEControllable_strong,
    isDAEControllable_impulse, isDAEControllable_behavioural,
    isStronglyControllable_iff_impulseControllable_and_behaviourallyControllable]
/-- Conservative port-Hamiltonian complete controllability intersection (`eq:Hcontr`). -/
theorem controllableSetH_complete_eq_inter (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    controllableSetH 𝕜 ℓ n m .complete =
      controllableSetH 𝕜 ℓ n m .freelyInitializable ∩ controllableSetH 𝕜 ℓ n m .behavioural := by
  ext S; simp only [mem_controllableSetH_iff, Set.mem_inter_iff, isDAEControllable_complete,
    isDAEControllable_freelyInitializable, isDAEControllable_behavioural,
    isCompletelyControllable_iff_freelyInitializable_and_behaviourallyControllable]; tauto
/-- Conservative port-Hamiltonian strong controllability intersection (`eq:Hcontr`). -/
theorem controllableSetH_strong_eq_inter (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    controllableSetH 𝕜 ℓ n m .strong =
      controllableSetH 𝕜 ℓ n m .impulse ∩ controllableSetH 𝕜 ℓ n m .behavioural := by
  ext S; simp only [mem_controllableSetH_iff, Set.mem_inter_iff, isDAEControllable_strong,
    isDAEControllable_impulse, isDAEControllable_behavioural,
    isStronglyControllable_iff_impulseControllable_and_behaviourallyControllable]; tauto
/-- Semi-dissipative port-Hamiltonian complete controllability intersection (`eq:dHcontr`). -/
theorem controllableSetSDH_complete_eq_inter (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    controllableSetSDH 𝕜 ℓ n m .complete =
      controllableSetSDH 𝕜 ℓ n m .freelyInitializable ∩
        controllableSetSDH 𝕜 ℓ n m .behavioural := by
  ext S; simp only [mem_controllableSetSDH_iff, Set.mem_inter_iff, isDAEControllable_complete,
    isDAEControllable_freelyInitializable, isDAEControllable_behavioural,
    isCompletelyControllable_iff_freelyInitializable_and_behaviourallyControllable]; tauto
/-- Semi-dissipative port-Hamiltonian strong controllability intersection (`eq:dHcontr`). -/
theorem controllableSetSDH_strong_eq_inter (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    controllableSetSDH 𝕜 ℓ n m .strong =
      controllableSetSDH 𝕜 ℓ n m .impulse ∩ controllableSetSDH 𝕜 ℓ n m .behavioural := by
  ext S; simp only [mem_controllableSetSDH_iff, Set.mem_inter_iff, isDAEControllable_strong,
    isDAEControllable_impulse, isDAEControllable_behavioural,
    isStronglyControllable_iff_impulseControllable_and_behaviourallyControllable]; tauto
/-- Dissipative port-Hamiltonian complete controllability intersection (`eq:dHcontr`). -/
theorem controllableSetDH_complete_eq_inter (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    controllableSetDH 𝕜 ℓ n m .complete =
      controllableSetDH 𝕜 ℓ n m .freelyInitializable ∩ controllableSetDH 𝕜 ℓ n m .behavioural := by
  ext S; simp only [mem_controllableSetDH_iff, Set.mem_inter_iff, isDAEControllable_complete,
    isDAEControllable_freelyInitializable, isDAEControllable_behavioural,
    isCompletelyControllable_iff_freelyInitializable_and_behaviourallyControllable]; tauto
/-- Dissipative port-Hamiltonian strong controllability intersection (`eq:dHcontr`). -/
theorem controllableSetDH_strong_eq_inter (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    controllableSetDH 𝕜 ℓ n m .strong =
      controllableSetDH 𝕜 ℓ n m .impulse ∩ controllableSetDH 𝕜 ℓ n m .behavioural := by
  ext S; simp only [mem_controllableSetDH_iff, Set.mem_inter_iff, isDAEControllable_strong,
    isDAEControllable_impulse, isDAEControllable_behavioural,
    isStronglyControllable_iff_impulseControllable_and_behaviourallyControllable]; tauto
end Papers.arxiv_2302_05156
