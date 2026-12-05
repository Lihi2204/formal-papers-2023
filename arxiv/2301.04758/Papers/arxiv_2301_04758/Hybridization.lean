module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04758.BlockSolvers

/-!
# Saddle-Point Hybridization and $3 \times 3$ Static Condensation for Mixed VEF

This module formalizes the saddle-point variational theory of hybridized radiation diffusion,
strong normal continuity from weak Lagrange-multiplier constraints, exact $3 \times 3$ block
Gaussian elimination (static condensation) without assuming nonsingularity of $\mathbf{M}_a$, and
symmetric positive (semi)definiteness of the reduced hybridized diffusion operator from Samuel
Olivier and Terry S. Haut, *High-Order Mixed Finite Element Variable Eddington Factor Methods*
(`arXiv:2301.04758`).

## Main declarations

* **Variational hybridization**: `Papers.arxiv_2301_04758.compEnergy`,
  `Papers.arxiv_2301_04758.mixedLagrangian`, `Papers.arxiv_2301_04758.hybridLagrangian`,
  `Papers.arxiv_2301_04758.isSaddlePoint_mixedLagrangian_iff`,
  `Papers.arxiv_2301_04758.isSaddlePoint_hybridLagrangian_iff`,
  `Papers.arxiv_2301_04758.tendsto_hybridLagrangian_smul_atTop`,
  `Papers.arxiv_2301_04758.tendsto_hybridLagrangian_jump_atTop`,
  `Papers.arxiv_2301_04758.forall_bilin_eq_zero_iff_eq_zero`,
  `Papers.arxiv_2301_04758.jumpMap_eq_zero_of_weak_continuity`,
  `Papers.arxiv_2301_04758.unhybridized_of_hybrid_diffusion`.
* **Static condensation & SPD of reduced diffusion operator**:
  `Papers.arxiv_2301_04758.hybridVEFMatrix`, `Papers.arxiv_2301_04758.localInvW`,
  `Papers.arxiv_2301_04758.localInvX`, `Papers.arxiv_2301_04758.localInvY`,
  `Papers.arxiv_2301_04758.localInvZ`, `Papers.arxiv_2301_04758.localInvBlock`,
  `Papers.arxiv_2301_04758.vefBlockMatrix_mul_localInvBlock`,
  `Papers.arxiv_2301_04758.localInvBlock_mul_vefBlockMatrix`,
  `Papers.arxiv_2301_04758.vefBlockMatrix_inv_eq_localInvBlock`,
  `Papers.arxiv_2301_04758.hybridReducedOp`, `Papers.arxiv_2301_04758.hybridReducedRhs`,
  `Papers.arxiv_2301_04758.hybridUpperTriMatrix`,
  `Papers.arxiv_2301_04758.hybridVEFMatrix_mulVec_iff_upperTri`,
  `Papers.arxiv_2301_04758.hybridUpperTriMatrix_mulVec_iff_condensed`,
  `Papers.arxiv_2301_04758.hybridVEFMatrix_mulVec_iff_condensed`,
  `Papers.arxiv_2301_04758.vefSchurComplement_neg_transpose`,
  `Papers.arxiv_2301_04758.posDef_vefSchurComplement_of_hasFullRowRank`,
  `Papers.arxiv_2301_04758.posDef_vefSchurComplement_of_posDef`,
  `Papers.arxiv_2301_04758.posSemidef_localInvW_diffusion`,
  `Papers.arxiv_2301_04758.posSemidef_hybridReducedOp_diffusion`,
  `Papers.arxiv_2301_04758.posDef_localInvW_diffusion`,
  `Papers.arxiv_2301_04758.posDef_hybridReducedOp_diffusion`,
  `Papers.arxiv_2301_04758.exists_hybridVEF_zero_absorption_witness`.

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  *  (lines 787–1107): , ,
    , , ,
    , , ,
    , , .

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix

namespace Papers.arxiv_2301_04758

private lemma mul_inv_of_isUnit' {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)

private lemma inv_mul_of_isUnit' {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)

private lemma sum_elim_eq_iff' {n m α : Type*} {a₁ b₁ : n → α} {a₂ b₂ : m → α} :
    Sum.elim a₁ a₂ = Sum.elim b₁ b₂ ↔ a₁ = b₁ ∧ a₂ = b₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

private lemma eq_zero_of_forall_add_sq_nonneg {r c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * r + (1 / 2 : ℝ) * t ^ 2 * c) : r = 0 := by
  by_contra hr; let d : ℝ := |c| + 1; have hd : 0 < d := by positivity
  have hc_lt : (1 / 2 : ℝ) * c - d < 0 := by dsimp only [d]; linarith [le_abs_self c, abs_nonneg c]
  have hval := h (-r / d)
  have hrew : (-r / d) * r + (1 / 2 : ℝ) * (-r / d) ^ 2 * c =
      (r / d) ^ 2 * ((1 / 2 : ℝ) * c - d) := by field_simp [hd.ne']; ring
  rw [hrew] at hval
  linarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (div_ne_zero hr hd.ne')) hc_lt]

/-! ### 1. Saddle-Point Variational Theory for Radiation Diffusion & Hybridization -/

section VariationalHybridization
variable {V E Λ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup Λ] [Module ℝ Λ]

section VariationalDefs
variable (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (m_a : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (d : E →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : E →ₗ[ℝ] ℝ) (c : Λ →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- Complementary energy functional `I(J) = (1 / 2) * a J J` for radiation diffusion. -/
noncomputable def compEnergy (J : V) : ℝ := (1 / 2 : ℝ) * a J J

/-- Definitional unfolding of `compEnergy`. -/
theorem compEnergy_def (J : V) : compEnergy a J = (1 / 2 : ℝ) * a J J := rfl

/-- Complementary energy vanishes at `0`. -/
@[simp, grind =] theorem compEnergy_zero : compEnergy a 0 = 0 := by
  simp only [compEnergy_def, map_zero, mul_zero]

/-- Mixed radiation-diffusion Lagrangian `L(J, φ) = I(J) - (d φ J + (1 / 2) * m_a φ φ - f φ)`. -/
noncomputable def mixedLagrangian (J : V) (φ : E) : ℝ :=
  compEnergy a J - (d φ J + (1 / 2 : ℝ) * m_a φ φ - f φ)

/-- Definitional unfolding of `mixedLagrangian`. -/
theorem mixedLagrangian_def (J : V) (φ : E) :
    mixedLagrangian a m_a d f J φ = compEnergy a J - (d φ J + (1 / 2 : ℝ) * m_a φ φ - f φ) := rfl

/-- `mixedLagrangian` vanishes at `(0, 0)`. -/
@[simp, grind =] theorem mixedLagrangian_zero_zero : mixedLagrangian a m_a d f 0 0 = 0 := by
  simp only [mixedLagrangian_def, compEnergy_zero, map_zero, mul_zero, add_zero, sub_zero]

/-- Hybridized radiation-diffusion Lagrangian `H(J, φ, μ) = L̂(J, φ) + c μ J`. -/
noncomputable def hybridLagrangian (J : V) (φ : E) (μ : Λ) : ℝ :=
  mixedLagrangian a m_a d f J φ + c μ J

/-- Definitional unfolding of `hybridLagrangian`. -/
theorem hybridLagrangian_def (J : V) (φ : E) (μ : Λ) :
    hybridLagrangian a m_a d f c J φ μ = mixedLagrangian a m_a d f J φ + c μ J := rfl

/-- At zero multiplier `μ = 0`, `hybridLagrangian` reduces to `mixedLagrangian`. -/
@[simp, grind =] theorem hybridLagrangian_zero_multiplier (J : V) (φ : E) :
    hybridLagrangian a m_a d f c J φ 0 = mixedLagrangian a m_a d f J φ := by
  simp only [hybridLagrangian_def, map_zero, LinearMap.zero_apply, add_zero]
end VariationalDefs

section VariationalThms
variable {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {m_a : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {d : E →ₗ[ℝ] V →ₗ[ℝ] ℝ}
  {f : E →ₗ[ℝ] ℝ} {c : Λ →ₗ[ℝ] V →ₗ[ℝ] ℝ} {b : Λ →ₗ[ℝ] Λ →ₗ[ℝ] ℝ} {jumpMap : V →ₗ[ℝ] Λ}

private lemma mixedLagrangian_add_smul_current (ha_symm : ∀ x y : V, a x y = a y x)
    (m_a : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (d : E →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : E →ₗ[ℝ] ℝ) (J v : V) (φ : E) (t : ℝ) :
    mixedLagrangian a m_a d f (J + t • v) φ - mixedLagrangian a m_a d f J φ =
      t * (a v J - d φ v) + (1 / 2 : ℝ) * t ^ 2 * a v v := by
  simp only [mixedLagrangian_def, compEnergy_def, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, ha_symm J v]; ring

private lemma mixedLagrangian_add_smul_flux (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hm_symm : ∀ x y : E, m_a x y = m_a y x) (d : E →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : E →ₗ[ℝ] ℝ)
    (J : V) (φ u : E) (t : ℝ) :
    mixedLagrangian a m_a d f J (φ + t • u) - mixedLagrangian a m_a d f J φ =
      -t * (d u J + m_a u φ - f u) - (1 / 2 : ℝ) * t ^ 2 * m_a u u := by
  simp only [mixedLagrangian_def, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hm_symm φ u]; ring

/-- **Mixed saddle-point stationarity**: for symmetric PSD `a`, `m_a`, `(J, φ)` is a global saddle
point of `mixedLagrangian a m_a d f` iff it solves the mixed diffusion variational equations. -/
theorem isSaddlePoint_mixedLagrangian_iff (ha_symm : ∀ x y : V, a x y = a y x)
    (ha_psd : ∀ v : V, 0 ≤ a v v) (hm_symm : ∀ x y : E, m_a x y = m_a y x)
    (hm_psd : ∀ u : E, 0 ≤ m_a u u) (J : V) (φ : E) :
    (∀ (J' : V) (φ' : E),
        mixedLagrangian a m_a d f J φ' ≤ mixedLagrangian a m_a d f J φ ∧
        mixedLagrangian a m_a d f J φ ≤ mixedLagrangian a m_a d f J' φ) ↔
      ((∀ v : V, a v J - d φ v = 0) ∧ (∀ u : E, d u J + m_a u φ = f u)) := by
  refine ⟨fun hsaddle ↦ ⟨fun v ↦ eq_zero_of_forall_add_sq_nonneg (c := a v v) fun t ↦ ?_,
      fun u ↦ ?_⟩, fun ⟨hJ, hφ⟩ J' φ' ↦ ?_⟩
  · linarith [(hsaddle (J + t • v) φ).2, mixedLagrangian_add_smul_current ha_symm m_a d f J v φ t]
  · have h0 := eq_zero_of_forall_add_sq_nonneg (r := d u J + m_a u φ - f u) (c := m_a u u)
      fun t ↦ by linarith [(hsaddle J (φ + t • u)).1,
        mixedLagrangian_add_smul_flux a hm_symm d f J φ u t]
    linarith
  · have hdiff_φ := mixedLagrangian_add_smul_flux a hm_symm d f J φ (φ' - φ) 1
    have hdiff_J := mixedLagrangian_add_smul_current ha_symm m_a d f J (J' - J) φ 1
    simp only [one_smul, add_sub_cancel, one_pow, mul_one] at hdiff_φ hdiff_J
    exact ⟨by linarith [hdiff_φ, hφ (φ' - φ), hm_psd (φ' - φ)],
      by linarith [hdiff_J, hJ (J' - J), ha_psd (J' - J)]⟩

/-- **Hybridized saddle-point stationarity**: for symmetric PSD `a`, `m_a`, `(J, φ, μ)` is a global
saddle point of `hybridLagrangian a m_a d f c` iff it solves the three hybridized equations. -/
theorem isSaddlePoint_hybridLagrangian_iff (ha_symm : ∀ x y : V, a x y = a y x)
    (ha_psd : ∀ v : V, 0 ≤ a v v) (hm_symm : ∀ x y : E, m_a x y = m_a y x)
    (hm_psd : ∀ u : E, 0 ≤ m_a u u) (J : V) (φ : E) (μ : Λ) :
    (∀ (J' : V) (φ' : E) (μ' : Λ),
        hybridLagrangian a m_a d f c J φ' μ' ≤ hybridLagrangian a m_a d f c J φ μ ∧
        hybridLagrangian a m_a d f c J φ μ ≤ hybridLagrangian a m_a d f c J' φ μ) ↔
      ((∀ v : V, a v J - d φ v + c μ v = 0) ∧
        (∀ u : E, d u J + m_a u φ = f u) ∧ (∀ μ' : Λ, c μ' J = 0)) := by
  refine ⟨fun hsaddle ↦ ⟨fun v ↦ ?_, fun u ↦ ?_, fun μ' ↦ ?_⟩, fun ⟨hJ, hφ, hcJ⟩ J' φ' μ' ↦ ?_⟩
  · refine eq_zero_of_forall_add_sq_nonneg (c := a v v) fun t ↦ ?_
    have hle := (hsaddle (J + t • v) φ μ).2
    have hdiff := mixedLagrangian_add_smul_current ha_symm m_a d f J v φ t
    have hc : c μ (J + t • v) - c μ J = t * c μ v := by
      simp only [map_add, map_smul, smul_eq_mul]; ring
    simp only [hybridLagrangian_def] at hle; linarith
  · have h0 := eq_zero_of_forall_add_sq_nonneg (r := d u J + m_a u φ - f u) (c := m_a u u)
      fun t ↦ by
        have hle := (hsaddle J (φ + t • u) μ).1; simp only [hybridLagrangian_def] at hle
        linarith [mixedLagrangian_add_smul_flux a hm_symm d f J φ u t]
    linarith
  · have hpos := (hsaddle J φ (μ + μ')).1; have hneg := (hsaddle J φ (μ - μ')).1
    simp only [hybridLagrangian_def, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply] at hpos hneg; linarith
  · have hdiff_φ := mixedLagrangian_add_smul_flux a hm_symm d f J φ (φ' - φ) 1
    have hdiff_J := mixedLagrangian_add_smul_current ha_symm m_a d f J (J' - J) φ 1
    simp only [one_smul, add_sub_cancel, one_pow, mul_one] at hdiff_φ hdiff_J
    have hcsub : c μ J' - c μ J = c μ (J' - J) := (map_sub (c μ) J' J).symm
    simp only [hybridLagrangian_def, hcJ μ', add_zero]
    exact ⟨by rw [hcJ μ, add_zero]; linarith [hdiff_φ, hφ (φ' - φ), hm_psd (φ' - φ)],
      by linarith [hdiff_J, hcsub, hJ (J' - J), ha_psd (J' - J)]⟩

/-- **Unbounded-supremum penalty divergence**: `c μ₀ J > 0 → H(J, φ, τ • μ₀) → +∞`. -/
theorem tendsto_hybridLagrangian_smul_atTop {J : V} (φ : E) {μ₀ : Λ} (hc : 0 < c μ₀ J) :
    Tendsto (fun τ : ℝ ↦ hybridLagrangian a m_a d f c J φ (τ • μ₀)) atTop atTop := by
  have heq : (fun τ : ℝ ↦ hybridLagrangian a m_a d f c J φ (τ • μ₀)) =
      fun τ : ℝ ↦ mixedLagrangian a m_a d f J φ + τ * c μ₀ J := by
    ext τ; simp only [hybridLagrangian_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [heq]; exact tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hc)

/-- **Jump-penalty divergence**: if `jumpMap J ≠ 0` and `b` is positive definite,
`H(J, φ, τ • jumpMap J) → +∞` as `τ → +∞`. -/
theorem tendsto_hybridLagrangian_jump_atTop (hc_def : ∀ (μ : Λ) (v : V), c μ v = b μ (jumpMap v))
    (hb_pd : ∀ χ : Λ, χ ≠ 0 → 0 < b χ χ) {J : V} (φ : E) (hjump : jumpMap J ≠ 0) :
    Tendsto (fun τ : ℝ ↦ hybridLagrangian a m_a d f c J φ (τ • jumpMap J)) atTop atTop := by
  refine tendsto_hybridLagrangian_smul_atTop φ ?_; rw [hc_def]; exact hb_pd (jumpMap J) hjump

/-- **Positive-definite bilinear nondegeneracy**: `(∀ μ, b μ χ = 0) ↔ χ = 0`. -/
theorem forall_bilin_eq_zero_iff_eq_zero (hb_pd : ∀ χ : Λ, χ ≠ 0 → 0 < b χ χ) (χ : Λ) :
    (∀ μ : Λ, b μ χ = 0) ↔ χ = 0 := by
  refine ⟨fun h ↦ ?_, fun hχ μ ↦ by rw [hχ, map_zero]⟩
  by_contra hne; linarith [hb_pd χ hne, h χ]

/-- **Strong normal continuity from weak continuity**: `(∀ μ, c μ J = 0) ↔ jumpMap J = 0`. -/
theorem jumpMap_eq_zero_of_weak_continuity (hc_def : ∀ (μ : Λ) (v : V), c μ v = b μ (jumpMap v))
    (hb_pd : ∀ χ : Λ, χ ≠ 0 → 0 < b χ χ) (J : V) : (∀ μ : Λ, c μ J = 0) ↔ jumpMap J = 0 := by
  simp_rw [hc_def]; exact forall_bilin_eq_zero_iff_eq_zero hb_pd (jumpMap J)

/-- **Equivalence of hybridized and unhybridized mixed radiation diffusion**: any hybridized
solution `(J, φ, μ)` has `jumpMap J = 0` and solves the unhybridized equations for all conforming
test currents `v` (`jumpMap v = 0`). -/
theorem unhybridized_of_hybrid_diffusion (hc_def : ∀ (μ : Λ) (v : V), c μ v = b μ (jumpMap v))
    (hb_pd : ∀ χ : Λ, χ ≠ 0 → 0 < b χ χ) {J : V} {φ : E} {μ : Λ}
    (hsol : (∀ v : V, a v J - d φ v + c μ v = 0) ∧
      (∀ u : E, d u J + m_a u φ = f u) ∧ (∀ μ' : Λ, c μ' J = 0)) :
    jumpMap J = 0 ∧ (∀ v : V, jumpMap v = 0 → a v J - d φ v = 0) ∧
      (∀ u : E, d u J + m_a u φ = f u) := by
  refine ⟨(jumpMap_eq_zero_of_weak_continuity hc_def hb_pd J).mp hsol.2.2, fun v hv ↦ ?_, hsol.2.1⟩
  have h1 := hsol.1 v; rw [hc_def μ v, hv, map_zero, add_zero] at h1; exact h1
end VariationalThms
end VariationalHybridization

/-! ### 2. 3×3 Hybridized VEF Block Elimination & Static Condensation -/

section HybridBlockElimination
variable {n m l R : Type*}

/-- The $3 \times 3$ hybridized VEF block matrix `[[Ahat, Ghat, C₂], [Dhat, Ma, 0], [C₁, 0, 0]]`. -/
def hybridVEFMatrix [Zero R] (Ahat : Matrix n n R) (Ghat : Matrix n m R) (Dhat : Matrix m n R)
    (Ma : Matrix m m R) (C₁ : Matrix l n R) (C₂ : Matrix n l R) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R := Matrix.fromBlocks3 Ahat Ghat C₂ Dhat Ma 0 C₁ 0 0

/-- Definitional unfolding of `hybridVEFMatrix`. -/
theorem hybridVEFMatrix_def [Zero R] (Ahat : Matrix n n R) (Ghat : Matrix n m R)
    (Dhat : Matrix m n R) (Ma : Matrix m m R) (C₁ : Matrix l n R) (C₂ : Matrix n l R) :
    hybridVEFMatrix Ahat Ghat Dhat Ma C₁ C₂ =
      Matrix.fromBlocks3 Ahat Ghat C₂ Dhat Ma 0 C₁ 0 0 := rfl

/-- Matrix-vector product of `hybridVEFMatrix` with `Matrix.vec3 J φ lam`. -/
theorem hybridVEFMatrix_mulVec_vec3 [Fintype n] [Fintype m] [Fintype l]
    [NonUnitalNonAssocSemiring R] (Ahat : Matrix n n R) (Ghat : Matrix n m R)
    (Dhat : Matrix m n R) (Ma : Matrix m m R) (C₁ : Matrix l n R) (C₂ : Matrix n l R)
    (J : n → R) (φ : m → R) (lam : l → R) :
    hybridVEFMatrix Ahat Ghat Dhat Ma C₁ C₂ *ᵥ Matrix.vec3 J φ lam =
      Matrix.vec3 (Ahat *ᵥ J + Ghat *ᵥ φ + C₂ *ᵥ lam) (Dhat *ᵥ J + Ma *ᵥ φ) (C₁ *ᵥ J) := by
  rw [hybridVEFMatrix_def, fromBlocks3_mulVec_vec3]; simp only [zero_mulVec, add_zero]

section LocalInverseBlocks
variable [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing R]

section LocalInverseDefs
variable (Ahat : Matrix n n R) (Ghat : Matrix n m R) (Dhat : Matrix m n R) (Ma : Matrix m m R)

/-- Top-left block `W = Ahat⁻¹ * (1 + Ghat * Shat⁻¹ * Dhat * Ahat⁻¹)` of the local VEF inverse. -/
noncomputable def localInvW : Matrix n n R :=
  Ahat⁻¹ * (1 + Ghat * (vefSchurComplement Ahat Ghat Dhat Ma)⁻¹ * Dhat * Ahat⁻¹)

/-- Top-right block `X = -Ahat⁻¹ * Ghat * Shat⁻¹` of the element-local VEF inverse. -/
noncomputable def localInvX : Matrix n m R :=
  -(Ahat⁻¹ * Ghat * (vefSchurComplement Ahat Ghat Dhat Ma)⁻¹)

/-- Bottom-left block `Y = -Shat⁻¹ * Dhat * Ahat⁻¹` of the element-local VEF inverse. -/
noncomputable def localInvY : Matrix m n R :=
  -((vefSchurComplement Ahat Ghat Dhat Ma)⁻¹ * Dhat * Ahat⁻¹)

/-- Bottom-right block `Z = Shat⁻¹` of the element-local VEF inverse. -/
noncomputable def localInvZ : Matrix m m R := (vefSchurComplement Ahat Ghat Dhat Ma)⁻¹

/-- Assembled $2 \times 2$ local VEF inverse `[[W, X], [Y, Z]]`. -/
noncomputable def localInvBlock : Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.fromBlocks (localInvW Ahat Ghat Dhat Ma) (localInvX Ahat Ghat Dhat Ma)
    (localInvY Ahat Ghat Dhat Ma) (localInvZ Ahat Ghat Dhat Ma)

/-- Definitional unfolding of `localInvW`. -/
theorem localInvW_def : localInvW Ahat Ghat Dhat Ma =
    Ahat⁻¹ * (1 + Ghat * (vefSchurComplement Ahat Ghat Dhat Ma)⁻¹ * Dhat * Ahat⁻¹) := rfl

/-- Definitional unfolding of `localInvX`. -/
theorem localInvX_def : localInvX Ahat Ghat Dhat Ma =
    -(Ahat⁻¹ * Ghat * (vefSchurComplement Ahat Ghat Dhat Ma)⁻¹) := rfl

/-- Definitional unfolding of `localInvY`. -/
theorem localInvY_def : localInvY Ahat Ghat Dhat Ma =
    -((vefSchurComplement Ahat Ghat Dhat Ma)⁻¹ * Dhat * Ahat⁻¹) := rfl

/-- Definitional unfolding of `localInvZ`. -/
theorem localInvZ_def : localInvZ Ahat Ghat Dhat Ma =
    (vefSchurComplement Ahat Ghat Dhat Ma)⁻¹ := rfl

/-- Definitional unfolding of `localInvBlock`. -/
theorem localInvBlock_def : localInvBlock Ahat Ghat Dhat Ma =
    Matrix.fromBlocks (localInvW Ahat Ghat Dhat Ma) (localInvX Ahat Ghat Dhat Ma)
      (localInvY Ahat Ghat Dhat Ma) (localInvZ Ahat Ghat Dhat Ma) := rfl
end LocalInverseDefs

section LocalInverseThms
variable {Ahat : Matrix n n R} {Ghat : Matrix n m R} {Dhat : Matrix m n R} {Ma : Matrix m m R}

/-- **Right inverse of the element-local $2 \times 2$ VEF operator** (without `IsUnit Ma`). -/
theorem vefBlockMatrix_mul_localInvBlock (hA : IsUnit Ahat)
    (hS : IsUnit (vefSchurComplement Ahat Ghat Dhat Ma)) :
    vefBlockMatrix Ahat Ghat Dhat Ma * localInvBlock Ahat Ghat Dhat Ma = 1 := by
  let S := vefSchurComplement Ahat Ghat Dhat Ma
  have hA_mul : Ahat * Ahat⁻¹ = 1 := mul_inv_of_isUnit' hA
  have hS_mul : S * S⁻¹ = 1 := mul_inv_of_isUnit' hS
  have hMa : Ma = S + Dhat * Ahat⁻¹ * Ghat := by
    dsimp only [S]; rw [vefSchurComplement_def]; exact (sub_add_cancel Ma _).symm
  rw [vefBlockMatrix_def, localInvBlock_def, localInvW_def, localInvX_def, localInvY_def,
    localInvZ_def]
  change fromBlocks Ahat Ghat Dhat Ma *
      fromBlocks (Ahat⁻¹ * (1 + Ghat * S⁻¹ * Dhat * Ahat⁻¹)) (-(Ahat⁻¹ * Ghat * S⁻¹))
        (-(S⁻¹ * Dhat * Ahat⁻¹)) S⁻¹ = 1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc Ahat * (Ahat⁻¹ * (1 + Ghat * S⁻¹ * Dhat * Ahat⁻¹)) + Ghat * -(S⁻¹ * Dhat * Ahat⁻¹)
        = (Ahat * Ahat⁻¹) * (1 + Ghat * S⁻¹ * Dhat * Ahat⁻¹) - Ghat * S⁻¹ * Dhat * Ahat⁻¹ := by
          simp only [Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
      _ = 1 := by rw [hA_mul, Matrix.one_mul, add_sub_cancel_right]
  · calc Ahat * -(Ahat⁻¹ * Ghat * S⁻¹) + Ghat * S⁻¹
        = -((Ahat * Ahat⁻¹) * (Ghat * S⁻¹)) + Ghat * S⁻¹ := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hA_mul, Matrix.one_mul, neg_add_cancel]
  · rw [hMa, Matrix.mul_add, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_neg, Matrix.mul_neg]
    have hassoc : Dhat * (Ahat⁻¹ * (Ghat * S⁻¹ * Dhat * Ahat⁻¹)) =
        Dhat * Ahat⁻¹ * Ghat * (S⁻¹ * Dhat * Ahat⁻¹) := by simp only [Matrix.mul_assoc]
    have hcancel : S * (S⁻¹ * Dhat * Ahat⁻¹) = Dhat * Ahat⁻¹ := by
      calc S * (S⁻¹ * Dhat * Ahat⁻¹)
          = (S * S⁻¹) * (Dhat * Ahat⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Dhat * Ahat⁻¹ := by rw [hS_mul, Matrix.one_mul]
    rw [hassoc, hcancel]; abel
  · calc Dhat * -(Ahat⁻¹ * Ghat * S⁻¹) + Ma * S⁻¹
        = -(Dhat * Ahat⁻¹ * Ghat * S⁻¹) + (S + Dhat * Ahat⁻¹ * Ghat) * S⁻¹ := by
          rw [hMa, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.add_mul, add_comm (S * S⁻¹), neg_add_cancel_left, hS_mul]

/-- **Left inverse of the element-local $2 \times 2$ VEF operator** (without `IsUnit Ma`). -/
theorem localInvBlock_mul_vefBlockMatrix (hA : IsUnit Ahat)
    (hS : IsUnit (vefSchurComplement Ahat Ghat Dhat Ma)) :
    localInvBlock Ahat Ghat Dhat Ma * vefBlockMatrix Ahat Ghat Dhat Ma = 1 := by
  let S := vefSchurComplement Ahat Ghat Dhat Ma
  have hA_inv : Ahat⁻¹ * Ahat = 1 := inv_mul_of_isUnit' hA
  have hS_inv : S⁻¹ * S = 1 := inv_mul_of_isUnit' hS
  have hMa : Ma = S + Dhat * Ahat⁻¹ * Ghat := by
    dsimp only [S]; rw [vefSchurComplement_def]; exact (sub_add_cancel Ma _).symm
  rw [vefBlockMatrix_def, localInvBlock_def, localInvW_def, localInvX_def, localInvY_def,
    localInvZ_def]
  change fromBlocks (Ahat⁻¹ * (1 + Ghat * S⁻¹ * Dhat * Ahat⁻¹)) (-(Ahat⁻¹ * Ghat * S⁻¹))
      (-(S⁻¹ * Dhat * Ahat⁻¹)) S⁻¹ * fromBlocks Ahat Ghat Dhat Ma = 1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.neg_mul, ← sub_eq_add_neg]
    simp only [Matrix.mul_assoc, hA_inv, Matrix.mul_one, add_sub_cancel_right]
  · rw [hMa, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.neg_mul, Matrix.neg_mul]
    have hassoc : Ahat⁻¹ * (Ghat * S⁻¹ * Dhat * Ahat⁻¹) * Ghat =
        Ahat⁻¹ * Ghat * S⁻¹ * (Dhat * Ahat⁻¹ * Ghat) := by simp only [Matrix.mul_assoc]
    have hcancel : Ahat⁻¹ * Ghat * S⁻¹ * S = Ahat⁻¹ * Ghat := by
      rw [Matrix.mul_assoc (Ahat⁻¹ * Ghat), hS_inv, Matrix.mul_one]
    rw [hassoc, hcancel]; abel
  · rw [Matrix.neg_mul, Matrix.mul_assoc, hA_inv, Matrix.mul_one, neg_add_cancel]
  · calc -(S⁻¹ * Dhat * Ahat⁻¹) * Ghat + S⁻¹ * Ma
        = -(S⁻¹ * (Dhat * Ahat⁻¹ * Ghat)) + S⁻¹ * (S + Dhat * Ahat⁻¹ * Ghat) := by
          rw [hMa, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_add, add_comm (S⁻¹ * S), neg_add_cancel_left, hS_inv]

/-- Exact inverse `(vefBlockMatrix Ahat Ghat Dhat Ma)⁻¹ = localInvBlock Ahat Ghat Dhat Ma`. -/
theorem vefBlockMatrix_inv_eq_localInvBlock (hA : IsUnit Ahat)
    (hS : IsUnit (vefSchurComplement Ahat Ghat Dhat Ma)) :
    (vefBlockMatrix Ahat Ghat Dhat Ma)⁻¹ = localInvBlock Ahat Ghat Dhat Ma :=
  Matrix.inv_eq_left_inv (localInvBlock_mul_vefBlockMatrix hA hS)
end LocalInverseThms

section HybridReducedDefs
variable (Ahat : Matrix n n R) (Ghat : Matrix n m R) (Dhat : Matrix m n R) (Ma : Matrix m m R)
  (C₁ : Matrix l n R) (C₂ : Matrix n l R)

/-- Reduced Lagrange-multiplier operator `H = C₁ * W * C₂` obtained by static condensation. -/
noncomputable def hybridReducedOp : Matrix l l R := C₁ * localInvW Ahat Ghat Dhat Ma * C₂

/-- Definitional unfolding of `hybridReducedOp`. -/
theorem hybridReducedOp_def :
    hybridReducedOp Ahat Ghat Dhat Ma C₁ C₂ = C₁ * localInvW Ahat Ghat Dhat Ma * C₂ := rfl

/-- Reduced Lagrange-multiplier right-hand side `C₁ *ᵥ (W *ᵥ ghat + X *ᵥ f)`. -/
noncomputable def hybridReducedRhs (ghat : n → R) (f : m → R) : l → R :=
  C₁ *ᵥ (localInvW Ahat Ghat Dhat Ma *ᵥ ghat + localInvX Ahat Ghat Dhat Ma *ᵥ f)

/-- Definitional unfolding of `hybridReducedRhs`. -/
theorem hybridReducedRhs_def (ghat : n → R) (f : m → R) :
    hybridReducedRhs Ahat Ghat Dhat Ma C₁ ghat f =
      C₁ *ᵥ (localInvW Ahat Ghat Dhat Ma *ᵥ ghat + localInvX Ahat Ghat Dhat Ma *ᵥ f) := rfl

/-- Upper block-triangular reduced matrix `[[Ahat, Ghat, C₂], [Dhat, Ma, 0], [0, 0, H]]`. -/
noncomputable def hybridUpperTriMatrix : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  Matrix.fromBlocks3 Ahat Ghat C₂ Dhat Ma 0 0 0 (hybridReducedOp Ahat Ghat Dhat Ma C₁ C₂)

/-- Definitional unfolding of `hybridUpperTriMatrix`. -/
theorem hybridUpperTriMatrix_def : hybridUpperTriMatrix Ahat Ghat Dhat Ma C₁ C₂ =
    Matrix.fromBlocks3 Ahat Ghat C₂ Dhat Ma 0 0 0 (hybridReducedOp Ahat Ghat Dhat Ma C₁ C₂) := rfl
end HybridReducedDefs

section CondensationThms
variable {Ahat : Matrix n n R} {Ghat : Matrix n m R} {Dhat : Matrix m n R} {Ma : Matrix m m R}
  (C₁ : Matrix l n R) (C₂ : Matrix n l R)

/-- Block-elimination characterization `H = [C₁, 0] * [[Ahat, Ghat], [Dhat, Ma]]⁻¹ * [C₂; 0]`. -/
theorem hybridReducedOp_eq_fromCols_mul_inv_mul_fromRows (hA : IsUnit Ahat)
    (hS : IsUnit (vefSchurComplement Ahat Ghat Dhat Ma)) :
    Matrix.fromCols C₁ (0 : Matrix l m R) * (vefBlockMatrix Ahat Ghat Dhat Ma)⁻¹ *
        Matrix.fromRows C₂ (0 : Matrix m l R) = hybridReducedOp Ahat Ghat Dhat Ma C₁ C₂ := by
  rw [vefBlockMatrix_inv_eq_localInvBlock hA hS, localInvBlock_def, hybridReducedOp_def]; ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr,
    fromRows_apply_inl, fromRows_apply_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

private lemma local_vef_eq_iff (hA : IsUnit Ahat)
    (hS : IsUnit (vefSchurComplement Ahat Ghat Dhat Ma)) (J r₁ : n → R) (φ r₂ : m → R) :
    (Ahat *ᵥ J + Ghat *ᵥ φ = r₁ ∧ Dhat *ᵥ J + Ma *ᵥ φ = r₂) ↔
      (J = localInvW Ahat Ghat Dhat Ma *ᵥ r₁ + localInvX Ahat Ghat Dhat Ma *ᵥ r₂ ∧
        φ = localInvY Ahat Ghat Dhat Ma *ᵥ r₁ + localInvZ Ahat Ghat Dhat Ma *ᵥ r₂) := by
  rw [← sum_elim_eq_iff', ← vefBlockMatrix_mulVec_sumElim, ← sum_elim_eq_iff']
  have hrhs : Sum.elim (localInvW Ahat Ghat Dhat Ma *ᵥ r₁ + localInvX Ahat Ghat Dhat Ma *ᵥ r₂)
      (localInvY Ahat Ghat Dhat Ma *ᵥ r₁ + localInvZ Ahat Ghat Dhat Ma *ᵥ r₂) =
        localInvBlock Ahat Ghat Dhat Ma *ᵥ Sum.elim r₁ r₂ := by
    rw [localInvBlock_def, fromBlocks_mulVec]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hrhs]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← one_mulVec (Sum.elim J φ), ← localInvBlock_mul_vefBlockMatrix hA hS, ← mulVec_mulVec, h]
  · rw [h, mulVec_mulVec, vefBlockMatrix_mul_localInvBlock hA hS, one_mulVec]

/-- **Equivalence of the $3 \times 3$ hybridized system and its upper block-triangular
reduction**. -/
theorem hybridVEFMatrix_mulVec_iff_upperTri [Fintype l] (hA : IsUnit Ahat)
    (hS : IsUnit (vefSchurComplement Ahat Ghat Dhat Ma))
    (ghat J : n → R) (f φ : m → R) (lam : l → R) :
    hybridVEFMatrix Ahat Ghat Dhat Ma C₁ C₂ *ᵥ Matrix.vec3 J φ lam = Matrix.vec3 ghat f 0 ↔
      hybridUpperTriMatrix Ahat Ghat Dhat Ma C₁ C₂ *ᵥ Matrix.vec3 J φ lam =
        Matrix.vec3 ghat f (hybridReducedRhs Ahat Ghat Dhat Ma C₁ ghat f) := by
  rw [hybridVEFMatrix_mulVec_vec3, hybridUpperTriMatrix_def, fromBlocks3_mulVec_vec3]
  simp only [zero_mulVec, zero_add, add_zero, vec3_ext_iff]
  have hH_apply : hybridReducedOp Ahat Ghat Dhat Ma C₁ C₂ *ᵥ lam =
      C₁ *ᵥ (localInvW Ahat Ghat Dhat Ma *ᵥ (C₂ *ᵥ lam)) := by
    rw [hybridReducedOp_def, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, ?_⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, ?_⟩⟩
  · have hJ := ((local_vef_eq_iff hA hS J (ghat - C₂ *ᵥ lam) φ f).mp ⟨eq_sub_of_add_eq h₁, h₂⟩).1
    rw [hJ, mulVec_sub, sub_add_eq_add_sub, mulVec_sub, ← hH_apply,
      ← hybridReducedRhs_def, sub_eq_zero] at h₃; exact h₃.symm
  · have hJ := ((local_vef_eq_iff hA hS J (ghat - C₂ *ᵥ lam) φ f).mp ⟨eq_sub_of_add_eq h₁, h₂⟩).1
    rw [hJ, mulVec_sub, sub_add_eq_add_sub, mulVec_sub, ← hybridReducedRhs_def, ← hH_apply,
      h₃, sub_self]

/-- **Equivalence of the upper block-triangular system and decoupled back-substitution**. -/
theorem hybridUpperTriMatrix_mulVec_iff_condensed [Fintype l] (hA : IsUnit Ahat)
    (hS : IsUnit (vefSchurComplement Ahat Ghat Dhat Ma))
    (ghat J : n → R) (f φ : m → R) (lam : l → R) :
    hybridUpperTriMatrix Ahat Ghat Dhat Ma C₁ C₂ *ᵥ Matrix.vec3 J φ lam =
        Matrix.vec3 ghat f (hybridReducedRhs Ahat Ghat Dhat Ma C₁ ghat f) ↔
      (hybridReducedOp Ahat Ghat Dhat Ma C₁ C₂ *ᵥ lam =
          hybridReducedRhs Ahat Ghat Dhat Ma C₁ ghat f ∧
        J = localInvW Ahat Ghat Dhat Ma *ᵥ (ghat - C₂ *ᵥ lam) +
          localInvX Ahat Ghat Dhat Ma *ᵥ f ∧
        φ = localInvY Ahat Ghat Dhat Ma *ᵥ (ghat - C₂ *ᵥ lam) +
          localInvZ Ahat Ghat Dhat Ma *ᵥ f) := by
  rw [hybridUpperTriMatrix_def, fromBlocks3_mulVec_vec3]
  simp only [zero_mulVec, zero_add, add_zero, vec3_ext_iff]
  have hfirst : Ahat *ᵥ J + Ghat *ᵥ φ + C₂ *ᵥ lam = ghat ↔
      Ahat *ᵥ J + Ghat *ᵥ φ = ghat - C₂ *ᵥ lam :=
    ⟨eq_sub_of_add_eq, fun h ↦ by rw [h, sub_add_cancel]⟩
  rw [hfirst, ← and_assoc, local_vef_eq_iff hA hS J (ghat - C₂ *ᵥ lam) φ f]; tauto

/-- **Exact $3 \times 3$ static-condensation equivalence**: under `IsUnit Ahat` and
`IsUnit (vefSchurComplement Ahat Ghat Dhat Ma)` (without assuming `Ma` is nonsingular),
`(J, φ, lam)` solves the $3 \times 3$ hybridized VEF system iff `lam` solves
`H *ᵥ lam = C₁ *ᵥ (W *ᵥ ghat + X *ᵥ f)` and `(J, φ)` is recovered locally via `W, X, Y, Z`. -/
theorem hybridVEFMatrix_mulVec_iff_condensed [Fintype l] (hA : IsUnit Ahat)
    (hS : IsUnit (vefSchurComplement Ahat Ghat Dhat Ma))
    (ghat J : n → R) (f φ : m → R) (lam : l → R) :
    hybridVEFMatrix Ahat Ghat Dhat Ma C₁ C₂ *ᵥ Matrix.vec3 J φ lam = Matrix.vec3 ghat f 0 ↔
      (hybridReducedOp Ahat Ghat Dhat Ma C₁ C₂ *ᵥ lam =
          hybridReducedRhs Ahat Ghat Dhat Ma C₁ ghat f ∧
        J = localInvW Ahat Ghat Dhat Ma *ᵥ (ghat - C₂ *ᵥ lam) +
          localInvX Ahat Ghat Dhat Ma *ᵥ f ∧
        φ = localInvY Ahat Ghat Dhat Ma *ᵥ (ghat - C₂ *ᵥ lam) +
          localInvZ Ahat Ghat Dhat Ma *ᵥ f) :=
  (hybridVEFMatrix_mulVec_iff_upperTri C₁ C₂ hA hS ghat J f φ lam).trans
    (hybridUpperTriMatrix_mulVec_iff_condensed C₁ C₂ hA hS ghat J f φ lam)
end CondensationThms
end LocalInverseBlocks
end HybridBlockElimination

/-! ### 3. Symmetric Positive (Semi)Definiteness of the Hybridized Diffusion Operator -/

section SymmetricDiffusionSPD
variable {n m l : Type*} [Fintype n] [DecidableEq n]

/-- In symmetric radiation diffusion (`Ghat = -Dhatᵀ`), `S = Ma + Dhat * Ahat⁻¹ * Dhatᵀ`. -/
theorem vefSchurComplement_neg_transpose (Ahat : Matrix n n ℝ) (Dhat : Matrix m n ℝ)
    (Ma : Matrix m m ℝ) : vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma = Ma + Dhat * Ahat⁻¹ * Dhatᵀ :=
  by rw [vefSchurComplement_def, Matrix.mul_neg, sub_neg_eq_add]

/-- When `Ahat.PosDef`, `Ma.PosSemidef`, and `Dhat.HasFullRowRank`, the symmetric diffusion Schur
complement is positive definite even when `Ma = 0`. -/
theorem posDef_vefSchurComplement_of_hasFullRowRank [Finite m] {Ahat : Matrix n n ℝ}
    {Dhat : Matrix m n ℝ} {Ma : Matrix m m ℝ} (hA : Ahat.PosDef) (hMa : Ma.PosSemidef)
    (hD : Dhat.HasFullRowRank) : (vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma).PosDef := by
  rw [vefSchurComplement_neg_transpose]
  exact PosDef.posSemidef_add hMa (hD.posDef_mul_inv_mul_transpose hA)

/-- When `Ahat` and `Ma` are positive definite, `vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma` is
positive definite for any `Dhat`. -/
theorem posDef_vefSchurComplement_of_posDef [Finite m] {Ahat : Matrix n n ℝ} (Dhat : Matrix m n ℝ)
    {Ma : Matrix m m ℝ} (hA : Ahat.PosDef) (hMa : Ma.PosDef) :
    (vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma).PosDef := by
  have := Fintype.ofFinite m; rw [vefSchurComplement_neg_transpose]
  exact hMa.add_posSemidef (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hA.inv.posSemidef.mul_mul_conjTranspose_same Dhat)

section FiniteFlux
variable [Fintype m] [DecidableEq m] {Ahat : Matrix n n ℝ} {Dhat : Matrix m n ℝ}
  {Ma : Matrix m m ℝ}

private lemma localInvW_diffusion_quad_decomp (hA : Ahat.PosDef)
    (hS : (vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma).PosDef) (x : n → ℝ) :
    let S := vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma
    let y : m → ℝ := S⁻¹ *ᵥ (Dhat *ᵥ (Ahat⁻¹ *ᵥ x))
    let w : n → ℝ := x - Dhatᵀ *ᵥ y
    x ⬝ᵥ localInvW Ahat (-Dhatᵀ) Dhat Ma *ᵥ x = w ⬝ᵥ Ahat⁻¹ *ᵥ w + y ⬝ᵥ Ma *ᵥ y := by
  intro S y w
  have hSy : S *ᵥ y = Dhat *ᵥ (Ahat⁻¹ *ᵥ x) := by
    dsimp only [y]; rw [mulVec_mulVec, mul_inv_of_isUnit' hS.isUnit, one_mulVec]
  have hMay :
      y ⬝ᵥ Ma *ᵥ y = y ⬝ᵥ (Dhat *ᵥ (Ahat⁻¹ *ᵥ x)) - y ⬝ᵥ ((Dhat * Ahat⁻¹ * Dhatᵀ) *ᵥ y) := by
    have h2 : y ⬝ᵥ S *ᵥ y = y ⬝ᵥ Ma *ᵥ y + y ⬝ᵥ ((Dhat * Ahat⁻¹ * Dhatᵀ) *ᵥ y) := by
      dsimp only [S]; rw [vefSchurComplement_neg_transpose, add_mulVec, dotProduct_add]
    rw [hSy] at h2; linarith
  have ht1 : (Dhatᵀ *ᵥ y) ⬝ᵥ (Ahat⁻¹ *ᵥ x) = y ⬝ᵥ (Dhat *ᵥ (Ahat⁻¹ *ᵥ x)) := by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  have ht2 : x ⬝ᵥ (Ahat⁻¹ *ᵥ (Dhatᵀ *ᵥ y)) = y ⬝ᵥ (Dhat *ᵥ (Ahat⁻¹ *ᵥ x)) := by
    rw [hA.inv.isHermitian.isSymm.dotProduct_mulVec_comm, ht1]
  have ht3 : (Dhatᵀ *ᵥ y) ⬝ᵥ (Ahat⁻¹ *ᵥ (Dhatᵀ *ᵥ y)) = y ⬝ᵥ ((Dhat * Ahat⁻¹ * Dhatᵀ) *ᵥ y) := by
    calc (Dhatᵀ *ᵥ y) ⬝ᵥ (Ahat⁻¹ *ᵥ (Dhatᵀ *ᵥ y))
        = (y ᵥ* Dhat) ⬝ᵥ (Ahat⁻¹ *ᵥ (Dhatᵀ *ᵥ y)) := by rw [mulVec_transpose]
      _ = y ⬝ᵥ (Dhat *ᵥ (Ahat⁻¹ *ᵥ (Dhatᵀ *ᵥ y))) := (dotProduct_mulVec y Dhat _).symm
      _ = y ⬝ᵥ ((Dhat * Ahat⁻¹ * Dhatᵀ) *ᵥ y) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hwAw : w ⬝ᵥ Ahat⁻¹ *ᵥ w = x ⬝ᵥ Ahat⁻¹ *ᵥ x - 2 * (y ⬝ᵥ (Dhat *ᵥ (Ahat⁻¹ *ᵥ x))) +
      y ⬝ᵥ ((Dhat * Ahat⁻¹ * Dhatᵀ) *ᵥ y) := by
    dsimp only [w]
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, ht1, ht2, ht3]; ring
  have hWx : x ⬝ᵥ localInvW Ahat (-Dhatᵀ) Dhat Ma *ᵥ x =
      x ⬝ᵥ Ahat⁻¹ *ᵥ x - y ⬝ᵥ (Dhat *ᵥ (Ahat⁻¹ *ᵥ x)) := by
    rw [localInvW_def, Matrix.mul_add, Matrix.mul_one, add_mulVec, dotProduct_add]
    have hterm : (Ahat⁻¹ * (-Dhatᵀ * S⁻¹ * Dhat * Ahat⁻¹)) *ᵥ x = -(Ahat⁻¹ *ᵥ (Dhatᵀ *ᵥ y)) := by
      dsimp only [y]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    rw [hterm, dotProduct_neg, ht2]; ring
  linarith

private lemma isHermitian_localInvW_diffusion (hA : Ahat.PosDef)
    (hS : (vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma).PosDef) :
    (localInvW Ahat (-Dhatᵀ) Dhat Ma).IsHermitian := by
  rw [isHermitian_iff_isSymm, Matrix.IsSymm, localInvW_def, Matrix.mul_add, Matrix.mul_one,
    transpose_add]
  have hA_sym : Ahat⁻¹ᵀ = Ahat⁻¹ := hA.inv.isHermitian.isSymm.eq
  have hS_sym : (vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma)⁻¹ᵀ =
      (vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma)⁻¹ := hS.inv.isHermitian.isSymm.eq
  rw [hA_sym]; congr 1
  simp only [Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_mul, transpose_transpose,
    hA_sym, hS_sym, Matrix.mul_assoc]

/-- **Positive semidefiniteness of `W` in symmetric radiation diffusion**. -/
theorem posSemidef_localInvW_diffusion (hA : Ahat.PosDef) (hMa : Ma.PosSemidef)
    (hS : (vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma).PosDef) :
    (localInvW Ahat (-Dhatᵀ) Dhat Ma).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_localInvW_diffusion hA hS) fun x ↦ ?_
  rw [star_trivial, localInvW_diffusion_quad_decomp hA hS x]
  exact add_nonneg
    (by simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg _)
    (by simpa only [star_trivial] using hMa.dotProduct_mulVec_nonneg _)

/-- **Positive semidefiniteness of the symmetric hybridized diffusion operator `H`**. -/
theorem posSemidef_hybridReducedOp_diffusion [Finite l] (C₁ : Matrix l n ℝ)
    (hA : Ahat.PosDef) (hMa : Ma.PosSemidef)
    (hS : (vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma).PosDef) :
    (hybridReducedOp Ahat (-Dhatᵀ) Dhat Ma C₁ C₁ᵀ).PosSemidef := by
  rw [hybridReducedOp_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_localInvW_diffusion hA hMa hS).mul_mul_conjTranspose_same C₁

/-- **Positive definiteness of `W` under positive absorption**: when `Ahat.PosDef` and `Ma.PosDef`,
`localInvW Ahat (-Dhatᵀ) Dhat Ma` is symmetric positive definite. -/
theorem posDef_localInvW_diffusion (Dhat : Matrix m n ℝ) (hA : Ahat.PosDef) (hMa : Ma.PosDef) :
    (localInvW Ahat (-Dhatᵀ) Dhat Ma).PosDef := by
  have hS := posDef_vefSchurComplement_of_posDef Dhat hA hMa
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_localInvW_diffusion hA hS) fun x hx ↦ ?_
  rw [star_trivial, localInvW_diffusion_quad_decomp hA hS x]
  let y : m → ℝ := (vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma)⁻¹ *ᵥ (Dhat *ᵥ (Ahat⁻¹ *ᵥ x))
  let w : n → ℝ := x - Dhatᵀ *ᵥ y
  have h1 : 0 ≤ w ⬝ᵥ Ahat⁻¹ *ᵥ w := by
    simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg w
  have h2 : 0 ≤ y ⬝ᵥ Ma *ᵥ y := by
    simpa only [star_trivial] using hMa.posSemidef.dotProduct_mulVec_nonneg y
  by_cases hy : y = 0
  · have hw : w ≠ 0 := by dsimp only [w]; rw [hy, mulVec_zero, sub_zero]; exact hx
    linarith [show 0 < w ⬝ᵥ Ahat⁻¹ *ᵥ w by
      simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos hw]
  · linarith [show 0 < y ⬝ᵥ Ma *ᵥ y by simpa only [star_trivial] using hMa.dotProduct_mulVec_pos hy]

/-- **Positive definiteness of the reduced hybridized diffusion operator `H`**: when `Ahat.PosDef`,
`Ma.PosDef`, and `C₁.HasFullRowRank`, `H = C₁ * W * C₁ᵀ` is symmetric positive definite. -/
theorem posDef_hybridReducedOp_diffusion [Finite l] (Dhat : Matrix m n ℝ) {C₁ : Matrix l n ℝ}
    (hA : Ahat.PosDef) (hMa : Ma.PosDef) (hC₁ : C₁.HasFullRowRank) :
    (hybridReducedOp Ahat (-Dhatᵀ) Dhat Ma C₁ C₁ᵀ).PosDef := by
  rw [hybridReducedOp_def]
  exact hC₁.posDef_mul_mul_transpose (posDef_localInvW_diffusion Dhat hA hMa)
end FiniteFlux
end SymmetricDiffusionSPD

/-! ### 4. Non-Vacuous Concrete Witness with Zero Absorption (`Ma = 0`) -/

section ConcreteWitness

/-- Concrete witness of $3 \times 3$ hybridized static condensation on `Fin 2 × Fin 1 × Fin 1`
with singular `Ma = 0` (`¬ IsUnit Ma`), where `Ahat.PosDef`, `Shat.PosDef`, `localInvBlock` inverts
`vefBlockMatrix`, and the condensed operator `H` is positive definite. -/
theorem exists_hybridVEF_zero_absorption_witness :
    ∃ (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (Dhat : Matrix (Fin 1) (Fin 2) ℝ)
      (Ma : Matrix (Fin 1) (Fin 1) ℝ) (C₁ : Matrix (Fin 1) (Fin 2) ℝ),
      Ma = 0 ∧ ¬ IsUnit Ma ∧ Ahat.PosDef ∧
      (vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma).PosDef ∧
      vefBlockMatrix Ahat (-Dhatᵀ) Dhat Ma * localInvBlock Ahat (-Dhatᵀ) Dhat Ma = 1 ∧
      (hybridReducedOp Ahat (-Dhatᵀ) Dhat Ma C₁ C₁ᵀ).PosDef := by
  let Ahat : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Dhat : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let Ma : Matrix (Fin 1) (Fin 1) ℝ := 0
  let C₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  have hMa_not_unit : ¬ IsUnit Ma := by rw [Matrix.isUnit_iff_isUnit_det]; simp [Ma]
  have hA : Ahat.PosDef := PosDef.one
  have hD : Dhat.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]
    intro y; refine ⟨fun j ↦ if j = 0 then y 0 else 0, ?_⟩
    ext i; rw [Fin.eq_zero i]; simp [Dhat, mulVec, dotProduct]
  have hS := posDef_vefSchurComplement_of_hasFullRowRank hA PosSemidef.zero hD
  have hH_psd := posSemidef_hybridReducedOp_diffusion C₁ hA PosSemidef.zero hS
  have hH_pos : (hybridReducedOp Ahat (-Dhatᵀ) Dhat Ma C₁ C₁ᵀ).PosDef := by
    refine hH_psd.posDef_iff_det_ne_zero.mpr ?_
    have hS_one : vefSchurComplement Ahat (-Dhatᵀ) Dhat Ma = 1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, vefSchurComplement_neg_transpose]
      simp [Ahat, Dhat, Ma, Matrix.mul_apply]
    have hH_one : hybridReducedOp Ahat (-Dhatᵀ) Dhat Ma C₁ C₁ᵀ = 1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, hybridReducedOp_def, localInvW_def, hS_one]
      simp [Ahat, Dhat, C₁, Matrix.mul_apply]
    rw [hH_one, det_one]; exact one_ne_zero
  exact ⟨Ahat, Dhat, Ma, C₁, rfl, hMa_not_unit, hA, hS,
    vefBlockMatrix_mul_localInvBlock hA.isUnit hS.isUnit, hH_pos⟩

end ConcreteWitness

end Papers.arxiv_2301_04758
