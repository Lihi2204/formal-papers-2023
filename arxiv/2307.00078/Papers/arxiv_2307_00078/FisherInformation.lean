module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don-Roberts Emenonye, Harpreet S. Dhillon,
   R. Michael Buehrer, "On the Limits of Single Anchor Localization: Near-Field vs Far-Field",
   arXiv:2307.00078 (v1), https://arxiv.org/abs/2307.00078. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Gaussian Fisher Information Matrix and Cramér–Rao Lower Bound

Formalizes the complex-Gaussian Fisher Information Matrix (FIM), quadratic-form identities,
positive-semidefiniteness nullspace characterization, the Cramér–Rao lower bound connection to
`InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral`, and the $8 \times 8$ block
partitioning with complex path-gain orthogonality (`arXiv:2307.00078v1`, Section III).

## Main declarations

- `Papers.arxiv_2307_00078.gaussianFIM`: Fisher Information Matrix for a multi-transmission
  complex Gaussian observation model with noise variance $\sigma^2$.
- `Papers.arxiv_2307_00078.gaussianFIM_quadForm_eq`,
  `Papers.arxiv_2307_00078.gaussianFIM_posSemidef`,
  `Papers.arxiv_2307_00078.gaussianFIM_posDef_of_inj`: exact quadratic-form identity, positive
  semidefiniteness, and injectivity criterion for strict positive definiteness.
- `Papers.arxiv_2307_00078.posSemidef_quad_nonneg`,
  `Papers.arxiv_2307_00078.mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero`: quadratic
  nonnegativity and null-vector criterion for positive-semidefinite matrices.
- `Papers.arxiv_2307_00078.cramerRaoBoundHolds`,
  `Papers.arxiv_2307_00078.cramerRaoBoundHolds.posDef`,
  `Papers.arxiv_2307_00078.cramerRaoBoundHolds.posSemidef_sub_inv`,
  `Papers.arxiv_2307_00078.not_cramerRaoBoundHolds_of_not_posDef`,
  `Papers.arxiv_2307_00078.not_cramerRaoBoundHolds_zero`,
  `Papers.arxiv_2307_00078.cramerRaoBoundHolds_of_fisherMatrix`,
  `Papers.arxiv_2307_00078.exists_cramerRaoBoundHolds_of_fisherMatrix_fin2`: matrix
  Loewner-order Cramér–Rao lower bound guarded by `J.PosDef`, projection and singular-FIM
  rejection lemmas, connection to `InformationTheory.fisherMatrix`, and non-degenerate
  `Fin 2` witness.
- `Papers.arxiv_2307_00078.fimBlock8x8`,
  `Papers.arxiv_2307_00078.gaussianFIM_complexGain_orth`: $8 \times 8$ FIM block partitioning
  and complex path-gain orthogonality $J_{\beta_{\mathrm{R}}, \beta_{\mathrm{I}}} = 0$.

## Source correspondence

- `main.tex` Section III Definition 1
  (`\label{definition_FIM_1_fundamentals}`, Eq. `(4)`,
  lines 528–541) and Gaussian inner-product formula (line 557): `gaussianFIM`,
  `cramerRaoBoundHolds`, `cramerRaoBoundHolds_of_fisherMatrix`, `gaussianFIM_isSymm`,
  `gaussianFIM_posSemidef`.
- `main.tex` Section III Eq. `(5)`
  (`\label{equ:FIM_parameter_matrix}`, lines 545–556): `fimBlock8x8`,
  `gaussianFIM_complexGain_orth`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Matrix MeasureTheory

/-! ### 1. Gaussian Fisher Information Matrix and Quadratic-Form Identities -/

/-- Fisher Information Matrix $\mathbf{J}_{\boldsymbol{\eta}} \in \mathbb{R}^{\iota \times \iota}$
for $T$ complex Gaussian observations $\mathbf{y}_t \sim \mathcal{CN}(\boldsymbol{\mu}_t
(\boldsymbol{\eta}), \sigma^2 \mathbf{I}_{N_U})$, defined by
$[\mathbf{J}]_{i,j} = \frac{2}{\sigma^2} \sum_{t=1}^T \Re\left\{\left(\frac{\partial
\boldsymbol{\mu}_t}{\partial \eta_i}\right)^H \frac{\partial \boldsymbol{\mu}_t}{\partial
\eta_j}\right\}$. -/
@[expose] def gaussianFIM {ι : Type*} {T NU : ℕ} (σSq : ℝ) (dμ : ι → Fin T → Fin NU → ℂ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
      Complex.re (star (dμ i t u) * dμ j t u)

/-- Entry `(i, j)` of `gaussianFIM`. -/
@[simp]
theorem gaussianFIM_apply {ι : Type*} {T NU : ℕ} (σSq : ℝ) (dμ : ι → Fin T → Fin NU → ℂ)
    (i j : ι) :
    gaussianFIM σSq dμ i j =
      (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμ i t u) * dμ j t u) := rfl

/-- The Gaussian Fisher Information Matrix is symmetric: $\mathbf{J}^T = \mathbf{J}$. -/
theorem gaussianFIM_isSymm {ι : Type*} {T NU : ℕ} (σSq : ℝ) (dμ : ι → Fin T → Fin NU → ℂ) :
    (gaussianFIM σSq dμ).IsSymm := by
  ext i j
  simp only [transpose_apply, gaussianFIM_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hconj : star (star (dμ i t u) * dμ j t u) = star (dμ j t u) * dμ i t u := by
    simp [mul_comm]
  rw [← hconj, Complex.star_def, Complex.conj_re]

/-- The Gaussian Fisher Information Matrix is Hermitian as a real matrix. -/
theorem gaussianFIM_isHermitian {ι : Type*} {T NU : ℕ} (σSq : ℝ) (dμ : ι → Fin T → Fin NU → ℂ) :
    (gaussianFIM σSq dμ).IsHermitian :=
  gaussianFIM_isSymm σSq dμ

/-- Exact vector quadratic form of `gaussianFIM`:
$\mathbf{x}^T \mathbf{J} \mathbf{x} = \frac{2}{\sigma^2} \sum_{t,u} \left|\sum_i x_i
\frac{\partial \mu_{t,u}}{\partial \eta_i}\right|^2$. -/
theorem gaussianFIM_quadForm_eq {ι : Type*} [Fintype ι] {T NU : ℕ} (σSq : ℝ)
    (dμ : ι → Fin T → Fin NU → ℂ) (x : ι → ℝ) :
    x ⬝ᵥ (gaussianFIM σSq dμ *ᵥ x) =
      (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
        Complex.normSq (∑ i : ι, (x i : ℂ) * dμ i t u) := by
  have hinner : ∀ t : Fin T, ∀ u : Fin NU,
      Complex.normSq (∑ i : ι, (x i : ℂ) * dμ i t u) =
        ∑ i : ι, ∑ j : ι, x i * Complex.re (star (dμ i t u) * dμ j t u) * x j := by
    intro t u
    rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    x ⬝ᵥ (gaussianFIM σSq dμ *ᵥ x)
        = ∑ i : ι, ∑ j : ι, x i * gaussianFIM σSq dμ i j * x j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : ι, ∑ j : ι, x i * ((2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
          Complex.re (star (dμ i t u) * dμ j t u)) * x j := by
        simp only [gaussianFIM_apply]
    _ = ∑ i : ι, ∑ t : Fin T, ∑ j : ι, ∑ u : Fin NU,
          (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc
          (∑ j : ι, x i * ((2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
              Complex.re (star (dμ i t u) * dμ j t u)) * x j)
              = ∑ j : ι, ∑ t : Fin T, ∑ u : Fin NU,
                  (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ ↦ by ring
          _ = ∑ t : Fin T, ∑ j : ι, ∑ u : Fin NU,
                (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j) :=
              Finset.sum_comm
    _ = ∑ t : Fin T, ∑ i : ι, ∑ j : ι, ∑ u : Fin NU,
          (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j) :=
        Finset.sum_comm
    _ = (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
          ∑ i : ι, ∑ j : ι, x i * Complex.re (star (dμ i t u) * dμ j t u) * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hswap2 :
            (∑ i : ι, ∑ j : ι, ∑ u : Fin NU,
                (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j)) =
            ∑ i : ι, ∑ u : Fin NU, ∑ j : ι,
                (2 / σSq) * (x i * Complex.re (star (dμ i t u) * dμ j t u) * x j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        rw [hswap2, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
          Complex.normSq (∑ i : ι, (x i : ℂ) * dμ i t u) := by
        simp_rw [hinner]

/-- Conversion between `Finsupp` matrix quadratic forms and `v ⬝ᵥ (A *ᵥ v)` on finite index
types. -/
theorem finsupp_sum_eq_dotProduct_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (v : ι → ℝ) :
    ((Finsupp.equivFunOnFinite.symm v).sum fun i zi ↦
      (Finsupp.equivFunOnFinite.symm v).sum fun j zj ↦ star zi * A i j * zj) =
      v ⬝ᵥ (A *ᵥ v) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, star_trivial, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    ring

/-- `Finsupp` quadratic-form identity for `gaussianFIM`. -/
theorem gaussianFIM_finsupp_quadForm_eq {ι : Type*} [Fintype ι] {T NU : ℕ} (σSq : ℝ)
    (dμ : ι → Fin T → Fin NU → ℂ) (x : ι →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * gaussianFIM σSq dμ i j * xj) =
      (2 / σSq) * ∑ t : Fin T, ∑ u : Fin NU,
        Complex.normSq (∑ i : ι, (x i : ℂ) * dμ i t u) := by
  have h1 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * gaussianFIM σSq dμ i j * xj) =
      x ⬝ᵥ (gaussianFIM σSq dμ *ᵥ x) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, gaussianFIM_quadForm_eq]

/-- The Gaussian Fisher Information Matrix is positive semidefinite whenever $\sigma^2 \ge 0$. -/
theorem gaussianFIM_posSemidef {ι : Type*} [Finite ι] {T NU : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (dμ : ι → Fin T → Fin NU → ℂ) :
    (gaussianFIM σSq dμ).PosSemidef := by
  have := Fintype.ofFinite ι
  refine ⟨gaussianFIM_isHermitian σSq dμ, fun x ↦ ?_⟩
  rw [gaussianFIM_finsupp_quadForm_eq]
  refine mul_nonneg (div_nonneg (by norm_num) hσ) ?_
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun u _ ↦ Complex.normSq_nonneg _

/-- Positive definiteness of `gaussianFIM` when $\sigma^2 > 0$ and the real linear map
$x \mapsto \sum_i x_i \frac{\partial \boldsymbol{\mu}}{\partial \eta_i}$ is injective. -/
theorem gaussianFIM_posDef_of_inj {ι : Type*} [Fintype ι] {T NU : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (dμ : ι → Fin T → Fin NU → ℂ)
    (hinj : ∀ x : ι → ℝ, (∀ (t : Fin T) (u : Fin NU), ∑ i : ι, (x i : ℂ) * dμ i t u = 0) →
      x = 0) :
    (gaussianFIM σSq dμ).PosDef := by
  have hpsd := gaussianFIM_posSemidef hσ.le dμ
  refine ⟨hpsd.1, fun {x} hx ↦ ?_⟩
  refine lt_of_le_of_ne (hpsd.2 x) (Ne.symm ?_)
  intro hzero
  rw [gaussianFIM_finsupp_quadForm_eq] at hzero
  have h2σ : (2 / σSq : ℝ) ≠ 0 := (div_pos (by norm_num) hσ).ne'
  have hsum0 : (∑ t : Fin T, ∑ u : Fin NU,
      Complex.normSq (∑ i : ι, (x i : ℂ) * dμ i t u)) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left h2σ
  have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
    Finset.sum_nonneg fun u _ ↦ Complex.normSq_nonneg _).mp hsum0
  have hlin : ∀ (t : Fin T) (u : Fin NU), ∑ i : ι, (x i : ℂ) * dμ i t u = 0 := fun t u ↦
    Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
      Complex.normSq_nonneg _).mp (ht0 t (Finset.mem_univ t)) u (Finset.mem_univ u))
  exact hx (DFunLike.ext' (hinj (fun i ↦ x i) hlin))

/-- Nonnegativity of `v ⬝ᵥ (A *ᵥ v)` for any positive-semidefinite real matrix `A`. -/
theorem posSemidef_quad_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  rw [← finsupp_sum_eq_dotProduct_mulVec]
  exact hA.2 _

/-- Any vector achieving zero quadratic form `c ⬝ᵥ (A *ᵥ c) = 0` on a positive-semidefinite
real matrix `A` lies in the nullspace `A *ᵥ c = 0`. -/
theorem mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {c : ι → ℝ} (hc : c ⬝ᵥ (A *ᵥ c) = 0) :
    A *ᵥ c = 0 := by
  classical
  ext i
  set w : ι → ℝ := Pi.single i 1
  have hquad : ∀ r : ℝ, 0 ≤ (c + r • w) ⬝ᵥ (A *ᵥ (c + r • w)) := fun r ↦
    posSemidef_quad_nonneg hA (c + r • w)
  have hsym : ∀ u v : ι → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    intro u v
    calc
      u ⬝ᵥ (A *ᵥ v) = (u ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec u A v
      _ = (Aᵀ *ᵥ u) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = (A *ᵥ u) ⬝ᵥ v := by rw [hA.1.isSymm.eq]
      _ = v ⬝ᵥ (A *ᵥ u) := dotProduct_comm _ _
  have hexp : ∀ r : ℝ,
      (c + r • w) ⬝ᵥ (A *ᵥ (c + r • w)) =
        c ⬝ᵥ (A *ᵥ c) + 2 * r * (w ⬝ᵥ (A *ᵥ c)) + r ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
    intro r
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hsym c w]
    ring
  set b : ℝ := w ⬝ᵥ (A *ᵥ c)
  set a : ℝ := w ⬝ᵥ (A *ᵥ w)
  have hpoly : ∀ r : ℝ, 0 ≤ 2 * r * b + r ^ 2 * a := by
    intro r
    have h := hquad r
    rw [hexp r, hc, zero_add] at h
    exact h
  have hb0 : b = 0 := by
    by_contra hb
    have h1 := hpoly (-b / (a + 1))
    have ha0 : 0 ≤ a := by
      have h0 := hquad 1
      rw [hexp 1, hc] at h0
      have hm1 := hquad (-1)
      rw [hexp (-1), hc] at hm1
      linarith
    have ha1 : 0 < a + 1 := by linarith
    have hneg : 2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a =
        -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
      field_simp [ha1.ne']
      ring
    rw [hneg] at h1
    have hnum : 0 < b ^ 2 * (a + 2) := mul_pos (sq_pos_of_ne_zero hb) (by linarith)
    have hden : 0 < (a + 1) ^ 2 := sq_pos_of_pos ha1
    have hlt : -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) hden
    linarith
  simpa [b, w, dotProduct] using hb0

/-! ### 2. Cramér–Rao Lower Bound and Block FIM Structure -/

/-- Information inequality (Cramér–Rao bound, `main.tex` Def. 1, line 539): an error covariance
matrix $\mathbf{C}$ satisfies $\mathbf{C} \succeq \mathbf{J}_{\boldsymbol{\eta}}^{-1}$ when
$\mathbf{J}_{\boldsymbol{\eta}}$ is positive definite and $\mathbf{C} -
\mathbf{J}_{\boldsymbol{\eta}}^{-1}$ is positive semidefinite. The `J.PosDef` conjunct guards
against Mathlib's totalized `Matrix.inv` (`J⁻¹ = 0`) on singular Fisher information matrices. -/
@[expose] def cramerRaoBoundHolds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Cov J : Matrix ι ι ℝ) : Prop :=
  J.PosDef ∧ (Cov - J⁻¹).PosSemidef

/-- Definitional equivalence for `cramerRaoBoundHolds`. -/
theorem cramerRaoBoundHolds_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Cov J : Matrix ι ι ℝ) :
    cramerRaoBoundHolds Cov J ↔ J.PosDef ∧ (Cov - J⁻¹).PosSemidef := Iff.rfl

/-- Extract positive definiteness of the Fisher information matrix from `cramerRaoBoundHolds`. -/
theorem cramerRaoBoundHolds.posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Cov J : Matrix ι ι ℝ} (h : cramerRaoBoundHolds Cov J) : J.PosDef := h.1

/-- Extract the Loewner-order inequality `(Cov - J⁻¹).PosSemidef` from `cramerRaoBoundHolds`. -/
theorem cramerRaoBoundHolds.posSemidef_sub_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Cov J : Matrix ι ι ℝ} (h : cramerRaoBoundHolds Cov J) : (Cov - J⁻¹).PosSemidef := h.2

/-- Negative guard: `cramerRaoBoundHolds Cov J` fails whenever `J` is not positive definite. -/
theorem not_cramerRaoBoundHolds_of_not_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Cov J : Matrix ι ι ℝ} (hJ : ¬ J.PosDef) : ¬ cramerRaoBoundHolds Cov J :=
  fun h ↦ hJ h.posDef

/-- Negative guard: on any nonempty parameter space, `cramerRaoBoundHolds Cov 0` is false,
blocking vacuous satisfaction via Mathlib's totalized `0⁻¹ = 0`. -/
theorem not_cramerRaoBoundHolds_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Cov : Matrix ι ι ℝ) : ¬ cramerRaoBoundHolds Cov (0 : Matrix ι ι ℝ) := by
  refine not_cramerRaoBoundHolds_of_not_posDef fun h0 ↦ ?_
  have hdiag : (0 : ℝ) < (0 : Matrix ι ι ℝ) (Classical.arbitrary ι) (Classical.arbitrary ι) :=
    h0.diag_pos
  simp at hdiag

/-- **Multivariate Cramér–Rao Bound (`main.tex` Def. 1, line 539)**:
For any finite-measure regular parametric score operator $S : (\iota \to \mathbb{R}) \to_L
L^2(\mu)$ with positive-definite `InformationTheory.fisherMatrix S` and any square-integrable
unbiased estimator $T : \Omega \to (\iota \to \mathbb{R})$ (`J = 1` in the covariance identity),
the error covariance matrix `Cov i j = ∫ x, (T x i - m i) * (T x j - m j) ∂μ` satisfies
`cramerRaoBoundHolds Cov (InformationTheory.fisherMatrix S)`. -/
theorem cramerRaoBoundHolds_of_fisherMatrix {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype ι] [DecidableEq ι]
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ} (hS : (InformationTheory.fisherMatrix S).PosDef)
    {T : Ω → (ι → ℝ)} (hT : ∀ a : ι, MemLp (fun x ↦ T x a) 2 μ)
    (hcov : ∀ (v w : ι → ℝ),
      w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) * (S v) x ∂μ) :
    let m : ι → ℝ := fun a ↦ ∫ y, T y a ∂μ
    let Cov : Matrix ι ι ℝ := Matrix.of fun i j ↦ ∫ x, (T x i - m i) * (T x j - m j) ∂μ
    cramerRaoBoundHolds Cov (InformationTheory.fisherMatrix S) := by
  classical
  dsimp only
  set m : ι → ℝ := fun a ↦ ∫ y, T y a ∂μ
  set Cov : Matrix ι ι ℝ := Matrix.of fun i j ↦ ∫ x, (T x i - m i) * (T x j - m j) ∂μ
  have hint_prod : ∀ i j : ι, Integrable (fun x ↦ (T x i - m i) * (T x j - m j)) μ := by
    intro i j
    have hi : MemLp (fun x ↦ T x i - m i) 2 μ := (hT i).sub (memLp_const (m i))
    have hj : MemLp (fun x ↦ T x j - m j) 2 μ := (hT j).sub (memLp_const (m j))
    exact hi.integrable_mul hj
  have hsum_int_fn : ∀ (s : Finset ι) (g : ι → Ω → ℝ),
      (∀ k ∈ s, Integrable (g k) μ) →
      Integrable (fun x ↦ ∑ k ∈ s, g k x) μ ∧
        (∑ k ∈ s, ∫ x, g k x ∂μ) = ∫ x, ∑ k ∈ s, g k x ∂μ := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ _, by simp⟩
    | @insert k s hk ih =>
      have hk_int : Integrable (g k) μ := hg k (Finset.mem_insert_self k s)
      have hs_int : ∀ a ∈ s, Integrable (g a) μ := fun a ha ↦ hg a (Finset.mem_insert_of_mem ha)
      rcases ih hs_int with ⟨hsum_i, hsum_eq⟩
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert hk]
        exact hk_int.add hsum_i
      · simp only [Finset.sum_insert hk, hsum_eq]
        exact (MeasureTheory.integral_add hk_int hsum_i).symm
  have hCovHerm : Cov.IsHermitian := by
    ext i j
    simp only [Cov, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hJInvHerm : (InformationTheory.fisherMatrix S)⁻¹.IsHermitian := hS.inv.1
  have hquad_cov : ∀ w : ι → ℝ,
      w ⬝ᵥ (Cov *ᵥ w) = ∫ x, (w ⬝ᵥ (T x - m)) ^ 2 ∂μ := by
    intro w
    have h1 : ∀ i : ι,
        Integrable (fun x ↦ ∑ j : ι, w i * w j * ((T x i - m i) * (T x j - m j))) μ ∧
        (∑ j : ι, w i * w j * ∫ x, (T x i - m i) * (T x j - m j) ∂μ) =
          ∫ x, (∑ j : ι, w i * w j * ((T x i - m i) * (T x j - m j))) ∂μ := by
      intro i
      have hsub := hsum_int_fn Finset.univ
        (fun j x ↦ w i * w j * ((T x i - m i) * (T x j - m j)))
        (fun j _ ↦ (hint_prod i j).const_mul _)
      refine ⟨hsub.1, ?_⟩
      rw [← hsub.2]
      refine Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
    have h2 := hsum_int_fn Finset.univ
      (fun i x ↦ ∑ j : ι, w i * w j * ((T x i - m i) * (T x j - m j)))
      (fun i _ ↦ (h1 i).1)
    have hsum_int :
        (∑ i : ι, ∑ j : ι, w i * w j * ∫ x, (T x i - m i) * (T x j - m j) ∂μ) =
        ∫ x, (∑ i : ι, ∑ j : ι, w i * w j * ((T x i - m i) * (T x j - m j))) ∂μ := by
      rw [← h2.2]
      refine Finset.sum_congr rfl fun i _ ↦ (h1 i).2
    calc
      w ⬝ᵥ (Cov *ᵥ w)
          = ∑ i : ι, ∑ j : ι, w i * w j * ∫ x, (T x i - m i) * (T x j - m j) ∂μ := by
            simp only [dotProduct, Matrix.mulVec, Cov, Matrix.of_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∫ x, (∑ i : ι, ∑ j : ι, w i * w j * ((T x i - m i) * (T x j - m j))) ∂μ := hsum_int
      _ = ∫ x, (w ⬝ᵥ (T x - m)) ^ 2 ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            simp only [dotProduct, Pi.sub_apply, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcr := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral hS hT (J := 1)
    (fun v w ↦ by simpa [Matrix.one_mulVec] using hcov v w)
  refine ⟨hS, hCovHerm.sub hJInvHerm, fun x ↦ ?_⟩
  have hquad_sub :
      (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * (Cov - (InformationTheory.fisherMatrix S)⁻¹) i j * xj) =
      (x : ι → ℝ) ⬝ᵥ (Cov *ᵥ (x : ι → ℝ)) -
        (x : ι → ℝ) ⬝ᵥ ((InformationTheory.fisherMatrix S)⁻¹ *ᵥ (x : ι → ℝ)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hrow : ∀ i : ι,
        (x.sum fun j xj ↦
          star (x i) * (Cov - (InformationTheory.fisherMatrix S)⁻¹) i j * xj) =
        x i * (Cov *ᵥ (x : ι → ℝ)) i -
          x i * ((InformationTheory.fisherMatrix S)⁻¹ *ᵥ (x : ι → ℝ)) i := by
      intro i
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [star_trivial, Matrix.sub_apply, Matrix.mulVec, dotProduct, mul_sub, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow, Finset.sum_sub_distrib, dotProduct]
  rw [hquad_sub, hquad_cov (x : ι → ℝ)]
  have hxcr := hcr (x : ι → ℝ)
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hxcr
  linarith

/-- Unconditional non-vacuity witness for `cramerRaoBoundHolds_of_fisherMatrix` and
`cramerRaoBoundHolds` on `Bool × Bool` with two real parameters (`Fin 2 → ℝ`). -/
theorem exists_cramerRaoBoundHolds_of_fisherMatrix_fin2 :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 μ) (T : Bool × Bool → (Fin 2 → ℝ)),
      (InformationTheory.fisherMatrix S).PosDef ∧
      (∀ a : Fin 2, MemLp (fun x ↦ T x a) 2 μ) ∧
      (∀ (v w : Fin 2 → ℝ),
        w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) * (S v) x ∂μ) ∧
      let m : Fin 2 → ℝ := fun a ↦ ∫ y, T y a ∂μ
      let Cov : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ ∫ x, (T x i - m i) * (T x j - m j) ∂μ
      cramerRaoBoundHolds Cov (InformationTheory.fisherMatrix S) := by
  rcases InformationTheory.exists_cramerRao_equality_fin2 with
    ⟨μ, hprob, S₀, T₀, _, hfisher_id, hcov₀, _⟩
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let S : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 μ := S₀.comp e.symm.toContinuousLinearMap
  let T : Bool × Bool → (Fin 2 → ℝ) := fun x ↦ e (T₀ x)
  have hinj₀ : Function.Injective S₀ :=
    (InformationTheory.injective_fisherOperator_iff S₀).mp
      (by rw [hfisher_id]; exact Function.injective_id)
  have hS : (InformationTheory.fisherMatrix S).PosDef :=
    (InformationTheory.posDef_fisherMatrix_iff_injective S).mpr (hinj₀.comp e.symm.injective)
  have hT : ∀ a : Fin 2, MemLp (fun x ↦ T x a) 2 μ := fun _ ↦ MemLp.of_discrete
  have hmean : e (∫ y, T₀ y ∂μ) = fun a ↦ ∫ y, T y a ∂μ := by
    ext a
    have hcomm : e (∫ y, T₀ y ∂μ) = ∫ y, e (T₀ y) ∂μ :=
      (e.toContinuousLinearMap.integral_comp_comm Integrable.of_finite).symm
    rw [hcomm]
    exact MeasureTheory.eval_integral (fun _ ↦ Integrable.of_finite) a
  have hcov : ∀ (v w : Fin 2 → ℝ),
      w ⬝ᵥ v = ∫ x, (w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) * (S v) x ∂μ := by
    intro v w
    have h0 := hcov₀ (e.symm v) (e.symm w)
    have hinner_vw : inner ℝ (e.symm v) (e.symm w) = w ⬝ᵥ v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
    rw [hinner_vw] at h0
    refine h0.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    have hinner_Tx :
        inner ℝ (e.symm w) (T₀ x - ∫ y, T₀ y ∂μ) =
          w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (T₀ x - ∫ y, T₀ y ∂μ).ofLp ⬝ᵥ w = w ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)
      rw [dotProduct_comm, ← hmean]
      rfl
    dsimp only
    rw [hinner_Tx]
    rfl
  exact ⟨μ, hprob, S, T, hS, hT, hcov, cramerRaoBoundHolds_of_fisherMatrix hS hT hcov⟩

/-- $4 \times 4$ block-matrix assembly of the $8 \times 8$ FIM
$\mathbf{J}_{\boldsymbol{\eta}}$ for $\boldsymbol{\eta} = [\mathbf{p}_U, \mathbf{\Phi}_B,
\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T \in \mathbb{R}^{(3 \oplus 3) \oplus (1 \oplus 1)}$. -/
@[expose] def fimBlock8x8
    (Jpp JpΦ : Matrix (Fin 3) (Fin 3) ℝ) (JpR JpI : Matrix (Fin 3) (Fin 1) ℝ)
    (JΦΦ : Matrix (Fin 3) (Fin 3) ℝ) (JΦR JΦI : Matrix (Fin 3) (Fin 1) ℝ)
    (JRR JRI JII : Matrix (Fin 1) (Fin 1) ℝ) :
    Matrix ((Fin 3 ⊕ Fin 3) ⊕ (Fin 1 ⊕ Fin 1)) ((Fin 3 ⊕ Fin 3) ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks Jpp JpΦ JpΦᵀ JΦΦ)
    (Matrix.fromBlocks JpR JpI JΦR JΦI)
    (Matrix.fromBlocks JpRᵀ JΦRᵀ JpIᵀ JΦIᵀ)
    (Matrix.fromBlocks JRR JRI JRIᵀ JII)

/-- Definitional expansion of `fimBlock8x8`. -/
theorem fimBlock8x8_def
    (Jpp JpΦ : Matrix (Fin 3) (Fin 3) ℝ) (JpR JpI : Matrix (Fin 3) (Fin 1) ℝ)
    (JΦΦ : Matrix (Fin 3) (Fin 3) ℝ) (JΦR JΦI : Matrix (Fin 3) (Fin 1) ℝ)
    (JRR JRI JII : Matrix (Fin 1) (Fin 1) ℝ) :
    fimBlock8x8 Jpp JpΦ JpR JpI JΦΦ JΦR JΦI JRR JRI JII =
      Matrix.fromBlocks
        (Matrix.fromBlocks Jpp JpΦ JpΦᵀ JΦΦ)
        (Matrix.fromBlocks JpR JpI JΦR JΦI)
        (Matrix.fromBlocks JpRᵀ JΦRᵀ JpIᵀ JΦIᵀ)
        (Matrix.fromBlocks JRR JRI JRIᵀ JII) := rfl

/-- When $\frac{\partial \boldsymbol{\mu}_t}{\partial \beta_{\mathrm{I}}} = j
\frac{\partial \boldsymbol{\mu}_t}{\partial \beta_{\mathrm{R}}}$, the complex path-gain
diagonal entries of the FIM are equal ($J_{\beta_{\mathrm{R}}, \beta_{\mathrm{R}}} =
J_{\beta_{\mathrm{I}}, \beta_{\mathrm{I}}}$) and their cross-information vanishes
($J_{\beta_{\mathrm{R}}, \beta_{\mathrm{I}}} = 0$). -/
theorem gaussianFIM_complexGain_orth {T NU : ℕ} (σSq : ℝ)
    (dμR dμI : Fin T → Fin NU → ℂ)
    (hI : ∀ t u, dμI t u = Complex.I * dμR t u) :
    let J := gaussianFIM σSq (fun b : Fin 2 ↦ if b = 0 then dμR else dμI)
    J 0 0 = J 1 1 ∧ J 0 1 = 0 ∧ J 1 0 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [gaussianFIM_apply, ↓reduceIte, one_ne_zero]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [hI t u, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [gaussianFIM_apply, ↓reduceIte, one_ne_zero]
    have hzero : ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμR t u) * dμI t u) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      rw [hI t u]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hzero, mul_zero]
  · simp only [gaussianFIM_apply, ↓reduceIte, one_ne_zero]
    have hzero : ∑ t : Fin T, ∑ u : Fin NU, Complex.re (star (dμI t u) * dμR t u) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      rw [hI t u]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hzero, mul_zero]

end Papers.arxiv_2307_00078
