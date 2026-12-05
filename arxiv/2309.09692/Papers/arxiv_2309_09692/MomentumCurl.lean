module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomi Saleva, Jukka Tuomela, "A Method for
   Finding Exact Solutions to the 2D and 3D Euler-Boussinesq Equations in Lagrangian
   Coordinates", arXiv:2309.09692, https://arxiv.org/abs/2309.09692v1, DOI:
   https://doi.org/10.1007/s00021-023-00835-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09692.Defs
public import Papers.arxiv_2309_09692.LagrangianModel

/-!
# Spatial Curl Derivations of the 2D and 3D Lagrangian Momentum Equations

This module formalizes the spatial curl operator in 2D and 3D and carries out the explicit
curl derivations from Section 2.2 (`main.tex:214-240`) of Tomi Saleva and Jukka Tuomela,
*A Method for Finding Exact Solutions to the 2D and 3D Euler--Boussinesq Equations in Lagrangian
Coordinates* (`arXiv:2309.09692v1`):

1. `spatialCurl3D` and `spatialCurl2D`, curl of a gradient (`curl (∇p) = 0`), and the product
   rule for `curl (f • G)`.
2. Curl of the pullback acceleration field `w ↦ dφ(w, t)^T φ''(w, t)` in 3D and 2D.
3. Derivation of Eq. (2.8) and Eq. (2.9) by taking the 3D
   spatial curl of the heterogeneous Lagrangian momentum equation Eq. (2.6b).
4. Derivation of the 3D and 2D Boussinesq vorticity equations by taking the spatial curl of the
   standard Boussinesq momentum equation Eq. (2.7).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_09692

open Matrix BigOperators

/-! ### 3D and 2D spatial curl operators -/

/-- Three-dimensional spatial curl $\nabla \times F(z)$ of a vector field
$F : \mathbb{R}^3 \to \mathbb{R}^3$. -/
noncomputable def spatialCurl3D (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![partialDeriv 1 (fun w ↦ F w 2) z - partialDeriv 2 (fun w ↦ F w 1) z,
    partialDeriv 2 (fun w ↦ F w 0) z - partialDeriv 0 (fun w ↦ F w 2) z,
    partialDeriv 0 (fun w ↦ F w 1) z - partialDeriv 1 (fun w ↦ F w 0) z]

lemma spatialCurl3D_def (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) :
    spatialCurl3D F z =
      ![partialDeriv 1 (fun w ↦ F w 2) z - partialDeriv 2 (fun w ↦ F w 1) z,
        partialDeriv 2 (fun w ↦ F w 0) z - partialDeriv 0 (fun w ↦ F w 2) z,
        partialDeriv 0 (fun w ↦ F w 1) z - partialDeriv 1 (fun w ↦ F w 0) z] := by rfl

@[simp]
lemma spatialCurl3D_apply_zero (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) :
    spatialCurl3D F z 0 =
      partialDeriv 1 (fun w ↦ F w 2) z - partialDeriv 2 (fun w ↦ F w 1) z := by rfl

@[simp]
lemma spatialCurl3D_apply_one (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) :
    spatialCurl3D F z 1 =
      partialDeriv 2 (fun w ↦ F w 0) z - partialDeriv 0 (fun w ↦ F w 2) z := by rfl

@[simp]
lemma spatialCurl3D_apply_two (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) :
    spatialCurl3D F z 2 =
      partialDeriv 0 (fun w ↦ F w 1) z - partialDeriv 1 (fun w ↦ F w 0) z := by rfl

/-- Two-dimensional scalar spatial curl
$\partial_{z_1} F_2(z) - \partial_{z_2} F_1(z)$ of a vector field
$F : \mathbb{R}^2 \to \mathbb{R}^2$. -/
noncomputable def spatialCurl2D (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (z : Fin 2 → ℝ) : ℝ :=
  partialDeriv 0 (fun w ↦ F w 1) z - partialDeriv 1 (fun w ↦ F w 0) z

lemma spatialCurl2D_def (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (z : Fin 2 → ℝ) :
    spatialCurl2D F z =
      partialDeriv 0 (fun w ↦ F w 1) z - partialDeriv 1 (fun w ↦ F w 0) z := by rfl

@[simp]
lemma spatialCurl3D_zero (z : Fin 3 → ℝ) :
    spatialCurl3D (fun _ ↦ (0 : Fin 3 → ℝ)) z = 0 := by
  ext c; fin_cases c <;> simp

@[simp]
lemma spatialCurl2D_zero (z : Fin 2 → ℝ) :
    spatialCurl2D (fun _ ↦ (0 : Fin 2 → ℝ)) z = 0 := by
  rw [spatialCurl2D_def]; simp

private lemma crossProduct_apply_zero (u v : Fin 3 → ℝ) :
    crossProduct u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

private lemma crossProduct_apply_one (u v : Fin 3 → ℝ) :
    crossProduct u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

private lemma crossProduct_apply_two (u v : Fin 3 → ℝ) :
    crossProduct u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private lemma diff_spatialGrad_apply {n : ℕ} {f : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ} {j : Fin n}
    (hf : DifferentiableAt ℝ (fun w ↦ partialDeriv j f w) z) :
    DifferentiableAt ℝ (fun w ↦ spatialGrad f w j) z := by
  simpa only [spatialGrad_apply] using hf

private lemma partialDeriv_congr_of_eventuallyEq {n : ℕ} (i : Fin n)
    {f g : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ} (hfg : f =ᶠ[nhds z] g) :
    partialDeriv i f z = partialDeriv i g z := by
  rw [partialDeriv_def, partialDeriv_def, hfg.fderiv_eq]

private lemma spatialCurl3D_eq_zero_of_eq_zero_on {D : Set (Fin 3 → ℝ)}
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hD : IsOpen D) (hz : z ∈ D) (hF : ∀ w ∈ D, F w = 0) :
    spatialCurl3D F z = 0 := by
  have hcomp : ∀ (i j : Fin 3), partialDeriv i (fun w ↦ F w j) z = 0 := fun i j ↦ by
    have hev : (fun w ↦ F w j) =ᶠ[nhds z] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hz) fun w hw ↦ congr_fun (hF w hw) j
    rw [partialDeriv_congr_of_eventuallyEq i hev, partialDeriv_const]
  ext c; fin_cases c <;> simp [hcomp]

private lemma spatialCurl2D_eq_zero_of_eq_zero_on {D : Set (Fin 2 → ℝ)}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {z : Fin 2 → ℝ}
    (hD : IsOpen D) (hz : z ∈ D) (hF : ∀ w ∈ D, F w = 0) :
    spatialCurl2D F z = 0 := by
  have hcomp : ∀ (i j : Fin 2), partialDeriv i (fun w ↦ F w j) z = 0 := fun i j ↦ by
    have hev : (fun w ↦ F w j) =ᶠ[nhds z] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hz) fun w hw ↦ congr_fun (hF w hw) j
    rw [partialDeriv_congr_of_eventuallyEq i hev, partialDeriv_const]
  rw [spatialCurl2D_def, hcomp 0 1, hcomp 1 0, sub_self]

/-! ### Linearity, curl of gradient, and product rule -/

/-- Additivity of the 3D spatial curl. -/
theorem spatialCurl3D_add {F G : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hF : ∀ j : Fin 3, DifferentiableAt ℝ (fun w ↦ F w j) z)
    (hG : ∀ j : Fin 3, DifferentiableAt ℝ (fun w ↦ G w j) z) :
    spatialCurl3D (fun w ↦ F w + G w) z = spatialCurl3D F z + spatialCurl3D G z := by
  ext c
  fin_cases c
  · simp only [Fin.zero_eta, Pi.add_apply, spatialCurl3D_apply_zero,
      partialDeriv_add 1 (hF 2) (hG 2), partialDeriv_add 2 (hF 1) (hG 1)]
    ring
  · simp only [Fin.mk_one, Pi.add_apply, spatialCurl3D_apply_one,
      partialDeriv_add 2 (hF 0) (hG 0), partialDeriv_add 0 (hF 2) (hG 2)]
    ring
  · simp only [Fin.reduceFinMk, Pi.add_apply, spatialCurl3D_apply_two,
      partialDeriv_add 0 (hF 1) (hG 1), partialDeriv_add 1 (hF 0) (hG 0)]
    ring

/-- Additivity of the 2D spatial curl. -/
theorem spatialCurl2D_add {F G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {z : Fin 2 → ℝ}
    (hF : ∀ j : Fin 2, DifferentiableAt ℝ (fun w ↦ F w j) z)
    (hG : ∀ j : Fin 2, DifferentiableAt ℝ (fun w ↦ G w j) z) :
    spatialCurl2D (fun w ↦ F w + G w) z = spatialCurl2D F z + spatialCurl2D G z := by
  simp only [spatialCurl2D_def, Pi.add_apply, partialDeriv_add 0 (hF 1) (hG 1),
    partialDeriv_add 1 (hF 0) (hG 0)]
  ring

/-- Constant scalar homogeneity of the 3D spatial curl. -/
theorem spatialCurl3D_const_smul (c : ℝ) {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hF : ∀ j : Fin 3, DifferentiableAt ℝ (fun w ↦ F w j) z) :
    spatialCurl3D (fun w ↦ c • F w) z = c • spatialCurl3D F z := by
  ext r
  fin_cases r
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, spatialCurl3D_apply_zero,
      partialDeriv_const_mul 1 c (hF 2), partialDeriv_const_mul 2 c (hF 1)]
    ring
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, spatialCurl3D_apply_one,
      partialDeriv_const_mul 2 c (hF 0), partialDeriv_const_mul 0 c (hF 2)]
    ring
  · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul, spatialCurl3D_apply_two,
      partialDeriv_const_mul 0 c (hF 1), partialDeriv_const_mul 1 c (hF 0)]
    ring

/-- Constant scalar homogeneity of the 2D spatial curl. -/
theorem spatialCurl2D_const_smul (c : ℝ) {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {z : Fin 2 → ℝ}
    (hF : ∀ j : Fin 2, DifferentiableAt ℝ (fun w ↦ F w j) z) :
    spatialCurl2D (fun w ↦ c • F w) z = c * spatialCurl2D F z := by
  simp only [spatialCurl2D_def, Pi.smul_apply, smul_eq_mul,
    partialDeriv_const_mul 0 c (hF 1), partialDeriv_const_mul 1 c (hF 0)]
  ring

private lemma spatialCurl3D_sum {ι : Type*} (s : Finset ι)
    {F : ι → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {z : Fin 3 → ℝ}
    (hF : ∀ k ∈ s, ∀ j : Fin 3, DifferentiableAt ℝ (fun w ↦ F k w j) z) :
    spatialCurl3D (fun w ↦ ∑ k ∈ s, F k w) z = ∑ k ∈ s, spatialCurl3D (F k) z := by
  ext r
  fin_cases r
  · simp only [Fin.zero_eta, Finset.sum_apply, spatialCurl3D_apply_zero,
      partialDeriv_sum s 1 (fun k hk ↦ hF k hk 2),
      partialDeriv_sum s 2 (fun k hk ↦ hF k hk 1), Finset.sum_sub_distrib]
  · simp only [Fin.mk_one, Finset.sum_apply, spatialCurl3D_apply_one,
      partialDeriv_sum s 2 (fun k hk ↦ hF k hk 0),
      partialDeriv_sum s 0 (fun k hk ↦ hF k hk 2), Finset.sum_sub_distrib]
  · simp only [Fin.reduceFinMk, Finset.sum_apply, spatialCurl3D_apply_two,
      partialDeriv_sum s 0 (fun k hk ↦ hF k hk 1),
      partialDeriv_sum s 1 (fun k hk ↦ hF k hk 0), Finset.sum_sub_distrib]

private lemma spatialCurl2D_sum {ι : Type*} (s : Finset ι)
    {F : ι → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {z : Fin 2 → ℝ}
    (hF : ∀ k ∈ s, ∀ j : Fin 2, DifferentiableAt ℝ (fun w ↦ F k w j) z) :
    spatialCurl2D (fun w ↦ ∑ k ∈ s, F k w) z = ∑ k ∈ s, spatialCurl2D (F k) z := by
  simp only [spatialCurl2D_def, Finset.sum_apply,
    partialDeriv_sum s 0 (fun k hk ↦ hF k hk 1),
    partialDeriv_sum s 1 (fun k hk ↦ hF k hk 0), Finset.sum_sub_distrib]

/-- Vanishing of the 3D curl of a gradient, $\nabla \times (\nabla p) = 0$, under symmetry of
mixed second partial derivatives at $z$. -/
theorem spatialCurl3D_spatialGrad_eq_zero {p : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hsym : ∀ i j : Fin 3,
      partialDeriv i (fun w ↦ partialDeriv j p w) z =
        partialDeriv j (fun w ↦ partialDeriv i p w) z) :
    spatialCurl3D (spatialGrad p) z = 0 := by
  ext c
  fin_cases c
  · simp only [Fin.zero_eta, Pi.zero_apply, spatialCurl3D_apply_zero, spatialGrad_apply,
      hsym 1 2, sub_self]
  · simp only [Fin.mk_one, Pi.zero_apply, spatialCurl3D_apply_one, spatialGrad_apply,
      hsym 2 0, sub_self]
  · simp only [Fin.reduceFinMk, Pi.zero_apply, spatialCurl3D_apply_two, spatialGrad_apply,
      hsym 0 1, sub_self]

/-- Vanishing of the 2D scalar curl of a gradient under symmetry of mixed second partial
derivatives at $z$. -/
theorem spatialCurl2D_spatialGrad_eq_zero {p : (Fin 2 → ℝ) → ℝ} {z : Fin 2 → ℝ}
    (hsym : ∀ i j : Fin 2,
      partialDeriv i (fun w ↦ partialDeriv j p w) z =
        partialDeriv j (fun w ↦ partialDeriv i p w) z) :
    spatialCurl2D (spatialGrad p) z = 0 := by
  simp only [spatialCurl2D_def, spatialGrad_apply, hsym 0 1, sub_self]

/-- Product rule for the 3D spatial curl:
$\nabla \times (f G) = \nabla f \times G + f (\nabla \times G)$. -/
theorem spatialCurl3D_smul {f : (Fin 3 → ℝ) → ℝ} {G : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {z : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f z)
    (hG : ∀ j : Fin 3, DifferentiableAt ℝ (fun w ↦ G w j) z) :
    spatialCurl3D (fun w ↦ f w • G w) z =
      crossProduct (spatialGrad f z) (G z) + f z • spatialCurl3D G z := by
  ext c
  fin_cases c
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, spatialCurl3D_apply_zero,
      crossProduct_apply_zero, spatialGrad_apply, partialDeriv_mul 1 hf (hG 2),
      partialDeriv_mul 2 hf (hG 1)]
    ring
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, spatialCurl3D_apply_one,
      crossProduct_apply_one, spatialGrad_apply, partialDeriv_mul 2 hf (hG 0),
      partialDeriv_mul 0 hf (hG 2)]
    ring
  · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, spatialCurl3D_apply_two,
      crossProduct_apply_two, spatialGrad_apply, partialDeriv_mul 0 hf (hG 1),
      partialDeriv_mul 1 hf (hG 0)]
    ring

/-- Product rule for the 2D scalar spatial curl:
$\mathrm{curl}_{2\mathrm{D}}(f G) = \det(\nabla f, G) + f \, \mathrm{curl}_{2\mathrm{D}}(G)$. -/
theorem spatialCurl2D_smul {f : (Fin 2 → ℝ) → ℝ} {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {z : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f z)
    (hG : ∀ j : Fin 2, DifferentiableAt ℝ (fun w ↦ G w j) z) :
    spatialCurl2D (fun w ↦ f w • G w) z =
      det2Vec (spatialGrad f z) (G z) + f z * spatialCurl2D G z := by
  simp only [spatialCurl2D_def, det2Vec_def, Pi.smul_apply, smul_eq_mul, spatialGrad_apply,
    partialDeriv_mul 0 hf (hG 1), partialDeriv_mul 1 hf (hG 0)]
  ring

/-! ### Curl of the transposed-Jacobian acceleration pullback $d\varphi^T \varphi''$ -/

private lemma transpose_jacobianMatrix_mulVec_eq_sum {n m : ℕ}
    (ψ : (Fin n → ℝ) → (Fin m → ℝ)) (a : Fin m → ℝ) (w : Fin n → ℝ) :
    (jacobianMatrix ψ w)ᵀ.mulVec a =
      ∑ i : Fin m, a i • spatialGrad (fun u ↦ ψ u i) w := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, jacobianMatrix_apply,
    Finset.sum_apply, Pi.smul_apply, spatialGrad_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma diff_transpose_jacobianMatrix_mulVec {n m : ℕ}
    {ψ : (Fin n → ℝ) → (Fin m → ℝ)} {a : (Fin n → ℝ) → (Fin m → ℝ)} {z : Fin n → ℝ}
    (hψ_diff : ∀ i j, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ ψ u i) w) z)
    (ha_diff : ∀ i, DifferentiableAt ℝ (fun w ↦ a w i) z) (j : Fin n) :
    DifferentiableAt ℝ (fun w ↦ (jacobianMatrix ψ w)ᵀ.mulVec (a w) j) z := by
  have heq : (fun w ↦ (jacobianMatrix ψ w)ᵀ.mulVec (a w) j) =
      fun w ↦ ∑ i : Fin m, a w i * partialDeriv j (fun u ↦ ψ u i) w := by
    ext w
    rw [transpose_jacobianMatrix_mulVec_eq_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, spatialGrad_apply, smul_eq_mul]
  rw [heq]
  exact DifferentiableAt.fun_sum fun i _ ↦ (ha_diff i).mul (hψ_diff i j)

/-- 3D spatial curl of the pullback acceleration $w \mapsto d\varphi(w, t)^T \varphi''(w, t)$:
$\nabla \times (d\varphi^T \varphi'') = \sum_{i=1}^3 \nabla \varphi_i'' \times \nabla \varphi_i$
(`main.tex:229-233`). -/
theorem spatialCurl3D_transpose_jacobianMatrix_mulVec_timeDeriv2Vec
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (z : Fin 3 → ℝ) (t : ℝ)
    (hφ_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ_sym : ∀ i j k : Fin 3,
      partialDeriv j (fun w ↦ partialDeriv k (fun u ↦ φ u t i) w) z =
        partialDeriv k (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ''_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z) :
    spatialCurl3D (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t)) z =
      ∑ i : Fin 3, crossProduct (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
        (spatialGrad (fun w ↦ φ w t i) z) := by
  have hfun : (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t)) =
      fun w ↦ ∑ i : Fin 3, timeDeriv2Vec φ w t i • spatialGrad (fun u ↦ φ u t i) w := by
    ext w j
    exact congr_fun (transpose_jacobianMatrix_mulVec_eq_sum (fun u ↦ φ u t)
      (timeDeriv2Vec φ w t) w) j
  have hterm_diff : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j : Fin 3,
      DifferentiableAt ℝ
        (fun w ↦ (timeDeriv2Vec φ w t i • spatialGrad (fun u ↦ φ u t i) w) j) z :=
    fun i _ j ↦ (hφ''_diff i).fun_mul (diff_spatialGrad_apply (hφ_diff i j))
  rw [hfun, spatialCurl3D_sum Finset.univ hterm_diff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialCurl3D_smul (hφ''_diff i) (fun j ↦ diff_spatialGrad_apply (hφ_diff i j)),
    spatialCurl3D_spatialGrad_eq_zero (hφ_sym i), smul_zero, add_zero]

/-- 2D scalar spatial curl of the pullback acceleration
$w \mapsto d\varphi(w, t)^T \varphi''(w, t)$:
$\mathrm{curl}_{2\mathrm{D}}(d\varphi^T \varphi'') =
\sum_{i=1}^2 \det(\nabla \varphi_i'', \nabla \varphi_i)$. -/
theorem spatialCurl2D_transpose_jacobianMatrix_mulVec_timeDeriv2Vec
    (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (z : Fin 2 → ℝ) (t : ℝ)
    (hφ_diff : ∀ i j : Fin 2, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ_sym : ∀ i j k : Fin 2,
      partialDeriv j (fun w ↦ partialDeriv k (fun u ↦ φ u t i) w) z =
        partialDeriv k (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ''_diff : ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z) :
    spatialCurl2D (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t)) z =
      ∑ i : Fin 2, det2Vec (spatialGrad (fun w ↦ timeDeriv2Vec φ w t i) z)
        (spatialGrad (fun w ↦ φ w t i) z) := by
  have hfun : (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t)) =
      fun w ↦ ∑ i : Fin 2, timeDeriv2Vec φ w t i • spatialGrad (fun u ↦ φ u t i) w := by
    ext w j
    exact congr_fun (transpose_jacobianMatrix_mulVec_eq_sum (fun u ↦ φ u t)
      (timeDeriv2Vec φ w t) w) j
  have hterm_diff : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j : Fin 2,
      DifferentiableAt ℝ
        (fun w ↦ (timeDeriv2Vec φ w t i • spatialGrad (fun u ↦ φ u t i) w) j) z :=
    fun i _ j ↦ (hφ''_diff i).fun_mul (diff_spatialGrad_apply (hφ_diff i j))
  rw [hfun, spatialCurl2D_sum Finset.univ hterm_diff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialCurl2D_smul (hφ''_diff i) (fun j ↦ diff_spatialGrad_apply (hφ_diff i j)),
    spatialCurl2D_spatialGrad_eq_zero (hφ_sym i), mul_zero, add_zero]

/-! ### Curl of Eq. (2.6b) and derivation of Eqs. (2.8)--(2.9) -/

/-- Taking the 3D spatial curl of the left-hand side of the heterogeneous Lagrangian momentum
equation Eq. (2.6b) produces `lagrangianMomentumCurlLHS3D`, the left-hand
side of Eq. (2.8) (`\label{newton}`, `main.tex:216-233`). -/
theorem spatialCurl3D_lagrangianMomentum_eq (g : ℝ)
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (ρHat : (Fin 3 → ℝ) → ℝ)
    (pHat : (Fin 3 → ℝ) → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hφ_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ_sym : ∀ i j k : Fin 3,
      partialDeriv j (fun w ↦ partialDeriv k (fun u ↦ φ u t i) w) z =
        partialDeriv k (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ''_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z)
    (hρ_diff : DifferentiableAt ℝ ρHat z)
    (hp_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z)
    (hp_sym : ∀ i j : Fin 3,
      partialDeriv i (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z =
        partialDeriv j (fun w ↦ partialDeriv i (fun u ↦ pHat u t) w) z) :
    spatialCurl3D
        (fun w ↦ ρHat w • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (timeDeriv2Vec φ w t + g • stdBasisVec 3 2)) +
          spatialGrad (fun u ↦ pHat u t) w) z =
      lagrangianMomentumCurlLHS3D g φ ρHat z t := by
  have hsplit :
      (fun w ↦ ρHat w • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (timeDeriv2Vec φ w t + g • stdBasisVec 3 2)) +
          spatialGrad (fun u ↦ pHat u t) w) =
      fun w ↦
        (ρHat w • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t)) +
          g • (ρHat w • spatialGrad (fun u ↦ φ u t 2) w)) +
        spatialGrad (fun u ↦ pHat u t) w := by
    ext w j
    rw [Matrix.mulVec_add, Matrix.mulVec_smul,
      transpose_jacobianMatrix_mulVec_stdBasisVec (fun u ↦ φ u t) 2 w, smul_add, smul_comm]
  have hacc_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ
        (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t) j) z :=
    diff_transpose_jacobianMatrix_mulVec hφ_diff hφ''_diff
  have hterm1_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ
        (fun w ↦ (ρHat w • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (timeDeriv2Vec φ w t))) j) z :=
    fun j ↦ hρ_diff.mul (hacc_diff j)
  have hterm2_inner_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun w ↦ (ρHat w • spatialGrad (fun u ↦ φ u t 2) w) j) z :=
    fun j ↦ hρ_diff.mul (diff_spatialGrad_apply (hφ_diff 2 j))
  have hterm2_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun w ↦ (g • (ρHat w • spatialGrad (fun u ↦ φ u t 2) w)) j) z :=
    fun j ↦ (hterm2_inner_diff j).const_mul g
  have hsum12_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ
        (fun w ↦ (ρHat w • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t)) +
          g • (ρHat w • spatialGrad (fun u ↦ φ u t 2) w)) j) z :=
    fun j ↦ (hterm1_diff j).add (hterm2_diff j)
  have hp_grad_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun w ↦ spatialGrad (fun u ↦ pHat u t) w j) z :=
    fun j ↦ diff_spatialGrad_apply (hp_diff j)
  rw [hsplit, spatialCurl3D_add hsum12_diff hp_grad_diff,
    spatialCurl3D_spatialGrad_eq_zero hp_sym, add_zero,
    spatialCurl3D_add hterm1_diff hterm2_diff,
    spatialCurl3D_smul hρ_diff hacc_diff,
    spatialCurl3D_transpose_jacobianMatrix_mulVec_timeDeriv2Vec φ z t hφ_diff hφ_sym hφ''_diff,
    spatialCurl3D_const_smul g hterm2_inner_diff,
    spatialCurl3D_smul hρ_diff (fun j ↦ diff_spatialGrad_apply (hφ_diff 2 j)),
    spatialCurl3D_spatialGrad_eq_zero (hφ_sym 2), smul_zero, add_zero,
    lagrangianMomentumCurlLHS3D_def]

/-- Direct derivation of the 3D Boussinesq vorticity equation Eq. (2.9) from
the heterogeneous Lagrangian momentum equation Eq. (2.6b) holding on an
open domain $D \subseteq \mathbb{R}^3$, under the Boussinesq condition
$\nabla \hat{\rho} \times (d\varphi^T \varphi'') = 0$ and logarithmic density scaling
$\rho = g \ln \hat{\rho}$ (`main.tex:216-239`). -/
theorem vorticityLHS3D_eq_zero_of_lagrangianMomentum_on (g : ℝ)
    (D : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (ρHat : (Fin 3 → ℝ) → ℝ) (pHat : (Fin 3 → ℝ) → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hD : IsOpen D) (hz : z ∈ D)
    (hmom : ∀ w ∈ D,
      ρHat w • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
        (timeDeriv2Vec φ w t + g • stdBasisVec 3 2)) +
        spatialGrad (fun u ↦ pHat u t) w = 0)
    (hφ_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ_sym : ∀ i j k : Fin 3,
      partialDeriv j (fun w ↦ partialDeriv k (fun u ↦ φ u t i) w) z =
        partialDeriv k (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ''_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z)
    (hρ_diff : DifferentiableAt ℝ ρHat z) (hρz : ρHat z ≠ 0)
    (hp_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z)
    (hp_sym : ∀ i j : Fin 3,
      partialDeriv i (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z =
        partialDeriv j (fun w ↦ partialDeriv i (fun u ↦ pHat u t) w) z)
    (happrox :
      crossProduct (spatialGrad ρHat z)
        ((jacobianMatrix (fun w ↦ φ w t) z)ᵀ.mulVec (timeDeriv2Vec φ z t)) = 0) :
    vorticityLHS3D φ (fun w ↦ g * Real.log (ρHat w)) z t = 0 := by
  have hcurl_zero :
      spatialCurl3D
        (fun w ↦ ρHat w • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (timeDeriv2Vec φ w t + g • stdBasisVec 3 2)) +
          spatialGrad (fun u ↦ pHat u t) w) z = 0 :=
    spatialCurl3D_eq_zero_of_eq_zero_on hD hz hmom
  have hcurl_eq : lagrangianMomentumCurlLHS3D g φ ρHat z t = 0 := by
    rw [← spatialCurl3D_lagrangianMomentum_eq g φ ρHat pHat z t hφ_diff hφ_sym hφ''_diff
      hρ_diff hp_diff hp_sym]
    exact hcurl_zero
  exact vorticityLHS3D_eq_zero_of_lagrangianMomentumCurl g φ t hρ_diff hρz hcurl_eq happrox

/-! ### Curl of Eq. (2.7) (standard Boussinesq momentum) in 3D and 2D -/

/-- Taking the 3D spatial curl of the left-hand side of the standard Boussinesq momentum equation
Eq. (2.7) (`\label{newton2}`, `main.tex:226-240`) with $\overline{\rho} \ne 0$ yields
$\overline{\rho}$ times `vorticityLHS3D φ (fun w ↦ g * ρHat w / ρBar) z t`. -/
theorem spatialCurl3D_standardBoussinesqMomentum_eq (ρBar g : ℝ)
    (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (ρHat : (Fin 3 → ℝ) → ℝ)
    (pHat : (Fin 3 → ℝ) → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hρBar : ρBar ≠ 0)
    (hφ_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ_sym : ∀ i j k : Fin 3,
      partialDeriv j (fun w ↦ partialDeriv k (fun u ↦ φ u t i) w) z =
        partialDeriv k (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ''_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z)
    (hρ_diff : DifferentiableAt ℝ ρHat z)
    (hp_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z)
    (hp_sym : ∀ i j : Fin 3,
      partialDeriv i (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z =
        partialDeriv j (fun w ↦ partialDeriv i (fun u ↦ pHat u t) w) z) :
    spatialCurl3D
        (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (ρBar • timeDeriv2Vec φ w t + (ρHat w * g) • stdBasisVec 3 2) +
          spatialGrad (fun u ↦ pHat u t) w) z =
      ρBar • vorticityLHS3D φ (fun w ↦ g * ρHat w / ρBar) z t := by
  have hsplit :
      (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (ρBar • timeDeriv2Vec φ w t + (ρHat w * g) • stdBasisVec 3 2) +
          spatialGrad (fun u ↦ pHat u t) w) =
      fun w ↦
        (ρBar • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t)) +
          g • (ρHat w • spatialGrad (fun u ↦ φ u t 2) w)) +
        spatialGrad (fun u ↦ pHat u t) w := by
    ext w j
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      transpose_jacobianMatrix_mulVec_stdBasisVec (fun u ↦ φ u t) 2 w,
      mul_comm (ρHat w) g, mul_smul]
  have hacc_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ
        (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t) j) z :=
    diff_transpose_jacobianMatrix_mulVec hφ_diff hφ''_diff
  have hterm1_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ
        (fun w ↦ (ρBar • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (timeDeriv2Vec φ w t))) j) z :=
    fun j ↦ (hacc_diff j).const_mul ρBar
  have hterm2_inner_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun w ↦ (ρHat w • spatialGrad (fun u ↦ φ u t 2) w) j) z :=
    fun j ↦ hρ_diff.mul (diff_spatialGrad_apply (hφ_diff 2 j))
  have hterm2_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun w ↦ (g • (ρHat w • spatialGrad (fun u ↦ φ u t 2) w)) j) z :=
    fun j ↦ (hterm2_inner_diff j).const_mul g
  have hsum12_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ
        (fun w ↦ (ρBar • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t)) +
          g • (ρHat w • spatialGrad (fun u ↦ φ u t 2) w)) j) z :=
    fun j ↦ (hterm1_diff j).add (hterm2_diff j)
  have hp_grad_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun w ↦ spatialGrad (fun u ↦ pHat u t) w j) z :=
    fun j ↦ diff_spatialGrad_apply (hp_diff j)
  rw [hsplit, spatialCurl3D_add hsum12_diff hp_grad_diff,
    spatialCurl3D_spatialGrad_eq_zero hp_sym, add_zero,
    spatialCurl3D_add hterm1_diff hterm2_diff,
    spatialCurl3D_const_smul ρBar hacc_diff,
    spatialCurl3D_transpose_jacobianMatrix_mulVec_timeDeriv2Vec φ z t hφ_diff hφ_sym hφ''_diff,
    spatialCurl3D_const_smul g hterm2_inner_diff,
    spatialCurl3D_smul hρ_diff (fun j ↦ diff_spatialGrad_apply (hφ_diff 2 j)),
    spatialCurl3D_spatialGrad_eq_zero (hφ_sym 2), smul_zero, add_zero,
    ← standardBoussinesq_vorticityLHS3D ρBar g φ t hρBar hρ_diff]

/-- Direct derivation of the 3D Boussinesq vorticity equation Eq. (2.9) from
the standard Boussinesq momentum equation Eq. (2.7) holding on an open domain
$D \subseteq \mathbb{R}^3$ with $\overline{\rho} \ne 0$ and $\rho = g \hat{\rho} / \overline{\rho}$
(`main.tex:226-240`). -/
theorem vorticityLHS3D_eq_zero_of_standardBoussinesqMomentum_on (ρBar g : ℝ)
    (D : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (ρHat : (Fin 3 → ℝ) → ℝ) (pHat : (Fin 3 → ℝ) → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hD : IsOpen D) (hz : z ∈ D) (hρBar : ρBar ≠ 0)
    (hmom : ∀ w ∈ D,
      (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
        (ρBar • timeDeriv2Vec φ w t + (ρHat w * g) • stdBasisVec 3 2) +
        spatialGrad (fun u ↦ pHat u t) w = 0)
    (hφ_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ_sym : ∀ i j k : Fin 3,
      partialDeriv j (fun w ↦ partialDeriv k (fun u ↦ φ u t i) w) z =
        partialDeriv k (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ''_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z)
    (hρ_diff : DifferentiableAt ℝ ρHat z)
    (hp_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z)
    (hp_sym : ∀ i j : Fin 3,
      partialDeriv i (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z =
        partialDeriv j (fun w ↦ partialDeriv i (fun u ↦ pHat u t) w) z) :
    vorticityLHS3D φ (fun w ↦ g * ρHat w / ρBar) z t = 0 := by
  have hcurl_zero :
      spatialCurl3D
        (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (ρBar • timeDeriv2Vec φ w t + (ρHat w * g) • stdBasisVec 3 2) +
          spatialGrad (fun u ↦ pHat u t) w) z = 0 :=
    spatialCurl3D_eq_zero_of_eq_zero_on hD hz hmom
  have hscaled : ρBar • vorticityLHS3D φ (fun w ↦ g * ρHat w / ρBar) z t = 0 := by
    rw [← spatialCurl3D_standardBoussinesqMomentum_eq ρBar g φ ρHat pHat z t hρBar
      hφ_diff hφ_sym hφ''_diff hρ_diff hp_diff hp_sym]
    exact hcurl_zero
  ext r
  have hr := congr_fun hscaled r
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hr
  exact hr.resolve_left hρBar

/-- Taking the 2D scalar spatial curl of the left-hand side of the standard Boussinesq momentum
equation Eq. (2.7) (`\label{newton2}`, `main.tex:226-240`) with $\overline{\rho} \ne 0$ yields
$\overline{\rho}$ times `vorticityLHS2D φ (fun w ↦ g * ρHat w / ρBar) z t`. -/
theorem spatialCurl2D_standardBoussinesqMomentum_eq (ρBar g : ℝ)
    (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (ρHat : (Fin 2 → ℝ) → ℝ)
    (pHat : (Fin 2 → ℝ) → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hρBar : ρBar ≠ 0)
    (hφ_diff : ∀ i j : Fin 2, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ_sym : ∀ i j k : Fin 2,
      partialDeriv j (fun w ↦ partialDeriv k (fun u ↦ φ u t i) w) z =
        partialDeriv k (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ''_diff : ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z)
    (hρ_diff : DifferentiableAt ℝ ρHat z)
    (hp_diff : ∀ j : Fin 2, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z)
    (hp_sym : ∀ i j : Fin 2,
      partialDeriv i (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z =
        partialDeriv j (fun w ↦ partialDeriv i (fun u ↦ pHat u t) w) z) :
    spatialCurl2D
        (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (ρBar • timeDeriv2Vec φ w t + (ρHat w * g) • stdBasisVec 2 1) +
          spatialGrad (fun u ↦ pHat u t) w) z =
      ρBar * vorticityLHS2D φ (fun w ↦ g * ρHat w / ρBar) z t := by
  have hsplit :
      (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (ρBar • timeDeriv2Vec φ w t + (ρHat w * g) • stdBasisVec 2 1) +
          spatialGrad (fun u ↦ pHat u t) w) =
      fun w ↦
        (ρBar • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t)) +
          g • (ρHat w • spatialGrad (fun u ↦ φ u t 1) w)) +
        spatialGrad (fun u ↦ pHat u t) w := by
    ext w j
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      transpose_jacobianMatrix_mulVec_stdBasisVec (fun u ↦ φ u t) 1 w,
      mul_comm (ρHat w) g, mul_smul]
  have hacc_diff : ∀ j : Fin 2,
      DifferentiableAt ℝ
        (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t) j) z :=
    diff_transpose_jacobianMatrix_mulVec hφ_diff hφ''_diff
  have hterm1_diff : ∀ j : Fin 2,
      DifferentiableAt ℝ
        (fun w ↦ (ρBar • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (timeDeriv2Vec φ w t))) j) z :=
    fun j ↦ (hacc_diff j).const_mul ρBar
  have hterm2_inner_diff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun w ↦ (ρHat w • spatialGrad (fun u ↦ φ u t 1) w) j) z :=
    fun j ↦ hρ_diff.mul (diff_spatialGrad_apply (hφ_diff 1 j))
  have hterm2_diff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun w ↦ (g • (ρHat w • spatialGrad (fun u ↦ φ u t 1) w)) j) z :=
    fun j ↦ (hterm2_inner_diff j).const_mul g
  have hsum12_diff : ∀ j : Fin 2,
      DifferentiableAt ℝ
        (fun w ↦ (ρBar • ((jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec (timeDeriv2Vec φ w t)) +
          g • (ρHat w • spatialGrad (fun u ↦ φ u t 1) w)) j) z :=
    fun j ↦ (hterm1_diff j).add (hterm2_diff j)
  have hp_grad_diff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun w ↦ spatialGrad (fun u ↦ pHat u t) w j) z :=
    fun j ↦ diff_spatialGrad_apply (hp_diff j)
  rw [hsplit, spatialCurl2D_add hsum12_diff hp_grad_diff,
    spatialCurl2D_spatialGrad_eq_zero hp_sym, add_zero,
    spatialCurl2D_add hterm1_diff hterm2_diff,
    spatialCurl2D_const_smul ρBar hacc_diff,
    spatialCurl2D_transpose_jacobianMatrix_mulVec_timeDeriv2Vec φ z t hφ_diff hφ_sym hφ''_diff,
    spatialCurl2D_const_smul g hterm2_inner_diff,
    spatialCurl2D_smul hρ_diff (fun j ↦ diff_spatialGrad_apply (hφ_diff 1 j)),
    spatialCurl2D_spatialGrad_eq_zero (hφ_sym 1), mul_zero, add_zero,
    ← standardBoussinesq_vorticityLHS2D ρBar g φ t hρBar hρ_diff]

/-- Direct derivation of the 2D Boussinesq vorticity equation from the standard Boussinesq
momentum equation Eq. (2.7) holding on an open domain $D \subseteq \mathbb{R}^2$
with $\overline{\rho} \ne 0$ and $\rho = g \hat{\rho} / \overline{\rho}$ (`main.tex:226-240`). -/
theorem vorticityLHS2D_eq_zero_of_standardBoussinesqMomentum_on (ρBar g : ℝ)
    (D : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    (ρHat : (Fin 2 → ℝ) → ℝ) (pHat : (Fin 2 → ℝ) → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hD : IsOpen D) (hz : z ∈ D) (hρBar : ρBar ≠ 0)
    (hmom : ∀ w ∈ D,
      (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
        (ρBar • timeDeriv2Vec φ w t + (ρHat w * g) • stdBasisVec 2 1) +
        spatialGrad (fun u ↦ pHat u t) w = 0)
    (hφ_diff : ∀ i j : Fin 2, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ_sym : ∀ i j k : Fin 2,
      partialDeriv j (fun w ↦ partialDeriv k (fun u ↦ φ u t i) w) z =
        partialDeriv k (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ''_diff : ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z)
    (hρ_diff : DifferentiableAt ℝ ρHat z)
    (hp_diff : ∀ j : Fin 2, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z)
    (hp_sym : ∀ i j : Fin 2,
      partialDeriv i (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z =
        partialDeriv j (fun w ↦ partialDeriv i (fun u ↦ pHat u t) w) z) :
    vorticityLHS2D φ (fun w ↦ g * ρHat w / ρBar) z t = 0 := by
  have hcurl_zero :
      spatialCurl2D
        (fun w ↦ (jacobianMatrix (fun u ↦ φ u t) w)ᵀ.mulVec
          (ρBar • timeDeriv2Vec φ w t + (ρHat w * g) • stdBasisVec 2 1) +
          spatialGrad (fun u ↦ pHat u t) w) z = 0 :=
    spatialCurl2D_eq_zero_of_eq_zero_on hD hz hmom
  have hscaled : ρBar * vorticityLHS2D φ (fun w ↦ g * ρHat w / ρBar) z t = 0 := by
    rw [← spatialCurl2D_standardBoussinesqMomentum_eq ρBar g φ ρHat pHat z t hρBar
      hφ_diff hφ_sym hφ''_diff hρ_diff hp_diff hp_sym]
    exact hcurl_zero
  exact (mul_eq_zero.mp hscaled).resolve_left hρBar

/-- Direct derivation of Eq. (2.9) from `SatisfiesLagrangianMomentum`
(Eq. (2.6b)) on an open domain $D \subseteq \mathbb{R}^3$ (`main.tex:216-240`).
-/
theorem vorticityLHS3D_eq_zero_of_satisfiesLagrangianMomentum (g : ℝ)
    (D : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (ρHat : (Fin 3 → ℝ) → ℝ) (pHat : (Fin 3 → ℝ) → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hD : IsOpen D) (hz : z ∈ D) (hρz : ρHat z ≠ 0)
    (hmom : SatisfiesLagrangianMomentum (2 : Fin 3) g D φ (fun w _ ↦ ρHat w) pHat)
    (hφ_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ_sym : ∀ i j k : Fin 3,
      partialDeriv j (fun w ↦ partialDeriv k (fun u ↦ φ u t i) w) z =
        partialDeriv k (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ''_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z)
    (hρ_diff : DifferentiableAt ℝ ρHat z)
    (hp_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z)
    (hp_sym : ∀ i j : Fin 3,
      partialDeriv i (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z =
        partialDeriv j (fun w ↦ partialDeriv i (fun u ↦ pHat u t) w) z)
    (happrox :
      crossProduct (spatialGrad ρHat z)
        ((jacobianMatrix (fun w ↦ φ w t) z)ᵀ.mulVec (timeDeriv2Vec φ z t)) = 0) :
    vorticityLHS3D φ (fun w ↦ g * Real.log (ρHat w)) z t = 0 :=
  vorticityLHS3D_eq_zero_of_lagrangianMomentum_on g D φ ρHat pHat z t hD hz
    (fun w hw ↦ (satisfiesLagrangianMomentum_iff _ _ _ _ _ _).mp hmom w hw t)
    hφ_diff hφ_sym hφ''_diff hρ_diff hρz hp_diff hp_sym happrox

/-- Direct derivation of Eq. (2.9) from `SatisfiesStandardBoussinesqMomentum`
(Eq. (2.7)) on an open domain $D \subseteq \mathbb{R}^3$ (`main.tex:226-240`).
-/
theorem vorticityLHS3D_eq_zero_of_satisfiesStandardBoussinesqMomentum (ρBar g : ℝ)
    (D : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (ρHat : (Fin 3 → ℝ) → ℝ) (pHat : (Fin 3 → ℝ) → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hD : IsOpen D) (hz : z ∈ D) (hρBar : ρBar ≠ 0)
    (hmom : SatisfiesStandardBoussinesqMomentum (2 : Fin 3) ρBar g D φ (fun w _ ↦ ρHat w) pHat)
    (hφ_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ_sym : ∀ i j k : Fin 3,
      partialDeriv j (fun w ↦ partialDeriv k (fun u ↦ φ u t i) w) z =
        partialDeriv k (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ''_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z)
    (hρ_diff : DifferentiableAt ℝ ρHat z)
    (hp_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z)
    (hp_sym : ∀ i j : Fin 3,
      partialDeriv i (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z =
        partialDeriv j (fun w ↦ partialDeriv i (fun u ↦ pHat u t) w) z) :
    vorticityLHS3D φ (fun w ↦ g * ρHat w / ρBar) z t = 0 :=
  vorticityLHS3D_eq_zero_of_standardBoussinesqMomentum_on ρBar g D φ ρHat pHat z t hD hz hρBar
    (fun w hw ↦ (satisfiesStandardBoussinesqMomentum_iff _ _ _ _ _ _ _).mp hmom w hw t)
    hφ_diff hφ_sym hφ''_diff hρ_diff hp_diff hp_sym

/-- Direct derivation of the 2D Boussinesq vorticity equation from
`SatisfiesStandardBoussinesqMomentum` (Eq. (2.7)) on an open domain
$D \subseteq \mathbb{R}^2$ (`main.tex:226-240`). -/
theorem vorticityLHS2D_eq_zero_of_satisfiesStandardBoussinesqMomentum (ρBar g : ℝ)
    (D : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    (ρHat : (Fin 2 → ℝ) → ℝ) (pHat : (Fin 2 → ℝ) → ℝ → ℝ) (z : Fin 2 → ℝ) (t : ℝ)
    (hD : IsOpen D) (hz : z ∈ D) (hρBar : ρBar ≠ 0)
    (hmom : SatisfiesStandardBoussinesqMomentum (1 : Fin 2) ρBar g D φ (fun w _ ↦ ρHat w) pHat)
    (hφ_diff : ∀ i j : Fin 2, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ_sym : ∀ i j k : Fin 2,
      partialDeriv j (fun w ↦ partialDeriv k (fun u ↦ φ u t i) w) z =
        partialDeriv k (fun w ↦ partialDeriv j (fun u ↦ φ u t i) w) z)
    (hφ''_diff : ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ timeDeriv2Vec φ w t i) z)
    (hρ_diff : DifferentiableAt ℝ ρHat z)
    (hp_diff : ∀ j : Fin 2, DifferentiableAt ℝ (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z)
    (hp_sym : ∀ i j : Fin 2,
      partialDeriv i (fun w ↦ partialDeriv j (fun u ↦ pHat u t) w) z =
        partialDeriv j (fun w ↦ partialDeriv i (fun u ↦ pHat u t) w) z) :
    vorticityLHS2D φ (fun w ↦ g * ρHat w / ρBar) z t = 0 :=
  vorticityLHS2D_eq_zero_of_standardBoussinesqMomentum_on ρBar g D φ ρHat pHat z t hD hz hρBar
    (fun w hw ↦ (satisfiesStandardBoussinesqMomentum_iff _ _ _ _ _ _ _).mp hmom w hw t)
    hφ_diff hφ_sym hφ''_diff hρ_diff hp_diff hp_sym

end Papers.arxiv_2309_09692
