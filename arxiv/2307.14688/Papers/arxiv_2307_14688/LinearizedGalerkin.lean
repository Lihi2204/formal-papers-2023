module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christian Helanow and Josefin Ahlkrona,
"Theoretical results on a block preconditioner used in ice-sheet modeling: eigenvalue bounds for
singular power-law fluids", arXiv:2307.14688 (v1), https://arxiv.org/abs/2307.14688. Original
paper copyright (c) 2023 Christian Helanow and Josefin Ahlkrona, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2307_14688.GalerkinInfSup

/-!
# Galerkin Saddle-Point Equivalence for Linearized Power-Law Stokes Steps

Formalizes in Lean with standard axioms the exact equivalence between the continuous linearized
weak `p`-Stokes step (`IsLinearizedPowerLawStokesStep`, Section 2.2, `\label{eq:linearStokes}`)
restricted to conforming mixed finite-element spaces `(V_h, Q_h) = (span φ, span ψ)` and the
discrete `2 × 2` saddle-point linear system (`\label{eq:linearsystem}`, lines 231--256)
from `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`):
`[[A, Bᵀ], [B, 0]] [du; dpi] = [F; G]`,
with `G = 0` when the previous velocity iterate is weakly solenoidal (`∇ · u^k = 0`), together with
unique discrete solvability when `B` has full row rank and `HasBoundedStrain u^k`.

## Main declarations

* `Papers.«arxiv-2307.14688».stokesLinearizedRhsVel`: discrete velocity right-hand side `F_i`.
* `Papers.«arxiv-2307.14688».galerkin_isLinearizedPowerLawStokesStep_iff_saddleBlockMatrix`:
  variational-to-matrix equivalence on `span φ × span ψ`.
* `Papers.«arxiv-2307.14688».isLinearizedPowerLawStokesStep_galerkin_iff_saddleBlockMatrix`:
  conforming zero-mean Galerkin equivalence for `IsLinearizedPowerLawStokesStep`.
* `Papers.«arxiv-2307.14688».isLinearizedPowerLawStokesStep_galerkin_solenoidal_iff`:
  specialization to `sobolevDivL u_k = 0` matching `[A, Bᵀ; B, 0] [u; π] = [F; 0]`.
* `Papers.«arxiv-2307.14688».existsUnique_galerkin_isLinearizedPowerLawStokesStep`:
  unique existence of discrete Galerkin update coefficients `(du, dpi)`.

## Source correspondence

Formalizes `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`):
* Section 2.2--2.3 (`\label{eq:linearStokes}`, `\label{eq:linearsystem}`, `\label{eq:Amatrix}`,
  lines 205--256).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14688

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section LinearizedGalerkinEquivalence

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ι κ : Type*}

/-- Discrete velocity right-hand side vector
`F_i = (f, φ_i)_Ω - a(u^k)(φ_i) - b(φ_i, π^k)` of the linearized Galerkin saddle-point system
(`\label{eq:linearsystem}`, lines 240--256). -/
def stokesLinearizedRhsVel (ν₀ ε p : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u_k : SobolevH1Vec Ω)
    (pi_k : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : ι → SobolevH10Vec Ω) (i : ι) : ℝ :=
  ⟪f, sobolevH1VecValueL (sobolevH10VecInclL (φ i))⟫_ℝ -
    nonlinearViscousForm ν₀ ε p u_k (sobolevH10VecInclL (φ i)) -
    divPressureForm (sobolevH10VecInclL (φ i)) pi_k

@[simp, grind =]
theorem stokesLinearizedRhsVel_apply (ν₀ ε p : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u_k : SobolevH1Vec Ω)
    (pi_k : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : ι → SobolevH10Vec Ω) (i : ι) :
    stokesLinearizedRhsVel ν₀ ε p f u_k pi_k φ i =
      ⟪f, sobolevH1VecValueL (sobolevH10VecInclL (φ i))⟫_ℝ -
        nonlinearViscousForm ν₀ ε p u_k (sobolevH10VecInclL (φ i)) -
        divPressureForm (sobolevH10VecInclL (φ i)) pi_k := by
  rfl

private theorem inner_sobolevH1VecValueL_sum_smul
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (s : Finset ι) (c : ι → ℝ) (φ : ι → SobolevH10Vec Ω) :
    ⟪f, sobolevH1VecValueL (sobolevH10VecInclL (∑ i ∈ s, c i • φ i))⟫_ℝ =
      ∑ i ∈ s, c i * ⟪f, sobolevH1VecValueL (sobolevH10VecInclL (φ i))⟫_ℝ := by
  have hval : ∀ u : SobolevH10Vec Ω,
      sobolevH1VecValueL (sobolevH10VecInclL u) = sobolevH10VecValueL u := fun u ↦ by
    rw [sobolevH10VecValueL_def]; rfl
  simp only [hval, map_sum, map_smul, inner_sum, real_inner_smul_right]

private theorem incl_finset_sum_smul_lg (s : Finset ι) (c : ι → ℝ) (φ : ι → SobolevH10Vec Ω) :
    ∑ i ∈ s, c i • sobolevH10VecInclL (φ i) =
      sobolevH10VecInclL (∑ i ∈ s, c i • φ i) := by
  classical
  refine PiLp.ext fun k ↦ ?_
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
      sobolevH10VecInclL_apply] at ih ⊢
    rw [ih]
    rfl

private theorem nonlinearViscousForm_sum_right_h1 {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u : SobolevH1Vec Ω)
    (s : Finset ι) (c : ι → ℝ) (f : ι → SobolevH1Vec Ω) :
    nonlinearViscousForm ν₀ ε p u (∑ i ∈ s, c i • f i) =
      ∑ i ∈ s, c i * nonlinearViscousForm ν₀ ε p u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nonlinearViscousForm_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, nonlinearViscousForm_add_right hν hε hp,
      nonlinearViscousForm_smul_right, ih, Finset.sum_insert hi]

private theorem nonlinearViscousForm_sum_right {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u : SobolevH1Vec Ω)
    (s : Finset ι) (c : ι → ℝ) (φ : ι → SobolevH10Vec Ω) :
    nonlinearViscousForm ν₀ ε p u (sobolevH10VecInclL (∑ i ∈ s, c i • φ i)) =
      ∑ i ∈ s, c i * nonlinearViscousForm ν₀ ε p u (sobolevH10VecInclL (φ i)) := by
  let f : ι → SobolevH1Vec Ω := fun i ↦ sobolevH10VecInclL (φ i)
  have hsum : sobolevH10VecInclL (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • f i :=
    (incl_finset_sum_smul_lg s c φ).symm
  rw [hsum]
  exact nonlinearViscousForm_sum_right_h1 hν hε hp u s c f

private theorem linearizedViscousForm_add_right_lg {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ) (u_k du v₁ v₂ : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k du (v₁ + v₂) =
      linearizedViscousForm ν₀ ε p γ u_k du v₁ + linearizedViscousForm ν₀ ε p γ u_k du v₂ := by
  rw [linearizedViscousForm_symm, linearizedViscousForm_add_left hν hε hp γ,
    linearizedViscousForm_symm ν₀ ε p γ u_k v₁ du,
    linearizedViscousForm_symm ν₀ ε p γ u_k v₂ du]

private theorem linearizedViscousForm_smul_right_lg (ν₀ ε p γ c : ℝ) (u_k du v : SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k du (c • v) =
      c * linearizedViscousForm ν₀ ε p γ u_k du v := by
  rw [linearizedViscousForm_symm, linearizedViscousForm_smul_left, linearizedViscousForm_symm]

private theorem linearizedViscousForm_sum_right_h1 {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (u_k du : SobolevH1Vec Ω) (s : Finset ι) (c : ι → ℝ) (f : ι → SobolevH1Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k du (∑ i ∈ s, c i • f i) =
      ∑ i ∈ s, c i * linearizedViscousForm ν₀ ε p γ u_k du (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linearizedViscousForm_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, linearizedViscousForm_add_right_lg hν hε hp γ,
      linearizedViscousForm_smul_right_lg, ih, Finset.sum_insert hi]

private theorem linearizedViscousForm_sum_right {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (u_k du : SobolevH1Vec Ω)
    (s : Finset ι) (c : ι → ℝ) (φ : ι → SobolevH10Vec Ω) :
    linearizedViscousForm ν₀ ε p γ u_k du (sobolevH10VecInclL (∑ i ∈ s, c i • φ i)) =
      ∑ i ∈ s, c i * linearizedViscousForm ν₀ ε p γ u_k du (sobolevH10VecInclL (φ i)) := by
  let f : ι → SobolevH1Vec Ω := fun i ↦ sobolevH10VecInclL (φ i)
  have hsum : sobolevH10VecInclL (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • f i :=
    (incl_finset_sum_smul_lg s c φ).symm
  rw [hsum]
  exact linearizedViscousForm_sum_right_h1 hν hε hp γ u_k du s c f

private theorem divPressureForm_sum_left (s : Finset ι) (c : ι → ℝ) (φ : ι → SobolevH10Vec Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (sobolevH10VecInclL (∑ i ∈ s, c i • φ i)) q =
      ∑ i ∈ s, c i * divPressureForm (sobolevH10VecInclL (φ i)) q := by
  simp only [← divPressureBilin_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    divPressureBilin_apply]

private theorem divPressureForm_sum_right (u : SobolevH1Vec Ω) (s : Finset κ) (d_c : κ → ℝ)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm u (∑ k ∈ s, d_c k • ψ k) =
      ∑ k ∈ s, d_c k * divPressureForm u (ψ k) := by
  simp only [divPressureForm_def, inner_sum, real_inner_smul_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem divPressureForm_sum_right_neg (u du : SobolevH1Vec Ω) (s : Finset κ)
    (d_c : κ → ℝ) (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (h : ∀ k : κ, divPressureForm du (ψ k) = -divPressureForm u (ψ k)) :
    divPressureForm du (∑ k ∈ s, d_c k • ψ k) = -divPressureForm u (∑ k ∈ s, d_c k • ψ k) := by
  rw [divPressureForm_sum_right du s d_c ψ, divPressureForm_sum_right u s d_c ψ,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h k]
  ring

private lemma divPressureForm_zero_right_lg (u : SobolevH1Vec Ω) :
    divPressureForm u (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) = 0 := by
  rw [divPressureForm_def, inner_zero_right, neg_zero]

private lemma divPressureForm_zero_left_lg
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    divPressureForm (0 : SobolevH1Vec Ω) q = 0 := by
  rw [divPressureForm_def, map_zero, inner_zero_left, neg_zero]

private lemma sum_add_eq_sum_sub_sub {s : Finset ι} {c A B F N D : ι → ℝ}
    (h : ∀ i, A i + B i = F i - N i - D i) :
    (∑ i ∈ s, c i * A i) + (∑ i ∈ s, c i * B i) =
      (∑ i ∈ s, c i * F i) - (∑ i ∈ s, c i * N i) - (∑ i ∈ s, c i * D i) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := h i
  linear_combination c i * hi

private lemma add_eq_sub_sub_of_eqs {A A' B B' F F' N N' D D' : ℝ}
    (hA : A = A') (hB : B = B') (hF : F = F') (hN : N = N') (hD : D = D')
    (heq : A' + B' = F' - N' - D') : A + B = F - N - D := by
  rw [hA, hB, hF, hN, hD, heq]

private lemma add_add_eq_sub_sub_sub_of_two {A B C F N D G : ℝ}
    (h1 : A + B = F - N - D) (h2 : C = -G) :
    A + B + C = F - N - D - G := by
  rw [h1, h2]
  ring

private theorem stokesViscousMatrix_mulVec_add_transpose [Fintype ι] [Fintype κ]
    {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (u_k : SobolevH1Vec Ω) (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (du_coeffs : ι → ℝ) (dpi_coeffs : κ → ℝ) (i : ι) :
    (stokesViscousMatrix ν₀ ε p γ u_k φ *ᵥ du_coeffs +
        (stokesDivMatrix φ ψ)ᵀ *ᵥ dpi_coeffs) i =
      linearizedViscousForm ν₀ ε p γ u_k
          (sobolevH10VecInclL (∑ j, du_coeffs j • φ j)) (sobolevH10VecInclL (φ i)) +
        divPressureForm (sobolevH10VecInclL (φ i)) (∑ k, dpi_coeffs k • ψ k) := by
  have hA_row : (stokesViscousMatrix ν₀ ε p γ u_k φ *ᵥ du_coeffs) i =
      linearizedViscousForm ν₀ ε p γ u_k
        (sobolevH10VecInclL (∑ j, du_coeffs j • φ j)) (sobolevH10VecInclL (φ i)) := by
    rw [linearizedViscousForm_symm, linearizedViscousForm_sum_right hν hε hp γ]
    simp only [Matrix.mulVec, dotProduct, stokesViscousMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hBT_row : ((stokesDivMatrix φ ψ)ᵀ *ᵥ dpi_coeffs) i =
      divPressureForm (sobolevH10VecInclL (φ i)) (∑ k, dpi_coeffs k • ψ k) := by
    rw [divPressureForm_def, ← sobolevDivH10L_apply, inner_sum, ← Finset.sum_neg_distrib]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, stokesDivMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right]
    ring
  exact congrArg₂ (· + ·) hA_row hBT_row

private theorem stokesDivMatrix_mulVec_apply [Fintype ι]
    (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (du_coeffs : ι → ℝ) (k : κ) :
    (stokesDivMatrix φ ψ *ᵥ du_coeffs) k =
      divPressureForm (sobolevH10VecInclL (∑ j, du_coeffs j • φ j)) (ψ k) := by
  rw [divPressureForm_def, ← sobolevDivH10L_apply, map_sum, sum_inner, ← Finset.sum_neg_distrib]
  simp only [Matrix.mulVec, dotProduct, stokesDivMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_left]
  ring

private theorem sum_elim_eq_iff {u₁ u₂ : ι → ℝ} {p₁ p₂ : κ → ℝ} :
    Sum.elim u₁ p₁ = Sum.elim u₂ p₂ ↔ (∀ i : ι, u₁ i = u₂ i) ∧ (∀ k : κ, p₁ k = p₂ k) :=
  ⟨fun h ↦ ⟨fun i ↦ congrFun h (Sum.inl i), fun k ↦ congrFun h (Sum.inr k)⟩,
   fun ⟨hu, hp⟩ ↦ funext fun x ↦ by cases x with | inl i => exact hu i | inr k => exact hp k⟩

/-- **Galerkin variational equivalence with the discrete saddle-point matrix system**
(`\label{eq:linearStokes}` and `\label{eq:linearsystem}`, lines 206--256):
for finite conforming families `φ` in `H¹₀(Ω; ℝ^d)` and `ψ` in `L²(Ω)`, the pair
`(δu_h, δπ_h) = (∑ j, du_j φ_j, ∑ k, dpi_k ψ_k)` satisfies the linearized variational equation
restricted to `span φ × span ψ` if and only if the coefficient vector `(du, dpi)` solves
`[[A, Bᵀ], [B, 0]] [du; dpi] = [F; G]` with `A = stokesViscousMatrix ν₀ ε p γ u_k φ`,
`B = stokesDivMatrix φ ψ`, `F = stokesLinearizedRhsVel ν₀ ε p f u_k pi_k φ`, and
`G_k = -b(u_k, ψ_k) = (∇ · u_k, ψ_k)_Ω`. -/
theorem galerkin_isLinearizedPowerLawStokesStep_iff_saddleBlockMatrix
    [Fintype ι] [Fintype κ]
    {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u_k : SobolevH1Vec Ω)
    (pi_k : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (du_coeffs : ι → ℝ) (dpi_coeffs : κ → ℝ) :
    (∀ v ∈ Submodule.span ℝ (Set.range φ), ∀ q ∈ Submodule.span ℝ (Set.range ψ),
      linearizedViscousForm ν₀ ε p γ u_k
          (sobolevH10VecInclL (∑ j, du_coeffs j • φ j)) (sobolevH10VecInclL v) +
        divPressureForm (sobolevH10VecInclL v) (∑ k, dpi_coeffs k • ψ k) +
        divPressureForm (sobolevH10VecInclL (∑ j, du_coeffs j • φ j)) q =
        ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ -
          nonlinearViscousForm ν₀ ε p u_k (sobolevH10VecInclL v) -
          divPressureForm (sobolevH10VecInclL v) pi_k -
          divPressureForm u_k q) ↔
      saddleBlockMatrix (stokesViscousMatrix ν₀ ε p γ u_k φ) (stokesDivMatrix φ ψ) *ᵥ
        Sum.elim du_coeffs dpi_coeffs =
      Sum.elim (stokesLinearizedRhsVel ν₀ ε p f u_k pi_k φ)
        (fun k ↦ -divPressureForm u_k (ψ k)) := by
  conv_rhs =>
    rw [saddleBlockMatrix_mulVec_sumElim, sum_elim_eq_iff]
    simp only [stokesViscousMatrix_mulVec_add_transpose hν hε hp γ, stokesDivMatrix_mulVec_apply,
      stokesLinearizedRhsVel_apply]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · have hi := h (φ i) (Submodule.subset_span ⟨i, rfl⟩) 0 (Submodule.zero_mem _)
      simp only [divPressureForm_zero_right_lg, add_zero, sub_zero] at hi
      exact hi
    · have hk := h 0 (Submodule.zero_mem _) (ψ k) (Submodule.subset_span ⟨k, rfl⟩)
      have hinc0 : sobolevH10VecInclL (0 : SobolevH10Vec Ω) = 0 := map_zero _
      have hf0 : ⟪f, sobolevH1VecValueL (0 : SobolevH1Vec Ω)⟫_ℝ = 0 := by
        rw [map_zero, inner_zero_right]
      simp only [hinc0, linearizedViscousForm_zero_right, divPressureForm_zero_left_lg,
        zero_add, hf0, nonlinearViscousForm_zero_right, sub_self, zero_sub] at hk
      exact hk
  · rintro ⟨hvel, hpress⟩ v hv q hq
    rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hv hq
    obtain ⟨c, rfl⟩ := hv
    obtain ⟨d_c, rfl⟩ := hq
    have hv_sum := add_eq_sub_sub_of_eqs
      (linearizedViscousForm_sum_right hν hε hp γ u_k _ Finset.univ c φ)
      (divPressureForm_sum_left Finset.univ c φ (∑ k, dpi_coeffs k • ψ k))
      (inner_sobolevH1VecValueL_sum_smul f Finset.univ c φ)
      (nonlinearViscousForm_sum_right hν hε hp u_k Finset.univ c φ)
      (divPressureForm_sum_left Finset.univ c φ pi_k)
      (sum_add_eq_sum_sub_sub hvel)
    exact add_add_eq_sub_sub_sub_of_two hv_sum
      (divPressureForm_sum_right_neg u_k _ Finset.univ d_c ψ hpress)

/-- **Conforming Galerkin equivalence for `IsLinearizedPowerLawStokesStep`**: when `∇ · u^k ∈ L²₀`
and the conforming pressure basis `ψ` lies in `L²₀(Ω)`, satisfying the Galerkin restriction of
`IsLinearizedPowerLawStokesStep` on `(span φ, span ψ)` is equivalent to solving the block
saddle-point system `saddleBlockMatrix (stokesViscousMatrix ...) (stokesDivMatrix φ ψ) *ᵥ
Sum.elim du_coeffs dpi_coeffs = Sum.elim (stokesLinearizedRhsVel ...) (fun k ↦ -b(u^k, ψ_k))`. -/
theorem isLinearizedPowerLawStokesStep_galerkin_iff_saddleBlockMatrix
    [Fintype ι] [Fintype κ]
    {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u_k : SobolevH1Vec Ω)
    (pi_k : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (huk_zm : sobolevDivL u_k ∈ l2ZeroMeanSubmodule Ω)
    (hψ_zm : ∀ k : κ, ψ k ∈ l2ZeroMeanSubmodule Ω)
    (du_coeffs : ι → ℝ) (dpi_coeffs : κ → ℝ) :
    (sobolevDivL u_k ∈ l2ZeroMeanSubmodule Ω ∧
      (∑ k, dpi_coeffs k • ψ k) ∈ l2ZeroMeanSubmodule Ω ∧
      ∀ v ∈ Submodule.span ℝ (Set.range φ), ∀ q ∈ Submodule.span ℝ (Set.range ψ),
        linearizedViscousForm ν₀ ε p γ u_k
            (sobolevH10VecInclL (∑ j, du_coeffs j • φ j)) (sobolevH10VecInclL v) +
          divPressureForm (sobolevH10VecInclL v) (∑ k, dpi_coeffs k • ψ k) +
          divPressureForm (sobolevH10VecInclL (∑ j, du_coeffs j • φ j)) q =
          ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ -
            nonlinearViscousForm ν₀ ε p u_k (sobolevH10VecInclL v) -
            divPressureForm (sobolevH10VecInclL v) pi_k -
            divPressureForm u_k q) ↔
      saddleBlockMatrix (stokesViscousMatrix ν₀ ε p γ u_k φ) (stokesDivMatrix φ ψ) *ᵥ
        Sum.elim du_coeffs dpi_coeffs =
      Sum.elim (stokesLinearizedRhsVel ν₀ ε p f u_k pi_k φ)
        (fun k ↦ -divPressureForm u_k (ψ k)) := by
  have hpi_zm : (∑ k, dpi_coeffs k • ψ k) ∈ l2ZeroMeanSubmodule Ω :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hψ_zm k)
  have heq := galerkin_isLinearizedPowerLawStokesStep_iff_saddleBlockMatrix hν hε hp γ f u_k pi_k φ
    ψ du_coeffs dpi_coeffs
  constructor
  · rintro ⟨_, _, h⟩
    exact heq.mp h
  · intro h
    exact ⟨huk_zm, hpi_zm, heq.mpr h⟩

/-- **Solenoidal discrete saddle-point equation (`\label{eq:linearsystem}`, lines 233--244)**:
when the previous velocity iterate is weakly divergence-free (`sobolevDivL u_k = 0`) and `ψ`
ranges in `L²₀(Ω)`, the Galerkin restriction of `IsLinearizedPowerLawStokesStep` reduces exactly
to `[A, Bᵀ; B, 0] [du; dpi] = [F; 0]`. -/
theorem isLinearizedPowerLawStokesStep_galerkin_solenoidal_iff
    [Fintype ι] [Fintype κ]
    {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (γ : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (u_k : SobolevH1Vec Ω)
    (pi_k : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdiv0 : sobolevDivL u_k = 0)
    (hψ_zm : ∀ k : κ, ψ k ∈ l2ZeroMeanSubmodule Ω)
    (du_coeffs : ι → ℝ) (dpi_coeffs : κ → ℝ) :
    (sobolevDivL u_k ∈ l2ZeroMeanSubmodule Ω ∧
      (∑ k, dpi_coeffs k • ψ k) ∈ l2ZeroMeanSubmodule Ω ∧
      ∀ v ∈ Submodule.span ℝ (Set.range φ), ∀ q ∈ Submodule.span ℝ (Set.range ψ),
        linearizedViscousForm ν₀ ε p γ u_k
            (sobolevH10VecInclL (∑ j, du_coeffs j • φ j)) (sobolevH10VecInclL v) +
          divPressureForm (sobolevH10VecInclL v) (∑ k, dpi_coeffs k • ψ k) +
          divPressureForm (sobolevH10VecInclL (∑ j, du_coeffs j • φ j)) q =
          ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ -
            nonlinearViscousForm ν₀ ε p u_k (sobolevH10VecInclL v) -
            divPressureForm (sobolevH10VecInclL v) pi_k -
            divPressureForm u_k q) ↔
      saddleBlockMatrix (stokesViscousMatrix ν₀ ε p γ u_k φ) (stokesDivMatrix φ ψ) *ᵥ
        Sum.elim du_coeffs dpi_coeffs =
      Sum.elim (stokesLinearizedRhsVel ν₀ ε p f u_k pi_k φ) 0 := by
  have huk_zm : sobolevDivL u_k ∈ l2ZeroMeanSubmodule Ω := by
    rw [hdiv0]
    exact (l2ZeroMeanSubmodule Ω).zero_mem
  have hG0 : (fun k : κ ↦ -divPressureForm u_k (ψ k)) = 0 := by
    ext k
    simp only [divPressureForm_def, hdiv0, inner_zero_left, neg_zero, Pi.zero_apply]
  have heq := isLinearizedPowerLawStokesStep_galerkin_iff_saddleBlockMatrix
    hν hε hp γ f u_k pi_k φ ψ huk_zm hψ_zm du_coeffs dpi_coeffs
  conv_rhs at heq => rw [hG0]
  exact heq

private theorem existsUnique_prod_of_iff [Fintype ι] [Fintype κ]
    {P : (ι → ℝ) → (κ → ℝ) → Prop} {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ}
    {F : ι → ℝ} {G : κ → ℝ}
    (hiff : ∀ u p, P u p ↔ saddleBlockMatrix A B *ᵥ Sum.elim u p = Sum.elim F G)
    (hA : A.PosDef) (hB : B.HasFullRowRank) :
    ∃! p_c : (ι → ℝ) × (κ → ℝ), P p_c.1 p_c.2 := by
  obtain ⟨x, hx_sat, hx_uniq⟩ := existsUnique_saddleBlockMatrix_mulVec hA hB F G
  refine ⟨(fun i ↦ x (Sum.inl i), fun k ↦ x (Sum.inr k)), (hiff _ _).mpr ?_, ?_⟩
  · have hx_elim : Sum.elim (fun i ↦ x (Sum.inl i)) (fun k ↦ x (Sum.inr k)) = x := by
      ext (i | k) <;> rfl
    rwa [hx_elim]
  · intro y hy
    have hxeq := hx_uniq (Sum.elim y.1 y.2) ((hiff y.1 y.2).mp hy)
    exact Prod.ext (funext fun i ↦ congrFun hxeq (Sum.inl i))
      (funext fun k ↦ congrFun hxeq (Sum.inr k))

/-- **Unique solvability of the conforming Galerkin linearized `p`-Stokes system**: on a bounded
open domain `Ω ⊆ ℝ^d` under `HasBoundedStrain u_k`, `0 < ν₀`, `0 < ε`, `p ≤ 2`, `0 ≤ γ`,
`0 < 1 + γ(p - 2)`, linearly independent `φ`, full-row-rank `stokesDivMatrix φ ψ`, compatible
`∇ · u^k ∈ L²₀(Ω)`, and zero-mean pressures `ψ k ∈ L²₀(Ω)`, there exists a unique coefficient pair
`(du_coeffs, dpi_coeffs)` solving the Galerkin restriction of `IsLinearizedPowerLawStokesStep`. -/
theorem existsUnique_galerkin_isLinearizedPowerLawStokesStep
    [Fintype ι] [Fintype κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p γ : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 < 1 + γ * (p - 2))
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    (pi_k : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank)
    (huk_zm : sobolevDivL u_k ∈ l2ZeroMeanSubmodule Ω)
    (hψ_zm : ∀ k : κ, ψ k ∈ l2ZeroMeanSubmodule Ω) :
    ∃! p_c : (ι → ℝ) × (κ → ℝ),
      sobolevDivL u_k ∈ l2ZeroMeanSubmodule Ω ∧
        (∑ k, p_c.2 k • ψ k) ∈ l2ZeroMeanSubmodule Ω ∧
        ∀ v ∈ Submodule.span ℝ (Set.range φ), ∀ q ∈ Submodule.span ℝ (Set.range ψ),
          linearizedViscousForm ν₀ ε p γ u_k
              (sobolevH10VecInclL (∑ j, p_c.1 j • φ j)) (sobolevH10VecInclL v) +
            divPressureForm (sobolevH10VecInclL v) (∑ k, p_c.2 k • ψ k) +
            divPressureForm (sobolevH10VecInclL (∑ j, p_c.1 j • φ j)) q =
            ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ -
              nonlinearViscousForm ν₀ ε p u_k (sobolevH10VecInclL v) -
              divPressureForm (sobolevH10VecInclL v) pi_k -
              divPressureForm u_k q :=
  existsUnique_prod_of_iff
    (fun du_coeffs dpi_coeffs ↦
      isLinearizedPowerLawStokesStep_galerkin_iff_saddleBlockMatrix hν.le hε hp γ f u_k
        pi_k φ ψ huk_zm hψ_zm du_coeffs dpi_coeffs)
    (posDef_stokesViscousMatrix hb hν hε hp hγ hγp hu_k hφ) hB

end LinearizedGalerkinEquivalence

end Papers.arxiv_2307_14688
