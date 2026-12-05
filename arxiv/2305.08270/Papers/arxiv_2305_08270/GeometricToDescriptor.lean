module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hannes Gernandt, Friedrich Philipp, Till Preuster, Manuel Schaller, "On the equivalence of
geometric and descriptor representations of linear port-Hamiltonian systems", arXiv:2305.08270
(v1), https://arxiv.org/abs/2305.08270. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_08270.Preliminaries
public import Papers.arxiv_2305_08270.Systems

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equivalence from Geometric to Descriptor Port-Hamiltonian Systems

This module formalizes Subsection 4.1 (`\label{sec:equivalence}`, lines 495–619 and 633–638) of
Gernandt, Philipp, Preuster, and Schaller, *On the equivalence of geometric and descriptor
representations of linear port-Hamiltonian systems* (`arXiv:2305.08270v1`), constructing a
canonical port-Hamiltonian differential-algebraic descriptor system with $Q = I$, $P = 0$, and
$S = 0$ from any stationary finite-dimensional geometric port-Hamiltonian system
$(\mathcal{D}, \mathcal{L}, \mathcal{R})$ and establishing behavioral trajectory equivalence and
the maximal-monotone generalization. All declarations live in `Papers.arxiv_2305_08270`.

## Main declarations (in `Papers.arxiv_2305_08270`)

- `effortLOfDescriptorState`, `effortLOfDescriptorState_def`: projection onto the leading
  $e_L \in \mathbb{K}^n$ state block of $z \in \mathbb{K}^{n + r + p}$.
- `GeometricPHSystem.auxDim`, `GeometricPHSystem.toDescriptorSystem`,
  `GeometricPHSystem.Q_toDescriptorSystem`, `GeometricPHSystem.P_toDescriptorSystem`,
  `GeometricPHSystem.S_toDescriptorSystem`, `GeometricPHSystem.posSemidef_R_toDescriptorSystem`,
  `GeometricPHSystem.toDescriptorSystem_of_euclidInvGraph`: auxiliary multiplier dimension
  $p = \dim\ker\mathcal{D} + \dim\ker\mathcal{R} + \dim\ker\mathcal{L}$, canonical descriptor
  realization on $\mathbb{K}^{n + r + p}$, and explicit block specialization for inverse-graph
  subspaces.
- `GeometricPHSystem.IsSolutionWith.exists_toDescriptorSystem_isSolution`,
  `GeometricPHSystem.IsSolution.exists_toDescriptorSystem_isSolution`,
  `GeometricPHSystem.exists_lagrange_initial_of_toDescriptorSystem_isSolution`,
  `GeometricPHSystem.exists_isSolutionWith_of_toDescriptorSystem_isSolution`,
  `GeometricPHSystem.exists_isSolution_of_toDescriptorSystem_isSolution`,
  `GeometricPHSystem.posSemidef_E_toDescriptorSystem_of_relNeg_resistive`,
  `GeometricPHSystem.exists_phDescriptorSystem`: forward and converse trajectory equivalence and
  positive semi-definiteness of $E$ when $-\mathcal{L}$ is resistive.
- `IsGeometricTrajectory`, `IsStandardDAESolution`, `exists_monotone_descriptor_representation`:
  generalization to maximal monotone storage relations $\mathcal{M}$ yielding descriptor matrices
  with positive Hermitian part $E + E^* \ge 0$.

## Source correspondence

* `GPPS23_arxiv.tex`, Subsection 4.1 (`\label{sec:equivalence}`,
  lines 495–619, 633–638), declarations in `Papers.arxiv_2305_08270`:
  - Theorem 15 (`\label{thm:diractovolker}`, lines 498–619):
    `effortLOfDescriptorState`, `GeometricPHSystem.auxDim`,
    `GeometricPHSystem.toDescriptorSystem`,
    `GeometricPHSystem.toDescriptorSystem_of_euclidInvGraph`,
    `GeometricPHSystem.IsSolutionWith.exists_toDescriptorSystem_isSolution`,
    `GeometricPHSystem.IsSolution.exists_toDescriptorSystem_isSolution`,
    `GeometricPHSystem.exists_lagrange_initial_of_toDescriptorSystem_isSolution`,
    `GeometricPHSystem.exists_isSolutionWith_of_toDescriptorSystem_isSolution`,
    `GeometricPHSystem.exists_isSolution_of_toDescriptorSystem_isSolution`,
    `GeometricPHSystem.posSemidef_E_toDescriptorSystem_of_relNeg_resistive`,
    `GeometricPHSystem.exists_phDescriptorSystem`.
  - Remark 17 (lines 633–638): `IsGeometricTrajectory`, `IsStandardDAESolution`,
    `exists_monotone_descriptor_representation`.

## Formalization notes

* In the proof of Theorem 15(ii) (`arXiv:2305.08270v1`, line 616), writing
  $x_0 = L e_L(0) + G_L \lambda_L^0$ alongside $x(t) = L e_L(t) - G_L \lambda_L(t)$ and
  $\lambda_L(t) = \lambda_L^0 + \int_0^t \mu_L(s)\,\mathrm{d}s$ has a sign slip on $\lambda_L^0$
  (using $x_0 = L e_L(0) - G_L \lambda_L^0$ gives $x(0) = x_0$). In Remark 17 (line 636), invoking
  Proposition 8 for monotone relations uses maximal monotonicity
  (`Submodule.IsMaximalMonotoneRelation`).
-/

public section

namespace Papers.arxiv_2305_08270

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### Leading effort projection on descriptor state spaces -/

section EffortProjection

variable {𝕜 : Type*} {n r p : ℕ}

/-- Projects a descriptor state $z \in \mathbb{K}^{n + r + p}$ onto its leading Lagrangian effort
block $e_L \in \mathbb{K}^n$. -/
@[expose] def effortLOfDescriptorState (z : EuclideanSpace 𝕜 (Fin (n + r + p))) :
    EuclideanSpace 𝕜 (Fin n) :=
  euclidFirstBlock (euclidFirstBlock z)

/-- Definitional unfolding of `Papers.arxiv_2305_08270.effortLOfDescriptorState`. -/
theorem effortLOfDescriptorState_def (z : EuclideanSpace 𝕜 (Fin (n + r + p))) :
    effortLOfDescriptorState z = euclidFirstBlock (euclidFirstBlock z) := by rfl

@[simp, grind =] theorem effortLOfDescriptorState_euclidAppend₂
    (eL : EuclideanSpace 𝕜 (Fin n)) (eR : EuclideanSpace 𝕜 (Fin r))
    (w : EuclideanSpace 𝕜 (Fin p)) :
    effortLOfDescriptorState (euclidAppend₂ (euclidAppend₂ eL eR) w) = eL := by
  simp [effortLOfDescriptorState_def]

@[simp] theorem effortLOfDescriptorState_smul {S : Type*} [SMul S 𝕜] (c : S)
    (z : EuclideanSpace 𝕜 (Fin (n + r + p))) :
    effortLOfDescriptorState (c • z) = c • effortLOfDescriptorState z := by
  simp [effortLOfDescriptorState_def]

@[simp] theorem effortLOfDescriptorState_zero [RCLike 𝕜] :
    effortLOfDescriptorState (0 : EuclideanSpace 𝕜 (Fin (n + r + p))) = 0 := by
  have h0 : (0 : EuclideanSpace 𝕜 (Fin (n + r + p))) = euclidAppend₂ (euclidAppend₂
    (0 : EuclideanSpace 𝕜 (Fin n)) (0 : EuclideanSpace 𝕜 (Fin r))) 0 := by simp
  rw [h0, effortLOfDescriptorState_euclidAppend₂]

@[simp] theorem effortLOfDescriptorState_add [RCLike 𝕜]
    (z₁ z₂ : EuclideanSpace 𝕜 (Fin (n + r + p))) :
    effortLOfDescriptorState (z₁ + z₂) =
      effortLOfDescriptorState z₁ + effortLOfDescriptorState z₂ := by
  simp [effortLOfDescriptorState_def]

/-- Continuity of `Papers.arxiv_2305_08270.effortLOfDescriptorState` along a curve on
$[0, \infty)$. -/
theorem continuousOn_effortLOfDescriptorState [RCLike 𝕜]
    {z : ℝ → EuclideanSpace 𝕜 (Fin (n + r + p))} (hz : ContinuousOn z (Set.Ici 0)) :
    ContinuousOn (fun t ↦ effortLOfDescriptorState (z t)) (Set.Ici 0) :=
  continuousOn_euclidFirstBlock (continuousOn_euclidFirstBlock hz)

end EffortProjection

/-! ### Private block-matrix, projection, and trajectory equivalence core -/

section Core

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma euclidAppend₂_sub {n₁ n₂ : ℕ} (u₁ v₁ : EuclideanSpace 𝕜 (Fin n₁))
    (u₂ v₂ : EuclideanSpace 𝕜 (Fin n₂)) :
    euclidAppend₂ (u₁ - v₁) (u₂ - v₂) = euclidAppend₂ u₁ u₂ - euclidAppend₂ v₁ v₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, euclidAppend₂_add, euclidAppend₂_neg, ← sub_eq_add_neg]

private lemma toEuclideanLin_stackRows {n₁ n₂ d : ℕ}
    (P : Matrix (Fin n₁) (Fin d) 𝕜) (S : Matrix (Fin n₂) (Fin d) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin d)) :
    Matrix.toEuclideanLin (stackRows P S) v =
      euclidAppend₂ (Matrix.toEuclideanLin P v) (Matrix.toEuclideanLin S v) := by
  ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
    simp [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_stackCols_euclidAppend₂ {p n₁ n₂ : ℕ}
    (K : Matrix (Fin p) (Fin n₁) 𝕜) (L : Matrix (Fin p) (Fin n₂) 𝕜)
    (v₁ : EuclideanSpace 𝕜 (Fin n₁)) (v₂ : EuclideanSpace 𝕜 (Fin n₂)) :
    Matrix.toEuclideanLin (stackCols K L) (euclidAppend₂ v₁ v₂) =
      Matrix.toEuclideanLin K v₁ + Matrix.toEuclideanLin L v₂ := by
  ext i; simp [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

omit [RCLike 𝕜] in
private lemma eq_fromBlocksFin_submatrix {n₁ m₁ n₂ m₂ : ℕ}
    (M : Matrix (Fin (n₁ + m₁)) (Fin (n₂ + m₂)) 𝕜) :
    M = fromBlocksFin (M.submatrix (Fin.castAdd m₁) (Fin.castAdd m₂))
      (M.submatrix (Fin.castAdd m₁) (Fin.natAdd n₂))
      (M.submatrix (Fin.natAdd n₁) (Fin.castAdd m₂))
      (M.submatrix (Fin.natAdd n₁) (Fin.natAdd n₂)) := by
  ext i j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp

omit [RCLike 𝕜] in
private lemma eq_stackRows_submatrix {n₁ n₂ d : ℕ} (G : Matrix (Fin (n₁ + n₂)) (Fin d) 𝕜) :
    G = stackRows (G.submatrix (Fin.castAdd n₂) id) (G.submatrix (Fin.natAdd n₁) id) := by
  ext i j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp

private lemma skew_blocks_of_skew {n₁ m₁ : ℕ}
    {M : Matrix (Fin (n₁ + m₁)) (Fin (n₁ + m₁)) 𝕜} (hM : M = -Mᴴ) :
    let A := M.submatrix (Fin.castAdd m₁) (Fin.castAdd m₁)
    let B := M.submatrix (Fin.castAdd m₁) (Fin.natAdd n₁)
    let D := M.submatrix (Fin.natAdd n₁) (Fin.natAdd n₁)
    A = -Aᴴ ∧ D = -Dᴴ ∧ M = fromBlocksFin A B (-Bᴴ) D := by
  intro A B D
  have hentry : ∀ i j, M i j = -star (M j i) := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simpa [A, Matrix.conjTranspose_apply] using hentry (Fin.castAdd m₁ i) (Fin.castAdd m₁ j)
  · ext i j
    simpa [D, Matrix.conjTranspose_apply] using hentry (Fin.natAdd n₁ i) (Fin.natAdd n₁ j)
  · have hBL : M.submatrix (Fin.natAdd n₁) (Fin.castAdd m₁) = -Bᴴ := by
      ext i j; simpa [B, Matrix.conjTranspose_apply] using
        hentry (Fin.natAdd n₁ i) (Fin.castAdd m₁ j)
    rw [eq_fromBlocksFin_submatrix M, hBL]

private lemma posSemidef_fromBlocksFin_diag {n₁ n₂ : ℕ}
    {A : Matrix (Fin n₁) (Fin n₁) 𝕜} {D : Matrix (Fin n₂) (Fin n₂) 𝕜}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocksFin A 0 0 D).PosSemidef := by
  have hHerm : (fromBlocksFin A 0 0 D).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_fromBlocksFin, hA.isHermitian.eq,
      hD.isHermitian.eq]
    simp only [Matrix.conjTranspose_zero]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  let x : EuclideanSpace 𝕜 (Fin (n₁ + n₂)) := WithLp.toLp 2 v
  let x₁ := euclidFirstBlock x; let x₂ := euclidSecondBlock x
  have hx : x = euclidAppend₂ x₁ x₂ := (euclidAppend₂_blocks x).symm
  have hdot : star v ⬝ᵥ (fromBlocksFin A 0 0 D *ᵥ v) =
      ⟪x, Matrix.toEuclideanLin (fromBlocksFin A 0 0 D) x⟫_𝕜 := by
    rw [inner_eq_star_dotProduct_left, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rw [hdot, hx, toEuclideanLin_fromBlocksFin_euclidAppend₂]
  simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add, inner_euclidAppend₂]
  rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left,
    Matrix.ofLp_toLpLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.toLin'_apply]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg x₁.ofLp) (hD.dotProduct_mulVec_nonneg x₂.ofLp)

private noncomputable def rangeCompProj {n l : ℕ} (G₀ : Matrix (Fin n) (Fin l) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 := 1 - G₀ * G₀.pinv

private lemma rangeCompProj_conjTranspose {n l : ℕ} (G₀ : Matrix (Fin n) (Fin l) 𝕜) :
    (rangeCompProj G₀)ᴴ = rangeCompProj G₀ := by
  rw [rangeCompProj, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (Matrix.isHermitian_mul_pinv G₀).eq]

private lemma rangeCompProj_mul_self {n l : ℕ} (G₀ : Matrix (Fin n) (Fin l) 𝕜) :
    rangeCompProj G₀ * rangeCompProj G₀ = rangeCompProj G₀ := by
  rw [rangeCompProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc (G₀ * G₀.pinv) G₀ G₀.pinv, Matrix.mul_pinv_mul_self, sub_self, sub_zero]

private lemma pinv_mul_rangeCompProj {n l : ℕ} (G₀ : Matrix (Fin n) (Fin l) 𝕜) :
    G₀.pinv * rangeCompProj G₀ = 0 := by
  rw [rangeCompProj, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.pinv_mul_self_mul_pinv, sub_self]

private lemma rangeCompProj_mul_self_matrix {n l : ℕ} (G₀ : Matrix (Fin n) (Fin l) 𝕜) :
    rangeCompProj G₀ * G₀ = 0 := by
  rw [rangeCompProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]

private lemma conjTranspose_mul_rangeCompProj {n l : ℕ} (G₀ : Matrix (Fin n) (Fin l) 𝕜) :
    G₀ᴴ * rangeCompProj G₀ = 0 := by
  rw [← rangeCompProj_conjTranspose G₀, ← Matrix.conjTranspose_mul,
    rangeCompProj_mul_self_matrix, Matrix.conjTranspose_zero]

private lemma toEuclideanLin_rangeCompProj_of_ker {n l : ℕ} {G₀ : Matrix (Fin n) (Fin l) 𝕜}
    {e : EuclideanSpace 𝕜 (Fin n)} (he : Matrix.toEuclideanLin G₀ᴴ e = 0) :
    Matrix.toEuclideanLin (rangeCompProj G₀) e = e := by
  have hmul : G₀ * G₀.pinv = G₀.pinvᴴ * G₀ᴴ := by
    conv_lhs => rw [← (Matrix.isHermitian_mul_pinv G₀).eq, Matrix.conjTranspose_mul]
  have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) 𝕜) e = e := by ext i; simp
  rw [rangeCompProj, map_sub, LinearMap.sub_apply, h1, hmul, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, he, map_zero, sub_zero]

private noncomputable def projCoeff {n l : ℕ} (L₀ : Matrix (Fin n) (Fin n) 𝕜)
    (G₀ : Matrix (Fin n) (Fin l) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  rangeCompProj G₀ * L₀ * rangeCompProj G₀

private lemma pinv_mul_projCoeff {n l : ℕ} (L₀ : Matrix (Fin n) (Fin n) 𝕜)
    (G₀ : Matrix (Fin n) (Fin l) 𝕜) : G₀.pinv * projCoeff L₀ G₀ = 0 := by
  rw [projCoeff, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pinv_mul_rangeCompProj,
    Matrix.zero_mul, Matrix.zero_mul]

private lemma projCoeff_mul_rangeCompProj {n l : ℕ} (L₀ : Matrix (Fin n) (Fin n) 𝕜)
    (G₀ : Matrix (Fin n) (Fin l) 𝕜) : projCoeff L₀ G₀ * rangeCompProj G₀ = projCoeff L₀ G₀ := by
  rw [projCoeff, Matrix.mul_assoc (rangeCompProj G₀ * L₀), rangeCompProj_mul_self]

private lemma rangeCompProj_conjTranspose_mul_projCoeff {n l : ℕ}
    (L₀ : Matrix (Fin n) (Fin n) 𝕜) (G₀ : Matrix (Fin n) (Fin l) 𝕜) :
    (rangeCompProj G₀)ᴴ * projCoeff L₀ G₀ = projCoeff L₀ G₀ := by
  rw [rangeCompProj_conjTranspose, projCoeff, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    rangeCompProj_mul_self]

private lemma extendedRelation_projCoeff_eq {n l : ℕ} {L₀ : Matrix (Fin n) (Fin n) 𝕜}
    {G₀ : Matrix (Fin n) (Fin l) 𝕜}
    (hinv : ∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ),
      Matrix.toEuclideanLin L₀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ)) :
    extendedRelation (projCoeff L₀ G₀) G₀ = extendedRelation L₀ G₀ := by
  ext ⟨f, e⟩; simp only [mem_extendedRelation]
  refine and_congr_right fun he0 ↦ exists_congr fun lam ↦ ?_
  have heP := toEuclideanLin_rangeCompProj_of_ker he0
  have hL₀e : Matrix.toEuclideanLin G₀ᴴ (Matrix.toEuclideanLin L₀ e) = 0 :=
    LinearMap.mem_ker.mp (hinv e (LinearMap.mem_ker.mpr he0))
  rw [projCoeff, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    LinearMap.comp_apply, heP, toEuclideanLin_rangeCompProj_of_ker hL₀e]

private lemma pair_mem_extendedRelation_projCoeff {n l : ℕ} (L₀ : Matrix (Fin n) (Fin n) 𝕜)
    (G₀ : Matrix (Fin n) (Fin l) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    (Matrix.toEuclideanLin (projCoeff L₀ G₀) v, Matrix.toEuclideanLin (rangeCompProj G₀) v) ∈
      extendedRelation (projCoeff L₀ G₀) G₀ := by
  rw [mem_extendedRelation]; refine ⟨?_, 0, ?_⟩
  · rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, conjTranspose_mul_rangeCompProj,
      map_zero, LinearMap.zero_apply]
  · rw [map_zero, sub_zero, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      projCoeff_mul_rangeCompProj]

private lemma projCoeff_eq_conjTranspose {n l : ℕ} {L₀ : Matrix (Fin n) (Fin n) 𝕜}
    (hL₀ : L₀ = L₀ᴴ) (G₀ : Matrix (Fin n) (Fin l) 𝕜) :
    projCoeff L₀ G₀ = (projCoeff L₀ G₀)ᴴ := by
  rw [projCoeff, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    rangeCompProj_conjTranspose, ← hL₀, Matrix.mul_assoc]

private lemma posSemidef_projCoeff_of_relNeg_resistive {n l : ℕ}
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))}
    {L₀ : Matrix (Fin n) (Fin n) 𝕜} {G₀ : Matrix (Fin n) (Fin l) 𝕜} (hL₀ : L₀ = L₀ᴴ)
    (hinv : ∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ),
      Matrix.toEuclideanLin L₀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ))
    (hcalM : calM = extendedRelation L₀ G₀)
    (hres : calM.relNeg.IsResistiveRelation) : (projCoeff L₀ G₀).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (projCoeff_eq_conjTranspose hL₀ G₀).symm fun w ↦ ?_
  let v : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 w
  have hmem : (Matrix.toEuclideanLin (projCoeff L₀ G₀) v,
      Matrix.toEuclideanLin (rangeCompProj G₀) v) ∈ calM := by
    rw [hcalM, ← extendedRelation_projCoeff_eq hinv]
    exact pair_mem_extendedRelation_projCoeff L₀ G₀ v
  have hneg : (Matrix.toEuclideanLin (projCoeff L₀ G₀) v,
      -Matrix.toEuclideanLin (rangeCompProj G₀) v) ∈ calM.relNeg :=
    Submodule.mem_relNeg.mpr (by simpa using hmem)
  have hle := (Submodule.isResistiveRelation_iff.mp hres).2 _ hneg
  dsimp only at hle; rw [inner_neg_left, neg_nonpos] at hle
  have hadj : ⟪Matrix.toEuclideanLin (rangeCompProj G₀) v,
      Matrix.toEuclideanLin (projCoeff L₀ G₀) v⟫_𝕜 =
      ⟪v, Matrix.toEuclideanLin (rangeCompProj G₀)ᴴ
        (Matrix.toEuclideanLin (projCoeff L₀ G₀) v)⟫_𝕜 := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hadj, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    rangeCompProj_conjTranspose_mul_projCoeff, inner_eq_star_dotProduct_left,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply] at hle
  exact hle

private lemma posSemidef_projCoeff_add_conjTranspose {n l : ℕ}
    {L₀ : Matrix (Fin n) (Fin n) 𝕜} (hL₀ : (L₀ + L₀ᴴ).PosSemidef)
    (G₀ : Matrix (Fin n) (Fin l) 𝕜) : (projCoeff L₀ G₀ + (projCoeff L₀ G₀)ᴴ).PosSemidef := by
  have heq : projCoeff L₀ G₀ + (projCoeff L₀ G₀)ᴴ =
      (rangeCompProj G₀)ᴴ * (L₀ + L₀ᴴ) * rangeCompProj G₀ := by
    simp only [projCoeff, Matrix.conjTranspose_mul, rangeCompProj_conjTranspose, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc]
  rw [heq]; exact hL₀.conjTranspose_mul_mul_same (rangeCompProj G₀)

section CoreDAE

variable {n r m d k l : ℕ}

private def packState₅ (eL : EuclideanSpace 𝕜 (Fin n)) (eR : EuclideanSpace 𝕜 (Fin r))
    (lam : EuclideanSpace 𝕜 (Fin d)) (lamR : EuclideanSpace 𝕜 (Fin k))
    (muL : EuclideanSpace 𝕜 (Fin l)) : EuclideanSpace 𝕜 (Fin (n + r + (d + k + l))) :=
  euclidAppend₂ (euclidAppend₂ eL eR) (euclidAppend₂ (euclidAppend₂ lam lamR) muL)

private def coreAuxCoupling (G_D : Matrix (Fin (n + r + m)) (Fin d) 𝕜)
    (G_R : Matrix (Fin r) (Fin k) 𝕜) (G_L : Matrix (Fin n) (Fin l) 𝕜) :
    Matrix (Fin (n + r)) (Fin (d + k + l)) 𝕜 :=
  stackCols (stackCols (G_D.submatrix (Fin.castAdd m) id)
    (stackRows (0 : Matrix (Fin n) (Fin k) 𝕜) G_R))
    (stackRows G_L (0 : Matrix (Fin r) (Fin l) 𝕜))

private def coreE (L : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin (n + r + (d + k + l))) (Fin (n + r + (d + k + l))) 𝕜 :=
  fromBlocksFin (fromBlocksFin L 0 0 (0 : Matrix (Fin r) (Fin r) 𝕜)) 0 0
    (0 : Matrix (Fin (d + k + l)) (Fin (d + k + l)) 𝕜)

private def coreJ (J_tilde : Matrix (Fin (n + r + m)) (Fin (n + r + m)) 𝕜)
    (G_D : Matrix (Fin (n + r + m)) (Fin d) 𝕜)
    (G_R : Matrix (Fin r) (Fin k) 𝕜) (G_L : Matrix (Fin n) (Fin l) 𝕜) :
    Matrix (Fin (n + r + (d + k + l))) (Fin (n + r + (d + k + l))) 𝕜 :=
  let C := coreAuxCoupling G_D G_R G_L
  fromBlocksFin (-J_tilde.submatrix (Fin.castAdd m) (Fin.castAdd m)) C (-Cᴴ) 0

private def coreR (R_tilde : Matrix (Fin r) (Fin r) 𝕜) :
    Matrix (Fin (n + r + (d + k + l))) (Fin (n + r + (d + k + l))) 𝕜 :=
  fromBlocksFin (fromBlocksFin (0 : Matrix (Fin n) (Fin n) 𝕜) 0 0 R_tilde) 0 0
    (0 : Matrix (Fin (d + k + l)) (Fin (d + k + l)) 𝕜)

private def coreB (J_tilde : Matrix (Fin (n + r + m)) (Fin (n + r + m)) 𝕜)
    (G_D : Matrix (Fin (n + r + m)) (Fin d) 𝕜) : Matrix (Fin (n + r + (d + k + l))) (Fin m) 𝕜 :=
  stackRows (-J_tilde.submatrix (Fin.castAdd m) (Fin.natAdd (n + r)))
    (stackRows (stackRows (-(G_D.submatrix (Fin.natAdd (n + r)) id)ᴴ)
      (0 : Matrix (Fin k) (Fin m) 𝕜)) (0 : Matrix (Fin l) (Fin m) 𝕜))

private def coreN (J_tilde : Matrix (Fin (n + r + m)) (Fin (n + r + m)) 𝕜) :
    Matrix (Fin m) (Fin m) 𝕜 := J_tilde.submatrix (Fin.natAdd (n + r)) (Fin.natAdd (n + r))

private lemma skew_coreJ {J_tilde : Matrix (Fin (n + r + m)) (Fin (n + r + m)) 𝕜}
    (hJ : J_tilde = -J_tildeᴴ) (G_D : Matrix (Fin (n + r + m)) (Fin d) 𝕜)
    (G_R : Matrix (Fin r) (Fin k) 𝕜) (G_L : Matrix (Fin n) (Fin l) 𝕜) :
    coreJ J_tilde G_D G_R G_L = -(coreJ J_tilde G_D G_R G_L)ᴴ := by
  obtain ⟨hJ_sr, _, _⟩ := skew_blocks_of_skew hJ
  have hneg : (-J_tilde.submatrix (Fin.castAdd m) (Fin.castAdd m))ᴴ =
      J_tilde.submatrix (Fin.castAdd m) (Fin.castAdd m) := by rw [Matrix.conjTranspose_neg, ← hJ_sr]
  rw [coreJ, conjTranspose_fromBlocksFin, fromBlocksFin_neg, hneg,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg,
    Matrix.conjTranspose_zero, neg_zero]

private lemma skew_coreN {J_tilde : Matrix (Fin (n + r + m)) (Fin (n + r + m)) 𝕜}
    (hJ : J_tilde = -J_tildeᴴ) : coreN J_tilde = -(coreN J_tilde)ᴴ :=
  (skew_blocks_of_skew hJ).2.1

private lemma herm_coreR {R_tilde : Matrix (Fin r) (Fin r) 𝕜} (hR : R_tilde = R_tildeᴴ) :
    coreR (n := n) (d := d) (k := k) (l := l) R_tilde =
      (coreR (n := n) (d := d) (k := k) (l := l) R_tilde)ᴴ := by
  rw [coreR, conjTranspose_fromBlocksFin, conjTranspose_fromBlocksFin, ← hR]
  simp only [Matrix.conjTranspose_zero]

private lemma posSemidef_coreR {R_tilde : Matrix (Fin r) (Fin r) 𝕜} (hR : R_tilde.PosSemidef) :
    (coreR (n := n) (d := d) (k := k) (l := l) R_tilde).PosSemidef :=
  posSemidef_fromBlocksFin_diag (posSemidef_fromBlocksFin_diag .zero hR) .zero

private lemma herm_coreE {L : Matrix (Fin n) (Fin n) 𝕜} (hL : L = Lᴴ) :
    coreE (r := r) (d := d) (k := k) (l := l) L =
      (coreE (r := r) (d := d) (k := k) (l := l) L)ᴴ := by
  rw [coreE, conjTranspose_fromBlocksFin, conjTranspose_fromBlocksFin, ← hL]
  simp only [Matrix.conjTranspose_zero]

private lemma posSemidef_coreE {L : Matrix (Fin n) (Fin n) 𝕜} (hL : L.PosSemidef) :
    (coreE (r := r) (d := d) (k := k) (l := l) L).PosSemidef :=
  posSemidef_fromBlocksFin_diag (posSemidef_fromBlocksFin_diag hL .zero) .zero

private lemma posSemidef_coreE_add_conjTranspose {L : Matrix (Fin n) (Fin n) 𝕜}
    (hL : (L + Lᴴ).PosSemidef) :
    (coreE (r := r) (d := d) (k := k) (l := l) L +
      (coreE (r := r) (d := d) (k := k) (l := l) L)ᴴ).PosSemidef := by
  have hadd : ∀ {p₁ p₂ : ℕ} (A₁ A₂ : Matrix (Fin p₁) (Fin p₁) 𝕜),
      fromBlocksFin A₁ 0 0 (0 : Matrix (Fin p₂) (Fin p₂) 𝕜) +
        fromBlocksFin A₂ 0 0 (0 : Matrix (Fin p₂) (Fin p₂) 𝕜) =
        fromBlocksFin (A₁ + A₂) 0 0 0 := fun A₁ A₂ ↦ by
    ext i j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp
  rw [coreE, conjTranspose_fromBlocksFin, conjTranspose_fromBlocksFin]
  simp only [Matrix.conjTranspose_zero]
  rw [hadd, hadd]
  exact posSemidef_fromBlocksFin_diag (posSemidef_fromBlocksFin_diag hL .zero) .zero

private lemma toEuclideanLin_coreE_apply (L : Matrix (Fin n) (Fin n) 𝕜)
    (z : EuclideanSpace 𝕜 (Fin (n + r + (d + k + l)))) :
    Matrix.toEuclideanLin (coreE (r := r) (d := d) (k := k) (l := l) L) z =
      packState₅ (Matrix.toEuclideanLin L (effortLOfDescriptorState z)) 0 0 0 0 := by
  have hz : z = euclidAppend₂ (euclidAppend₂ (effortLOfDescriptorState z)
      (euclidSecondBlock (euclidFirstBlock z))) (euclidSecondBlock z) := by
    rw [effortLOfDescriptorState_def, euclidAppend₂_blocks, euclidAppend₂_blocks]
  conv_lhs => rw [hz]
  simp [coreE, packState₅]

private lemma derivWithin_packState₅_first {g : ℝ → EuclideanSpace 𝕜 (Fin n)}
    (hg : ContDiffOn ℝ 1 g (Set.Ici 0)) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    derivWithin (fun s ↦ packState₅ (r := r) (d := d) (k := k) (l := l) (g s) 0 0 0 0)
      (Set.Ici 0) t = packState₅ (derivWithin g (Set.Ici 0) t) 0 0 0 0 := by
  have hd_g := hg.differentiableOn one_ne_zero t ht
  have hd_sr := (contDiffOn_euclidAppend₂ hg (contDiffOn_const
    (c := (0 : EuclideanSpace 𝕜 (Fin r))))).differentiableOn one_ne_zero t ht
  have h0 : ∀ {q : ℕ}, derivWithin (fun _ : ℝ ↦ (0 : EuclideanSpace 𝕜 (Fin q))) (Set.Ici 0) t =
      0 := (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0).derivWithin (uniqueDiffOn_Ici 0 t ht)
  simp only [packState₅, euclidAppend₂_zero]
  rw [derivWithin_euclidAppend₂ ht hd_sr (differentiableWithinAt_const 0),
    derivWithin_euclidAppend₂ ht hd_g (differentiableWithinAt_const 0), h0, h0]

private lemma dae_pointwise_iff
    {J_tilde : Matrix (Fin (n + r + m)) (Fin (n + r + m)) 𝕜} (hJ : J_tilde = -J_tildeᴴ)
    (G_D : Matrix (Fin (n + r + m)) (Fin d) 𝕜)
    (R_tilde : Matrix (Fin r) (Fin r) 𝕜) (G_R : Matrix (Fin r) (Fin k) 𝕜)
    (G_L : Matrix (Fin n) (Fin l) 𝕜)
    (dEL eL : EuclideanSpace 𝕜 (Fin n)) (eR : EuclideanSpace 𝕜 (Fin r))
    (lam : EuclideanSpace 𝕜 (Fin d)) (lamR : EuclideanSpace 𝕜 (Fin k))
    (muL : EuclideanSpace 𝕜 (Fin l)) (u y : EuclideanSpace 𝕜 (Fin m)) :
    (packState₅ dEL 0 0 0 0 =
        Matrix.toEuclideanLin
          (coreJ J_tilde G_D G_R G_L - coreR (n := n) (d := d) (k := k) (l := l) R_tilde)
          (packState₅ eL eR lam lamR muL) +
        Matrix.toEuclideanLin (coreB (k := k) (l := l) J_tilde G_D) u ∧
      y = Matrix.toEuclideanLin (coreB (k := k) (l := l) J_tilde G_D)ᴴ
          (packState₅ eL eR lam lamR muL) +
        Matrix.toEuclideanLin (coreN J_tilde) u) ↔
    (euclidAppend₃ (-(dEL - Matrix.toEuclideanLin G_L muL))
        (-Matrix.toEuclideanLin R_tilde eR + Matrix.toEuclideanLin G_R lamR) y =
      Matrix.toEuclideanLin J_tilde (euclidAppend₃ eL eR u) -
        Matrix.toEuclideanLin G_D lam ∧
      Matrix.toEuclideanLin G_Dᴴ (euclidAppend₃ eL eR u) = 0 ∧
      Matrix.toEuclideanLin G_Rᴴ eR = 0 ∧
      Matrix.toEuclideanLin G_Lᴴ eL = 0) := by
  let J_sr := J_tilde.submatrix (Fin.castAdd m) (Fin.castAdd m)
  let J_sp := J_tilde.submatrix (Fin.castAdd m) (Fin.natAdd (n + r))
  let G₁₂ := G_D.submatrix (Fin.castAdd m) id; let G₃ := G_D.submatrix (Fin.natAdd (n + r)) id
  obtain ⟨_, _, hJ_blocks⟩ := skew_blocks_of_skew hJ
  have hGD_blocks : G_D = stackRows G₁₂ G₃ := eq_stackRows_submatrix G_D
  have hC_apply : Matrix.toEuclideanLin (coreAuxCoupling G_D G_R G_L)
      (euclidAppend₂ (euclidAppend₂ lam lamR) muL) =
      Matrix.toEuclideanLin G₁₂ lam + euclidAppend₂ 0 (Matrix.toEuclideanLin G_R lamR) +
        euclidAppend₂ (Matrix.toEuclideanLin G_L muL) 0 := by
    simp [coreAuxCoupling, G₁₂, toEuclideanLin_stackCols_euclidAppend₂, toEuclideanLin_stackRows]
  have hCH_apply : Matrix.toEuclideanLin (-(coreAuxCoupling G_D G_R G_L)ᴴ)
      (euclidAppend₂ eL eR) = euclidAppend₂
        (euclidAppend₂ (-Matrix.toEuclideanLin G₁₂ᴴ (euclidAppend₂ eL eR))
          (-Matrix.toEuclideanLin G_Rᴴ eR)) (-Matrix.toEuclideanLin G_Lᴴ eL) := by
    simp [coreAuxCoupling, G₁₂, toEuclideanLin_stackRows, toEuclideanLin_stackCols_euclidAppend₂]
  have hB_apply : Matrix.toEuclideanLin (coreB (k := k) (l := l) J_tilde G_D) u =
      euclidAppend₂ (-Matrix.toEuclideanLin J_sp u)
        (euclidAppend₂ (euclidAppend₂ (-Matrix.toEuclideanLin G₃ᴴ u) 0) 0) := by
    simp [coreB, J_sp, G₃, toEuclideanLin_stackRows]
  have hBH_apply : Matrix.toEuclideanLin (coreB (k := k) (l := l) J_tilde G_D)ᴴ
      (packState₅ eL eR lam lamR muL) =
      -Matrix.toEuclideanLin J_spᴴ (euclidAppend₂ eL eR) - Matrix.toEuclideanLin G₃ lam := by
    simp [coreB, packState₅, J_sp, G₃, toEuclideanLin_stackCols_euclidAppend₂, sub_eq_add_neg]
  have hGDH_apply : Matrix.toEuclideanLin G_Dᴴ (euclidAppend₃ eL eR u) =
      Matrix.toEuclideanLin G₁₂ᴴ (euclidAppend₂ eL eR) + Matrix.toEuclideanLin G₃ᴴ u := by
    conv_lhs => rw [hGD_blocks, conjTranspose_stackRows, euclidAppend₃_def,
      toEuclideanLin_stackCols_euclidAppend₂]
  have hJ_tilde_apply : Matrix.toEuclideanLin J_tilde (euclidAppend₃ eL eR u) -
      Matrix.toEuclideanLin G_D lam = euclidAppend₂
        (Matrix.toEuclideanLin J_sr (euclidAppend₂ eL eR) +
          Matrix.toEuclideanLin J_sp u - Matrix.toEuclideanLin G₁₂ lam)
        (-Matrix.toEuclideanLin J_spᴴ (euclidAppend₂ eL eR) +
          Matrix.toEuclideanLin (coreN J_tilde) u - Matrix.toEuclideanLin G₃ lam) := by
    conv_lhs => rw [hJ_blocks, hGD_blocks, euclidAppend₃_def,
      toEuclideanLin_fromBlocksFin_euclidAppend₂, toEuclideanLin_stackRows]
    ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp [coreN, J_sr, J_sp, G₁₂, G₃]
  rw [hBH_apply, map_sub, LinearMap.sub_apply]
  simp only [packState₅, coreJ, coreR, toEuclideanLin_fromBlocksFin_euclidAppend₂,
    hC_apply, hCH_apply, hB_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add]
  rw [map_neg, LinearMap.neg_apply, ← euclidAppend₂_sub, ← euclidAppend₂_add, sub_zero,
    ← euclidAppend₂_add, ← euclidAppend₂_add, add_zero, add_zero,
    euclidAppend₂_inj, euclidAppend₂_inj, euclidAppend₂_inj,
    hJ_tilde_apply, hGDH_apply, euclidAppend₃_def, euclidAppend₂_inj]
  refine ⟨fun ⟨⟨hsr, ⟨hd, hk⟩, hl⟩, hy⟩ ↦ ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩,
    fun ⟨⟨hsr, hy⟩, hd, hk, hl⟩ ↦ ⟨⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · have h1 := congrArg (fun v ↦ v.ofLp (Fin.castAdd r i₁)) hsr
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, ofLp_euclidAppend₂_castAdd,
        WithLp.ofLp_zero, Pi.zero_apply, J_sr] at h1 ⊢
      exact eq_sub_of_add_eq (by linear_combination -h1)
    · have h2 := congrArg (fun v ↦ v.ofLp (Fin.natAdd n i₂)) hsr
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, ofLp_euclidAppend₂_natAdd,
        WithLp.ofLp_zero, Pi.zero_apply, J_sr] at h2 ⊢
      linear_combination -h2
  · rw [hy]; abel
  · exact neg_eq_zero.mp (by rw [neg_add]; exact (by simpa using hd.symm))
  · exact neg_eq_zero.mp (by simpa using hk.symm)
  · exact neg_eq_zero.mp (by simpa using hl.symm)
  · ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · have h1 := congrArg (fun v ↦ v.ofLp (Fin.castAdd r i₁)) hsr
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, ofLp_euclidAppend₂_castAdd,
        WithLp.ofLp_zero, Pi.zero_apply, J_sr] at h1 ⊢
      linear_combination -h1
    · have h2 := congrArg (fun v ↦ v.ofLp (Fin.natAdd n i₂)) hsr
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, ofLp_euclidAppend₂_natAdd,
        WithLp.ofLp_zero, Pi.zero_apply, J_sr] at h2 ⊢
      linear_combination -h2
  · have hd' := congrArg Neg.neg hd; rw [neg_zero, neg_add] at hd'; simpa using hd'.symm
  · simp [hk]
  · simp [hl]
  · rw [hy]; abel

private lemma core_forward_solution
    {calD : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + r + m)) × EuclideanSpace 𝕜 (Fin (n + r + m)))}
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))}
    {calR : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin r) × EuclideanSpace 𝕜 (Fin r))}
    {J_tilde : Matrix (Fin (n + r + m)) (Fin (n + r + m)) 𝕜}
    {G_D : Matrix (Fin (n + r + m)) (Fin d) 𝕜}
    {R_tilde : Matrix (Fin r) (Fin r) 𝕜} {G_R : Matrix (Fin r) (Fin k) 𝕜}
    {L₀ : Matrix (Fin n) (Fin n) 𝕜} {G₀ : Matrix (Fin n) (Fin l) 𝕜}
    (hGD : LinearMap.ker (Matrix.toEuclideanLin G_D) = ⊥) (hJ : J_tilde = -J_tildeᴴ)
    (hcalD : calD = extendedRelation J_tilde G_D)
    (hGR : LinearMap.ker (Matrix.toEuclideanLin G_R) = ⊥)
    (hcalR : calR = extendedRelation (-R_tilde) G_R)
    (hG₀ : LinearMap.ker (Matrix.toEuclideanLin G₀) = ⊥)
    (hinv₀ : ∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ),
      Matrix.toEuclideanLin L₀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ))
    (hcalM : calM = extendedRelation L₀ G₀)
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} {fR eR : ℝ → EuclideanSpace 𝕜 (Fin r)}
    {eL : ℝ → EuclideanSpace 𝕜 (Fin n)}
    (hu : ContinuousOn u (Set.Ici 0)) (hx : ContDiffOn ℝ 1 x (Set.Ici 0))
    (hy : ContinuousOn y (Set.Ici 0)) (hfR : ContinuousOn fR (Set.Ici 0))
    (heR : ContinuousOn eR (Set.Ici 0)) (heL : ContinuousOn eL (Set.Ici 0))
    (hmem : ∀ t ∈ Set.Ici (0 : ℝ),
      (euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t),
        euclidAppend₃ (eL t) (eR t) (u t)) ∈ calD ∧
      (x t, eL t) ∈ calM ∧ (fR t, eR t) ∈ calR) :
    let L := projCoeff L₀ G₀
    ∃ z : ℝ → EuclideanSpace 𝕜 (Fin (n + r + (d + k + l))),
      ContinuousOn z (Set.Ici 0) ∧
      ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin
        (coreE (r := r) (d := d) (k := k) (l := l) L) (z t)) (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), effortLOfDescriptorState (z t) = eL t) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        derivWithin (fun s ↦ Matrix.toEuclideanLin
            (coreE (r := r) (d := d) (k := k) (l := l) L) (z s)) (Set.Ici 0) t =
          Matrix.toEuclideanLin (coreJ J_tilde G_D G_R G₀ -
              coreR (n := n) (d := d) (k := k) (l := l) R_tilde) (z t) +
            Matrix.toEuclideanLin (coreB (k := k) (l := l) J_tilde G_D) (u t) ∧
        y t = Matrix.toEuclideanLin (coreB (k := k) (l := l) J_tilde G_D)ᴴ (z t) +
            Matrix.toEuclideanLin (coreN J_tilde) (u t) := by
  intro L
  have hcalM' : calM = extendedRelation L G₀ :=
    hcalM.trans (extendedRelation_projCoeff_eq hinv₀).symm
  have hx' : ContinuousOn (derivWithin x (Set.Ici 0)) (Set.Ici 0) :=
    hx.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  let fDir := fun t ↦ euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t)
  let eDir := fun t ↦ euclidAppend₃ (eL t) (eR t) (u t)
  let lam := fun t ↦ Matrix.toEuclideanLin G_D.pinv
    (Matrix.toEuclideanLin J_tilde (eDir t) - fDir t)
  let lamR := fun t ↦ -Matrix.toEuclideanLin G_R.pinv
    (Matrix.toEuclideanLin (-R_tilde) (eR t) - fR t)
  let lamL := fun t ↦ -Matrix.toEuclideanLin G₀.pinv (x t)
  let muL := fun t ↦ derivWithin lamL (Set.Ici 0) t
  let z := fun t ↦ packState₅ (eL t) (eR t) (lam t) (lamR t) (muL t)
  have hlamL_cd : ContDiffOn ℝ 1 lamL (Set.Ici 0) := (contDiffOn_toEuclideanLin G₀.pinv hx).neg
  have hmuL_cont : ContinuousOn muL (Set.Ici 0) :=
    hlamL_cd.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hfDir_cont : ContinuousOn fDir (Set.Ici 0) := by
    simp_rw [fDir, euclidAppend₃_def]
    exact continuousOn_euclidAppend₂ (continuousOn_euclidAppend₂ hx'.neg hfR) hy
  have heDir_cont : ContinuousOn eDir (Set.Ici 0) := by
    simp_rw [eDir, euclidAppend₃_def]
    exact continuousOn_euclidAppend₂ (continuousOn_euclidAppend₂ heL heR) hu
  have hlam_cont : ContinuousOn lam (Set.Ici 0) :=
    continuousOn_toEuclideanLin G_D.pinv
      ((continuousOn_toEuclideanLin J_tilde heDir_cont).sub hfDir_cont)
  have hlamR_cont : ContinuousOn lamR (Set.Ici 0) :=
    (continuousOn_toEuclideanLin G_R.pinv
      ((continuousOn_toEuclideanLin (-R_tilde) heR).sub hfR)).neg
  have hz_cont : ContinuousOn z (Set.Ici 0) :=
    continuousOn_euclidAppend₂ (continuousOn_euclidAppend₂ heL heR)
      (continuousOn_euclidAppend₂ (continuousOn_euclidAppend₂ hlam_cont hlamR_cont) hmuL_cont)
  have hx_decomp : ∀ t ∈ Set.Ici (0 : ℝ),
      x t = Matrix.toEuclideanLin L (eL t) - Matrix.toEuclideanLin G₀ (lamL t) := fun t ht ↦ by
    have hxt := hcalM' ▸ (hmem t ht).2.1
    obtain ⟨lam₀, hlam₀_eq, hlam₀_pinv⟩ :=
      (existsUnique_lam_of_mem_extendedRelation hG₀ hxt).exists
    have hpinvL : Matrix.toEuclideanLin G₀.pinv (Matrix.toEuclideanLin L (eL t)) = 0 := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, pinv_mul_projCoeff,
        map_zero, LinearMap.zero_apply]
    have hlam₀_val : lam₀ = lamL t := by rw [hlam₀_pinv, map_sub, hpinvL, zero_sub]
    rwa [← hlam₀_val]
  have hLeL_cd : ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin L (eL t)) (Set.Ici 0) :=
    (hx.add (contDiffOn_toEuclideanLin G₀ hlamL_cd)).congr
      fun t ht ↦ eq_add_of_sub_eq (hx_decomp t ht).symm
  have hEz_eq : (fun t ↦ Matrix.toEuclideanLin
      (coreE (r := r) (d := d) (k := k) (l := l) L) (z t)) =
      fun t ↦ packState₅ (Matrix.toEuclideanLin L (eL t)) 0 0 0 0 := by
    ext t i; simp [toEuclideanLin_coreE_apply, z, packState₅]
  have hEz_cd : ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin
      (coreE (r := r) (d := d) (k := k) (l := l) L) (z t)) (Set.Ici 0) := by
    rw [hEz_eq]; simp [packState₅, hLeL_cd, contDiffOn_const]
  refine ⟨z, hz_cont, hEz_cd, fun t _ ↦ by simp [z, packState₅], fun t ht ↦ ?_⟩
  have hd_LeL := hLeL_cd.differentiableOn one_ne_zero t ht
  have hd_Glam := (contDiffOn_toEuclideanLin G₀ hlamL_cd).differentiableOn one_ne_zero t ht
  have hd_lamL := hlamL_cd.differentiableOn one_ne_zero t ht
  have hx_deriv : derivWithin x (Set.Ici 0) t =
      derivWithin (fun s ↦ Matrix.toEuclideanLin L (eL s)) (Set.Ici 0) t -
        Matrix.toEuclideanLin G₀ (muL t) := by
    have hhas := (hd_LeL.hasDerivWithinAt.sub hd_Glam.hasDerivWithinAt).congr
      (fun s hs ↦ hx_decomp s hs) (hx_decomp t ht)
    rw [hhas.derivWithin (uniqueDiffOn_Ici 0 t ht), derivWithin_toEuclideanLin G₀ ht hd_lamL]
  rw [hEz_eq, derivWithin_packState₅_first hLeL_cd ht]
  refine (dae_pointwise_iff hJ G_D R_tilde G_R G₀ _ _ _ _ _ _ _ _).mpr ?_
  obtain ⟨hDt, hMt, hRt⟩ := hmem t ht
  rw [hcalD] at hDt; rw [hcalR] at hRt; rw [hcalM'] at hMt
  obtain ⟨lamD₀, hlamD₀_eq, hlamD₀_val⟩ :=
    (existsUnique_lam_of_mem_extendedRelation hGD hDt).exists
  obtain ⟨lamR₀, hlamR₀_eq, hlamR₀_val⟩ :=
    (existsUnique_lam_of_mem_extendedRelation hGR hRt).exists
  have hfR_eq : -Matrix.toEuclideanLin R_tilde (eR t) + Matrix.toEuclideanLin G_R (lamR t) =
      fR t := by
    have hlamR_neg : -lamR t = lamR₀ := by dsimp only [lamR]; rw [neg_neg, ← hlamR₀_val]
    calc -Matrix.toEuclideanLin R_tilde (eR t) + Matrix.toEuclideanLin G_R (lamR t)
        = Matrix.toEuclideanLin (-R_tilde) (eR t) - Matrix.toEuclideanLin G_R (-lamR t) := by
            simp [sub_eq_add_neg]
      _ = fR t := by rw [hlamR_neg, ← hlamR₀_eq]
  rw [← hx_deriv, hfR_eq, show lam t = lamD₀ from hlamD₀_val.symm]
  exact ⟨hlamD₀_eq, (mem_extendedRelation.mp hDt).1,
    (mem_extendedRelation.mp hRt).1, (mem_extendedRelation.mp hMt).1⟩

private lemma core_initial_exists
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))}
    {J_tilde : Matrix (Fin (n + r + m)) (Fin (n + r + m)) 𝕜}
    {G_D : Matrix (Fin (n + r + m)) (Fin d) 𝕜}
    {R_tilde : Matrix (Fin r) (Fin r) 𝕜} {G_R : Matrix (Fin r) (Fin k) 𝕜}
    {L₀ : Matrix (Fin n) (Fin n) 𝕜} {G₀ : Matrix (Fin n) (Fin l) 𝕜} (hJ : J_tilde = -J_tildeᴴ)
    (hinv₀ : ∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ),
      Matrix.toEuclideanLin L₀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ))
    (hcalM : calM = extendedRelation L₀ G₀)
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {z : ℝ → EuclideanSpace 𝕜 (Fin (n + r + (d + k + l)))}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)}
    (hEz : ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin
      (coreE (r := r) (d := d) (k := k) (l := l) (projCoeff L₀ G₀)) (z t)) (Set.Ici 0))
    (hdae : ∀ t ∈ Set.Ici (0 : ℝ),
      derivWithin (fun s ↦ Matrix.toEuclideanLin
          (coreE (r := r) (d := d) (k := k) (l := l) (projCoeff L₀ G₀)) (z s)) (Set.Ici 0) t =
        Matrix.toEuclideanLin (coreJ J_tilde G_D G_R G₀ -
            coreR (n := n) (d := d) (k := k) (l := l) R_tilde) (z t) +
          Matrix.toEuclideanLin (coreB (k := k) (l := l) J_tilde G_D) (u t) ∧
      y t = Matrix.toEuclideanLin (coreB (k := k) (l := l) J_tilde G_D)ᴴ (z t) +
          Matrix.toEuclideanLin (coreN J_tilde) (u t)) :
    ∃ x₀ : EuclideanSpace 𝕜 (Fin n), (x₀, effortLOfDescriptorState (z 0)) ∈ calM := by
  let L := projCoeff L₀ G₀
  have ht0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hLeL_cd : ContDiffOn ℝ 1 (fun s ↦ Matrix.toEuclideanLin L
      (effortLOfDescriptorState (z s))) (Set.Ici 0) := by
    have heq : (fun s ↦ Matrix.toEuclideanLin L (effortLOfDescriptorState (z s))) =
        fun s ↦ effortLOfDescriptorState (Matrix.toEuclideanLin
          (coreE (r := r) (d := d) (k := k) (l := l) L) (z s)) := by
      ext s i; simp [toEuclideanLin_coreE_apply, packState₅]
    rw [heq]; exact contDiffOn_euclidFirstBlock (contDiffOn_euclidFirstBlock hEz)
  have hEz_eq : (fun s ↦ Matrix.toEuclideanLin
      (coreE (r := r) (d := d) (k := k) (l := l) L) (z s)) =
      fun s ↦ packState₅ (Matrix.toEuclideanLin L (effortLOfDescriptorState (z s))) 0 0 0 0 :=
    funext fun s ↦ toEuclideanLin_coreE_apply L (z s)
  have hz0 : z 0 = packState₅ (effortLOfDescriptorState (z 0))
      (euclidSecondBlock (euclidFirstBlock (z 0)))
      (euclidFirstBlock (euclidFirstBlock (euclidSecondBlock (z 0))))
      (euclidSecondBlock (euclidFirstBlock (euclidSecondBlock (z 0))))
      (euclidSecondBlock (euclidSecondBlock (z 0))) := by
    simp [packState₅, effortLOfDescriptorState_def]
  have h0 := hdae 0 ht0
  change derivWithin (fun s ↦ Matrix.toEuclideanLin (coreE L) (z s)) (Set.Ici 0) 0 = _ ∧ _ at h0
  rw [hEz_eq, derivWithin_packState₅_first hLeL_cd ht0, hz0] at h0
  have hG0 := ((dae_pointwise_iff hJ G_D R_tilde G_R G₀ _ _ _ _ _ _ _ _).mp h0).2.2.2
  refine ⟨Matrix.toEuclideanLin L (effortLOfDescriptorState (z 0)), ?_⟩
  rw [hcalM, ← extendedRelation_projCoeff_eq hinv₀, mem_extendedRelation]
  exact ⟨hG0, 0, by simp [L]⟩

private lemma core_backward_solution
    {calD : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + r + m)) × EuclideanSpace 𝕜 (Fin (n + r + m)))}
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))}
    {calR : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin r) × EuclideanSpace 𝕜 (Fin r))}
    {J_tilde : Matrix (Fin (n + r + m)) (Fin (n + r + m)) 𝕜}
    {G_D : Matrix (Fin (n + r + m)) (Fin d) 𝕜}
    {R_tilde : Matrix (Fin r) (Fin r) 𝕜} {G_R : Matrix (Fin r) (Fin k) 𝕜}
    {L₀ : Matrix (Fin n) (Fin n) 𝕜} {G₀ : Matrix (Fin n) (Fin l) 𝕜}
    (hJ : J_tilde = -J_tildeᴴ) (hcalD : calD = extendedRelation J_tilde G_D)
    (hcalR : calR = extendedRelation (-R_tilde) G_R)
    (hinv₀ : ∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ),
      Matrix.toEuclideanLin L₀ e ∈ LinearMap.ker (Matrix.toEuclideanLin G₀ᴴ))
    (hcalM : calM = extendedRelation L₀ G₀)
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {z : ℝ → EuclideanSpace 𝕜 (Fin (n + r + (d + k + l)))}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} (hz : ContinuousOn z (Set.Ici 0))
    (hEz : ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin
      (coreE (r := r) (d := d) (k := k) (l := l) (projCoeff L₀ G₀)) (z t)) (Set.Ici 0))
    (hdae : ∀ t ∈ Set.Ici (0 : ℝ),
      derivWithin (fun s ↦ Matrix.toEuclideanLin
          (coreE (r := r) (d := d) (k := k) (l := l) (projCoeff L₀ G₀)) (z s)) (Set.Ici 0) t =
        Matrix.toEuclideanLin (coreJ J_tilde G_D G_R G₀ -
            coreR (n := n) (d := d) (k := k) (l := l) R_tilde) (z t) +
          Matrix.toEuclideanLin (coreB (k := k) (l := l) J_tilde G_D) (u t) ∧
      y t = Matrix.toEuclideanLin (coreB (k := k) (l := l) J_tilde G_D)ᴴ (z t) +
          Matrix.toEuclideanLin (coreN J_tilde) (u t))
    {x₀ : EuclideanSpace 𝕜 (Fin n)} (hx₀ : (x₀, effortLOfDescriptorState (z 0)) ∈ calM) :
    ∃ (x : ℝ → EuclideanSpace 𝕜 (Fin n)) (fR eR : ℝ → EuclideanSpace 𝕜 (Fin r)),
      x 0 = x₀ ∧ ContDiffOn ℝ 1 x (Set.Ici 0) ∧
      ContinuousOn fR (Set.Ici 0) ∧ ContinuousOn eR (Set.Ici 0) ∧
      ContinuousOn (fun t ↦ effortLOfDescriptorState (z t)) (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        (euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t),
          euclidAppend₃ (effortLOfDescriptorState (z t)) (eR t) (u t)) ∈ calD ∧
        (x t, effortLOfDescriptorState (z t)) ∈ calM ∧ (fR t, eR t) ∈ calR := by
  let L := projCoeff L₀ G₀
  have hcalM' : calM = extendedRelation L G₀ :=
    hcalM.trans (extendedRelation_projCoeff_eq hinv₀).symm
  let eL := fun t ↦ effortLOfDescriptorState (z t)
  let eR := fun t ↦ euclidSecondBlock (euclidFirstBlock (z t))
  let lam := fun t ↦ euclidFirstBlock (euclidFirstBlock (euclidSecondBlock (z t)))
  let lamR := fun t ↦ euclidSecondBlock (euclidFirstBlock (euclidSecondBlock (z t)))
  let muL := fun t ↦ euclidSecondBlock (euclidSecondBlock (z t))
  have heL_cont : ContinuousOn eL (Set.Ici 0) := continuousOn_effortLOfDescriptorState hz
  have heR_cont : ContinuousOn eR (Set.Ici 0) :=
    continuousOn_euclidSecondBlock (continuousOn_euclidFirstBlock hz)
  have hlamR_cont : ContinuousOn lamR (Set.Ici 0) :=
    continuousOn_euclidSecondBlock
      (continuousOn_euclidFirstBlock (continuousOn_euclidSecondBlock hz))
  have hmuL_cont : ContinuousOn muL (Set.Ici 0) :=
    continuousOn_euclidSecondBlock (continuousOn_euclidSecondBlock hz)
  have hLeL_cd : ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin L (eL t)) (Set.Ici 0) := by
    have heq : (fun t ↦ Matrix.toEuclideanLin L (eL t)) =
        fun t ↦ effortLOfDescriptorState (Matrix.toEuclideanLin
          (coreE (r := r) (d := d) (k := k) (l := l) L) (z t)) := by
      ext t i; simp [toEuclideanLin_coreE_apply, packState₅, eL]
    rw [heq]; exact contDiffOn_euclidFirstBlock (contDiffOn_euclidFirstBlock hEz)
  obtain ⟨_, lamL₀, hx₀_eq⟩ := mem_extendedRelation.mp (hcalM' ▸ hx₀)
  let muExt : ℝ → EuclideanSpace 𝕜 (Fin l) := fun t ↦ muL (max t 0)
  have hmuExt_cont : Continuous muExt :=
    hmuL_cont.comp_continuous (continuous_id.max continuous_const)
      fun t ↦ Set.mem_Ici.mpr (le_max_right t 0)
  let prim : ℝ → EuclideanSpace 𝕜 (Fin l) := fun t ↦ ∫ s in (0 : ℝ)..t, muExt s
  have hprim_deriv : ∀ t : ℝ, HasDerivAt prim (muExt t) t :=
    fun t ↦ (hmuExt_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hprim_cd : ContDiff ℝ 1 prim := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hprim_deriv t).differentiableAt, ?_⟩
    rwa [show deriv prim = muExt from funext fun t ↦ (hprim_deriv t).deriv]
  let lamL : ℝ → EuclideanSpace 𝕜 (Fin l) := fun t ↦ lamL₀ + prim t
  have hlamL_cd : ContDiffOn ℝ 1 lamL (Set.Ici 0) :=
    ((contDiff_const (n := 1)).add hprim_cd).contDiffOn
  let x := fun t ↦ Matrix.toEuclideanLin L (eL t) - Matrix.toEuclideanLin G₀ (lamL t)
  let fR := fun t ↦ -Matrix.toEuclideanLin R_tilde (eR t) + Matrix.toEuclideanLin G_R (lamR t)
  have hx0 : x 0 = x₀ := by
    have hp0 : prim 0 = 0 := intervalIntegral.integral_same
    dsimp only [x, lamL, eL]; rw [hp0, add_zero]; exact hx₀_eq.symm
  have hx_cd : ContDiffOn ℝ 1 x (Set.Ici 0) :=
    hLeL_cd.sub (contDiffOn_toEuclideanLin G₀ hlamL_cd)
  have hfR_cont : ContinuousOn fR (Set.Ici 0) :=
    (continuousOn_toEuclideanLin R_tilde heR_cont).neg.add
      (continuousOn_toEuclideanLin G_R hlamR_cont)
  refine ⟨x, fR, eR, hx0, hx_cd, hfR_cont, heR_cont, heL_cont, fun t ht ↦ ?_⟩
  have hd_LeL := hLeL_cd.differentiableOn one_ne_zero t ht
  have hlamL_hasDeriv : HasDerivWithinAt lamL (muL t) (Set.Ici 0) t := by
    have hadd : HasDerivAt lamL (0 + muExt t) t :=
      (hasDerivAt_const t lamL₀).add (hprim_deriv t)
    rw [zero_add, show muExt t = muL t from congrArg muL (max_eq_left (Set.mem_Ici.mp ht))] at hadd
    exact hadd.hasDerivWithinAt
  have hlamL_deriv : derivWithin lamL (Set.Ici 0) t = muL t :=
    hlamL_hasDeriv.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hd_Glam := (contDiffOn_toEuclideanLin G₀ hlamL_cd).differentiableOn one_ne_zero t ht
  have hx_deriv : derivWithin x (Set.Ici 0) t =
      derivWithin (fun s ↦ Matrix.toEuclideanLin L (eL s)) (Set.Ici 0) t -
        Matrix.toEuclideanLin G₀ (muL t) := by
    have hhas : HasDerivWithinAt x
        (derivWithin (fun s ↦ Matrix.toEuclideanLin L (eL s)) (Set.Ici 0) t -
          derivWithin (fun s ↦ Matrix.toEuclideanLin G₀ (lamL s)) (Set.Ici 0) t) (Set.Ici 0) t :=
      hd_LeL.hasDerivWithinAt.sub hd_Glam.hasDerivWithinAt
    rw [hhas.derivWithin (uniqueDiffOn_Ici 0 t ht),
      derivWithin_toEuclideanLin G₀ ht hlamL_hasDeriv.differentiableWithinAt, hlamL_deriv]
  have hEz_eq : (fun s ↦ Matrix.toEuclideanLin
      (coreE (r := r) (d := d) (k := k) (l := l) L) (z s)) =
      fun s ↦ packState₅ (Matrix.toEuclideanLin L (eL s)) 0 0 0 0 :=
    funext fun s ↦ toEuclideanLin_coreE_apply L (z s)
  have hzt : z t = packState₅ (eL t) (eR t) (lam t) (lamR t) (muL t) := by
    simp [packState₅, eL, eR, lam, lamR, muL, effortLOfDescriptorState_def]
  have hdaet := hdae t ht
  change derivWithin (fun s ↦ Matrix.toEuclideanLin (coreE L) (z s)) (Set.Ici 0) t = _ ∧ _ at hdaet
  rw [hEz_eq, derivWithin_packState₅_first hLeL_cd ht, hzt] at hdaet
  obtain ⟨hDir_eq, hGDH_zero, hGRH_zero, hG₀H_zero⟩ :=
    (dae_pointwise_iff hJ G_D R_tilde G_R G₀ _ _ _ _ _ _ _ _).mp hdaet
  rw [← hx_deriv] at hDir_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hcalD, mem_extendedRelation]; exact ⟨hGDH_zero, lam t, hDir_eq⟩
  · rw [hcalM', mem_extendedRelation]; exact ⟨hG₀H_zero, lamL t, rfl⟩
  · rw [hcalR, mem_extendedRelation]
    exact ⟨hGRH_zero, -lamR t, by dsimp only [fR]; simp [sub_eq_add_neg]⟩

end CoreDAE

end Core

/-! ### From geometric port-Hamiltonian systems to descriptor systems -/

namespace GeometricPHSystem

section ToDescriptor

variable {𝕜 : Type*} [RCLike 𝕜] {n r m : ℕ}

/-- Auxiliary multiplier dimension
$p = \dim\ker\mathcal{D} + \dim\ker\mathcal{R} + \dim\ker\mathcal{L}$ of a geometric
port-Hamiltonian system. -/
@[expose] noncomputable def auxDim (sys : GeometricPHSystem 𝕜 n r m) : ℕ :=
  Module.finrank 𝕜 sys.dirac.relKer + Module.finrank 𝕜 sys.resistive.relKer +
    Module.finrank 𝕜 sys.lagrange.relKer

/-- Definitional unfolding of `Papers.arxiv_2305_08270.GeometricPHSystem.auxDim`. -/
theorem auxDim_def (sys : GeometricPHSystem 𝕜 n r m) :
    sys.auxDim = Module.finrank 𝕜 sys.dirac.relKer + Module.finrank 𝕜 sys.resistive.relKer +
      Module.finrank 𝕜 sys.lagrange.relKer := by rfl

private noncomputable def diracG (sys : GeometricPHSystem 𝕜 n r m) :
    Matrix (Fin (n + r + m)) (Fin (Module.finrank 𝕜 sys.dirac.relKer)) 𝕜 :=
  (exists_extendedRelation_of_isDirac sys.is_dirac).choose

private noncomputable def diracJ (sys : GeometricPHSystem 𝕜 n r m) :
    Matrix (Fin (n + r + m)) (Fin (n + r + m)) 𝕜 :=
  (exists_extendedRelation_of_isDirac sys.is_dirac).choose_spec.choose

private lemma dirac_spec (sys : GeometricPHSystem 𝕜 n r m) :
    LinearMap.ker (Matrix.toEuclideanLin sys.diracG) = ⊥ ∧ sys.diracJ = -sys.diracJᴴ ∧
      (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin sys.diracGᴴ),
        Matrix.toEuclideanLin sys.diracJ e ∈ LinearMap.ker (Matrix.toEuclideanLin sys.diracGᴴ)) ∧
      sys.dirac = extendedRelation sys.diracJ sys.diracG :=
  (exists_extendedRelation_of_isDirac sys.is_dirac).choose_spec.choose_spec

private noncomputable def resistiveG (sys : GeometricPHSystem 𝕜 n r m) :
    Matrix (Fin r) (Fin (Module.finrank 𝕜 sys.resistive.relKer)) 𝕜 :=
  (exists_extendedRelation_of_isMaximalResistive sys.is_maximal_resistive).choose

private noncomputable def resistiveR (sys : GeometricPHSystem 𝕜 n r m) : Matrix (Fin r) (Fin r) 𝕜 :=
  -(exists_extendedRelation_of_isMaximalResistive
      sys.is_maximal_resistive).choose_spec.choose

private lemma resistive_spec (sys : GeometricPHSystem 𝕜 n r m) :
    LinearMap.ker (Matrix.toEuclideanLin sys.resistiveG) = ⊥ ∧
      sys.resistiveR = sys.resistiveRᴴ ∧ sys.resistiveR.PosSemidef ∧
      sys.resistive = extendedRelation (-sys.resistiveR) sys.resistiveG := by
  have h := (exists_extendedRelation_of_isMaximalResistive
    sys.is_maximal_resistive).choose_spec.choose_spec
  refine ⟨h.1, ?_, h.2.1.2, ?_⟩
  · dsimp only [resistiveR]; rw [Matrix.conjTranspose_neg, ← h.2.1.1]
  · dsimp only [resistiveR]; rw [neg_neg]; exact h.2.2.2

private noncomputable def lagrangeG (sys : GeometricPHSystem 𝕜 n r m) :
    Matrix (Fin n) (Fin (Module.finrank 𝕜 sys.lagrange.relKer)) 𝕜 :=
  (exists_extendedRelation_of_isLagrange sys.is_lagrange).choose

private noncomputable def lagrangeL₀ (sys : GeometricPHSystem 𝕜 n r m) : Matrix (Fin n) (Fin n) 𝕜 :=
  (exists_extendedRelation_of_isLagrange sys.is_lagrange).choose_spec.choose

private lemma lagrange_spec (sys : GeometricPHSystem 𝕜 n r m) :
    LinearMap.ker (Matrix.toEuclideanLin sys.lagrangeG) = ⊥ ∧
      sys.lagrangeL₀ = sys.lagrangeL₀ᴴ ∧
      (∀ e ∈ LinearMap.ker (Matrix.toEuclideanLin sys.lagrangeGᴴ),
        Matrix.toEuclideanLin sys.lagrangeL₀ e ∈
          LinearMap.ker (Matrix.toEuclideanLin sys.lagrangeGᴴ)) ∧
      sys.lagrange = extendedRelation sys.lagrangeL₀ sys.lagrangeG :=
  (exists_extendedRelation_of_isLagrange sys.is_lagrange).choose_spec.choose_spec

private lemma conjTranspose_mul_one_of_herm {N : ℕ} {E : Matrix (Fin N) (Fin N) 𝕜}
    (hE : E = Eᴴ) :
    Eᴴ * (1 : Matrix (Fin N) (Fin N) 𝕜) = (1 : Matrix (Fin N) (Fin N) 𝕜)ᴴ * E := by
  rw [Matrix.mul_one, Matrix.conjTranspose_one, Matrix.one_mul, ← hE]

private lemma posSemidef_W_of_posSemidef_R {N : ℕ} {R : Matrix (Fin N) (Fin N) 𝕜}
    (hR : R.PosSemidef) :
    (dissipationBlock (1 : Matrix (Fin N) (Fin N) 𝕜) R
      (0 : Matrix (Fin N) (Fin m) 𝕜) (0 : Matrix (Fin m) (Fin m) 𝕜)).PosSemidef := by
  rw [dissipationBlock_def]
  simpa only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, fromBlocksFin_one,
    Matrix.one_mul, Matrix.mul_one] using
    (posSemidef_fromBlocksFin_diag hR (.zero : (0 : Matrix (Fin m) (Fin m) 𝕜).PosSemidef))

/-- Canonical port-Hamiltonian descriptor realization on $\mathbb{K}^{n + r + p}$ associated with
a geometric port-Hamiltonian system `sys`, having $Q = I$, $P = 0$, and $S = 0$. -/
noncomputable def toDescriptorSystem (sys : GeometricPHSystem 𝕜 n r m) :
    PHDescriptorSystem 𝕜 (n + r + sys.auxDim) m where
  E := coreE (projCoeff sys.lagrangeL₀ sys.lagrangeG)
  J := coreJ sys.diracJ sys.diracG sys.resistiveG sys.lagrangeG
  R := coreR sys.resistiveR
  Q := 1
  B := coreB sys.diracJ sys.diracG
  P := 0
  S := 0
  N := coreN sys.diracJ
  conjTranspose_E_mul_Q :=
    conjTranspose_mul_one_of_herm
      (herm_coreE (projCoeff_eq_conjTranspose sys.lagrange_spec.2.1 sys.lagrangeG))
  skew_J := by
    have h := congrArg Matrix.conjTranspose
      (skew_coreJ sys.dirac_spec.2.1 sys.diracG sys.resistiveG sys.lagrangeG)
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] at h
    exact h
  skew_N := by
    simpa only [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose (skew_coreN sys.dirac_spec.2.1)
  herm_R := (herm_coreR sys.resistive_spec.2.1).symm
  herm_S := by simp
  posSemidef_W := posSemidef_W_of_posSemidef_R (posSemidef_coreR sys.resistive_spec.2.2.1)

private lemma toDescriptorSystem_E (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.E = coreE (projCoeff sys.lagrangeL₀ sys.lagrangeG) := rfl

private lemma toDescriptorSystem_J (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.J = coreJ sys.diracJ sys.diracG sys.resistiveG sys.lagrangeG := rfl

private lemma toDescriptorSystem_R (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.R = coreR sys.resistiveR := rfl

private lemma toDescriptorSystem_Q (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.Q = 1 := rfl

private lemma toDescriptorSystem_B (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.B = coreB sys.diracJ sys.diracG := rfl

private lemma toDescriptorSystem_P (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.P = 0 := rfl

private lemma toDescriptorSystem_S (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.S = 0 := rfl

private lemma toDescriptorSystem_N (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.N = coreN sys.diracJ := rfl

@[simp] theorem Q_toDescriptorSystem (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.Q = 1 := toDescriptorSystem_Q sys

@[simp] theorem P_toDescriptorSystem (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.P = 0 := toDescriptorSystem_P sys

@[simp] theorem S_toDescriptorSystem (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.S = 0 := toDescriptorSystem_S sys

/-- The co-energy matrix `sys.toDescriptorSystem.Q` is invertible. -/
theorem isUnit_Q_toDescriptorSystem (sys : GeometricPHSystem 𝕜 n r m) :
    IsUnit sys.toDescriptorSystem.Q := by simp

/-- The descriptor matrix `sys.toDescriptorSystem.E` is Hermitian. -/
theorem herm_E_toDescriptorSystem (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.E = sys.toDescriptorSystem.Eᴴ := by
  rw [toDescriptorSystem_E]
  exact herm_coreE (projCoeff_eq_conjTranspose sys.lagrange_spec.2.1 sys.lagrangeG)

/-- The state-dissipation matrix `sys.toDescriptorSystem.R` is positive semi-definite. -/
@[simp] theorem posSemidef_R_toDescriptorSystem (sys : GeometricPHSystem 𝕜 n r m) :
    sys.toDescriptorSystem.R.PosSemidef := by
  rw [toDescriptorSystem_R]
  exact posSemidef_coreR sys.resistive_spec.2.2.1

private lemma toDescriptorSystem_toEuclideanLin_E (sys : GeometricPHSystem 𝕜 n r m)
    (z : EuclideanSpace 𝕜 (Fin (n + r + sys.auxDim))) :
    Matrix.toEuclideanLin sys.toDescriptorSystem.E z =
      Matrix.toEuclideanLin (coreE (projCoeff sys.lagrangeL₀ sys.lagrangeG)) z := rfl

private lemma toDescriptorSystem_toEuclideanLin_JR (sys : GeometricPHSystem 𝕜 n r m)
    (z : EuclideanSpace 𝕜 (Fin (n + r + sys.auxDim))) :
    Matrix.toEuclideanLin (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R) z =
      Matrix.toEuclideanLin
        (coreJ sys.diracJ sys.diracG sys.resistiveG sys.lagrangeG - coreR sys.resistiveR) z := rfl

private lemma toDescriptorSystem_toEuclideanLin_B (sys : GeometricPHSystem 𝕜 n r m)
    (u : EuclideanSpace 𝕜 (Fin m)) :
    Matrix.toEuclideanLin sys.toDescriptorSystem.B u =
      Matrix.toEuclideanLin (coreB sys.diracJ sys.diracG) u := rfl

private lemma toDescriptorSystem_toEuclideanLin_BH (sys : GeometricPHSystem 𝕜 n r m)
    (z : EuclideanSpace 𝕜 (Fin (n + r + sys.auxDim))) :
    Matrix.toEuclideanLin sys.toDescriptorSystem.Bᴴ z =
      Matrix.toEuclideanLin (coreB sys.diracJ sys.diracG)ᴴ z := rfl

private lemma toDescriptorSystem_toEuclideanLin_N (sys : GeometricPHSystem 𝕜 n r m)
    (u : EuclideanSpace 𝕜 (Fin m)) :
    Matrix.toEuclideanLin sys.toDescriptorSystem.N u =
      Matrix.toEuclideanLin (coreN sys.diracJ) u := rfl

private lemma toDescriptorSystem_isSolution_iff (sys : GeometricPHSystem 𝕜 n r m)
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {z : ℝ → EuclideanSpace 𝕜 (Fin (n + r + sys.auxDim))}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} :
    sys.toDescriptorSystem.IsSolution u z y ↔
      ContinuousOn u (Set.Ici 0) ∧ ContinuousOn z (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
      ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin
        (coreE (projCoeff sys.lagrangeL₀ sys.lagrangeG)) (z t)) (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        derivWithin (fun s ↦ Matrix.toEuclideanLin
            (coreE (projCoeff sys.lagrangeL₀ sys.lagrangeG)) (z s)) (Set.Ici 0) t =
          Matrix.toEuclideanLin
              (coreJ sys.diracJ sys.diracG sys.resistiveG sys.lagrangeG -
                coreR sys.resistiveR) (z t) +
            Matrix.toEuclideanLin (coreB sys.diracJ sys.diracG) (u t) ∧
        y t = Matrix.toEuclideanLin (coreB sys.diracJ sys.diracG)ᴴ (z t) +
            Matrix.toEuclideanLin (coreN sys.diracJ) (u t) := by
  rw [PHDescriptorSystem.isSolution_iff]
  simp only [Q_toDescriptorSystem, P_toDescriptorSystem, S_toDescriptorSystem,
    sub_zero, add_zero, zero_add]
  simp only [toDescriptorSystem_toEuclideanLin_E, toDescriptorSystem_toEuclideanLin_JR,
    toDescriptorSystem_toEuclideanLin_B, toDescriptorSystem_toEuclideanLin_BH,
    toDescriptorSystem_toEuclideanLin_N]
  simp only [Matrix.toLpLin_one, LinearMap.id_apply]
  rfl

/-- Every witnessed trajectory `(u, x, y, fR, eR, eL)` of `sys` lifts to a solution `(u, z, y)` of
`sys.toDescriptorSystem` whose leading effort block equals `eL` on $[0, \infty)$. -/
theorem IsSolutionWith.exists_toDescriptorSystem_isSolution
    {sys : GeometricPHSystem 𝕜 n r m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} {fR eR : ℝ → EuclideanSpace 𝕜 (Fin r)}
    {eL : ℝ → EuclideanSpace 𝕜 (Fin n)} (hsol : sys.IsSolutionWith u x y fR eR eL) :
    ∃ z : ℝ → EuclideanSpace 𝕜 (Fin (n + r + sys.auxDim)),
      sys.toDescriptorSystem.IsSolution u z y ∧
      ∀ t ∈ Set.Ici (0 : ℝ), effortLOfDescriptorState (z t) = eL t := by
  obtain ⟨hu, hx, hy, hfR, heR, heL, hmem⟩ := isSolutionWith_iff.mp hsol
  obtain ⟨z, hz, hEz, heff, hdae⟩ := core_forward_solution
    sys.dirac_spec.1 sys.dirac_spec.2.1 sys.dirac_spec.2.2.2
    sys.resistive_spec.1 sys.resistive_spec.2.2.2
    sys.lagrange_spec.1 sys.lagrange_spec.2.2.1 sys.lagrange_spec.2.2.2 hu hx hy hfR heR heL hmem
  exact ⟨z, (sys.toDescriptorSystem_isSolution_iff).mpr ⟨hu, hz, hy, hEz, hdae⟩, heff⟩

/-- Every trajectory `(u, x, y)` solving `sys` lifts to a solution `(u, z, y)` of
`sys.toDescriptorSystem`. -/
theorem IsSolution.exists_toDescriptorSystem_isSolution
    {sys : GeometricPHSystem 𝕜 n r m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} (hsol : sys.IsSolution u x y) :
    ∃ z : ℝ → EuclideanSpace 𝕜 (Fin (n + r + sys.auxDim)),
      sys.toDescriptorSystem.IsSolution u z y := by
  obtain ⟨_, _, _, hw⟩ := isSolution_iff.mp hsol
  obtain ⟨z, hz, _⟩ := hw.exists_toDescriptorSystem_isSolution
  exact ⟨z, hz⟩

/-- For every solution `(u, z, y)` of `sys.toDescriptorSystem`, the initial effort
`effortLOfDescriptorState (z 0)` lies in the range of `sys.lagrange`. -/
theorem exists_lagrange_initial_of_toDescriptorSystem_isSolution
    {sys : GeometricPHSystem 𝕜 n r m} {u : ℝ → EuclideanSpace 𝕜 (Fin m)}
    {z : ℝ → EuclideanSpace 𝕜 (Fin (n + r + sys.auxDim))} {y : ℝ → EuclideanSpace 𝕜 (Fin m)}
    (hsol : sys.toDescriptorSystem.IsSolution u z y) :
    ∃ x₀ : EuclideanSpace 𝕜 (Fin n), (x₀, effortLOfDescriptorState (z 0)) ∈ sys.lagrange := by
  obtain ⟨_, _, _, hEz, hdae⟩ := (sys.toDescriptorSystem_isSolution_iff).mp hsol
  exact core_initial_exists sys.dirac_spec.2.1 sys.lagrange_spec.2.2.1
    sys.lagrange_spec.2.2.2 hEz hdae

/-- For every solution `(u, z, y)` of `sys.toDescriptorSystem` and every initial state `x₀`
satisfying `(x₀, effortLOfDescriptorState (z 0)) ∈ sys.lagrange`, there exist a state trajectory
`x` with `x 0 = x₀` and resistive curves `(fR, eR)` witnessing a geometric solution with effort
`t ↦ effortLOfDescriptorState (z t)`. -/
theorem exists_isSolutionWith_of_toDescriptorSystem_isSolution
    {sys : GeometricPHSystem 𝕜 n r m} {u : ℝ → EuclideanSpace 𝕜 (Fin m)}
    {z : ℝ → EuclideanSpace 𝕜 (Fin (n + r + sys.auxDim))} {y : ℝ → EuclideanSpace 𝕜 (Fin m)}
    (hsol : sys.toDescriptorSystem.IsSolution u z y) {x₀ : EuclideanSpace 𝕜 (Fin n)}
    (hx₀ : (x₀, effortLOfDescriptorState (z 0)) ∈ sys.lagrange) :
    ∃ (x : ℝ → EuclideanSpace 𝕜 (Fin n)) (fR eR : ℝ → EuclideanSpace 𝕜 (Fin r)),
      sys.IsSolutionWith u x y fR eR (fun t ↦ effortLOfDescriptorState (z t)) ∧ x 0 = x₀ := by
  obtain ⟨hu, hz, hy, hEz, hdae⟩ := (sys.toDescriptorSystem_isSolution_iff).mp hsol
  obtain ⟨x, fR, eR, hx0, hx_cd, hfR, heR, heL, hmem⟩ :=
    core_backward_solution sys.dirac_spec.2.1 sys.dirac_spec.2.2.2 sys.resistive_spec.2.2.2
      sys.lagrange_spec.2.2.1 sys.lagrange_spec.2.2.2 hz hEz hdae hx₀
  exact ⟨x, fR, eR, isSolutionWith_iff.mpr ⟨hu, hx_cd, hy, hfR, heR, heL, hmem⟩, hx0⟩

/-- Converse behavioral equivalence: if `(u, z, y)` solves `sys.toDescriptorSystem`, then for
every initial state `x₀` satisfying `(x₀, effortLOfDescriptorState (z 0)) ∈ sys.lagrange`, there
exists `x` solving `sys` with `x 0 = x₀`. -/
theorem exists_isSolution_of_toDescriptorSystem_isSolution
    {sys : GeometricPHSystem 𝕜 n r m} {u : ℝ → EuclideanSpace 𝕜 (Fin m)}
    {z : ℝ → EuclideanSpace 𝕜 (Fin (n + r + sys.auxDim))} {y : ℝ → EuclideanSpace 𝕜 (Fin m)}
    (hsol : sys.toDescriptorSystem.IsSolution u z y) {x₀ : EuclideanSpace 𝕜 (Fin n)}
    (hx₀ : (x₀, effortLOfDescriptorState (z 0)) ∈ sys.lagrange) :
    ∃ x : ℝ → EuclideanSpace 𝕜 (Fin n), sys.IsSolution u x y ∧ x 0 = x₀ := by
  obtain ⟨x, fR, eR, hsolW, hx0⟩ :=
    exists_isSolutionWith_of_toDescriptorSystem_isSolution hsol hx₀
  exact ⟨x, isSolution_iff.mpr ⟨fR, eR, _, hsolW⟩, hx0⟩

/-- If `sys.lagrange.relNeg` is resistive, then `sys.toDescriptorSystem.E` is Hermitian and
positive semi-definite. -/
theorem posSemidef_E_toDescriptorSystem_of_relNeg_resistive
    {sys : GeometricPHSystem 𝕜 n r m} (hres : sys.lagrange.relNeg.IsResistiveRelation) :
    sys.toDescriptorSystem.E = sys.toDescriptorSystem.Eᴴ ∧ sys.toDescriptorSystem.E.PosSemidef := by
  refine ⟨sys.herm_E_toDescriptorSystem, ?_⟩
  rw [toDescriptorSystem_E]
  exact posSemidef_coreE (posSemidef_projCoeff_of_relNeg_resistive
    sys.lagrange_spec.2.1 sys.lagrange_spec.2.2.1 sys.lagrange_spec.2.2.2 hres)

/-- Complete existential descriptor representation of a geometric port-Hamiltonian system `sys` on
$\mathbb{K}^{n + r + p}$ with $Q = I$, $P = 0$, $S = 0$, bidirectional trajectory equivalence, and
positive semi-definiteness of $E$ whenever $-\mathcal{L}$ is resistive. -/
theorem exists_phDescriptorSystem (sys : GeometricPHSystem 𝕜 n r m) :
    ∃ desc : PHDescriptorSystem 𝕜 (n + r + sys.auxDim) m,
      desc.Q = 1 ∧ desc.P = 0 ∧ desc.S = 0 ∧
      (∀ u x y, sys.IsSolution u x y → ∃ z, desc.IsSolution u z y) ∧
      (∀ u z y, desc.IsSolution u z y →
        ∀ x₀, (x₀, effortLOfDescriptorState (z 0)) ∈ sys.lagrange →
          ∃ x, sys.IsSolution u x y ∧ x 0 = x₀) ∧
      (sys.lagrange.relNeg.IsResistiveRelation → desc.E = desc.Eᴴ ∧ desc.E.PosSemidef) :=
  ⟨sys.toDescriptorSystem, sys.Q_toDescriptorSystem, sys.P_toDescriptorSystem,
    sys.S_toDescriptorSystem, fun _ _ _ h ↦ h.exists_toDescriptorSystem_isSolution,
    fun _ _ _ h _ hx₀ ↦ exists_isSolution_of_toDescriptorSystem_isSolution h hx₀,
    posSemidef_E_toDescriptorSystem_of_relNeg_resistive⟩

private lemma relKer_euclidInvGraph_eq_bot {N : ℕ} (A : Matrix (Fin N) (Fin N) 𝕜) :
    (euclidInvGraph A).relKer = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  rw [Submodule.mem_relKer, mem_euclidInvGraph, map_zero] at hf; exact hf.symm

private lemma eq_of_euclidInvGraph_eq_extendedRelation {N l : ℕ}
    {M₀ M : Matrix (Fin N) (Fin N) 𝕜} {G : Matrix (Fin N) (Fin l) 𝕜}
    (hl : l = 0) (hext : euclidInvGraph M₀ = extendedRelation M G) :
    G = 0 ∧ M = M₀ := by
  have hG : G = 0 := by ext i j; exact (Nat.not_lt_zero j.val (hl ▸ j.isLt)).elim
  refine ⟨hG, Matrix.toEuclideanLin.injective (LinearMap.ext fun e ↦ ?_)⟩
  have hmem : (Matrix.toEuclideanLin M e, e) ∈ extendedRelation M G := by
    rw [mem_extendedRelation, hG, Matrix.conjTranspose_zero]; exact ⟨by simp, 0, by simp⟩
  rw [← hext, mem_euclidInvGraph] at hmem; exact hmem.symm

/-- Explicit unconstrained descriptor matrices of `sys.toDescriptorSystem` when the Dirac,
Lagrange, and resistive subspaces are inverse operator graphs $\mathcal{D} = \mathrm{gr}^{-1} J_0$,
$\mathcal{L} = \mathrm{gr}^{-1} L_0$, and $\mathcal{R} = \mathrm{gr}^{-1}(-R_0)$: the auxiliary
multiplier dimension `sys.auxDim` vanishes and `(E, J, R, B, N)` reduce directly to the blocks of
$(L_0, J_0, R_0)$. -/
theorem toDescriptorSystem_of_euclidInvGraph {sys : GeometricPHSystem 𝕜 n r m}
    {J₀ : Matrix (Fin (n + r + m)) (Fin (n + r + m)) 𝕜}
    {L₀ : Matrix (Fin n) (Fin n) 𝕜} {R₀ : Matrix (Fin r) (Fin r) 𝕜}
    (hD : sys.dirac = euclidInvGraph J₀) (hL : sys.lagrange = euclidInvGraph L₀)
    (hR : sys.resistive = euclidInvGraph (-R₀)) :
    sys.auxDim = 0 ∧
    sys.toDescriptorSystem.E =
      fromBlocksFin (fromBlocksFin L₀ 0 0 (0 : Matrix (Fin r) (Fin r) 𝕜)) 0 0
        (0 : Matrix (Fin sys.auxDim) (Fin sys.auxDim) 𝕜) ∧
    sys.toDescriptorSystem.J =
      fromBlocksFin (-J₀.submatrix (Fin.castAdd m) (Fin.castAdd m)) 0 0
        (0 : Matrix (Fin sys.auxDim) (Fin sys.auxDim) 𝕜) ∧
    sys.toDescriptorSystem.R =
      fromBlocksFin (fromBlocksFin (0 : Matrix (Fin n) (Fin n) 𝕜) 0 0 R₀) 0 0
        (0 : Matrix (Fin sys.auxDim) (Fin sys.auxDim) 𝕜) ∧
    sys.toDescriptorSystem.B =
      stackRows (-J₀.submatrix (Fin.castAdd m) (Fin.natAdd (n + r)))
        (0 : Matrix (Fin sys.auxDim) (Fin m) 𝕜) ∧
    sys.toDescriptorSystem.N = J₀.submatrix (Fin.natAdd (n + r)) (Fin.natAdd (n + r)) := by
  have hd0 : Module.finrank 𝕜 sys.dirac.relKer = 0 := by
    rw [hD, relKer_euclidInvGraph_eq_bot, finrank_bot]
  have hk0 : Module.finrank 𝕜 sys.resistive.relKer = 0 := by
    rw [hR, relKer_euclidInvGraph_eq_bot, finrank_bot]
  have hl0 : Module.finrank 𝕜 sys.lagrange.relKer = 0 := by
    rw [hL, relKer_euclidInvGraph_eq_bot, finrank_bot]
  have hp0 : sys.auxDim = 0 := by rw [sys.auxDim_def, hd0, hk0, hl0]
  obtain ⟨_, hDJ_eq⟩ := eq_of_euclidInvGraph_eq_extendedRelation hd0
    (hD.symm.trans sys.dirac_spec.2.2.2)
  obtain ⟨_, hRR_neg⟩ := eq_of_euclidInvGraph_eq_extendedRelation hk0
    (hR.symm.trans sys.resistive_spec.2.2.2)
  have hRR_eq : sys.resistiveR = R₀ := neg_inj.mp hRR_neg
  obtain ⟨hGL_zero, hLL₀_eq⟩ := eq_of_euclidInvGraph_eq_extendedRelation hl0
    (hL.symm.trans sys.lagrange_spec.2.2.2)
  have hprojL_eq : projCoeff sys.lagrangeL₀ sys.lagrangeG = L₀ := by
    rw [projCoeff, rangeCompProj, hGL_zero, Matrix.pinv_zero, Matrix.mul_zero, sub_zero, hLL₀_eq,
      Matrix.mul_one, Matrix.one_mul]
  refine ⟨hp0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toDescriptorSystem_E, hprojL_eq, coreE]; rfl
  · rw [toDescriptorSystem_J]
    have hC0 : coreAuxCoupling sys.diracG sys.resistiveG sys.lagrangeG = 0 := by
      ext a b; exact (Nat.not_lt_zero b.val (hp0 ▸ b.isLt)).elim
    rw [coreJ, hDJ_eq, hC0, Matrix.conjTranspose_zero, neg_zero]; rfl
  · rw [toDescriptorSystem_R, hRR_eq, coreR]; rfl
  · rw [toDescriptorSystem_B]
    have hbot0 : stackRows
        (stackRows (-(sys.diracG.submatrix (Fin.natAdd (n + r)) id)ᴴ)
          (0 : Matrix (Fin (Module.finrank 𝕜 sys.resistive.relKer)) (Fin m) 𝕜))
        (0 : Matrix (Fin (Module.finrank 𝕜 sys.lagrange.relKer)) (Fin m) 𝕜) = 0 := by
      ext a b; exact (Nat.not_lt_zero a.val (hp0 ▸ a.isLt)).elim
    rw [coreB, hDJ_eq, hbot0]; rfl
  · rw [toDescriptorSystem_N, coreN, hDJ_eq]

end ToDescriptor

end GeometricPHSystem

/-! ### Monotone storage generalization with positive Hermitian part -/

section MonotoneGeneralization

variable {𝕜 : Type*} [RCLike 𝕜] {n r m : ℕ}

/-- Input-state-output trajectory `(u, x, y)` on $[0, \infty)$ solving a geometric triple
$(\mathcal{D}, \mathcal{M}, \mathcal{R})$ of interconnection, storage, and resistive subspaces. -/
def IsGeometricTrajectory
    (calD : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + r + m)) × EuclideanSpace 𝕜 (Fin (n + r + m))))
    (calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n)))
    (calR : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin r) × EuclideanSpace 𝕜 (Fin r)))
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (x : ℝ → EuclideanSpace 𝕜 (Fin n))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) : Prop :=
  ∃ (fR eR : ℝ → EuclideanSpace 𝕜 (Fin r)) (eL : ℝ → EuclideanSpace 𝕜 (Fin n)),
    ContinuousOn u (Set.Ici 0) ∧ ContDiffOn ℝ 1 x (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
    ContinuousOn fR (Set.Ici 0) ∧ ContinuousOn eR (Set.Ici 0) ∧ ContinuousOn eL (Set.Ici 0) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      (euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t),
        euclidAppend₃ (eL t) (eR t) (u t)) ∈ calD ∧
      (x t, eL t) ∈ calM ∧ (fR t, eR t) ∈ calR

/-- Definitional unfolding of `Papers.arxiv_2305_08270.IsGeometricTrajectory`. -/
theorem isGeometricTrajectory_def
    (calD : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + r + m)) × EuclideanSpace 𝕜 (Fin (n + r + m))))
    (calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n)))
    (calR : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin r) × EuclideanSpace 𝕜 (Fin r)))
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (x : ℝ → EuclideanSpace 𝕜 (Fin n))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) :
    IsGeometricTrajectory calD calM calR u x y ↔
      ∃ (fR eR : ℝ → EuclideanSpace 𝕜 (Fin r)) (eL : ℝ → EuclideanSpace 𝕜 (Fin n)),
        ContinuousOn u (Set.Ici 0) ∧ ContDiffOn ℝ 1 x (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
        ContinuousOn fR (Set.Ici 0) ∧ ContinuousOn eR (Set.Ici 0) ∧ ContinuousOn eL (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          (euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t),
            euclidAppend₃ (eL t) (eR t) (u t)) ∈ calD ∧
          (x t, eL t) ∈ calM ∧ (fR t, eR t) ∈ calR := by rfl

@[grind =] theorem isGeometricTrajectory_iff
    {calD : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + r + m)) × EuclideanSpace 𝕜 (Fin (n + r + m)))}
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))}
    {calR : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin r) × EuclideanSpace 𝕜 (Fin r))}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} :
    IsGeometricTrajectory calD calM calR u x y ↔
      ∃ (fR eR : ℝ → EuclideanSpace 𝕜 (Fin r)) (eL : ℝ → EuclideanSpace 𝕜 (Fin n)),
        ContinuousOn u (Set.Ici 0) ∧ ContDiffOn ℝ 1 x (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
        ContinuousOn fR (Set.Ici 0) ∧ ContinuousOn eR (Set.Ici 0) ∧ ContinuousOn eL (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          (euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t),
            euclidAppend₃ (eL t) (eR t) (u t)) ∈ calD ∧
          (x t, eL t) ∈ calM ∧ (fR t, eR t) ∈ calR := by rfl

/-- On a `GeometricPHSystem`, `IsGeometricTrajectory` coincides with
`GeometricPHSystem.IsSolution`. -/
@[simp] theorem GeometricPHSystem.isGeometricTrajectory_iff_isSolution
    (sys : GeometricPHSystem 𝕜 n r m)
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (x : ℝ → EuclideanSpace 𝕜 (Fin n))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) :
    IsGeometricTrajectory sys.dirac sys.lagrange sys.resistive u x y ↔ sys.IsSolution u x y := by
  rw [isGeometricTrajectory_iff, GeometricPHSystem.isSolution_iff]
  refine exists_congr fun fR ↦ exists_congr fun eR ↦ exists_congr fun eL ↦ ?_
  rw [GeometricPHSystem.isSolutionWith_iff]

/-- Solution predicate on $[0, \infty)$ for a differential-algebraic descriptor system in identity
co-energy form $\frac{\mathrm{d}}{\mathrm{d}t}(E z) = (J - R) z + B u$, $y = B^* z + N u$. -/
def IsStandardDAESolution {N m : ℕ}
    (E J R : Matrix (Fin N) (Fin N) 𝕜) (B : Matrix (Fin N) (Fin m) 𝕜)
    (N_mat : Matrix (Fin m) (Fin m) 𝕜)
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (z : ℝ → EuclideanSpace 𝕜 (Fin N))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) : Prop :=
  ContinuousOn u (Set.Ici 0) ∧ ContinuousOn z (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
    ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin E (z t)) (Set.Ici 0) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      derivWithin (fun s ↦ Matrix.toEuclideanLin E (z s)) (Set.Ici 0) t =
        Matrix.toEuclideanLin (J - R) (z t) + Matrix.toEuclideanLin B (u t) ∧
      y t = Matrix.toEuclideanLin Bᴴ (z t) + Matrix.toEuclideanLin N_mat (u t)

/-- Definitional unfolding of `Papers.arxiv_2305_08270.IsStandardDAESolution`. -/
theorem isStandardDAESolution_def {N m : ℕ}
    (E J R : Matrix (Fin N) (Fin N) 𝕜) (B : Matrix (Fin N) (Fin m) 𝕜)
    (N_mat : Matrix (Fin m) (Fin m) 𝕜)
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (z : ℝ → EuclideanSpace 𝕜 (Fin N))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) :
    IsStandardDAESolution E J R B N_mat u z y ↔
      ContinuousOn u (Set.Ici 0) ∧ ContinuousOn z (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
      ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin E (z t)) (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        derivWithin (fun s ↦ Matrix.toEuclideanLin E (z s)) (Set.Ici 0) t =
          Matrix.toEuclideanLin (J - R) (z t) + Matrix.toEuclideanLin B (u t) ∧
        y t = Matrix.toEuclideanLin Bᴴ (z t) + Matrix.toEuclideanLin N_mat (u t) := by rfl

@[grind =] theorem isStandardDAESolution_iff {N m : ℕ}
    {E J R : Matrix (Fin N) (Fin N) 𝕜} {B : Matrix (Fin N) (Fin m) 𝕜}
    {N_mat : Matrix (Fin m) (Fin m) 𝕜}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {z : ℝ → EuclideanSpace 𝕜 (Fin N)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} :
    IsStandardDAESolution E J R B N_mat u z y ↔
      ContinuousOn u (Set.Ici 0) ∧ ContinuousOn z (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
      ContDiffOn ℝ 1 (fun t ↦ Matrix.toEuclideanLin E (z t)) (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        derivWithin (fun s ↦ Matrix.toEuclideanLin E (z s)) (Set.Ici 0) t =
          Matrix.toEuclideanLin (J - R) (z t) + Matrix.toEuclideanLin B (u t) ∧
        y t = Matrix.toEuclideanLin Bᴴ (z t) + Matrix.toEuclideanLin N_mat (u t) := by rfl

/-- When a `PHDescriptorSystem` satisfies `Q = 1`, `P = 0`, and `S = 0`, its `IsSolution`
predicate coincides with `Papers.arxiv_2305_08270.IsStandardDAESolution`. -/
theorem PHDescriptorSystem.isSolution_iff_isStandardDAESolution {N m : ℕ}
    {desc : PHDescriptorSystem 𝕜 N m}
    (hQ : desc.Q = 1) (hP : desc.P = 0) (hS : desc.S = 0)
    (u : ℝ → EuclideanSpace 𝕜 (Fin m)) (z : ℝ → EuclideanSpace 𝕜 (Fin N))
    (y : ℝ → EuclideanSpace 𝕜 (Fin m)) :
    desc.IsSolution u z y ↔ IsStandardDAESolution desc.E desc.J desc.R desc.B desc.N u z y := by
  rw [PHDescriptorSystem.isSolution_iff, isStandardDAESolution_iff, hQ, hP, hS]; simp

/-- **Monotone generalization of geometric-to-descriptor equivalence.** If $\mathcal{D}$ is a
Dirac structure, $\mathcal{M}$ is a maximal monotone structure, and $\mathcal{R}$ is a maximal
resistive structure, then with $p = \dim\ker\mathcal{D} + \dim\ker\mathcal{R} +
\dim\ker\mathcal{M}$ there exist matrices $(E, J, R, B, N)$ on $\mathbb{K}^{n + r + p}$ satisfying
$J = -J^*$, $R = R^* \ge 0$, $N = -N^*$, and $E + E^* \ge 0$ (positive Hermitian part) with full
forward and converse trajectory equivalence between $(\mathcal{D}, \mathcal{M}, \mathcal{R})$ and
$\frac{\mathrm{d}}{\mathrm{d}t}(E z) = (J - R) z + B u$, $y = B^* z + N u$. -/
theorem exists_monotone_descriptor_representation
    {calD : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + r + m)) × EuclideanSpace 𝕜 (Fin (n + r + m)))}
    {calM : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n))}
    {calR : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin r) × EuclideanSpace 𝕜 (Fin r))}
    (hD : calD.IsDiracRelation) (hM : calM.IsMaximalMonotoneRelation)
    (hR : calR.IsMaximalResistiveRelation) :
    let p := Module.finrank 𝕜 calD.relKer + Module.finrank 𝕜 calR.relKer +
      Module.finrank 𝕜 calM.relKer
    ∃ (E J R : Matrix (Fin (n + r + p)) (Fin (n + r + p)) 𝕜)
      (B : Matrix (Fin (n + r + p)) (Fin m) 𝕜) (N_mat : Matrix (Fin m) (Fin m) 𝕜),
      J = -Jᴴ ∧ R = Rᴴ ∧ R.PosSemidef ∧ N_mat = -N_matᴴ ∧ (E + Eᴴ).PosSemidef ∧
      (∀ u x y, IsGeometricTrajectory calD calM calR u x y →
        ∃ z, IsStandardDAESolution E J R B N_mat u z y) ∧
      (∀ u z y, IsStandardDAESolution E J R B N_mat u z y →
        (∃ x₀, (x₀, effortLOfDescriptorState (z 0)) ∈ calM) ∧
        ∀ x₀, (x₀, effortLOfDescriptorState (z 0)) ∈ calM →
          ∃ x, IsGeometricTrajectory calD calM calR u x y ∧ x 0 = x₀) := by
  intro p
  obtain ⟨G_D, J_tilde, hGD, hJ_skew, _, hcalD⟩ := exists_extendedRelation_of_isDirac hD
  obtain ⟨G_R, M_R, hGR, ⟨hMR_herm, hMR_psd⟩, _, hcalR₀⟩ :=
    exists_extendedRelation_of_isMaximalResistive hR
  obtain ⟨G₀, L₀, hG₀, hL₀_psd, hinv₀, hcalM⟩ :=
    exists_extendedRelation_of_isMaximalMonotone hM
  let R_tilde := -M_R
  have hR_herm : R_tilde = R_tildeᴴ := by
    dsimp only [R_tilde]; rw [Matrix.conjTranspose_neg, ← hMR_herm]
  have hcalR : calR = extendedRelation (-R_tilde) G_R := by
    dsimp only [R_tilde]; rwa [neg_neg]
  let L := projCoeff L₀ G₀
  refine ⟨coreE L, coreJ J_tilde G_D G_R G₀, coreR R_tilde, coreB J_tilde G_D, coreN J_tilde,
    skew_coreJ hJ_skew G_D G_R G₀, herm_coreR hR_herm, posSemidef_coreR hMR_psd,
    skew_coreN hJ_skew,
    posSemidef_coreE_add_conjTranspose (posSemidef_projCoeff_add_conjTranspose hL₀_psd G₀),
    fun u x y htraj ↦ ?_, fun u z y hsol ↦ ?_⟩
  · obtain ⟨fR, eR, eL, hu, hx, hy, hfR, heR, heL, hmem⟩ := isGeometricTrajectory_iff.mp htraj
    obtain ⟨z, hz, hEz, _, hdae⟩ := core_forward_solution hGD hJ_skew hcalD hGR hcalR
      hG₀ hinv₀ hcalM hu hx hy hfR heR heL hmem
    exact ⟨z, isStandardDAESolution_iff.mpr ⟨hu, hz, hy, hEz, hdae⟩⟩
  · obtain ⟨hu, hz, hy, hEz, hdae⟩ := isStandardDAESolution_iff.mp hsol
    refine ⟨core_initial_exists hJ_skew hinv₀ hcalM hEz hdae, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨x, fR, eR, hx0, hx_cd, hfR, heR, heL, hmem⟩ :=
      core_backward_solution hJ_skew hcalD hcalR hinv₀ hcalM hz hEz hdae hx₀
    exact ⟨x, isGeometricTrajectory_iff.mpr ⟨fR, eR, _, hu, hx_cd, hy, hfR, heR, heL, hmem⟩, hx0⟩

end MonotoneGeneralization

end Papers.arxiv_2305_08270
