module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baojian Zhou, Yifan Sun, Reza Babanezhad,
   "Fast Online Node Labeling for Very Large Graphs", arXiv:2305.16257 (v1),
   https://arxiv.org/abs/2305.16257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16257.Defs
public import Papers.arxiv_2305_16257.KernelPresentations
public import Papers.arxiv_2305_16257.FIFOPushNorm
public import Papers.arxiv_2305_16257.FIFOPushUnnorm
public import Papers.arxiv_2305_16257.SurrogateRegret
public import Papers.arxiv_2305_16257.MatrixSpectralBounds
import Mathlib.Algebra.Order.Star.Real

/-!
# Spectral Approximation Guarantees (`arXiv:2305.16257v1`)

Formalizes Appendix B.3 (`thm:bounding-error`) of Zhou, Sun, and Babanezhad (`arXiv:2305.16257v1`)
under standard Lean axioms, together with computable counterexamples refuting both the omitted `α`
factor on `K_2` and the claim that `‖R_ε‖_2 < 1` guarantees positive semidefiniteness of
`symMat M_ε` on the connected 4-vertex graph `w4Graph`.

## Source correspondence

* `appendix.tex:635-680` (`thm:bounding-error`) and `main.tex:466-472`, `appendix.tex:963` —
  repaired Lemma B.3 for Kernel 3 and Kernel 4, PSDness sufficiency bounds, `K_2` (`α = 2`)
  counterexample to the missing `α`, and 4-vertex `W_4` (`α = 1`) counterexample showing
  `symMat M_ε` can fail to be positive semidefinite even when `‖R_ε‖_2 < 1`.
-/

public section

namespace Papers.arxiv_2305_16257

open Matrix BigOperators
open scoped Matrix.Norms.L2Operator

/-! ### Repaired Lemma B.3 (`appendix.tex:635-680`), PSDness sufficiency, and counterexamples -/

private lemma dotProduct_symMat_approx_ge_of_Icc {V : Type*} [Fintype V] [DecidableEq V]
    {M Mε Z : Matrix V V ℝ} (hM : M.PosDef) (hdecomp : M = Mε + M * Z)
    {μMin μMax : ℝ} (hμMin : 0 < μMin)
    (hIcc : ∀ i, hM.isHermitian.eigenvalues i ∈ Set.Icc μMin μMax) (x : V → ℝ) :
    dotProduct x (M *ᵥ x) * (1 - Real.sqrt (μMax / μMin) * ‖Z‖) ≤
      dotProduct x (symMat Mε *ᵥ x) := by
  have hsym : dotProduct x (symMat Mε *ᵥ x) =
      dotProduct x (M *ᵥ x) - (1 / 2 : ℝ) * dotProduct x ((M * Z + Zᵀ * M) *ᵥ x) := by
    have hMε : Mε = M - M * Z := eq_sub_of_add_eq hdecomp.symm
    have hM_symm : Mᵀ = M := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
    rw [dotProduct_symMat_mulVec, hMε, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.add_mulVec, dotProduct_add]
    have h1 : dotProduct x ((Zᵀ * M) *ᵥ x) = dotProduct x ((M * Z) *ᵥ x) := by
      calc dotProduct x ((Zᵀ * M) *ᵥ x)
          = dotProduct (x ᵥ* Zᵀ) (M *ᵥ x) := by rw [← mulVec_mulVec, dotProduct_mulVec]
        _ = dotProduct (Z *ᵥ x) (M *ᵥ x) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct (M *ᵥ x) (Z *ᵥ x) := dotProduct_comm _ _
        _ = dotProduct (x ᵥ* Mᵀ) (Z *ᵥ x) := by rw [← Matrix.vecMul_transpose]
        _ = dotProduct (x ᵥ* M) (Z *ᵥ x) := by rw [hM_symm]
        _ = dotProduct x ((M * Z) *ᵥ x) := by rw [← Matrix.dotProduct_mulVec, mulVec_mulVec]
    linarith
  have hB2 := abs_half_dotProduct_mul_add_transpose_mul_le_of_Icc hM hμMin hIcc Z x
  have hle := (le_abs_self _).trans hB2
  linarith

private lemma eigenvalues_mem_Icc_of_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) {m Mmax : ℝ}
    (hlow : ∀ y : V → ℝ, m * dotProduct y y ≤ dotProduct y (M *ᵥ y))
    (hhigh : ∀ y : V → ℝ, dotProduct y (M *ᵥ y) ≤ Mmax * dotProduct y y) (i : V) :
    hM.isHermitian.eigenvalues i ∈ Set.Icc m Mmax := by
  let v : V → ℝ := ⇑(hM.isHermitian.eigenvectorBasis i)
  have hv : dotProduct v v = 1 := by
    have h := congr_arg (· ^ 2) (hM.isHermitian.eigenvectorBasis.orthonormal.1 i)
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      one_pow] at h
  have hvM : dotProduct v (M *ᵥ v) = hM.isHermitian.eigenvalues i := by
    have h := hM.isHermitian.eigenvalues_eq i
    simpa [v, RCLike.re_to_real, star_trivial] using h.symm
  have hl := hlow v; have hu := hhigh v
  rw [hv, mul_one, hvM] at hl hu
  exact ⟨hl, hu⟩

/-- **Repaired Lemma B.3 (Case 1, Kernel 3)**: with `α = (n + λ - β n)/(n + λ)`,
`M = regularizedKernel (G.kernelInv3 β) lam`, and `M_ε = c • (D^{-1/2} X_ε D^{1/2})`,
`xᵀ M x · (1 - √((2 - α)/α) ‖D^{-1/2} R_ε D^{1/2}‖_2) ≤ xᵀ symMat(M_ε) x`. -/
theorem repaired_lemma_B3_kernelInv3 {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees)
    {β lam ε : ℝ} (hlam : 0 < lam) (hβ0 : 0 < β)
    (hβ1 : β * (Fintype.card V : ℝ) < (Fintype.card V : ℝ) + lam) (x : V → ℝ) :
    let n : ℝ := (Fintype.card V : ℝ)
    let α : ℝ := (n + lam - β * n) / (n + lam)
    let c : ℝ := 2 * lam * n / (n + lam - β * n)
    let M : Matrix V V ℝ := regularizedKernel (G.kernelInv3 β) lam
    let Mε : Matrix V V ℝ := c • (G.invSqrtDegDiag * fifoPushNormEstMat G ε α * G.sqrtDegDiag)
    let Z : Matrix V V ℝ := G.invSqrtDegDiag * fifoPushNormResMat G ε α * G.sqrtDegDiag
    dotProduct x (M *ᵥ x) * (1 - Real.sqrt ((2 - α) / α) * ‖Z‖) ≤
      dotProduct x (symMat Mε *ᵥ x) := by
  intro n α c M Mε Z
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hden : 0 < n + lam := by linarith
  have hnum : 0 < n + lam - β * n := sub_pos.mpr hβ1
  have hα : α ∈ Set.Ioo 0 1 := ⟨div_pos hnum hden, (div_lt_one hden).mpr (by nlinarith)⟩
  have hc_pos : 0 < c := div_pos (by positivity) hnum
  have hM_eq : M = c • G.symBasicKernelNorm α := by
    simpa [M, c, α, n, G.symBasicKernelNorm_def] using
      regularizedKernel_kernelInv3 G hG hlam hβ0 hβ1
  have hM_pos : M.PosDef := hM_eq ▸ (G.posDef_symBasicKernelNorm hG hα).smul hc_pos
  have hdecomp : M = Mε + M * Z := by
    have hinv := basicKernelNorm_eq_estMat_add_mul_resMat (G := G) ε hG hα
    have happ := regularizedKernel_kernelInv3_approx G hG hlam hβ0 hβ1 hinv
    dsimp only [M, Mε, Z, c, α, n]
    dsimp only [M, c, α, n] at hM_eq happ
    nth_rw 1 [happ]; congr 1
    nth_rw 1 [hM_eq]
    rw [Matrix.smul_mul, G.symBasicKernelNorm_def]
    simp only [Matrix.mul_assoc]
    have hmul : G.sqrtDegDiag * G.invSqrtDegDiag = 1 :=
      G.sqrtDegDiag_def ▸ G.invSqrtDegDiag_def ▸
        sqrtDiag_mul_invSqrtDiag (G.hasPosDegrees_iff.mp hG)
    rw [← Matrix.mul_assoc G.sqrtDegDiag G.invSqrtDegDiag, hmul, Matrix.one_mul]
  have hsym_pos := G.posDef_symBasicKernelNorm hG hα
  have hIcc : ∀ i, hM_pos.isHermitian.eigenvalues i ∈ Set.Icc (c * (α / (2 - α))) c := by
    refine fun i ↦ eigenvalues_mem_Icc_of_rayleigh hM_pos ?_ ?_ i
    · intro y
      have hmin : (α / (2 - α)) * dotProduct y y ≤ dotProduct y (G.symBasicKernelNorm α *ᵥ y) := by
        have hI := G.eigenvalues_symBasicKernelNorm_mem_Icc hG hα hsym_pos
        exact (rayleigh_sq_bounds_of_Icc hsym_pos (div_pos hα.1 (by linarith [hα.2])) hI y).1
      rw [hM_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      nlinarith
    · intro y
      have hmax : dotProduct y (G.symBasicKernelNorm α *ᵥ y) ≤ 1 * dotProduct y y := by
        have hI := G.eigenvalues_symBasicKernelNorm_mem_Icc hG hα hsym_pos
        have hspec := hsym_pos.isHermitian.spectral_theorem
        let U : Matrix V V ℝ := (hsym_pos.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
        let μ := hsym_pos.isHermitian.eigenvalues
        have hUUt : U * Uᵀ = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
            using Unitary.coe_mul_star_self hsym_pos.isHermitian.eigenvectorUnitary
        have hspec' : G.symBasicKernelNorm α = U * Matrix.diagonal μ * Uᵀ := by
          simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec
        let z : V → ℝ := Uᵀ *ᵥ y
        have hzz : dotProduct z z = dotProduct y y := by
          calc dotProduct (Uᵀ *ᵥ y) (Uᵀ *ᵥ y)
              = dotProduct (y ᵥ* U) (Uᵀ *ᵥ y) := by rw [← Matrix.mulVec_transpose]
            _ = dotProduct y (U *ᵥ (Uᵀ *ᵥ y)) := (Matrix.dotProduct_mulVec y U (Uᵀ *ᵥ y)).symm
            _ = dotProduct y ((U * Uᵀ) *ᵥ y) := by rw [mulVec_mulVec]
            _ = dotProduct y y := by rw [hUUt, one_mulVec]
        have hyAy : dotProduct y (G.symBasicKernelNorm α *ᵥ y) = ∑ j : V, μ j * z j ^ 2 := by
          rw [hspec', Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
            ← Matrix.mulVec_transpose]
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hyAy, ← hzz, one_mul, dotProduct]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← sq]; simpa using mul_le_mul_of_nonneg_right (hI j).2 (sq_nonneg _)
      rw [hM_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      nlinarith
  have hc_div : c / (c * (α / (2 - α))) = (2 - α) / α := by
    have hα_ne : α ≠ 0 := hα.1.ne'
    have h2_ne : 2 - α ≠ 0 := by linarith [hα.2]
    field_simp [hc_pos.ne', hα_ne, h2_ne]
  have hres := dotProduct_symMat_approx_ge_of_Icc hM_pos hdecomp
    (mul_pos hc_pos (div_pos hα.1 (by linarith [hα.2]))) hIcc x
  simpa [hc_div] using hres

/-- Positive semidefiniteness sufficiency for Kernel 3 (`symMat M_ε ≽ 0` when
`√((2 - α)/α) ‖D^{-1/2} R_ε D^{1/2}‖_2 ≤ 1`). -/
theorem posSemidef_symMat_approx_kernelInv3 {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees)
    {β lam ε : ℝ} (hlam : 0 < lam) (hβ0 : 0 < β)
    (hβ1 : β * (Fintype.card V : ℝ) < (Fintype.card V : ℝ) + lam)
    (hZ : Real.sqrt ((2 - ((Fintype.card V : ℝ) + lam - β * (Fintype.card V : ℝ)) /
        ((Fintype.card V : ℝ) + lam)) /
        (((Fintype.card V : ℝ) + lam - β * (Fintype.card V : ℝ)) /
          ((Fintype.card V : ℝ) + lam))) *
      ‖G.invSqrtDegDiag *
        fifoPushNormResMat G ε (((Fintype.card V : ℝ) + lam - β * (Fintype.card V : ℝ)) /
          ((Fintype.card V : ℝ) + lam)) * G.sqrtDegDiag‖ ≤ 1) :
    let n : ℝ := (Fintype.card V : ℝ)
    let α : ℝ := (n + lam - β * n) / (n + lam)
    let c : ℝ := 2 * lam * n / (n + lam - β * n)
    (symMat (c • (G.invSqrtDegDiag * fifoPushNormEstMat G ε α * G.sqrtDegDiag))).PosSemidef := by
  intro n α c
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hden : 0 < n + lam := by linarith
  have hnum : 0 < n + lam - β * n := sub_pos.mpr hβ1
  have hα : α ∈ Set.Ioo 0 1 := ⟨div_pos hnum hden, (div_lt_one hden).mpr (by nlinarith)⟩
  have hc_pos : 0 < c := div_pos (by positivity) hnum
  have hM_pos : (regularizedKernel (G.kernelInv3 β) lam).PosDef := by
    rw [regularizedKernel_kernelInv3 G hG hlam hβ0 hβ1, ← G.symBasicKernelNorm_def]
    exact (G.posDef_symBasicKernelNorm hG hα).smul hc_pos
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_symMat _) fun x ↦ ?_
  rw [star_trivial]
  have hB3 := repaired_lemma_B3_kernelInv3 G hG hlam hβ0 hβ1 (ε := ε) x
  dsimp only [n, α, c] at hB3 ⊢
  have hq : 0 ≤ dotProduct x (regularizedKernel (G.kernelInv3 β) lam *ᵥ x) := by
    simpa using hM_pos.posSemidef.dotProduct_mulVec_nonneg x
  exact (mul_nonneg hq (sub_nonneg.mpr hZ)).trans hB3

/-- **Repaired Lemma B.3 (Case 2, Kernel 4, general positive `s`)**:
`xᵀ M x · (1 - α √κ(M) ‖S^{-1/2} R_ε S^{1/2}‖_2) ≤ xᵀ symMat(M_ε) x`. -/
theorem repaired_lemma_B3_kernelInv4 {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees)
    {β lam ε : ℝ} {s : V → ℝ} (hlam : 0 < lam) (hs : ∀ u, 0 < s u)
    (hα_num : 0 < (Fintype.card V : ℝ) * β + lam) (hε : 0 < ε)
    (hM : (regularizedKernel (G.kernelInv4 β s) lam).PosDef) (x : V → ℝ) :
    let n : ℝ := (Fintype.card V : ℝ)
    let α : ℝ := (n * β + lam) / n
    let Mε : Matrix V V ℝ := (2 * lam) •
      (invSqrtDiag s * fifoPushUnnormScaledEstMat G s ε α * sqrtDiag s)
    let Z : Matrix V V ℝ := invSqrtDiag s * fifoPushUnnormScaledResMat G s ε α * sqrtDiag s
    dotProduct x (regularizedKernel (G.kernelInv4 β s) lam *ᵥ x) *
        (1 - α * Real.sqrt (spectralCondNum hM) * ‖Z‖) ≤
      dotProduct x (symMat Mε *ᵥ x) := by
  intro n α Mε Z
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hα : 0 < α := div_pos hα_num hn
  have hdecomp : regularizedKernel (G.kernelInv4 β s) lam =
      Mε + regularizedKernel (G.kernelInv4 β s) lam * (α • Z) := by
    have hinv := basicKernelUnnormScaled_eq_estMat_add_resMat (G := G) (sScale := s)
      hG hs hα hε
    have happ := regularizedKernel_kernelInv4_approx G hlam hs hα_num hinv
    have hM := regularizedKernel_kernelInv4 G hlam hs hα_num
    dsimp only [Mε, Z, α, n]
    dsimp only [α, n] at happ
    nth_rw 1 [happ]; congr 1
    nth_rw 1 [hM]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (sqrtDiag s) (invSqrtDiag s), sqrtDiag_mul_invSqrtDiag hs,
      Matrix.one_mul, mul_comm α (2 * lam)]
  have hZ_norm : ‖α • Z‖ = α * ‖Z‖ := by rw [norm_smul, Real.norm_of_nonneg hα.le]
  have hres := dotProduct_symMat_approx_ge_of_Icc hM hdecomp (spectralMin_pos hM)
    (eigenvalues_mem_Icc_spectralMinMax hM) x
  rw [hZ_norm, ← spectralCondNum_def] at hres
  rwa [show α * Real.sqrt (spectralCondNum hM) * ‖Z‖ =
    Real.sqrt (spectralCondNum hM) * (α * ‖Z‖) by ring]

/-- Positive semidefiniteness sufficiency for Kernel 4 (`symMat M_ε ≽ 0` when
`α √κ(M) ‖S^{-1/2} R_ε S^{1/2}‖_2 ≤ 1`). -/
theorem posSemidef_symMat_approx_kernelInv4 {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees)
    {β lam ε : ℝ} {s : V → ℝ} (hlam : 0 < lam) (hs : ∀ u, 0 < s u)
    (hα_num : 0 < (Fintype.card V : ℝ) * β + lam) (hε : 0 < ε)
    (hM : (regularizedKernel (G.kernelInv4 β s) lam).PosDef)
    (hZ : ((Fintype.card V : ℝ) * β + lam) / (Fintype.card V : ℝ) *
        Real.sqrt (spectralCondNum hM) *
        ‖invSqrtDiag s *
          fifoPushUnnormScaledResMat G s ε (((Fintype.card V : ℝ) * β + lam) /
            (Fintype.card V : ℝ)) * sqrtDiag s‖ ≤ 1) :
    let n : ℝ := (Fintype.card V : ℝ)
    let α : ℝ := (n * β + lam) / n
    (symMat ((2 * lam) •
      (invSqrtDiag s * fifoPushUnnormScaledEstMat G s ε α * sqrtDiag s))).PosSemidef := by
  intro n α
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_symMat _) fun x ↦ ?_
  rw [star_trivial]
  have hB3 := repaired_lemma_B3_kernelInv4 G hG hlam hs hα_num hε hM x
  have hq : 0 ≤ dotProduct x (regularizedKernel (G.kernelInv4 β s) lam *ᵥ x) := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg x
  exact (mul_nonneg hq (sub_nonneg.mpr hZ)).trans hB3

/-- Specialization of **Repaired Lemma B.3 (Case 2)** at unit scaling `s = 1`, where
`κ(M) ≤ (α + 2 D_max) / α`. -/
theorem repaired_lemma_B3_kernelInv4_one {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees)
    {β lam ε : ℝ} (hlam : 0 < lam) (hα_num : 0 < (Fintype.card V : ℝ) * β + lam) (hε : 0 < ε)
    (x : V → ℝ) :
    let n : ℝ := (Fintype.card V : ℝ)
    let α : ℝ := (n * β + lam) / n
    let M : Matrix V V ℝ := regularizedKernel (G.kernelInv4 β (fun _ ↦ 1)) lam
    let Mε : Matrix V V ℝ := (2 * lam) • fifoPushUnnormEstMat G ε α
    dotProduct x (M *ᵥ x) *
        (1 - α * Real.sqrt ((α + 2 * G.maxWeightedDeg) / α) * ‖fifoPushUnnormResMat G ε α‖) ≤
      dotProduct x (symMat Mε *ᵥ x) := by
  intro n α M Mε
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hα : 0 < α := div_pos hα_num hn
  have hs1 : invSqrtDiag (fun _ : V ↦ (1 : ℝ)) = 1 ∧ sqrtDiag (fun _ : V ↦ (1 : ℝ)) = 1 := by
    constructor <;> [rw [invSqrtDiag_def]; rw [sqrtDiag_def]] <;> simp
  have hM_eq : M = (2 * lam) • G.basicKernelUnnorm α := by
    dsimp only [M, α, n]
    rw [regularizedKernel_kernelInv4 G hlam (fun _ ↦ one_pos) hα_num, hs1.1, hs1.2,
      Matrix.one_mul, Matrix.mul_one, G.basicKernelUnnormScaled_one]
  have hM_pos : M.PosDef := by
    rw [hM_eq]; exact (G.posDef_basicKernelUnnorm hα).smul (by positivity)
  have hB3 := repaired_lemma_B3_kernelInv4 G hG hlam (fun _ ↦ one_pos) hα_num hε hM_pos x
  have hU_pos : (G.basicKernelUnnorm α).PosDef := G.posDef_basicKernelUnnorm hα
  have hIcc_U := G.eigenvalues_basicKernelUnnorm_mem_Icc hα hU_pos
  have hIcc_M : ∀ i, hM_pos.isHermitian.eigenvalues i ∈
      Set.Icc ((2 * lam) / (α + 2 * G.maxWeightedDeg)) ((2 * lam) / α) := by
    refine fun i ↦ eigenvalues_mem_Icc_of_rayleigh hM_pos ?_ ?_ i
    · intro y
      have hlow := (rayleigh_sq_bounds_of_Icc hU_pos
        (div_pos one_pos (by linarith [G.maxWeightedDeg_nonneg])) hIcc_U y).1
      rw [hM_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      calc (2 * lam) / (α + 2 * G.maxWeightedDeg) * dotProduct y y
          = (2 * lam) * ((1 / (α + 2 * G.maxWeightedDeg)) * dotProduct y y) := by ring
        _ ≤ (2 * lam) * dotProduct y (G.basicKernelUnnorm α *ᵥ y) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
    · intro y
      have hspec := hU_pos.isHermitian.spectral_theorem
      let U : Matrix V V ℝ := (hU_pos.isHermitian.eigenvectorUnitary : Matrix V V ℝ)
      let μ := hU_pos.isHermitian.eigenvalues
      have hUUt : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
          using Unitary.coe_mul_star_self hU_pos.isHermitian.eigenvectorUnitary
      have hspec' : G.basicKernelUnnorm α = U * Matrix.diagonal μ * Uᵀ := by
        simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec
      let z : V → ℝ := Uᵀ *ᵥ y
      have hzz : dotProduct z z = dotProduct y y := by
        calc dotProduct (Uᵀ *ᵥ y) (Uᵀ *ᵥ y)
            = dotProduct (y ᵥ* U) (Uᵀ *ᵥ y) := by rw [← Matrix.mulVec_transpose]
          _ = dotProduct y (U *ᵥ (Uᵀ *ᵥ y)) := (Matrix.dotProduct_mulVec y U (Uᵀ *ᵥ y)).symm
          _ = dotProduct y ((U * Uᵀ) *ᵥ y) := by rw [mulVec_mulVec]
          _ = dotProduct y y := by rw [hUUt, one_mulVec]
      have hyAy : dotProduct y (G.basicKernelUnnorm α *ᵥ y) = ∑ j : V, μ j * z j ^ 2 := by
        rw [hspec', Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hhigh : dotProduct y (G.basicKernelUnnorm α *ᵥ y) ≤ (1 / α) * dotProduct y y := by
        rw [hyAy, ← hzz, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← sq]; exact mul_le_mul_of_nonneg_right (hIcc_U j).2 (sq_nonneg _)
      rw [hM_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      calc (2 * lam) * dotProduct y (G.basicKernelUnnorm α *ᵥ y)
          ≤ (2 * lam) * ((1 / α) * dotProduct y y) :=
            mul_le_mul_of_nonneg_left hhigh (by positivity)
        _ = (2 * lam) / α * dotProduct y y := by ring
  have hκ : spectralCondNum hM_pos ≤ (α + 2 * G.maxWeightedDeg) / α := by
    have hdiv := spectralCondNum_le_of_eigenvalues_mem_Icc hM_pos
      (div_pos (by positivity) (by linarith [G.maxWeightedDeg_nonneg])) hIcc_M
    have hD_ne : α + 2 * G.maxWeightedDeg ≠ 0 := by linarith [G.maxWeightedDeg_nonneg]
    have heq : ((2 * lam) / α) / ((2 * lam) / (α + 2 * G.maxWeightedDeg)) =
        (α + 2 * G.maxWeightedDeg) / α := by field_simp [hlam.ne', hα.ne', hD_ne]
    exact heq ▸ hdiv
  have hEst : fifoPushUnnormScaledEstMat G (fun _ ↦ 1) ε α = fifoPushUnnormEstMat G ε α := by
    ext i j; simp [fifoPushUnnormEstMat_apply, fifoPushUnnormScaledEstMat_apply, fifoPushUnnorm_def]
  have hRes : fifoPushUnnormScaledResMat G (fun _ ↦ 1) ε α = fifoPushUnnormResMat G ε α := by
    ext i j; simp [fifoPushUnnormResMat_apply, fifoPushUnnormScaledResMat_apply, fifoPushUnnorm_def]
  have hZ_eq : invSqrtDiag (fun _ : V ↦ (1 : ℝ)) * fifoPushUnnormScaledResMat G (fun _ ↦ 1) ε α *
      sqrtDiag (fun _ : V ↦ (1 : ℝ)) = fifoPushUnnormResMat G ε α := by
    rw [hs1.1, hs1.2, Matrix.one_mul, Matrix.mul_one, hRes]
  have hMε_eq : (2 * lam) • (invSqrtDiag (fun _ : V ↦ (1 : ℝ)) *
      fifoPushUnnormScaledEstMat G (fun _ ↦ 1) ε α * sqrtDiag (fun _ : V ↦ (1 : ℝ))) = Mε := by
    dsimp only [Mε]; rw [hs1.1, hs1.2, Matrix.one_mul, Matrix.mul_one, hEst]
  dsimp only at hB3
  rw [hZ_eq, hMε_eq] at hB3
  have hq : 0 ≤ dotProduct x (M *ᵥ x) := by
    simpa using hM_pos.posSemidef.dotProduct_mulVec_nonneg x
  have hsqrt : Real.sqrt (spectralCondNum hM_pos) ≤ Real.sqrt ((α + 2 * G.maxWeightedDeg) / α) :=
    Real.sqrt_le_sqrt hκ
  have hfac : α * Real.sqrt (spectralCondNum hM_pos) * ‖fifoPushUnnormResMat G ε α‖ ≤
      α * Real.sqrt ((α + 2 * G.maxWeightedDeg) / α) * ‖fifoPushUnnormResMat G ε α‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hα.le) (norm_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hq) hB3

/-- Counterexample refuting the missing `α` factor in literal **Lemma B.3 (Case 2)**
(`appendix.tex:639`): on `K_2` with `β = 1, λ = 2` (`α = 2`), `s = 1`, `ε = 1/3`, and `x = ![1, 1]`,
`‖R_ε‖_2 = 1 / 6` and `xᵀ symMat(M_ε) x = 8 / 3 < 10 / 3 = (xᵀ M x)(1 - ‖R_ε‖_2)`. -/
theorem counterexample_literal_lemma_B3_missing_alpha :
    let G := k2UnweightedGraph
    let s : Fin 2 → ℝ := fun _ ↦ 1
    let M := regularizedKernel (G.kernelInv4 1 s) 2
    let Mε := (2 * (2 : ℝ)) • (invSqrtDiag s * fifoPushUnnormEstMat G (1 / 3) 2 * sqrtDiag s)
    let Z := invSqrtDiag s * fifoPushUnnormResMat G (1 / 3) 2 * sqrtDiag s
    let x : Fin 2 → ℝ := ![1, 1]
    G.graph.Connected ∧ G.HasPosDegrees ∧ ‖Z‖ = 1 / 6 ∧
      dotProduct x (symMat Mε *ᵥ x) = 8 / 3 ∧ dotProduct x (M *ᵥ x) = 4 ∧
      dotProduct x (symMat Mε *ᵥ x) < dotProduct x (M *ᵥ x) * (1 - ‖Z‖) := by
  intro G s M Mε Z x
  have hd : ∀ u : Fin 2, G.degree u = 1 := fun u ↦ by
    dsimp only [G]; rw [k2UnweightedGraph_def, EdgeWeightedGraph.degree_ofSimpleGraph]
    fin_cases u <;> decide
  have hwd : ∀ u : Fin 2, G.weightedDeg u = 1 := fun u ↦ by
    rw [G.weightedDeg_eq_degree_of_isUnweighted k2UnweightedGraph_standing.2.1, hd u]; norm_num
  have hW : ∀ u v : Fin 2, G.weight u v =
      (((if u ≠ v then (1 : ℚ) else 0) : ℚ) : ℝ) := fun u v ↦ by
    fin_cases u <;> fin_cases v <;>
      simp [G, k2UnweightedGraph_def, EdgeWeightedGraph.ofSimpleGraph_weight_apply]
  have hnbr : ∀ u : Fin 2, (G.neighborFinset u).toList = if u = 0 then [1] else [0] := fun u ↦ by
    have h0 : G.neighborFinset 0 = {1} := by
      ext v; rw [EdgeWeightedGraph.mem_neighborFinset_iff]
      dsimp only [G]; rw [k2UnweightedGraph_def, EdgeWeightedGraph.ofSimpleGraph_graph]
      fin_cases v <;> decide
    have h1 : G.neighborFinset 1 = {0} := by
      ext v; rw [EdgeWeightedGraph.mem_neighborFinset_iff]
      dsimp only [G]; rw [k2UnweightedGraph_def, EdgeWeightedGraph.ofSimpleGraph_graph]
      fin_cases v <;> decide
    fin_cases u
    · simp [h0, Finset.toList_singleton]
    · simp [h1, Finset.toList_singleton]
  let norm2 : (Fin 2 → ℚ) → (Fin 2 → ℚ) := fun f ↦ ![f 0, f 1]
  have hnorm2 : ∀ f, norm2 f = f := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
  let WQ : Fin 2 → Fin 2 → ℚ := fun u v ↦ if u ≠ v then 1 else 0
  let degQ : Fin 2 → ℕ := fun _ ↦ 1
  let wDegQ : Fin 2 → ℚ := fun _ ↦ 1
  let nbrQ : Fin 2 → List (Fin 2) := fun u ↦ if u = 0 then [1] else [0]
  have hrun0 : fifoPushUnnormRunQ WQ degQ wDegQ nbrQ (1 / 3) 2 norm2 4 [0] 0
      (fun v ↦ if v = 0 then 1 / 2 else 0) = some (![1 / 3, 0], ![0, 1 / 6]) := by
    decide +kernel
  have hrun1 : fifoPushUnnormRunQ WQ degQ wDegQ nbrQ (1 / 3) 2 norm2 4 [1] 0
      (fun v ↦ if v = 1 then 1 / 2 else 0) = some (![0, 1 / 3], ![1 / 6, 0]) := by
    decide +kernel
  have h0 := fifoPushUnnorm_eq_of_runQ (G := G) k2UnweightedGraph_standing.2.2 (by norm_num)
    (by norm_num) norm2 hW hd (fun u ↦ by simpa [wDegQ] using hwd u) hnbr hnorm2 4 0 hrun0
  have h1 := fifoPushUnnorm_eq_of_runQ (G := G) k2UnweightedGraph_standing.2.2 (by norm_num)
    (by norm_num) norm2 hW hd (fun u ↦ by simpa [wDegQ] using hwd u) hnbr hnorm2 4 1 hrun1
  have h0r : ∀ v : Fin 2, (fifoPushUnnorm G (1 / 3 : ℝ) 2 0).r v = (![0, 1 / 6] : Fin 2 → ℝ) v :=
    fun v ↦ by
      have hv := h0.2 v
      fin_cases v <;> (rw [show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num,
        show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num, hv]; dsimp; norm_num)
  have h1r : ∀ v : Fin 2, (fifoPushUnnorm G (1 / 3 : ℝ) 2 1).r v = (![1 / 6, 0] : Fin 2 → ℝ) v :=
    fun v ↦ by
      have hv := h1.2 v
      fin_cases v <;> (rw [show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num,
        show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num, hv]; dsimp; norm_num)
  have h0x : ∀ v : Fin 2, (fifoPushUnnorm G (1 / 3 : ℝ) 2 0).x v = (![1 / 3, 0] : Fin 2 → ℝ) v :=
    fun v ↦ by
      have hv := h0.1 v
      fin_cases v
      · rw [show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num,
          show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num, hv]; dsimp
      · rw [show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num,
          show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num, hv]; dsimp; norm_num
  have h1x : ∀ v : Fin 2, (fifoPushUnnorm G (1 / 3 : ℝ) 2 1).x v = (![0, 1 / 3] : Fin 2 → ℝ) v :=
    fun v ↦ by
      have hv := h1.1 v
      fin_cases v
      · rw [show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num,
          show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num, hv]; dsimp; norm_num
      · rw [show (1 / 3 : ℝ) = ((1 / 3 : ℚ) : ℝ) by norm_num,
          show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num, hv]; dsimp
  have hs1 : invSqrtDiag s = 1 ∧ sqrtDiag s = 1 := by
    constructor <;> [rw [invSqrtDiag_def]; rw [sqrtDiag_def]] <;> simp [s]
  have hZ_eq : Z = Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 / 6 : ℝ) else 0 := by
    rw [show Z = fifoPushUnnormResMat G (1 / 3) 2 by simp [Z, hs1.1, hs1.2]]
    ext i j; rw [fifoPushUnnormResMat_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;>
      [simpa using h0r 0; simpa using h1r 0; simpa using h0r 1; simpa using h1r 1]
  have hZ_norm : ‖Z‖ = 1 / 6 := by
    rw [hZ_eq]
    have hZZ : (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 / 6 : ℝ) else 0)ᵀ *
        (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 / 6 : ℝ) else 0) =
        Matrix.diagonal ![1 / 36, 1 / 36] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
    have hsq : ‖Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 / 6 : ℝ) else 0‖ *
        ‖Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 / 6 : ℝ) else 0‖ = 1 / 36 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self,
        Matrix.conjTranspose_eq_transpose_of_trivial, hZZ, Matrix.l2_opNorm_diagonal]
      simp [Pi.norm_def, Fin.univ_succ]
    nlinarith [norm_nonneg (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 / 6 : ℝ) else 0)]
  have hMε_val : dotProduct x (symMat Mε *ᵥ x) = 8 / 3 := by
    have hX : fifoPushUnnormEstMat G (1 / 3) 2 = Matrix.diagonal ![1 / 3, 1 / 3] := by
      ext i j; rw [fifoPushUnnormEstMat_apply]
      fin_cases i <;> fin_cases j <;> dsimp <;>
        [simpa using h0x 0; simpa using h1x 0; simpa using h0x 1; simpa using h1x 1]
    have hMε' : Mε = (4 : ℝ) • Matrix.diagonal ![1 / 3, 1 / 3] := by
      dsimp only [Mε]; rw [hs1.1, hs1.2, Matrix.one_mul, Matrix.mul_one, hX]; norm_num
    rw [dotProduct_symMat_mulVec, hMε', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp [x, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; norm_num
  have hM_val : dotProduct x (M *ᵥ x) = 4 := by
    have hM_eq : M = (4 : ℝ) • G.basicKernelUnnorm 2 := by
      dsimp only [M]
      rw [regularizedKernel_kernelInv4 G (by norm_num) (fun _ ↦ one_pos) (by norm_num)]
      rw [hs1.1, hs1.2, Matrix.one_mul, Matrix.mul_one, G.basicKernelUnnormScaled_one]
      norm_num
    have hx_one : x = fun _ ↦ 1 := funext fun i ↦ by fin_cases i <;> rfl
    have hX1 : G.basicKernelUnnorm 2 *ᵥ x = fun _ ↦ (1 / 2 : ℝ) := by
      rw [hx_one]; simpa using G.basicKernelUnnorm_mulVec_one (α := 2) (by norm_num)
    rw [hM_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hX1]
    simp [x, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨k2UnweightedGraph_standing.1, k2UnweightedGraph_standing.2.2, hZ_norm,
    hMε_val, hM_val, by rw [hMε_val, hM_val, hZ_norm]; norm_num⟩

/-- Explicit connected 4-vertex unweighted-edge-constant graph `W_4` (`w_{uv} = 30`) on `Fin 4`:
vertex `1` connects to `{0, 2, 3}` and `{2, 3}` form an edge. -/
noncomputable def w4Graph : EdgeWeightedGraph (Fin 4) where
  graph :=
    { Adj := fun i j ↦ i ≠ j ∧ (i = 1 ∨ j = 1 ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
      symm := ⟨fun i j ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
      loopless := ⟨fun i ⟨hne, _⟩ ↦ hne rfl⟩ }
  weight := Matrix.of fun i j ↦
    if i ≠ j ∧ (i = 1 ∨ j = 1 ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) then (30 : ℝ) else 0
  isSymm_weight := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i ≠ j ∧ (i = 1 ∨ j = 1 ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
    · have h' : j ≠ i ∧ (j = 1 ∨ i = 1 ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 2)) :=
        ⟨h.1.symm, by tauto⟩
      simp [h, h']
    · have h' : ¬ (j ≠ i ∧ (j = 1 ∨ i = 1 ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 2))) :=
        fun h1 ↦ h ⟨h1.1.symm, by tauto⟩
      simp [h, h']
  weight_nonneg i j := by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num
  adj_iff_weight_pos i j := by
    dsimp only [Matrix.of_apply]; split_ifs with h <;> simp [h]

private def w4WeightQ : Fin 4 → Fin 4 → ℚ :=
  fun i j ↦ if i ≠ j ∧ (i = 1 ∨ j = 1 ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) then 30 else 0

private def normFin4Q (f : Fin 4 → ℚ) : Fin 4 → ℚ :=
  let a := f 0; let b := f 1; let c := f 2; let d := f 3
  fun u ↦ match u.val with | 0 => a | 1 => b | 2 => c | _ => d

private def w4Perms1 : List (List (Fin 4)) :=
  [[0, 2, 3], [0, 3, 2], [2, 0, 3], [2, 3, 0], [3, 0, 2], [3, 2, 0]]
private def w4Perms2 : List (List (Fin 4)) := [[1, 3], [3, 1]]
private def w4Perms3 : List (List (Fin 4)) := [[1, 2], [2, 1]]

private def w4Deg : Fin 4 → ℕ := ![1, 3, 2, 2]
private def w4WDeg : Fin 4 → ℚ := ![30, 90, 60, 60]
private def w4Nbrs (p1 p2 p3 : List (Fin 4)) : Fin 4 → List (Fin 4) := fun u ↦
  match u with | 0 => [1] | 1 => p1 | 2 => p2 | 3 => p3

private def w4RunS (p1 p2 p3 : List (Fin 4)) (s : Fin 4) :
    Option ((Fin 4 → ℚ) × (Fin 4 → ℚ)) :=
  fifoPushUnnormRunQ w4WeightQ w4Deg w4WDeg (w4Nbrs p1 p2 p3) (1 / 5) 1 normFin4Q 23 [s] 0
    (fun v ↦ if v = s then 1 / 1 else 0)

private def w4CheckSingle (p1 p2 p3 : List (Fin 4)) : Bool :=
  match w4RunS p1 p2 p3 0, w4RunS p1 p2 p3 1, w4RunS p1 p2 p3 2, w4RunS p1 p2 p3 3 with
  | some (x0, r0), some (x1, r1), some (x2, r2), some (x3, r3) =>
      let X : Fin 4 → Fin 4 → ℚ := fun i s ↦
        match s with | 0 => x0 i | 1 => x1 i | 2 => x2 i | 3 => x3 i
      let R : Fin 4 → Fin 4 → ℚ := fun i s ↦
        match s with | 0 => r0 i | 1 => r1 i | 2 => r2 i | 3 => r3 i
      let v : Fin 4 → ℚ := ![-2, 95, -21, -21]
      let qSym : ℚ := ∑ i : Fin 4, ∑ j : Fin 4, v i * ((X i j + X j i) / 2) * v j
      let frobRtR : ℚ := ∑ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin 4, R k i * R k j) ^ 2
      decide (qSym < 0 ∧ frobRtR < 1)
  | _, _, _, _ => false

private def w4CheckProp (p1 p2 p3 : List (Fin 4)) : Prop :=
  ∃ x0 r0 x1 r1 x2 r2 x3 r3,
    fifoPushUnnormRunQ w4WeightQ w4Deg w4WDeg (w4Nbrs p1 p2 p3) (1 / 5) 1 normFin4Q 23 [0] 0
      (fun v ↦ if v = 0 then 1 / 1 else 0) = some (x0, r0) ∧
    fifoPushUnnormRunQ w4WeightQ w4Deg w4WDeg (w4Nbrs p1 p2 p3) (1 / 5) 1 normFin4Q 23 [1] 0
      (fun v ↦ if v = 1 then 1 / 1 else 0) = some (x1, r1) ∧
    fifoPushUnnormRunQ w4WeightQ w4Deg w4WDeg (w4Nbrs p1 p2 p3) (1 / 5) 1 normFin4Q 23 [2] 0
      (fun v ↦ if v = 2 then 1 / 1 else 0) = some (x2, r2) ∧
    fifoPushUnnormRunQ w4WeightQ w4Deg w4WDeg (w4Nbrs p1 p2 p3) (1 / 5) 1 normFin4Q 23 [3] 0
      (fun v ↦ if v = 3 then 1 / 1 else 0) = some (x3, r3) ∧
    (let X : Fin 4 → Fin 4 → ℚ := fun i s ↦
      match s with | 0 => x0 i | 1 => x1 i | 2 => x2 i | 3 => x3 i
     let R : Fin 4 → Fin 4 → ℚ := fun i s ↦
      match s with | 0 => r0 i | 1 => r1 i | 2 => r2 i | 3 => r3 i
     let v : Fin 4 → ℚ := ![-2, 95, -21, -21]
     (∑ i : Fin 4, ∑ j : Fin 4, v i * ((X i j + X j i) / 2) * v j) < 0 ∧
     (∑ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin 4, R k i * R k j) ^ 2) < 1)

private lemma w4CheckSingle_sound {p1 p2 p3 : List (Fin 4)}
    (h : w4CheckSingle p1 p2 p3 = true) : w4CheckProp p1 p2 p3 := by
  unfold w4CheckSingle at h
  unfold w4CheckProp
  dsimp only [w4RunS] at h
  split at h
  · next x0 r0 x1 r1 x2 r2 x3 r3 hr0 hr1 hr2 hr3 =>
    rw [decide_eq_true_eq] at h
    exact ⟨x0, r0, x1, r1, x2, r2, x3, r3, hr0, hr1, hr2, hr3, h.1, h.2⟩
  · cases h

private def w4CheckP12 (p1 p2 : List (Fin 4)) : Bool :=
  w4Perms3.all fun p3 ↦ w4CheckSingle p1 p2 p3

private lemma w4Check_1a : w4CheckP12 [0, 2, 3] [1, 3] = true := by decide +kernel
private lemma w4Check_1b : w4CheckP12 [0, 2, 3] [3, 1] = true := by decide +kernel
private lemma w4Check_2a : w4CheckP12 [0, 3, 2] [1, 3] = true := by decide +kernel
private lemma w4Check_2b : w4CheckP12 [0, 3, 2] [3, 1] = true := by decide +kernel
private lemma w4Check_3a : w4CheckP12 [2, 0, 3] [1, 3] = true := by decide +kernel
private lemma w4Check_3b : w4CheckP12 [2, 0, 3] [3, 1] = true := by decide +kernel
private lemma w4Check_4a : w4CheckP12 [2, 3, 0] [1, 3] = true := by decide +kernel
private lemma w4Check_4b : w4CheckP12 [2, 3, 0] [3, 1] = true := by decide +kernel
private lemma w4Check_5a : w4CheckP12 [3, 0, 2] [1, 3] = true := by decide +kernel
private lemma w4Check_5b : w4CheckP12 [3, 0, 2] [3, 1] = true := by decide +kernel
private lemma w4Check_6a : w4CheckP12 [3, 2, 0] [1, 3] = true := by decide +kernel
private lemma w4Check_6b : w4CheckP12 [3, 2, 0] [3, 1] = true := by decide +kernel

private lemma w4Check_all_true :
    (w4Perms1.all fun p1 ↦ w4Perms2.all fun p2 ↦ w4Perms3.all fun p3 ↦
      w4CheckSingle p1 p2 p3) = true := by
  change (w4Perms1.all fun p1 ↦ w4Perms2.all fun p2 ↦ w4CheckP12 p1 p2) = true
  simp only [w4Perms1, w4Perms2, List.all_cons, List.all_nil, Bool.and_true]
  simp only [w4Check_1a, w4Check_1b, w4Check_2a, w4Check_2b, w4Check_3a, w4Check_3b,
    w4Check_4a, w4Check_4b, w4Check_5a, w4Check_5b, w4Check_6a, w4Check_6b, Bool.and_self]

private lemma list_nodup_mem_two {a b : Fin 4} (hab : a ≠ b) :
    ∀ l : List (Fin 4), l.Nodup → (∀ x, x ∈ l ↔ x = a ∨ x = b) → l = [a, b] ∨ l = [b, a]
  | [], _, hmem => absurd ((hmem a).mpr (Or.inl rfl)) List.not_mem_nil
  | [x], _, hmem => by
      have hb := (hmem b).mpr (Or.inr rfl); simp only [List.mem_singleton] at hb
      have ha := (hmem a).mpr (Or.inl rfl); simp only [List.mem_singleton] at ha
      exact absurd (ha.trans hb.symm) hab
  | [x, y], hnd, hmem => by
      have hxy : x ≠ y := by simp only [List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
      have hx : x = a ∨ x = b := (hmem x).mp List.mem_cons_self
      have hy : y = a ∨ y = b := (hmem y).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  | x :: y :: z :: t, hnd, hmem => by
      exfalso
      have hsub : (x :: y :: z :: t).toFinset ⊆ ({a, b} : Finset (Fin 4)) := fun u hu ↦ by
        simp only [List.mem_toFinset] at hu
        rcases (hmem u).mp hu with rfl | rfl <;> simp
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd] at hle
      have hcard : ({a, b} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
      simp at hle; omega

private lemma list_nodup_mem_three_023 :
    ∀ l : List (Fin 4), l.Nodup → (∀ x, x ∈ l ↔ x = 0 ∨ x = 2 ∨ x = 3) → l ∈ w4Perms1
  | [], _, hm => absurd ((hm 0).mpr (Or.inl rfl)) List.not_mem_nil
  | [_], _, hm => by
      have h0 := (hm 0).mpr (Or.inl rfl); have h2 := (hm 2).mpr (Or.inr (Or.inl rfl))
      simp only [List.mem_singleton] at h0 h2; exact absurd (h0.trans h2.symm) (by decide)
  | [x, y], _, hm => by
      have h0 := (hm 0).mpr (Or.inl rfl); have h2 := (hm 2).mpr (Or.inr (Or.inl rfl))
      have h3 := (hm 3).mpr (Or.inr (Or.inr rfl))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h2 h3
      fin_cases x <;> fin_cases y <;> simp_all
  | [x, y, z], hnd, hm => by
      have hx : x = 0 ∨ x = 2 ∨ x = 3 := (hm x).mp List.mem_cons_self
      have hy : y = 0 ∨ y = 2 ∨ y = 3 := (hm y).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      have hz : z = 0 ∨ z = 2 ∨ z = 3 := (hm z).mp (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> simp [w4Perms1] at hnd ⊢
  | x :: y :: z :: w :: t, hnd, hm => by
      exfalso
      have hsub : (x :: y :: z :: w :: t).toFinset ⊆ ({0, 2, 3} : Finset (Fin 4)) := fun u hu ↦ by
        simp only [List.mem_toFinset] at hu
        rcases (hm u).mp hu with rfl | rfl | rfl <;> simp
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd] at hle
      have hcard : ({0, 2, 3} : Finset (Fin 4)).card ≤ 3 := by decide
      simp at hle; omega

/-- **Counterexample refuting `main.tex:466`, `appendix.tex:639`, and `appendix.tex:963`**:
on the connected 4-vertex graph `w4Graph` (`n = 4`) with `γ = 1 / 2`, `λ = 4^{1/2} = 2`,
`β = 1 - λ/n = 1 / 2`, `s = 1` (`α = 1`), and `ε = 1 / 5`, Type-`ℒ` `FIFOPush` satisfies
`‖R_ε‖_2 < 1` (`α ‖R_ε‖_2 < 1`), and `ℱ_{λ, β}` is nonempty, yet `symMat M_ε` is NOT positive
semidefinite (`vᵀ symMat(M_ε) v < 0` for `v = ![-2, 95, -21, -21]`), violating both the PSDness
claim of Theorem 5.3 and the un-conditioned inequality of Lemma B.3 (Case 2). -/
theorem counterexample_non_psd_approx_kernelInv4 :
    let G := w4Graph
    let lam : ℝ := (4 : ℝ) ^ (1 / 2 : ℝ)
    let β : ℝ := 1 - lam / (Fintype.card (Fin 4) : ℝ)
    let s : Fin 4 → ℝ := fun _ ↦ 1
    let α : ℝ := ((Fintype.card (Fin 4) : ℝ) * β + lam) / (Fintype.card (Fin 4) : ℝ)
    let M := regularizedKernel (G.kernelInv4 β s) lam
    let Mε := (2 * lam) • (invSqrtDiag s * fifoPushUnnormEstMat G (1 / 5) α * sqrtDiag s)
    let Z := invSqrtDiag s * fifoPushUnnormResMat G (1 / 5) α * sqrtDiag s
    let v : Fin 4 → ℝ := ![-2, 95, -21, -21]
    G.graph.Connected ∧ G.HasPosDegrees ∧ α = 1 ∧ ‖Z‖ < 1 ∧ α * ‖Z‖ < 1 ∧
      {F : Matrix (Fin 2) (Fin 4) ℝ | IsSmoothLabeling (G.kernelInv4 β s) lam F}.Nonempty ∧
      ¬ (symMat Mε).PosSemidef ∧
      dotProduct v (symMat Mε *ᵥ v) < 0 ∧
      dotProduct v (symMat Mε *ᵥ v) < dotProduct v (M *ᵥ v) * (1 - α * ‖Z‖) := by
  intro G lam β s α M Mε Z v
  have hlam2 : lam = 2 := by
    dsimp only [lam]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hα1 : α = 1 := by dsimp only [α, β]; rw [Fintype.card_fin]; push_cast; ring
  have hβ_half : β = 1 / 2 := by dsimp only [β]; rw [hlam2, Fintype.card_fin]; norm_num
  have hconn : G.graph.Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    rcases (eq_or_ne u 1) with rfl | hu
    · rcases eq_or_ne v 1 with rfl | hv
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable ⟨hv.symm, Or.inl rfl⟩
    · have hu1 : G.graph.Adj u 1 := ⟨hu, Or.inr (Or.inl rfl)⟩
      rcases eq_or_ne v 1 with rfl | hv
      · exact hu1.reachable
      · exact hu1.reachable.trans (SimpleGraph.Adj.reachable ⟨hv.symm, Or.inl rfl⟩)
  have hnbr0 : G.neighborFinset 0 = {1} := by
    ext j; rw [EdgeWeightedGraph.mem_neighborFinset_iff]; fin_cases j <;> simp [G, w4Graph]
  have hnbr1 : ∀ j, j ∈ (G.neighborFinset 1).toList ↔ j = 0 ∨ j = 2 ∨ j = 3 := fun j ↦ by
    rw [Finset.mem_toList, EdgeWeightedGraph.mem_neighborFinset_iff]
    fin_cases j <;> simp [G, w4Graph]
  have hnbr2 : ∀ j, j ∈ (G.neighborFinset 2).toList ↔ j = 1 ∨ j = 3 := fun j ↦ by
    rw [Finset.mem_toList, EdgeWeightedGraph.mem_neighborFinset_iff]
    fin_cases j <;> simp [G, w4Graph]
  have hnbr3 : ∀ j, j ∈ (G.neighborFinset 3).toList ↔ j = 1 ∨ j = 2 := fun j ↦ by
    rw [Finset.mem_toList, EdgeWeightedGraph.mem_neighborFinset_iff]
    fin_cases j <;> simp [G, w4Graph]
  have hd : ∀ u : Fin 4, G.degree u = w4Deg u := fun u ↦ by
    fin_cases u <;> dsimp [w4Deg]
    · rw [← G.card_neighborFinset 0, hnbr0]; decide
    · have h1 : G.neighborFinset 1 = {0, 2, 3} := by
        ext j; rw [EdgeWeightedGraph.mem_neighborFinset_iff]; fin_cases j <;> simp [G, w4Graph]
      rw [← G.card_neighborFinset 1, h1]; decide
    · have h2 : G.neighborFinset 2 = {1, 3} := by
        ext j; rw [EdgeWeightedGraph.mem_neighborFinset_iff]; fin_cases j <;> simp [G, w4Graph]
      rw [← G.card_neighborFinset 2, h2]; decide
    · have h3 : G.neighborFinset 3 = {1, 2} := by
        ext j; rw [EdgeWeightedGraph.mem_neighborFinset_iff]; fin_cases j <;> simp [G, w4Graph]
      rw [← G.card_neighborFinset 3, h3]; decide
  have hwd : ∀ u : Fin 4, G.weightedDeg u = (w4WDeg u : ℝ) := fun u ↦ by
    rw [EdgeWeightedGraph.weightedDeg_def, Fin.sum_univ_four]
    fin_cases u <;> simp [G, w4Graph, w4WDeg] <;> norm_num
  have hpos : G.HasPosDegrees := G.hasPosDegrees_iff.mpr fun u ↦ by
    rw [hwd u]; fin_cases u <;> norm_num [w4WDeg]
  have hW : ∀ u v : Fin 4, G.weight u v = (w4WeightQ u v : ℝ) := fun u v ↦ by
    simp only [G, w4Graph, w4WeightQ, Matrix.of_apply]; split_ifs <;> norm_num
  have hp1 : (G.neighborFinset 1).toList ∈ w4Perms1 :=
    list_nodup_mem_three_023 _ (G.neighborFinset 1).nodup_toList hnbr1
  have hp2 : (G.neighborFinset 2).toList ∈ w4Perms2 := by
    rcases list_nodup_mem_two (by decide : (1 : Fin 4) ≠ 3) _
        (G.neighborFinset 2).nodup_toList hnbr2 with h | h <;> simp [w4Perms2, h]
  have hp3 : (G.neighborFinset 3).toList ∈ w4Perms3 := by
    rcases list_nodup_mem_two (by decide : (1 : Fin 4) ≠ 2) _
        (G.neighborFinset 3).nodup_toList hnbr3 with h | h <;> simp [w4Perms3, h]
  have hchk := w4Check_all_true
  rw [List.all_eq_true] at hchk
  have h1 := hchk _ hp1; rw [List.all_eq_true] at h1
  have h2 := h1 _ hp2; rw [List.all_eq_true] at h2
  have h3 := h2 _ hp3
  have hnbr : ∀ u : Fin 4, (G.neighborFinset u).toList =
      w4Nbrs (G.neighborFinset 1).toList (G.neighborFinset 2).toList
        (G.neighborFinset 3).toList u := fun u ↦ by
    fin_cases u
    · simp [w4Nbrs, hnbr0, Finset.toList_singleton]
    · rfl
    · rfl
    · rfl
  have hnorm : ∀ f : Fin 4 → ℚ, normFin4Q f = f := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
  obtain ⟨x0, r0, x1, r1, x2, r2, x3, r3, hr0, hr1, hr2, hr3, hqSym_lt, hfrob_lt⟩ :=
    w4CheckSingle_sound h3
  have heq0 := fifoPushUnnorm_eq_of_runQ (G := G) hpos (by norm_num) (by norm_num) normFin4Q
    hW hd hwd hnbr hnorm 23 0 hr0
  have heq1 := fifoPushUnnorm_eq_of_runQ (G := G) hpos (by norm_num) (by norm_num) normFin4Q
    hW hd hwd hnbr hnorm 23 1 hr1
  have heq2 := fifoPushUnnorm_eq_of_runQ (G := G) hpos (by norm_num) (by norm_num) normFin4Q
    hW hd hwd hnbr hnorm 23 2 hr2
  have heq3 := fifoPushUnnorm_eq_of_runQ (G := G) hpos (by norm_num) (by norm_num) normFin4Q
    hW hd hwd hnbr hnorm 23 3 hr3
  classical
  have hs1 : invSqrtDiag s = 1 ∧ sqrtDiag s = 1 := by
    constructor <;> [rw [invSqrtDiag_def]; rw [sqrtDiag_def]] <;> simp [s]
  have hX_entry : ∀ i j : Fin 4, fifoPushUnnormEstMat G (1 / 5) α i j =
      (((match j with | 0 => x0 i | 1 => x1 i | 2 => x2 i | 3 => x3 i) : ℚ) : ℝ) :=
    fun i j ↦ by
      rw [fifoPushUnnormEstMat_apply, hα1]; fin_cases j <;>
        [simpa using heq0.1 i; simpa using heq1.1 i; simpa using heq2.1 i; simpa using heq3.1 i]
  have hR_entry : ∀ i j : Fin 4, fifoPushUnnormResMat G (1 / 5) α i j =
      (((match j with | 0 => r0 i | 1 => r1 i | 2 => r2 i | 3 => r3 i) : ℚ) : ℝ) :=
    fun i j ↦ by
      rw [fifoPushUnnormResMat_apply, hα1]; fin_cases j <;>
        [simpa using heq0.2 i; simpa using heq1.2 i; simpa using heq2.2 i; simpa using heq3.2 i]
  have hZ_eq : Z = fifoPushUnnormResMat G (1 / 5) α := by
    dsimp only [Z]; rw [hs1.1, hs1.2, Matrix.one_mul, Matrix.mul_one]
  have hfrob_real : frobNormSq (Zᵀ * Z) < 1 := by
    have hcast : frobNormSq (Zᵀ * Z) =
        (((∑ i : Fin 4, ∑ j : Fin 4,
          (∑ k : Fin 4,
            (match i with | 0 => r0 k | 1 => r1 k | 2 => r2 k | 3 => r3 k) *
            (match j with | 0 => r0 k | 1 => r1 k | 2 => r2 k | 3 => r3 k)) ^ 2) :
          ℚ) : ℝ) := by
      rw [frobNormSq_def, hZ_eq]; push_cast
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hR_entry k i, hR_entry k j]
    rw [hcast]; exact_mod_cast hfrob_lt
  have hZ_lt : ‖Z‖ < 1 := l2_opNorm_lt_one_of_frobNormSq_transpose_mul_lt_one hfrob_real
  have hv_neg : dotProduct v (symMat Mε *ᵥ v) < 0 := by
    have hMε' : Mε = (4 : ℝ) • fifoPushUnnormEstMat G (1 / 5) α := by
      dsimp only [Mε]; rw [hlam2, hs1.1, hs1.2, Matrix.one_mul, Matrix.mul_one]; norm_num
    have hcast : dotProduct v (symMat Mε *ᵥ v) = 4 *
        (((∑ i : Fin 4, ∑ j : Fin 4, (![-2, 95, -21, -21] : Fin 4 → ℚ) i *
          (((match j with | 0 => x0 i | 1 => x1 i | 2 => x2 i | 3 => x3 i) +
            (match i with | 0 => x0 j | 1 => x1 j | 2 => x2 j | 3 => x3 j)) / 2) *
          (![-2, 95, -21, -21] : Fin 4 → ℚ) j) : ℚ) : ℝ) := by
      rw [hMε']
      simp only [symMat_apply, dotProduct, mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hvi : v i = (((![-2, 95, -21, -21] : Fin 4 → ℚ) i : ℚ) : ℝ) := by
        fin_cases i <;> norm_num [v]
      have hvj : v j = (((![-2, 95, -21, -21] : Fin 4 → ℚ) j : ℚ) : ℝ) := by
        fin_cases j <;> norm_num [v]
      rw [hvi, hvj, hX_entry i j, hX_entry j i]; ring
    rw [hcast]
    have hq_real : (((∑ i : Fin 4, ∑ j : Fin 4, (![-2, 95, -21, -21] : Fin 4 → ℚ) i *
        (((match j with | 0 => x0 i | 1 => x1 i | 2 => x2 i | 3 => x3 i) +
          (match i with | 0 => x0 j | 1 => x1 j | 2 => x2 j | 3 => x3 j)) / 2) *
        (![-2, 95, -21, -21] : Fin 4 → ℚ) j) : ℚ) : ℝ) < 0 := by
      exact_mod_cast hqSym_lt
    linarith
  have hnot_psd : ¬ (symMat Mε).PosSemidef := fun hpsd ↦ by
    have := hpsd.dotProduct_mulVec_nonneg v; rw [star_trivial] at this; linarith
  have hFne : {F : Matrix (Fin 2) (Fin 4) ℝ |
      IsSmoothLabeling (G.kernelInv4 β s) lam F}.Nonempty := by
    refine ⟨Matrix.of fun i _ ↦ oneHot (0 : Fin 2) i, isSmoothLabeling_iff.mpr ⟨?_, ?_⟩⟩
    · exact isAllowedLabeling_iff.mpr ⟨fun i _ ↦ by fin_cases i <;> simp, fun _ ↦ by simp⟩
    · have hK4 : G.kernelInv4 β s = β • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
          G.unnormLaplacian := by
        rw [G.kernelInv4_def, hs1.1, Matrix.one_mul, Matrix.mul_one]
      have hL0 : G.unnormLaplacian *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 :=
        G.unnormLaplacian_mulVec_one
      rw [quadSmoothness_def, hK4, Fin.sum_univ_two]
      have h0r : (Matrix.of fun i _ ↦ oneHot (0 : Fin 2) i : Matrix (Fin 2) (Fin 4) ℝ) 0 =
          fun _ ↦ 1 := by ext j; simp
      have h1r : (Matrix.of fun i _ ↦ oneHot (0 : Fin 2) i : Matrix (Fin 2) (Fin 4) ℝ) 1 =
          0 := by ext j; simp
      rw [h0r, h1r, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hL0, add_zero,
        Matrix.mulVec_zero, dotProduct_zero, add_zero, dotProduct_smul, smul_eq_mul,
        show dotProduct (fun _ : Fin 4 ↦ (1 : ℝ)) (fun _ ↦ 1) = 4 by simp [dotProduct],
        hβ_half, hlam2]
      norm_num
  have hM_pos : M.PosDef := by
    refine regularizedKernel_posDef ?_ (by rw [hlam2]; norm_num)
    have hK4 : G.kernelInv4 β s = β • (1 : Matrix (Fin 4) (Fin 4) ℝ) + G.unnormLaplacian := by
      rw [G.kernelInv4_def, hs1.1, Matrix.one_mul, Matrix.mul_one]
    rw [hK4, hβ_half]
    exact (Matrix.PosDef.one.smul (by norm_num)).posSemidef.add G.posSemidef_unnormLaplacian
  have hv_ne : v ≠ 0 := fun h ↦ by have := congr_fun h 1; norm_num [v] at this
  have hM_val_pos : 0 < dotProduct v (M *ᵥ v) := by
    simpa using hM_pos.dotProduct_mulVec_pos hv_ne
  have hrhs_pos : 0 < dotProduct v (M *ᵥ v) * (1 - α * ‖Z‖) :=
    mul_pos hM_val_pos (by rw [hα1, one_mul]; linarith)
  exact ⟨hconn, hpos, hα1, hZ_lt, by rwa [hα1, one_mul], hFne, hnot_psd, hv_neg,
    hv_neg.trans hrhs_pos⟩

end Papers.arxiv_2305_16257
