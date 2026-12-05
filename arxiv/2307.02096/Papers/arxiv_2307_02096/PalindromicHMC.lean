module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Nagar, Mario Fernández-Pendás,
   Jesús María Sanz-Serna, Elena Akhmatskaya, "Adaptive multi-stage integration schemes for
   Hamiltonian Monte Carlo", arXiv:2307.02096 (v1), https://arxiv.org/abs/2307.02096v1, DOI:
   https://doi.org/10.1016/j.jcp.2024.112800. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_02096/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import PaperLib.Probability.MonteCarlo.Leapfrog.Basic
public import PaperLib.Probability.MonteCarlo.Leapfrog.Hamiltonian
public import PaperLib.Probability.MonteCarlo.Leapfrog.InvolutionKernel
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Palindromic Multi-Stage Splitting Integrators for Hamiltonian Monte Carlo

Formalization of Sections 2 and 3.1 of Nagar, Fernández-Pendás, Sanz-Serna, and Akhmatskaya
(*Adaptive multi-stage integration schemes for Hamiltonian Monte Carlo*, `arXiv:2307.02096v1`):
1. **Hamiltonian, Symplectic Matrices, and Verlet Flows**: `hmcBoltzmannDensity`,
   `metropolisAcceptProb`, `paperSymplecticJ`, `IsSymplecticMatrix`, and Verlet integrators.
2. **Palindromic Multi-Stage Weights**: `palindromicEvenWeights` ($k=2k'$) and
   `palindromicOddWeights` ($k=2k'-1$), time-symmetry, consistency, and drift/kick counts.
3. **Symplecticity, Reversibility, Volume Preservation, and Target Invariance**:
   `hmcSplittingStep`, Fréchet symplecticity, momentum-flip conjugation, involution reversibility,
   Lebesgue volume preservation, and exact HMC target-measure invariance.
4. **FSAL Kick Fusion and Cost Fairness**: `fsalFuseSteps`, trajectory equivalence, $k L + 1$
   kick count, and cost-fair trajectory length.
-/

public section
open Matrix MeasureTheory
open scoped ENNReal InnerProductSpace
namespace Papers.arxiv_2307_02096

/-! ### 1. Separable Hamiltonian, Symplectic Matrices, and Verlet Integrators -/

section HamiltonianAndMetropolis
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
  (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)

/-- Unnormalized joint Boltzmann weight $\exp(-H(\theta, p))$ for the separable Hamiltonian. -/
noncomputable def hmcBoltzmannWeight : ℝ :=
  Real.exp (-ProbabilityTheory.separableHamiltonian M U z)
/-- Definitional unfolding of `hmcBoltzmannWeight`. -/
theorem hmcBoltzmannWeight_def :
    hmcBoltzmannWeight M U z = Real.exp (-ProbabilityTheory.separableHamiltonian M U z) := by rfl
/-- Factorization $\exp(-H(\theta, p)) = \exp(-U(\theta)) \exp(-K(p))$ of `hmcBoltzmannWeight`. -/
@[simp, grind =] theorem hmcBoltzmannWeight_apply : hmcBoltzmannWeight M U z =
    Real.exp (-U z.1) * Real.exp (-ProbabilityTheory.hmcKineticEnergy M z.2) := by
  rw [hmcBoltzmannWeight_def, ProbabilityTheory.separableHamiltonian_def, neg_add, Real.exp_add]

/-- Joint target density $\pi(\theta, p) = \mathrm{ofReal}(\exp(-H(\theta, p)))$. -/
noncomputable def hmcBoltzmannDensity : ℝ≥0∞ := ENNReal.ofReal (hmcBoltzmannWeight M U z)
/-- Definitional unfolding of `hmcBoltzmannDensity`. -/
theorem hmcBoltzmannDensity_def :
    hmcBoltzmannDensity M U z = ENNReal.ofReal (hmcBoltzmannWeight M U z) := by rfl
/-- Product factorization of `hmcBoltzmannDensity` into position and momentum Boltzmann factors. -/
@[simp, grind =] theorem hmcBoltzmannDensity_apply :
    hmcBoltzmannDensity M U z = ENNReal.ofReal (Real.exp (-U z.1)) *
      ENNReal.ofReal (Real.exp (-ProbabilityTheory.hmcKineticEnergy M z.2)) := by
  rw [hmcBoltzmannDensity_def, hmcBoltzmannWeight_apply, ENNReal.ofReal_mul (Real.exp_nonneg _)]

section Metropolis
variable {Z : Type*} (H : Z → ℝ) (z z' : Z)

/-- Metropolis acceptance probability $\alpha(z, z') = \min(1, \exp(-(H(z') - H(z))))$. -/
noncomputable def metropolisAcceptProb : ℝ := min 1 (Real.exp (-(H z' - H z)))
/-- Definitional unfolding of `metropolisAcceptProb`. -/
theorem metropolisAcceptProb_def :
    metropolisAcceptProb H z z' = min 1 (Real.exp (-(H z' - H z))) := by rfl
/-- Pointwise evaluation of `metropolisAcceptProb`. -/
@[simp, grind =] theorem metropolisAcceptProb_apply :
    metropolisAcceptProb H z z' = min 1 (Real.exp (-(H z' - H z))) := by rfl
/-- `metropolisAcceptProb` is nonnegative everywhere. -/
theorem metropolisAcceptProb_nonneg : 0 ≤ metropolisAcceptProb H z z' := by
  rw [metropolisAcceptProb_def]; exact le_min zero_le_one (Real.exp_nonneg _)
/-- `metropolisAcceptProb` is bounded above by `1`. -/
theorem metropolisAcceptProb_le_one : metropolisAcceptProb H z z' ≤ 1 := by
  rw [metropolisAcceptProb_def]; exact min_le_left 1 _
/-- Lift of `metropolisAcceptProb` to `ℝ≥0∞` matches `ProbabilityTheory.targetRatioAcceptProb`. -/
theorem ofReal_metropolisAcceptProb_eq_targetRatioAcceptProb :
    ENNReal.ofReal (metropolisAcceptProb H z z') =
      ProbabilityTheory.targetRatioAcceptProb (fun w ↦ ENNReal.ofReal (Real.exp (-H w))) z z' := by
  have hz0 : ENNReal.ofReal (Real.exp (-H z)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [metropolisAcceptProb_def, ProbabilityTheory.targetRatioAcceptProb_of_ne_zero
      (π := fun w ↦ ENNReal.ofReal (Real.exp (-H w))) hz0,
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub,
    show -H z' - -H z = -(H z' - H z) by ring]
  rcases le_total 1 (Real.exp (-(H z' - H z))) with hle | hge
  · rw [min_eq_left hle, ENNReal.ofReal_one,
      min_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hle)]
  · rw [min_eq_right hge,
      min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hge)]
end Metropolis
end HamiltonianAndMetropolis

section SymplecticMatrixBridge
/-- Canonical skew-symmetric block matrix $J = \begin{pmatrix} 0 & I \\ -I & 0 \end{pmatrix}$. -/
def paperSymplecticJ (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0
/-- Definitional unfolding of `paperSymplecticJ`. -/
theorem paperSymplecticJ_def (ι : Type*) [DecidableEq ι] :
    paperSymplecticJ ι = Matrix.fromBlocks 0 1 (-1) 0 := by rfl
/-- Dimension-$D$ specialization `paperSymplecticJ (Fin D)` on `Fin D ⊕ Fin D`. -/
def stdSymplecticBlock (D : ℕ) : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℝ :=
  paperSymplecticJ (Fin D)
/-- Definitional unfolding of `stdSymplecticBlock`. -/
theorem stdSymplecticBlock_def (D : ℕ) : stdSymplecticBlock D = paperSymplecticJ (Fin D) := by rfl
/-- Relation `paperSymplecticJ ι = -Matrix.J ι ℝ` to Mathlib's canonical symplectic matrix. -/
theorem paperSymplecticJ_eq_neg_J (ι : Type*) [DecidableEq ι] :
    paperSymplecticJ ι = -Matrix.J ι ℝ := by
  rw [paperSymplecticJ_def, Matrix.J, ← neg_one_smul ℝ (Matrix.fromBlocks _ _ _ _),
    Matrix.fromBlocks_smul]; simp [Matrix.fromBlocks]
/-- Inverse identity `(paperSymplecticJ ι)⁻¹ = Matrix.J ι ℝ`. -/
theorem paperSymplecticJ_inv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (paperSymplecticJ ι)⁻¹ = Matrix.J ι ℝ :=
  Matrix.inv_eq_right_inv (by rw [paperSymplecticJ_eq_neg_J, Matrix.neg_mul, Matrix.J_squared,
    neg_neg])

section MatrixDefs
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)

/-- Matrix symplecticity condition $A^\top J^{-1} A = J^{-1}$ from Section 2. -/
def IsSymplecticMatrix : Prop := Aᵀ * (paperSymplecticJ ι)⁻¹ * A = (paperSymplecticJ ι)⁻¹
/-- Definitional unfolding of `IsSymplecticMatrix`. -/
theorem isSymplecticMatrix_def :
    IsSymplecticMatrix A = (Aᵀ * (paperSymplecticJ ι)⁻¹ * A = (paperSymplecticJ ι)⁻¹) := by rfl
/-- Equivalence between `IsSymplecticMatrix` and membership in `Matrix.symplecticGroup ι ℝ`. -/
@[simp, grind =] theorem isSymplecticMatrix_iff_mem_symplecticGroup :
    IsSymplecticMatrix A ↔ A ∈ Matrix.symplecticGroup ι ℝ := by
  rw [isSymplecticMatrix_def, paperSymplecticJ_inv, SymplecticGroup.mem_iff']
end MatrixDefs

/-- Action of a `(ι ⊕ ι) × (ι ⊕ ι)` matrix as a continuous linear map on Euclidean phase space. -/
noncomputable def blockMatrixToPhaseLin {ι : Type*} [Fintype ι] (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        (WithLp.toLp 2 (fun i ↦ ∑ j, A (Sum.inl i) (Sum.inl j) * u.1.ofLp j +
            ∑ j, A (Sum.inl i) (Sum.inr j) * u.2.ofLp j),
         WithLp.toLp 2 (fun i ↦ ∑ j, A (Sum.inr i) (Sum.inl j) * u.1.ofLp j +
            ∑ j, A (Sum.inr i) (Sum.inr j) * u.2.ofLp j))
      map_add' := fun u v ↦ by ext i <;> simp [mul_add, Finset.sum_add_distrib] <;> ring
      map_smul' := fun c u ↦ by
        ext i <;> simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_left_comm, ← Finset.mul_sum] <;> ring }
/-- Coordinate evaluation of `blockMatrixToPhaseLin`. -/
@[simp, grind =] theorem blockMatrixToPhaseLin_apply {ι : Type*} [Fintype ι]
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    blockMatrixToPhaseLin A u =
      (WithLp.toLp 2 (fun i ↦ ∑ j, A (Sum.inl i) (Sum.inl j) * u.1.ofLp j +
          ∑ j, A (Sum.inl i) (Sum.inr j) * u.2.ofLp j),
       WithLp.toLp 2 (fun i ↦ ∑ j, A (Sum.inr i) (Sum.inl j) * u.1.ofLp j +
          ∑ j, A (Sum.inr i) (Sum.inr j) * u.2.ofLp j)) := by rfl

private lemma pairingSymplecticForm_eq_neg_J_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    SeparableSplitting.pairingSymplecticForm u v =
      -(Sum.elim u.1.ofLp u.2.ofLp ⬝ᵥ (Matrix.J ι ℝ).mulVec (Sum.elim v.1.ofLp v.2.ofLp)) := by
  simp only [SeparableSplitting.pairingSymplecticForm_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec,
    Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, zero_mul,
    ite_mul, one_mul, neg_mul, mul_neg, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, zero_add, add_zero, Finset.sum_neg_distrib, mul_comm]; ring

private lemma blockMatrixToPhaseLin_elim {ι : Type*} [Fintype ι]
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Sum.elim (blockMatrixToPhaseLin A u).1.ofLp (blockMatrixToPhaseLin A u).2.ofLp =
      A.mulVec (Sum.elim u.1.ofLp u.2.ofLp) := by
  ext x; cases x <;> simp [blockMatrixToPhaseLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]

/-- Equivalence of `IsSymplecticMatrix A` and `IsSymplecticLinear (blockMatrixToPhaseLin A)`. -/
theorem isSymplecticMatrix_iff_isSymplecticLinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    IsSymplecticMatrix A ↔ SeparableSplitting.IsSymplecticLinear (blockMatrixToPhaseLin A) := by
  rw [isSymplecticMatrix_def, paperSymplecticJ_inv, SeparableSplitting.isSymplecticLinear_iff]
  refine ⟨fun hA u v ↦ ?_, fun hlin ↦ Matrix.ext fun x y ↦ ?_⟩
  · rw [pairingSymplecticForm_eq_neg_J_dot, pairingSymplecticForm_eq_neg_J_dot,
      blockMatrixToPhaseLin_elim, blockMatrixToPhaseLin_elim,
      Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hA, ← Matrix.dotProduct_mulVec]
  · let e : ι ⊕ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
      Sum.elim (fun i ↦ (WithLp.toLp 2 (Pi.single i 1), 0))
        (fun i ↦ (0, WithLp.toLp 2 (Pi.single i 1)))
    have he : ∀ z : ι ⊕ ι, Sum.elim (e z).1.ofLp (e z).2.ofLp = Pi.single z 1 := by
      intro z; cases z <;> ext w <;> cases w <;> simp [e, Pi.single_apply]
    have hxy := hlin (e x) (e y)
    rw [pairingSymplecticForm_eq_neg_J_dot, pairingSymplecticForm_eq_neg_J_dot,
      blockMatrixToPhaseLin_elim, blockMatrixToPhaseLin_elim, he, he,
      Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul] at hxy
    have hxy' : (Pi.single x (1 : ℝ) ᵥ* (Aᵀ * Matrix.J ι ℝ * A)) ⬝ᵥ Pi.single y 1 =
        Pi.single x (1 : ℝ) ⬝ᵥ (Matrix.J ι ℝ).mulVec (Pi.single y 1) := by linarith
    simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply] using hxy'
end SymplecticMatrixBridge

section VerletSteps
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
  (gradU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : ℝ)

/-- Velocity Verlet step $\varphi^B_{h/2} \circ \varphi^A_h \circ \varphi^B_{h/2}$. -/
noncomputable def velocityVerletStep :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  ProbabilityTheory.momentumKick gradU (h / 2) ∘
    ProbabilityTheory.positionDrift M h ∘ ProbabilityTheory.momentumKick gradU (h / 2)
/-- Definitional unfolding of `velocityVerletStep`. -/
theorem velocityVerletStep_def : velocityVerletStep M gradU h =
    ProbabilityTheory.momentumKick gradU (h / 2) ∘
      ProbabilityTheory.positionDrift M h ∘ ProbabilityTheory.momentumKick gradU (h / 2) := by rfl
/-- Position Verlet step $\varphi^A_{h/2} \circ \varphi^B_h \circ \varphi^A_{h/2}$. -/
noncomputable def positionVerletStep :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  ProbabilityTheory.positionDrift M (h / 2) ∘
    ProbabilityTheory.momentumKick gradU h ∘ ProbabilityTheory.positionDrift M (h / 2)
/-- Definitional unfolding of `positionVerletStep`. -/
theorem positionVerletStep_def : positionVerletStep M gradU h =
    ProbabilityTheory.positionDrift M (h / 2) ∘
      ProbabilityTheory.momentumKick gradU h ∘ ProbabilityTheory.positionDrift M (h / 2) := by rfl
/-- `velocityVerletStep` coincides identically with `ProbabilityTheory.leapfrogStep`. -/
theorem velocityVerletStep_eq_leapfrogStep :
    velocityVerletStep M gradU h = ProbabilityTheory.leapfrogStep M gradU h := by
  rw [velocityVerletStep_def, ProbabilityTheory.leapfrogStep_def]
end VerletSteps

/-! ### 2. General Even and Odd $k$-Stage Palindromic Splitting Integrators -/

section PalindromicWeights
/-- Stage weight list for an even $k = 2 k'$ palindromic splitting scheme. -/
def palindromicEvenWeights {k' : ℕ} (b : Fin (k' + 1) → ℝ) (a : Fin k' → ℝ) : List (ℝ ⊕ ℝ) :=
  let bHalf := List.ofFn (fun i : Fin k' ↦ b i.castSucc); let aHalf := List.ofFn a
  SeparableSplitting.sbabStages (bHalf ++ [b (Fin.last k')] ++ bHalf.reverse)
    (aHalf ++ aHalf.reverse)
/-- Definitional unfolding of `palindromicEvenWeights`. -/
theorem palindromicEvenWeights_def {k' : ℕ} (b : Fin (k' + 1) → ℝ) (a : Fin k' → ℝ) :
    palindromicEvenWeights b a =
      let bHalf := List.ofFn (fun i : Fin k' ↦ b i.castSucc); let aHalf := List.ofFn a
      SeparableSplitting.sbabStages (bHalf ++ [b (Fin.last k')] ++ bHalf.reverse)
        (aHalf ++ aHalf.reverse) := by rfl
/-- Stage weight list for an odd $k = 2 k' - 1$ ($1 \le k'$) palindromic splitting scheme. -/
def palindromicOddWeights {k' : ℕ} (b a : Fin k' → ℝ) : List (ℝ ⊕ ℝ) :=
  match k' with
  | 0 => []
  | m + 1 =>
    let bHalf := List.ofFn b; let aHalf := List.ofFn (fun j : Fin m ↦ a j.castSucc)
    SeparableSplitting.sbabStages (bHalf ++ bHalf.reverse)
      (aHalf ++ [a (Fin.last m)] ++ aHalf.reverse)
/-- Definitional unfolding of `palindromicOddWeights` in the positive-stage case `k' = m + 1`. -/
theorem palindromicOddWeights_succ_def {m : ℕ} (b a : Fin (m + 1) → ℝ) :
    palindromicOddWeights b a =
      let bHalf := List.ofFn b; let aHalf := List.ofFn (fun j : Fin m ↦ a j.castSucc)
      SeparableSplitting.sbabStages (bHalf ++ bHalf.reverse)
        (aHalf ++ [a (Fin.last m)] ++ aHalf.reverse) := by rfl

private lemma sum_ofFn_eq {n : ℕ} (f : Fin n → ℝ) : (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih (fun i ↦ f i.succ)]

/-- Every even-stage palindromic weight list `palindromicEvenWeights b a` is time-symmetric. -/
theorem isTimeSymmetricWeights_palindromicEvenWeights {k' : ℕ}
    (b : Fin (k' + 1) → ℝ) (a : Fin k' → ℝ) :
    SeparableSplitting.IsTimeSymmetricWeights (palindromicEvenWeights b a) := by
  rw [palindromicEvenWeights_def]
  exact SeparableSplitting.isTimeSymmetricWeights_sbabStages (by simp; omega)
    (by simp [List.append_assoc]) (by simp)
/-- Every odd-stage palindromic weight list `palindromicOddWeights b a` is time-symmetric. -/
theorem isTimeSymmetricWeights_palindromicOddWeights {k' : ℕ} (b a : Fin k' → ℝ) :
    SeparableSplitting.IsTimeSymmetricWeights (palindromicOddWeights b a) := by
  rcases k' with _ | m; · rfl
  rw [palindromicOddWeights_succ_def]
  exact SeparableSplitting.isTimeSymmetricWeights_sbabStages (by simp)
    (by simp) (by simp [List.append_assoc])
/-- First-order consistency characterization for `palindromicEvenWeights`. -/
theorem isConsistentWeights_palindromicEvenWeights_iff {k' : ℕ}
    (b : Fin (k' + 1) → ℝ) (a : Fin k' → ℝ) :
    SeparableSplitting.IsConsistentWeights (palindromicEvenWeights b a) ↔
      2 * (∑ j : Fin k', a j) = 1 ∧ 2 * (∑ i : Fin k', b i.castSucc) + b (Fin.last k') = 1 := by
  rw [palindromicEvenWeights_def, SeparableSplitting.isConsistentWeights_sbabStages_iff]
  simp only [List.sum_append, List.sum_reverse, List.sum_singleton, sum_ofFn_eq]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- First-order consistency characterization for `palindromicOddWeights` (`k' = m + 1`). -/
theorem isConsistentWeights_palindromicOddWeights_iff {m : ℕ}
    (b a : Fin (m + 1) → ℝ) :
    SeparableSplitting.IsConsistentWeights (palindromicOddWeights b a) ↔
      2 * (∑ j : Fin m, a j.castSucc) + a (Fin.last m) = 1 ∧ 2 * (∑ i : Fin (m + 1), b i) = 1 := by
  rw [palindromicOddWeights_succ_def, SeparableSplitting.isConsistentWeights_sbabStages_iff]
  simp only [List.sum_append, List.sum_reverse, List.sum_singleton, sum_ofFn_eq]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Kick stage count of `palindromicEvenWeights` ($k = 2 k'$): `2 * k' + 1 = k + 1`. -/
@[simp, grind =] theorem kickCount_palindromicEvenWeights {k' : ℕ}
    (b : Fin (k' + 1) → ℝ) (a : Fin k' → ℝ) :
    SeparableSplitting.kickCount (palindromicEvenWeights b a) = 2 * k' + 1 := by
  rw [palindromicEvenWeights_def, SeparableSplitting.kickCount_sbabStages]; simp; omega
/-- Drift stage count of `palindromicEvenWeights` ($k = 2 k'$): `2 * k' = k`. -/
@[simp, grind =] theorem driftCount_palindromicEvenWeights {k' : ℕ}
    (b : Fin (k' + 1) → ℝ) (a : Fin k' → ℝ) :
    SeparableSplitting.driftCount (palindromicEvenWeights b a) = 2 * k' := by
  rw [palindromicEvenWeights_def, SeparableSplitting.driftCount_sbabStages]; simp; omega
/-- Kick stage count of `palindromicOddWeights` ($k = 2 k' - 1$, $1 \le k'$): `2 * k' = k + 1`. -/
@[simp, grind =] theorem kickCount_palindromicOddWeights {k' : ℕ} (b a : Fin k' → ℝ) :
    SeparableSplitting.kickCount (palindromicOddWeights b a) = 2 * k' := by
  rcases k' with _ | m; · rfl
  rw [palindromicOddWeights_succ_def, SeparableSplitting.kickCount_sbabStages]; simp; omega
/-- Drift stage count of `palindromicOddWeights` ($k = 2 k' - 1$, $1 \le k'$): `2 * k' - 1 = k`. -/
@[simp, grind =] theorem driftCount_palindromicOddWeights {k' : ℕ} (hk : 1 ≤ k')
    (b a : Fin k' → ℝ) :
    SeparableSplitting.driftCount (palindromicOddWeights b a) = 2 * k' - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
  rw [palindromicOddWeights_succ_def, SeparableSplitting.driftCount_sbabStages]; simp; omega
end PalindromicWeights

/-! ### 3. Symplecticity, Momentum-Flip Reversibility, and HMC Target Invariance -/

section HMCSplittingDynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section StepDefs
variable (M : Matrix ι ι ℝ) (gradU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- General multi-stage splitting step on Euclidean HMC phase space `(θ, p)`. -/
noncomputable def hmcSplittingStep (stages : List (ℝ ⊕ ℝ)) (h : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (SeparableSplitting.splittingStep
    (fun p ↦ M⁻¹.toEuclideanLin p) (fun θ ↦ -gradU θ) stages h z.swap).swap
/-- Definitional unfolding of `hmcSplittingStep`. -/
theorem hmcSplittingStep_def (stages : List (ℝ ⊕ ℝ)) (h : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hmcSplittingStep M gradU stages h z = (SeparableSplitting.splittingStep
      (fun p ↦ M⁻¹.toEuclideanLin p) (fun θ ↦ -gradU θ) stages h z.swap).swap := by rfl
/-- $L$-step trajectory $\Psi_h^L$ of `hmcSplittingStep`. -/
noncomputable def hmcSplittingTrajectory (stages : List (ℝ ⊕ ℝ)) (h : ℝ) (L : ℕ) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (hmcSplittingStep M gradU stages h)^[L]
/-- Definitional unfolding of `hmcSplittingTrajectory`. -/
theorem hmcSplittingTrajectory_def (stages : List (ℝ ⊕ ℝ)) (h : ℝ) (L : ℕ) :
    hmcSplittingTrajectory M gradU stages h L = (hmcSplittingStep M gradU stages h)^[L] := by rfl
/-- Momentum-flipped $L$-step trajectory $\mathcal{F} \circ \Psi_h^L$. -/
noncomputable def flippedHMCSplitting (stages : List (ℝ ⊕ ℝ)) (h : ℝ) (L : ℕ) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  ProbabilityTheory.momentumFlip ∘ hmcSplittingTrajectory M gradU stages h L
/-- Definitional unfolding of `flippedHMCSplitting`. -/
theorem flippedHMCSplitting_def (stages : List (ℝ ⊕ ℝ)) (h : ℝ) (L : ℕ) :
    flippedHMCSplitting M gradU stages h L =
      ProbabilityTheory.momentumFlip ∘ hmcSplittingTrajectory M gradU stages h L := by rfl

private lemma hmcSplittingStep_cons (st : ℝ ⊕ ℝ) (rest : List (ℝ ⊕ ℝ)) (h : ℝ) :
    hmcSplittingStep M gradU (st :: rest) h = hmcSplittingStep M gradU rest h ∘
      (match st with
       | Sum.inl c => ProbabilityTheory.positionDrift M (c * h)
       | Sum.inr d => ProbabilityTheory.momentumKick gradU (d * h)) := by
  have heq : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (SeparableSplitting.elemStage (fun p ↦ M⁻¹.toEuclideanLin p) (fun θ ↦ -gradU θ)
        h st z.swap).swap) = match st with
      | Sum.inl c => ProbabilityTheory.positionDrift M (c * h)
      | Sum.inr d => ProbabilityTheory.momentumKick gradU (d * h) := by
    rcases st with c | d
    · ext ⟨θ, p⟩ <;> rfl
    · ext ⟨θ, p⟩ <;> simp [ProbabilityTheory.momentumKick_def, SeparableSplitting.kickStep_def,
        sub_eq_add_neg]
  rw [← heq]; funext z; simp [hmcSplittingStep_def]

/-- `velocityVerletStep` equals `hmcSplittingStep` with `SeparableSplitting.leapfrogKDKWeights`. -/
theorem velocityVerletStep_eq_hmcSplittingStep (h : ℝ) :
    velocityVerletStep M gradU h =
      hmcSplittingStep M gradU SeparableSplitting.leapfrogKDKWeights h := by
  have hnil : hmcSplittingStep M gradU [] h = id := by ext z <;> rfl
  rw [velocityVerletStep_def, SeparableSplitting.leapfrogKDKWeights_def, hmcSplittingStep_cons,
    hmcSplittingStep_cons, hmcSplittingStep_cons, hnil, Function.id_comp]; dsimp only
  rw [one_mul, show (1 / 2 : ℝ) * h = h / 2 by ring, Function.comp_assoc]
/-- `positionVerletStep` equals `hmcSplittingStep` with `SeparableSplitting.leapfrogDKDWeights`. -/
theorem positionVerletStep_eq_hmcSplittingStep (h : ℝ) :
    positionVerletStep M gradU h =
      hmcSplittingStep M gradU SeparableSplitting.leapfrogDKDWeights h := by
  have hnil : hmcSplittingStep M gradU [] h = id := by ext z <;> rfl
  rw [positionVerletStep_def, SeparableSplitting.leapfrogDKDWeights_def, hmcSplittingStep_cons,
    hmcSplittingStep_cons, hmcSplittingStep_cons, hnil, Function.id_comp]; dsimp only
  rw [one_mul, show (1 / 2 : ℝ) * h = h / 2 by ring, Function.comp_assoc]
end StepDefs

private noncomputable def phaseSwapCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E)

private lemma isSymplecticFDerivAt_conj_swap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Φ : E × E → E × E} {z : E × E}
    (hΦ : SeparableSplitting.IsSymplecticFDerivAt Φ z.swap) :
    SeparableSplitting.IsSymplecticFDerivAt (fun w ↦ (Φ w.swap).swap) z := by
  rcases hΦ with ⟨L, hL, hsym⟩
  have hswap : ∀ w : E × E, HasFDerivAt (Prod.swap : E × E → E × E) (phaseSwapCLM E) w :=
    fun _ ↦ hasFDerivAt_snd.prodMk hasFDerivAt_fst
  refine ⟨(phaseSwapCLM E).comp (L.comp (phaseSwapCLM E)),
    by simpa [Function.comp_def] using (hswap (Φ z.swap)).comp z (hL.comp z (hswap z)),
    fun u v ↦ ?_⟩
  have hform : ∀ a b : E × E,
      SeparableSplitting.pairingSymplecticForm (phaseSwapCLM E a) (phaseSwapCLM E b) =
        -SeparableSplitting.pairingSymplecticForm a b := fun a b ↦ by
    simp only [SeparableSplitting.pairingSymplecticForm_apply, phaseSwapCLM,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
    rw [real_inner_comm a.2 b.1, real_inner_comm b.2 a.1]; ring
  simp only [ContinuousLinearMap.comp_apply]; rw [hform, hsym, hform, neg_neg]

/-- Every multi-stage HMC splitting step is Fréchet symplectic everywhere whenever `M` is
symmetric and `gradU` has everywhere symmetric Fréchet derivative. -/
theorem isSymplecticFDerivAt_hmcSplittingStep {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {gradU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hgradU : ∀ θ : EuclideanSpace ℝ ι, ∃ L_U : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      HasFDerivAt gradU L_U θ ∧ ∀ u v, ⟪L_U u, v⟫_ℝ = ⟪u, L_U v⟫_ℝ)
    (stages : List (ℝ ⊕ ℝ)) (h : ℝ) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    SeparableSplitting.IsSymplecticFDerivAt (hmcSplittingStep M gradU stages h) z := by
  rw [show hmcSplittingStep M gradU stages h = fun w ↦ (SeparableSplitting.splittingStep
      (fun p ↦ M⁻¹.toEuclideanLin p) (fun θ ↦ -gradU θ) stages h w.swap).swap from
    funext (hmcSplittingStep_def M gradU stages h)]
  refine isSymplecticFDerivAt_conj_swap
    (SeparableSplitting.isSymplecticFDerivAt_splittingStep ?_ ?_ stages h z.swap)
  · exact fun _ ↦ ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).hasFDerivAt, fun u v ↦ by
        simpa [Matrix.toEuclideanCLM_apply] using
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr (by simpa using Matrix.IsSymm.inv hM)) u v⟩
  · intro θ; obtain ⟨L_U, hLU, hsymU⟩ := hgradU θ
    exact ⟨-L_U, hLU.neg, fun u v ↦ by simp only [neg_apply, inner_neg_left, inner_neg_right,
      hsymU u v]⟩

/-- Time-reversal conjugation $\mathcal{F} \circ \Psi_h \circ \mathcal{F} = \Psi_{-h}$. -/
theorem momentumFlip_comp_hmcSplittingStep_comp_momentumFlip (M : Matrix ι ι ℝ)
    (gradU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (stages : List (ℝ ⊕ ℝ)) (h : ℝ) :
    ProbabilityTheory.momentumFlip ∘ hmcSplittingStep M gradU stages h ∘
      ProbabilityTheory.momentumFlip = hmcSplittingStep M gradU stages (-h) := by
  induction stages with
  | nil => ext ⟨θ, p⟩ <;> simp [hmcSplittingStep_def, ProbabilityTheory.momentumFlip_def]
  | cons st rest ih =>
    have hst : ProbabilityTheory.momentumFlip ∘
        (match st with
         | Sum.inl c => ProbabilityTheory.positionDrift M (c * h)
         | Sum.inr d => ProbabilityTheory.momentumKick gradU (d * h)) ∘
        ProbabilityTheory.momentumFlip =
        (match st with
         | Sum.inl c => ProbabilityTheory.positionDrift M (c * (-h))
         | Sum.inr d => ProbabilityTheory.momentumKick gradU (d * (-h))) := by
      rcases st with c | d <;> ext ⟨θ, p⟩ <;>
        simp [ProbabilityTheory.momentumFlip_def, ProbabilityTheory.positionDrift_def,
          ProbabilityTheory.momentumKick_def, mul_neg, neg_smul, sub_eq_add_neg, add_comm]
    rw [hmcSplittingStep_cons, hmcSplittingStep_cons, ← ih, ← hst]
    funext z; simp [Function.comp_apply]

/-- Opposite-step cancellation $\Psi_{-h}(\Psi_h(z)) = z$ for any palindromic HMC scheme. -/
theorem hmcSplittingStep_neg_self {stages : List (ℝ ⊕ ℝ)}
    (hsym : SeparableSplitting.IsTimeSymmetricWeights stages) (M : Matrix ι ι ℝ)
    (gradU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    hmcSplittingStep M gradU stages (-h) (hmcSplittingStep M gradU stages h z) = z := by
  simp only [hmcSplittingStep_def, Prod.swap_swap, hsym.splittingStep_neg_self]
/-- Reversibility: $\Psi_h \circ \mathcal{F}$ is an involution for every palindromic scheme. -/
theorem hmcSplittingStep_comp_momentumFlip_involutive {stages : List (ℝ ⊕ ℝ)}
    (hsym : SeparableSplitting.IsTimeSymmetricWeights stages)
    (M : Matrix ι ι ℝ) (gradU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : ℝ) :
    Function.Involutive (hmcSplittingStep M gradU stages h ∘ ProbabilityTheory.momentumFlip) :=
  fun z ↦ by
    have hs := congr_fun (momentumFlip_comp_hmcSplittingStep_comp_momentumFlip M gradU stages h) z
    simp only [Function.comp_apply] at hs ⊢; rw [hs]
    simpa using hmcSplittingStep_neg_self hsym M gradU (-h) z
/-- Trajectory conjugation $\mathcal{F} \circ \Psi_h^L \circ \mathcal{F} = \Psi_{-h}^L$. -/
theorem momentumFlip_comp_hmcSplittingTrajectory_comp_momentumFlip (M : Matrix ι ι ℝ)
    (gradU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (stages : List (ℝ ⊕ ℝ)) (h : ℝ) (L : ℕ) :
    ProbabilityTheory.momentumFlip ∘ hmcSplittingTrajectory M gradU stages h L ∘
      ProbabilityTheory.momentumFlip = hmcSplittingTrajectory M gradU stages (-h) L := by
  funext z; simp only [Function.comp_apply, hmcSplittingTrajectory_def]
  induction L generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simpa [Function.comp_apply] using congr_fun
      (momentumFlip_comp_hmcSplittingStep_comp_momentumFlip M gradU stages h)
      (ProbabilityTheory.momentumFlip
        ((hmcSplittingStep M gradU stages h)^[n] (ProbabilityTheory.momentumFlip z)))
/-- `flippedHMCSplitting` is an involution on phase space for any palindromic scheme. -/
theorem flippedHMCSplitting_involutive {stages : List (ℝ ⊕ ℝ)}
    (hsym : SeparableSplitting.IsTimeSymmetricWeights stages)
    (M : Matrix ι ι ℝ) (gradU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : ℝ) (L : ℕ) :
    Function.Involutive (flippedHMCSplitting M gradU stages h L) := fun z ↦ by
  have hconj := congr_fun
    (momentumFlip_comp_hmcSplittingTrajectory_comp_momentumFlip M gradU stages h L)
    (hmcSplittingTrajectory M gradU stages h L z)
  simp only [flippedHMCSplitting_def, Function.comp_apply] at hconj ⊢
  rw [hconj, hmcSplittingTrajectory_def, hmcSplittingTrajectory_def]; clear hconj
  induction L generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hmcSplittingStep_neg_self hsym]
    exact ih z

section VolumePreservation
variable (M : Matrix ι ι ℝ) {gradU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  (hg : Measurable gradU) (stages : List (ℝ ⊕ ℝ)) (h : ℝ)
include hg

/-- Every multi-stage HMC splitting step preserves product Lebesgue measure `volume.prod volume`. -/
theorem measurePreserving_hmcSplittingStep :
    MeasurePreserving (hmcSplittingStep M gradU stages h)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) := by
  induction stages with
  | nil => rw [show hmcSplittingStep M gradU [] h = id by ext z <;> rfl]; exact .id _
  | cons st rest ih =>
    rw [hmcSplittingStep_cons]; refine ih.comp ?_
    rcases st with c | d
    · exact ProbabilityTheory.measurePreserving_positionDrift M (c * h)
    · exact ProbabilityTheory.measurePreserving_momentumKick hg (d * h)
/-- Every $L$-step trajectory `hmcSplittingTrajectory` preserves `volume.prod volume`. -/
theorem measurePreserving_hmcSplittingTrajectory (L : ℕ) :
    MeasurePreserving (hmcSplittingTrajectory M gradU stages h L)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) :=
  (measurePreserving_hmcSplittingStep M hg stages h).iterate L
/-- Every momentum-flipped trajectory `flippedHMCSplitting` preserves `volume.prod volume`. -/
theorem measurePreserving_flippedHMCSplitting (L : ℕ) :
    MeasurePreserving (flippedHMCSplitting M gradU stages h L)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) :=
  ProbabilityTheory.measurePreserving_momentumFlip.comp
    (measurePreserving_hmcSplittingTrajectory M hg stages h L)
end VolumePreservation

private lemma measurable_hmcKineticEnergy (M : Matrix ι ι ℝ) :
    Measurable (fun p : EuclideanSpace ℝ ι ↦ ProbabilityTheory.hmcKineticEnergy M p) := by
  rw [funext (ProbabilityTheory.hmcKineticEnergy_def M)]
  exact (continuous_const.mul
    (continuous_id.inner M⁻¹.toEuclideanLin.continuous_of_finiteDimensional)).measurable

/-- Exact invariance of `hmcBoltzmannDensity M U` under the Metropolis kernel driven by any
palindromic multi-stage splitting integrator. -/
theorem invariant_involutionMetropolisKernel_hmcSplitting {stages : List (ℝ ⊕ ℝ)}
    (hsym : SeparableSplitting.IsTimeSymmetricWeights stages)
    (M : Matrix ι ι ℝ) {U : EuclideanSpace ℝ ι → ℝ} (hU : Measurable U)
    {gradU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable gradU) (h : ℝ) (L : ℕ) :
    (ProbabilityTheory.involutionMetropolisKernel
      (flippedHMCSplitting M gradU stages h L) (hmcBoltzmannDensity M U)).Invariant
      (((volume : Measure (EuclideanSpace ℝ ι)).prod volume).withDensity
        (hmcBoltzmannDensity M U)) := by
  refine ProbabilityTheory.invariant_involutionMetropolisKernel
    (measurePreserving_flippedHMCSplitting M hg stages h L)
    (flippedHMCSplitting_involutive hsym M gradU h L) ?_ (fun _ ↦ ENNReal.ofReal_ne_top)
  rw [funext (hmcBoltzmannDensity_apply M U)]
  exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hU.comp measurable_fst).neg)).mul
    (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_hmcKineticEnergy M).comp measurable_snd).neg))

/-- Exact invariance of the marginal position target `volume.withDensity πΘ` under the
momentum-refreshment HMC kernel using any palindromic multi-stage splitting integrator. -/
theorem invariant_marginalAuxKernel_hmcSplitting {stages : List (ℝ ⊕ ℝ)}
    (hsym : SeparableSplitting.IsTimeSymmetricWeights stages)
    (M : Matrix ι ι ℝ) {U : EuclideanSpace ℝ ι → ℝ} (hU : Measurable U)
    {gradU : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable gradU)
    [IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
      (fun p ↦ ENNReal.ofReal (Real.exp (-ProbabilityTheory.hmcKineticEnergy M p))))]
    (h : ℝ) (L : ℕ) :
    (ProbabilityTheory.marginalAuxKernel ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
        (fun p ↦ ENNReal.ofReal (Real.exp (-ProbabilityTheory.hmcKineticEnergy M p))))
      (ProbabilityTheory.involutionMetropolisKernel
        (flippedHMCSplitting M gradU stages h L) (hmcBoltzmannDensity M U))).Invariant
      ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
        (fun θ ↦ ENNReal.ofReal (Real.exp (-U θ)))) := by
  let πΘ : EuclideanSpace ℝ ι → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (Real.exp (-U θ))
  let πP : EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (Real.exp (-ProbabilityTheory.hmcKineticEnergy M p))
  have hπΘ : Measurable πΘ := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hU.neg)
  have hπP : Measurable πP :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_hmcKineticEnergy M).neg)
  rw [show hmcBoltzmannDensity M U = fun z ↦ πΘ z.1 * πP z.2 from
    funext (hmcBoltzmannDensity_apply M U)]
  have hπ_prod : Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ πΘ z.1 * πP z.2) :=
    (hπΘ.comp measurable_fst).mul (hπP.comp measurable_snd)
  let _inst := ProbabilityTheory.isMarkovKernel_involutionMetropolisKernel
    (measurePreserving_flippedHMCSplitting M hg stages h L).measurable hπ_prod
  exact ProbabilityTheory.invariant_marginalAuxKernel_withDensity hπΘ hπP
    (ProbabilityTheory.isReversible_involutionMetropolisKernel
      (measurePreserving_flippedHMCSplitting M hg stages h L)
      (flippedHMCSplitting_involutive hsym M gradU h L)
      hπ_prod (fun _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
end HMCSplittingDynamics

/-! ### 4. FSAL Gradient-Evaluation Accounting and Computational Cost Fairness -/

section FSALAndCostFairness
private def fsalFuseKickBounded (b₁ : ℝ) (mid : List (ℝ ⊕ ℝ)) (b₂ : ℝ) : ℕ → List (ℝ ⊕ ℝ)
  | 0 => []
  | 1 => Sum.inr b₁ :: mid ++ [Sum.inr b₂]
  | n + 2 =>
    (fsalFuseKickBounded b₁ mid b₂ (n + 1)).dropLast ++ (Sum.inr (b₂ + b₁) :: mid ++ [Sum.inr b₂])

/-- First-Same-As-Last (FSAL) fusion of `L` consecutive steps of a stage list `stages`. -/
def fsalFuseSteps (stages : List (ℝ ⊕ ℝ)) (L : ℕ) : List (ℝ ⊕ ℝ) :=
  match stages, (stages.drop 1).reverse with
  | Sum.inr b₁ :: _, Sum.inr b₂ :: midRev => fsalFuseKickBounded b₁ midRev.reverse b₂ L
  | _, _ => (List.replicate L stages).flatten
/-- Definitional unfolding of `fsalFuseSteps`. -/
theorem fsalFuseSteps_def (stages : List (ℝ ⊕ ℝ)) (L : ℕ) :
    fsalFuseSteps stages L =
      match stages, (stages.drop 1).reverse with
      | Sum.inr b₁ :: _, Sum.inr b₂ :: midRev =>
        match L with
        | 0 => []
        | 1 => Sum.inr b₁ :: midRev.reverse ++ [Sum.inr b₂]
        | n + 2 => (fsalFuseSteps stages (n + 1)).dropLast ++
            (Sum.inr (b₂ + b₁) :: midRev.reverse ++ [Sum.inr b₂])
      | _, _ => (List.replicate L stages).flatten := by
  rcases stages with _ | ⟨c | b₁, rest⟩ <;> try rfl
  simp only [fsalFuseSteps, List.drop_succ_cons, List.drop_zero]
  rcases rest.reverse with _ | ⟨c | b₂, midRev⟩ <;> try rfl
  rcases L with _ | _ | n <;> rfl

private lemma fsalFuseKickBounded_dropLast_append (b₁ : ℝ) (mid : List (ℝ ⊕ ℝ)) (b₂ : ℝ) :
    ∀ n : ℕ, (fsalFuseKickBounded b₁ mid b₂ (n + 1)).dropLast ++ [Sum.inr b₂] =
      fsalFuseKickBounded b₁ mid b₂ (n + 1)
  | 0 => by
    rw [show fsalFuseKickBounded b₁ mid b₂ 1 = (Sum.inr b₁ :: mid) ++ [Sum.inr b₂] from rfl,
      List.dropLast_concat]
  | n + 1 => by
    rw [show fsalFuseKickBounded b₁ mid b₂ (n + 2) =
      ((fsalFuseKickBounded b₁ mid b₂ (n + 1)).dropLast ++ (Sum.inr (b₂ + b₁) :: mid)) ++
        [Sum.inr b₂] by simp [fsalFuseKickBounded], List.dropLast_concat]

private lemma splittingStep_fsalFuseKickBounded {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P)
    (b₁ : ℝ) (mid : List (ℝ ⊕ ℝ)) (b₂ : ℝ) (L : ℕ) (h : ℝ) (z : P × Q) :
    SeparableSplitting.splittingStep drift kick (fsalFuseKickBounded b₁ mid b₂ L) h z =
      (SeparableSplitting.splittingStep drift kick
        (Sum.inr b₁ :: mid ++ [Sum.inr b₂]) h)^[L] z := by
  induction L with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | n; · rfl
    rw [Function.iterate_succ_apply', ← ih, show fsalFuseKickBounded b₁ mid b₂ (n + 2) =
      (fsalFuseKickBounded b₁ mid b₂ (n + 1)).dropLast ++
        (Sum.inr (b₂ + b₁) :: (mid ++ [Sum.inr b₂])) by simp [fsalFuseKickBounded],
      SeparableSplitting.splittingStep_append]
    conv_rhs =>
      rw [show Sum.inr b₁ :: mid ++ [Sum.inr b₂] = [Sum.inr b₁] ++ (mid ++ [Sum.inr b₂]) from rfl,
        SeparableSplitting.splittingStep_append, ← fsalFuseKickBounded_dropLast_append b₁ mid b₂ n,
        SeparableSplitting.splittingStep_append]
    simp only [SeparableSplitting.splittingStep_cons, SeparableSplitting.splittingStep_nil,
      SeparableSplitting.elemStage_inr, SeparableSplitting.splittingStep_append]
    congr 2; rw [SeparableSplitting.kickStep_kickStep, add_mul, add_comm (b₂ * h) (b₁ * h)]

private lemma splittingStep_replicate_flatten {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P)
    (stages : List (ℝ ⊕ ℝ)) (L : ℕ) (h : ℝ) (z : P × Q) :
    SeparableSplitting.splittingStep drift kick (List.replicate L stages).flatten h z =
      (SeparableSplitting.splittingStep drift kick stages h)^[L] z := by
  induction L generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, List.replicate_succ, List.flatten_cons,
      SeparableSplitting.splittingStep_append, ih]

/-- FSAL-fused stages compute the exact same trajectory as `L` un-fused steps of `stages`. -/
theorem splittingStep_fsalFuseSteps {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module ℝ P] [Module ℝ Q] (drift : P → Q) (kick : Q → P)
    (stages : List (ℝ ⊕ ℝ)) (L : ℕ) (h : ℝ) (z : P × Q) :
    SeparableSplitting.splittingStep drift kick (fsalFuseSteps stages L) h z =
      (SeparableSplitting.splittingStep drift kick stages h)^[L] z := by
  rcases stages with _ | ⟨c | b₁, rest⟩
  · exact splittingStep_replicate_flatten drift kick [] L h z
  · exact splittingStep_replicate_flatten drift kick (Sum.inl c :: rest) L h z
  · rcases hrev : rest.reverse with _ | ⟨c | b₂, midRev⟩
    · simp only [fsalFuseSteps, List.drop_succ_cons, List.drop_zero, hrev]
      exact splittingStep_replicate_flatten drift kick (Sum.inr b₁ :: rest) L h z
    · simp only [fsalFuseSteps, List.drop_succ_cons, List.drop_zero, hrev]
      exact splittingStep_replicate_flatten drift kick (Sum.inr b₁ :: rest) L h z
    · have hrest : rest = midRev.reverse ++ [Sum.inr b₂] := by
        simpa using congr_arg List.reverse hrev
      simp only [fsalFuseSteps, List.drop_succ_cons, List.drop_zero, hrev]
      rw [hrest]; exact splittingStep_fsalFuseKickBounded drift kick b₁ midRev.reverse b₂ L h z

private lemma kickCount_fsalFuseKickBounded (b₁ : ℝ) (mid : List (ℝ ⊕ ℝ)) (b₂ : ℝ) :
    ∀ {L : ℕ}, 1 ≤ L → SeparableSplitting.kickCount (fsalFuseKickBounded b₁ mid b₂ L) =
      (SeparableSplitting.kickCount mid + 1) * L + 1
  | 0, hL => by omega
  | 1, _ => by simp only [fsalFuseKickBounded, SeparableSplitting.kickCount_cons_inr,
      SeparableSplitting.kickCount_append, SeparableSplitting.kickCount_nil]; omega
  | n + 2, _ => by
    have ih := kickCount_fsalFuseKickBounded b₁ mid b₂ (L := n + 1) (by omega)
    have h1 := congr_arg SeparableSplitting.kickCount
      (fsalFuseKickBounded_dropLast_append b₁ mid b₂ n)
    simp only [SeparableSplitting.kickCount_append, SeparableSplitting.kickCount_cons_inr,
      SeparableSplitting.kickCount_nil] at h1
    rw [fsalFuseKickBounded, SeparableSplitting.kickCount_append,
      show SeparableSplitting.kickCount ((fsalFuseKickBounded b₁ mid b₂ (n + 1)).dropLast) =
        (SeparableSplitting.kickCount mid + 1) * (n + 1) by omega]
    simp only [SeparableSplitting.kickCount_cons_inr, SeparableSplitting.kickCount_append,
      SeparableSplitting.kickCount_nil]; ring

/-- Exact FSAL kick count `k * L + 1` for `L ≥ 1` steps of any kick-bounded scheme
`Sum.inr b₁ :: mid ++ [Sum.inr b₂]` with `k + 1` kicks per step. -/
theorem kickCount_fsalFuseSteps {k : ℕ} (b₁ b₂ : ℝ) (mid : List (ℝ ⊕ ℝ))
    (hkick : SeparableSplitting.kickCount (Sum.inr b₁ :: mid ++ [Sum.inr b₂]) = k + 1)
    {L : ℕ} (hL : 1 ≤ L) :
    SeparableSplitting.kickCount (fsalFuseSteps (Sum.inr b₁ :: mid ++ [Sum.inr b₂]) L) =
      k * L + 1 := by
  have hk_mid : SeparableSplitting.kickCount mid + 1 = k := by
    simp only [SeparableSplitting.kickCount_cons_inr, SeparableSplitting.kickCount_append,
      SeparableSplitting.kickCount_nil] at hkick; omega
  have hrev : (mid ++ [Sum.inr b₂]).reverse = Sum.inr b₂ :: mid.reverse := by simp
  simp only [fsalFuseSteps, List.cons_append, List.drop_succ_cons, List.drop_zero, hrev,
    List.reverse_reverse]
  rw [kickCount_fsalFuseKickBounded b₁ mid b₂ hL, hk_mid]

private lemma sbabStages_sandwich {R : Type*} (b₀ : R) (bMid aAll : List R)
    (hlen : aAll.length = bMid.length + 1) :
    SeparableSplitting.sbabStages ((b₀ :: bMid) ++ [b₀]) aAll =
      Sum.inr b₀ :: SeparableSplitting.sabaStages aAll bMid ++ [Sum.inr b₀] := by
  rcases aAll with _ | ⟨a₀, as⟩; · simp at hlen
  simp only [List.cons_append, SeparableSplitting.sbabStages_cons_cons, List.cons.injEq, true_and]
  have hlen' : as.length = bMid.length := by simp at hlen; omega
  clear hlen; induction bMid generalizing a₀ as with
  | nil => rcases as with _ | _ <;> [rfl; simp at hlen']
  | cons bm bms ih =>
    rcases as with _ | ⟨x, xs⟩; · simp at hlen'
    simp only [List.cons_append, SeparableSplitting.sbabStages_cons_cons,
      SeparableSplitting.sabaStages_cons_cons, List.cons.injEq, true_and]
    exact ih x xs (by simp at hlen'; omega)

/-- FSAL kick count for `L ≥ 1` steps of an even $k = 2 k'$ ($1 \le k'$) palindromic scheme. -/
theorem kickCount_fsalFuseSteps_palindromicEvenWeights {k' L : ℕ} (hk : 1 ≤ k') (hL : 1 ≤ L)
    (b : Fin (k' + 1) → ℝ) (a : Fin k' → ℝ) :
    SeparableSplitting.kickCount (fsalFuseSteps (palindromicEvenWeights b a) L) =
      (2 * k') * L + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
  let bHalf' := List.ofFn (fun i : Fin m ↦ b i.succ.castSucc)
  let bMid := bHalf' ++ [b (Fin.last (m + 1))] ++ bHalf'.reverse
  let aAll := List.ofFn a ++ (List.ofFn a).reverse
  have heq : palindromicEvenWeights b a =
      Sum.inr (b 0) :: SeparableSplitting.sabaStages aAll bMid ++ [Sum.inr (b 0)] := by
    rw [palindromicEvenWeights_def]; dsimp only
    rw [show (List.ofFn (fun i : Fin (m + 1) ↦ b i.castSucc)) ++ [b (Fin.last (m + 1))] ++
      (List.ofFn (fun i : Fin (m + 1) ↦ b i.castSucc)).reverse = (b 0 :: bMid) ++ [b 0] by
      simp [bMid, bHalf', List.ofFn_succ, List.append_assoc]]
    exact sbabStages_sandwich (b 0) bMid aAll (by simp [aAll, bMid, bHalf'])
  have hcnt := kickCount_palindromicEvenWeights b a; rw [heq] at hcnt ⊢
  exact kickCount_fsalFuseSteps (b 0) (b 0) (SeparableSplitting.sabaStages aAll bMid) hcnt hL
/-- FSAL kick count for `L ≥ 1` steps of an odd $k = 2 k' - 1$ ($1 \le k'$) palindromic scheme. -/
theorem kickCount_fsalFuseSteps_palindromicOddWeights {k' L : ℕ} (hk : 1 ≤ k') (hL : 1 ≤ L)
    (b a : Fin k' → ℝ) :
    SeparableSplitting.kickCount (fsalFuseSteps (palindromicOddWeights b a) L) =
      (2 * k' - 1) * L + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
  let bHalf := List.ofFn (fun i : Fin m ↦ b i.succ); let bMid := bHalf ++ bHalf.reverse
  let aHalf := List.ofFn (fun j : Fin m ↦ a j.castSucc)
  let aAll := aHalf ++ [a (Fin.last m)] ++ aHalf.reverse
  have heq : palindromicOddWeights b a =
      Sum.inr (b 0) :: SeparableSplitting.sabaStages aAll bMid ++ [Sum.inr (b 0)] := by
    rw [palindromicOddWeights_succ_def]; dsimp only
    rw [show List.ofFn b ++ (List.ofFn b).reverse = (b 0 :: bMid) ++ [b 0] by
      simp [bMid, bHalf, List.ofFn_succ, List.append_assoc]]
    exact sbabStages_sandwich (b 0) bMid aAll (by simp [aAll, aHalf, bMid, bHalf]; omega)
  have hcnt : SeparableSplitting.kickCount (palindromicOddWeights b a) =
      (2 * (m + 1) - 1) + 1 := by rw [kickCount_palindromicOddWeights]; omega
  rw [heq] at hcnt ⊢
  exact kickCount_fsalFuseSteps (b 0) (b 0) (SeparableSplitting.sabaStages aAll bMid) hcnt hL
/-- Cost-fairness integration-span identity: $L$ steps of size $k h$ equal $k L$ steps of $h$. -/
theorem trajectoryLength_cost_normalized (k L : ℕ) (h : ℝ) :
    (L : ℝ) * ((k : ℝ) * h) = ((k * L : ℕ) : ℝ) * h := by push_cast; ring
/-- Cost-fair comparison of $k$-stage ($L = \hat{L} / k$, $k h$) vs 1-stage ($\hat{L}$, $h$). -/
theorem fsal_cost_fair_comparison {k Lhat : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ Lhat) (hLhat : 1 ≤ Lhat)
    (h : ℝ) : let L := Lhat / k
    1 ≤ L ∧ (L : ℝ) * ((k : ℝ) * h) = (Lhat : ℝ) * h ∧ k * L + 1 = Lhat + 1 := by
  have hmul := Nat.mul_div_cancel' hdvd
  exact ⟨Nat.div_pos (Nat.le_of_dvd hLhat hdvd) hk,
    by rw [trajectoryLength_cost_normalized, hmul], by omega⟩
end FSALAndCostFairness

end Papers.arxiv_2307_02096
