module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Energy-Conserving Neural Network for Turbulence Closure Modeling",
   arXiv:2301.13770, https://arxiv.org/abs/2301.13770. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13770.DiscreteFiltering
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots

import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Linear SGS Variable Compression, State Reduction Jacobian, and SVD/POD Optimality

Formalizes Section 3.2 and Appendix C of van Gastelen, Edeling, and Sanderse
(`arXiv:2301.13770`) under
standard Lean axioms.

## Main declarations

- Local linear SGS compression and state reduction: `subcellExtract`,
  `filterMatrix_uniformOwner_mulVec_sq`, `sgsCompressionVec`, `sgsCompressionMatrix`,
  `sgsCompressionMatrix_mulVec`, `stateReductionMatrix`, `stateReductionMatrix_mulVec`,
  `hasFDerivAt_stateReduction`, `hasDerivAt_stateReduction`, `hasDerivAt_stateReduction_forcing`.
- Energy compression loss and projection equivalence: `sgsEnergyLoss`, `sgsProjectionLoss`,
  `sgsEnergyLoss_eq_sgsProjectionLoss`, `sgsSnapshotEnsemble`, `sgsSnapshotMatrix`,
  `sgsEnergyLoss_sgsSnapshotEnsemble`.
- Global rank-1 SVD and Sirovich POD optimality: `firstLeftSingular`,
  `dotProduct_firstLeftSingular_self`, `sgsProjectionLoss_firstLeftSingular_eq`,
  `sgsProjectionLoss_firstLeftSingular_le`, `sgsEnergyLoss_firstLeftSingular_le`,
  `exists_sgsEnergyLoss_minimizer`, `sgsProjectionLoss_eq_podResidual`,
  `dotProduct_snapshotPodMode_self`, `sgsProjectionLoss_snapshotPodMode_le`,
  `sgsEnergyLoss_snapshotPodMode_le`.

## Source correspondence

- `sections/framework.tex`:
  - : `filterMatrix_uniformOwner_mulVec_sq`.
  - : `subcellExtract`, `sgsCompressionVec`, `sgsCompressionMatrix`,
    `sgsCompressionMatrix_mulVec`.
  - State reduction `a = T u` and linear Jacobian `da/dt = T du/dt`: `stateReductionMatrix`,
    `stateReductionMatrix_mulVec`, `hasFDerivAt_stateReduction`, `hasDerivAt_stateReduction`,
    `hasDerivAt_stateReduction_forcing`.
- `appendices/SGS_compression.tex`:
  - : `sgsEnergyLoss`, `sgsProjectionLoss`, `sgsEnergyLoss_eq_sgsProjectionLoss`,
    `sgsSnapshotEnsemble`, `sgsEnergyLoss_sgsSnapshotEnsemble`.
  - SVD / POD rank-1 optimality (`X_μ = U_μ Σ_μ V_μᵀ`, `t̂ = (U_μ)_{:,0}`):
    `firstLeftSingular`, `dotProduct_firstLeftSingular_self`,
    `sgsProjectionLoss_firstLeftSingular_le`, `sgsEnergyLoss_firstLeftSingular_le`,
    `sgsProjectionLoss_eq_podResidual`, `sgsProjectionLoss_snapshotPodMode_le`,
    `sgsEnergyLoss_snapshotPodMode_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2301_13770

/-! ### Local Linear SGS Compression and State Reduction -/

section LocalCompression

/-- Extract the coarse-cell subgrid block `μ_i ∈ ℝ^J` from a fine-grid SGS vector
`u' ∈ ℝ^{I * J}` on a uniform subdivided grid. -/
def subcellExtract (I J : ℕ) (u' : Fin (I * J) → ℝ) (i : Fin I) (j : Fin J) : ℝ :=
  u' (finProdFinEquiv (i, j))

lemma subcellExtract_def (I J : ℕ) (u' : Fin (I * J) → ℝ) (i : Fin I) :
    subcellExtract I J u' i = fun j ↦ u' (finProdFinEquiv (i, j)) := by rfl

@[simp, grind =]
theorem subcellExtract_apply (I J : ℕ) (u' : Fin (I * J) → ℝ) (i : Fin I) (j : Fin J) :
    subcellExtract I J u' i j = u' (finProdFinEquiv (i, j)) := by rfl

/-- On a uniform subdivided grid (`J > 0`, `h ≠ 0`), the exact coarse-grid SGS energy
`(W (u')^2)_i` equals `J⁻¹ * μ_iᵀ μ_i`. -/
theorem filterMatrix_uniformOwner_mulVec_sq (I : ℕ) {J : ℕ} (hJ : 0 < J) {h : ℝ} (hh : h ≠ 0)
    (u' : Fin (I * J) → ℝ) (i : Fin I) :
    (filterMatrix (uniformOwner I J) (fun _ ↦ h) *ᵥ (fun k ↦ u' k ^ 2)) i =
      (1 / (J : ℝ)) * dotProduct (subcellExtract I J u' i) (subcellExtract I J u' i) := by
  rw [filterMatrix_uniformOwner_mulVec I hJ hh, dotProduct, one_div_mul_eq_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [subcellExtract_apply, sq]

/-- Local linear SGS compression `s_i = tᵀ μ_i`. -/
def sgsCompressionVec (I J : ℕ) (tVec : Fin J → ℝ) (u' : Fin (I * J) → ℝ) (i : Fin I) : ℝ :=
  dotProduct tVec (subcellExtract I J u' i)

lemma sgsCompressionVec_def (I J : ℕ) (tVec : Fin J → ℝ) (u' : Fin (I * J) → ℝ) :
    sgsCompressionVec I J tVec u' = fun i ↦ dotProduct tVec (subcellExtract I J u' i) := by rfl

@[simp, grind =]
theorem sgsCompressionVec_apply (I J : ℕ) (tVec : Fin J → ℝ) (u' : Fin (I * J) → ℝ) (i : Fin I) :
    sgsCompressionVec I J tVec u' i = dotProduct tVec (subcellExtract I J u' i) := by rfl

/-- Block-diagonal linear SGS compression operator `T_s ∈ ℝ^{I × (I * J)}` sending `u'` to `s`. -/
def sgsCompressionMatrix (I J : ℕ) (tVec : Fin J → ℝ) : Matrix (Fin I) (Fin (I * J)) ℝ :=
  Matrix.of fun i k ↦
    if (finProdFinEquiv.symm k).1 = i then tVec (finProdFinEquiv.symm k).2 else 0

lemma sgsCompressionMatrix_def (I J : ℕ) (tVec : Fin J → ℝ) :
    sgsCompressionMatrix I J tVec =
      Matrix.of fun i k ↦
        if (finProdFinEquiv.symm k).1 = i then tVec (finProdFinEquiv.symm k).2 else 0 := by rfl

@[simp, grind =]
theorem sgsCompressionMatrix_apply (I J : ℕ) (tVec : Fin J → ℝ) (i : Fin I) (k : Fin (I * J)) :
    sgsCompressionMatrix I J tVec i k =
      if (finProdFinEquiv.symm k).1 = i then tVec (finProdFinEquiv.symm k).2 else 0 := by rfl

/-- Applying `T_s` to the fine SGS content `u'` yields `s_i = tᵀ μ_i`. -/
@[simp, grind =]
theorem sgsCompressionMatrix_mulVec (I J : ℕ) (tVec : Fin J → ℝ) (u' : Fin (I * J) → ℝ) :
    sgsCompressionMatrix I J tVec *ᵥ u' = sgsCompressionVec I J tVec u' := by
  ext i
  rw [Matrix.mulVec, dotProduct, sgsCompressionVec_apply, dotProduct]
  have heq : (∑ k : Fin (I * J), sgsCompressionMatrix I J tVec i k * u' k) =
      ∑ p : Fin I × Fin J,
        (if p.1 = i then tVec p.2 else 0) * u' (finProdFinEquiv p) := by
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ ?_
    simp only [sgsCompressionMatrix_apply, finProdFinEquiv.apply_symm_apply]
  rw [heq, Fintype.sum_prod_type]
  have hinner : ∀ a : Fin I,
      (∑ j : Fin J, (if a = i then tVec j else 0) * u' (finProdFinEquiv (a, j))) =
        if a = i then ∑ j : Fin J, tVec j * u' (finProdFinEquiv (i, j)) else 0 := fun a ↦ by
    by_cases ha : a = i
    · subst ha
      simp
    · simp [ha]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, subcellExtract_apply]

/-- Combined linear state-reduction operator `T = [W; T_s (I - R W)] ∈ ℝ^{(I ⊕ I) × (I * J)}`
mapping a fine field `u` to the reduced state `a = [ū; s]`. -/
noncomputable def stateReductionMatrix (I J : ℕ) (h : ℝ) (tVec : Fin J → ℝ) :
    Matrix (Fin I ⊕ Fin I) (Fin (I * J)) ℝ :=
  Matrix.of
    (Sum.elim
      (fun i ↦ filterMatrix (uniformOwner I J) (fun _ ↦ h) i)
      (fun i ↦
        ((sgsCompressionMatrix I J tVec *
          (1 - reconMatrix (uniformOwner I J) *
            filterMatrix (uniformOwner I J) (fun _ ↦ h)) :
            Matrix (Fin I) (Fin (I * J)) ℝ)) i))

lemma stateReductionMatrix_def (I J : ℕ) (h : ℝ) (tVec : Fin J → ℝ) :
    stateReductionMatrix I J h tVec =
      Matrix.of
        (Sum.elim
          (fun i ↦ filterMatrix (uniformOwner I J) (fun _ ↦ h) i)
          (fun i ↦
            ((sgsCompressionMatrix I J tVec *
              (1 - reconMatrix (uniformOwner I J) *
                filterMatrix (uniformOwner I J) (fun _ ↦ h)) :
                Matrix (Fin I) (Fin (I * J)) ℝ)) i)) := by rfl

theorem stateReductionMatrix_apply_inl (I J : ℕ) (h : ℝ) (tVec : Fin J → ℝ) (i : Fin I)
    (k : Fin (I * J)) :
    stateReductionMatrix I J h tVec (Sum.inl i) k =
      filterMatrix (uniformOwner I J) (fun _ ↦ h) i k := by rfl

theorem stateReductionMatrix_apply_inr (I J : ℕ) (h : ℝ) (tVec : Fin J → ℝ) (i : Fin I)
    (k : Fin (I * J)) :
    stateReductionMatrix I J h tVec (Sum.inr i) k =
      (sgsCompressionMatrix I J tVec *
        (1 - reconMatrix (uniformOwner I J) *
          filterMatrix (uniformOwner I J) (fun _ ↦ h)) :
        Matrix (Fin I) (Fin (I * J)) ℝ) i k := by rfl

/-- Action of the state-reduction matrix `T`: `T u = [W u; T_s u']`. -/
@[simp, grind =]
theorem stateReductionMatrix_mulVec (I J : ℕ) (h : ℝ) (tVec : Fin J → ℝ) (u : Fin (I * J) → ℝ) :
    stateReductionMatrix I J h tVec *ᵥ u =
      Sum.elim
        (filterMatrix (uniformOwner I J) (fun _ ↦ h) *ᵥ u)
        (sgsCompressionVec I J tVec (sgsContent (uniformOwner I J) (fun _ ↦ h) u)) := by
  ext x
  cases x with
  | inl i =>
    simp only [Matrix.mulVec, dotProduct, stateReductionMatrix_apply_inl, Sum.elim_inl]
  | inr i =>
    have hrow : (stateReductionMatrix I J h tVec *ᵥ u) (Sum.inr i) =
        ((sgsCompressionMatrix I J tVec *
          (1 - reconMatrix (uniformOwner I J) *
            filterMatrix (uniformOwner I J) (fun _ ↦ h))) *ᵥ u) i := by
      simp only [Matrix.mulVec, dotProduct, stateReductionMatrix_apply_inr]
    rw [hrow, Sum.elim_inr, ← Matrix.mulVec_mulVec, ← sgsContent_eq_sub_mulVec,
      sgsCompressionMatrix_mulVec]

/-- Because `u ↦ T u` is linear, its Fréchet derivative (Jacobian) at every `u` is the constant
linear map `T`, independent of `u`. -/
theorem hasFDerivAt_stateReduction (I J : ℕ) (h : ℝ) (tVec : Fin J → ℝ) (u : Fin (I * J) → ℝ) :
    HasFDerivAt (fun v ↦ stateReductionMatrix I J h tVec *ᵥ v)
      (Matrix.mulVecLin (stateReductionMatrix I J h tVec)).toContinuousLinearMap u :=
  (Matrix.mulVecLin (stateReductionMatrix I J h tVec)).toContinuousLinearMap.hasFDerivAt

/-- Chain rule for linear state reduction: `d(T u)/dt = T (du/dt)`. -/
theorem hasDerivAt_stateReduction (I J : ℕ) (h : ℝ) (tVec : Fin J → ℝ)
    {u : ℝ → Fin (I * J) → ℝ} {u' : Fin (I * J) → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ stateReductionMatrix I J h tVec *ᵥ u τ)
      (stateReductionMatrix I J h tVec *ᵥ u') t := by
  let L : (Fin (I * J) → ℝ) →L[ℝ] (Fin I ⊕ Fin I → ℝ) :=
    (Matrix.mulVecLin (stateReductionMatrix I J h tVec)).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t hu

/-- Forcing compatibility under linear state reduction: if `du/dt = f_h(u) + F`, then
`da/dt = T f_h(u) + T F`. -/
theorem hasDerivAt_stateReduction_forcing (I J : ℕ) (h : ℝ) (tVec : Fin J → ℝ)
    (f_h : (Fin (I * J) → ℝ) → (Fin (I * J) → ℝ)) (F : Fin (I * J) → ℝ)
    {u : ℝ → Fin (I * J) → ℝ} {t : ℝ} (hu : HasDerivAt u (f_h (u t) + F) t) :
    HasDerivAt (fun τ ↦ stateReductionMatrix I J h tVec *ᵥ u τ)
      (stateReductionMatrix I J h tVec *ᵥ f_h (u t) +
        stateReductionMatrix I J h tVec *ᵥ F) t := by
  rw [← Matrix.mulVec_add]
  exact hasDerivAt_stateReduction I J h tVec hu

end LocalCompression

/-! ### SGS Energy Loss and Projection Equivalence -/

section EnergyLossEquivalence

/-- Energy compression loss `ℒ_s(X_μ; t) = (1 / M) ∑_m |J⁻¹ μ_mᵀ μ_m - (tᵀ μ_m)^2|`. -/
noncomputable def sgsEnergyLoss {M J : ℕ} (X : Fin M → Fin J → ℝ) (tVec : Fin J → ℝ) : ℝ :=
  (1 / (M : ℝ)) *
    ∑ m : Fin M, |(1 / (J : ℝ)) * dotProduct (X m) (X m) - dotProduct tVec (X m) ^ 2|

lemma sgsEnergyLoss_def {M J : ℕ} (X : Fin M → Fin J → ℝ) (tVec : Fin J → ℝ) :
    sgsEnergyLoss X tVec =
      (1 / (M : ℝ)) *
        ∑ m : Fin M, |(1 / (J : ℝ)) * dotProduct (X m) (X m) - dotProduct tVec (X m) ^ 2| := by
  rfl

theorem sgsEnergyLoss_nonneg {M J : ℕ} (X : Fin M → Fin J → ℝ) (tVec : Fin J → ℝ) :
    0 ≤ sgsEnergyLoss X tVec := by
  rw [sgsEnergyLoss_def]
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Rank-1 orthogonal projection loss `(1 / (M * J)) ∑_m ‖(t̂ᵀ μ_m) t̂ - μ_m‖_2^2`. -/
noncomputable def sgsProjectionLoss {M J : ℕ} (X : Fin M → Fin J → ℝ) (tHat : Fin J → ℝ) : ℝ :=
  (1 / ((M * J : ℕ) : ℝ)) *
    ∑ m : Fin M,
      dotProduct ((dotProduct tHat (X m)) • tHat - X m)
        ((dotProduct tHat (X m)) • tHat - X m)

lemma sgsProjectionLoss_def {M J : ℕ} (X : Fin M → Fin J → ℝ) (tHat : Fin J → ℝ) :
    sgsProjectionLoss X tHat =
      (1 / ((M * J : ℕ) : ℝ)) *
        ∑ m : Fin M,
          dotProduct ((dotProduct tHat (X m)) • tHat - X m)
            ((dotProduct tHat (X m)) • tHat - X m) := by rfl

theorem sgsProjectionLoss_nonneg {M J : ℕ} (X : Fin M → Fin J → ℝ) (tHat : Fin J → ℝ) :
    0 ≤ sgsProjectionLoss X tHat := by
  rw [sgsProjectionLoss_def]
  refine mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg (M * J))) ?_
  refine Finset.sum_nonneg fun m _ ↦ ?_
  exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

/-- Cauchy–Schwarz bound for a unit vector `t̂`: `(t̂ᵀ μ)^2 ≤ μᵀ μ`. -/
theorem sq_dotProduct_le_dotProduct_self {J : ℕ} {tHat : Fin J → ℝ}
    (ht : dotProduct tHat tHat = 1) (μ : Fin J → ℝ) :
    dotProduct tHat μ ^ 2 ≤ dotProduct μ μ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J)) tHat μ
  have htSq : ∑ j : Fin J, tHat j ^ 2 = 1 := by
    simpa only [dotProduct, sq] using ht
  have hμSq : ∑ j : Fin J, μ j ^ 2 = dotProduct μ μ := by
    simp only [dotProduct, sq]
  rw [htSq, one_mul, hμSq] at hcs
  simpa only [dotProduct] using hcs

/-- Rank-1 projection residual expansion for a unit vector `t̂`:
`((t̂ᵀ μ) t̂ - μ)ᵀ ((t̂ᵀ μ) t̂ - μ) = μᵀ μ - (t̂ᵀ μ)^2`. -/
theorem dotProduct_projResidual_self {J : ℕ} {tHat : Fin J → ℝ}
    (ht : dotProduct tHat tHat = 1) (μ : Fin J → ℝ) :
    dotProduct ((dotProduct tHat μ) • tHat - μ) ((dotProduct tHat μ) • tHat - μ) =
      dotProduct μ μ - dotProduct tHat μ ^ 2 := by
  set c : ℝ := dotProduct tHat μ
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ht, dotProduct_comm μ tHat]
  change c * (c * 1) - c * c - (c * c - dotProduct μ μ) = dotProduct μ μ - c ^ 2
  ring

/-- Decomposition of `sgsProjectionLoss` into total snapshot energy minus captured rank-1
energy for any unit vector `t̂`. -/
theorem sgsProjectionLoss_eq_sub {M J : ℕ} (X : Fin M → Fin J → ℝ) {tHat : Fin J → ℝ}
    (ht : dotProduct tHat tHat = 1) :
    sgsProjectionLoss X tHat =
      (1 / ((M * J : ℕ) : ℝ)) *
        ((∑ m : Fin M, dotProduct (X m) (X m)) - ∑ m : Fin M, dotProduct tHat (X m) ^ 2) := by
  rw [sgsProjectionLoss_def, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ dotProduct_projResidual_self ht (X m)

/-- Exact equivalence of the SGS energy loss and the rank-1 orthogonal projection loss:
when `J > 0`, `t̂ᵀ t̂ = 1`, and `t = J^{-1/2} t̂`, the absolute values drop via Cauchy–Schwarz and
`ℒ_s(X; t) = (1 / (M * J)) ∑_m ‖(t̂ᵀ μ_m) t̂ - μ_m‖_2^2`. -/
theorem sgsEnergyLoss_eq_sgsProjectionLoss {M J : ℕ} (hJ : 0 < J) (X : Fin M → Fin J → ℝ)
    {tHat tVec : Fin J → ℝ} (ht : dotProduct tHat tHat = 1)
    (htVec : tVec = (1 / Real.sqrt J) • tHat) :
    sgsEnergyLoss X tVec = sgsProjectionLoss X tHat := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hsq : (1 / Real.sqrt (J : ℝ)) ^ 2 = 1 / (J : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hJpos.le]
  have hterm : ∀ m : Fin M,
      |(1 / (J : ℝ)) * dotProduct (X m) (X m) - dotProduct tVec (X m) ^ 2| =
        (1 / (J : ℝ)) *
          dotProduct ((dotProduct tHat (X m)) • tHat - X m)
            ((dotProduct tHat (X m)) • tHat - X m) := fun m ↦ by
    have hdot : dotProduct tVec (X m) ^ 2 = (1 / (J : ℝ)) * dotProduct tHat (X m) ^ 2 := by
      rw [htVec, smul_dotProduct, smul_eq_mul, mul_pow, hsq]
    rw [hdot, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg zero_le_one hJpos.le),
      abs_of_nonneg (sub_nonneg.mpr (sq_dotProduct_le_dotProduct_self ht (X m))),
      dotProduct_projResidual_self ht (X m)]
  rw [sgsEnergyLoss_def, sgsProjectionLoss_def]
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [one_div_mul_one_div, Nat.cast_mul]

/-- Coarse-cell SGS snapshot ensemble `X_μ` (`p * I` snapshots in `ℝ^J`) formed by taking the SGS
content `u'_q = (I - R W) u_q` of `p` DNS snapshots and extracting each coarse-cell block
`μ_i`. -/
noncomputable def sgsSnapshotEnsemble (I J p : ℕ) (h : ℝ)
    (uSnap : Fin p → Fin (I * J) → ℝ) (m : Fin (p * I)) : Fin J → ℝ :=
  subcellExtract I J
    (sgsContent (uniformOwner I J) (fun _ ↦ h) (uSnap (finProdFinEquiv.symm m).1))
    (finProdFinEquiv.symm m).2

lemma sgsSnapshotEnsemble_def (I J p : ℕ) (h : ℝ) (uSnap : Fin p → Fin (I * J) → ℝ)
    (m : Fin (p * I)) :
    sgsSnapshotEnsemble I J p h uSnap m =
      subcellExtract I J
        (sgsContent (uniformOwner I J) (fun _ ↦ h) (uSnap (finProdFinEquiv.symm m).1))
        (finProdFinEquiv.symm m).2 := by rfl

/-- Matrix form `X_μ ∈ ℝ^{J × (p * I)}` whose columns are the coarse-cell SGS blocks
`sgsSnapshotEnsemble I J p h uSnap m`. -/
noncomputable def sgsSnapshotMatrix (I J p : ℕ) (h : ℝ)
    (uSnap : Fin p → Fin (I * J) → ℝ) : Matrix (Fin J) (Fin (p * I)) ℝ :=
  Matrix.of fun j m ↦ sgsSnapshotEnsemble I J p h uSnap m j

lemma sgsSnapshotMatrix_def (I J p : ℕ) (h : ℝ) (uSnap : Fin p → Fin (I * J) → ℝ) :
    sgsSnapshotMatrix I J p h uSnap =
      Matrix.of fun j m ↦ sgsSnapshotEnsemble I J p h uSnap m j := by rfl

@[simp, grind =]
theorem sgsSnapshotMatrix_apply (I J p : ℕ) (h : ℝ) (uSnap : Fin p → Fin (I * J) → ℝ)
    (j : Fin J) (m : Fin (p * I)) :
    sgsSnapshotMatrix I J p h uSnap j m = sgsSnapshotEnsemble I J p h uSnap m j := by rfl

/-- On the reshaped DNS snapshot ensemble `X_μ`, `sgsEnergyLoss` measures the mean absolute error
between the exact coarse SGS energy `(W (u')^2)_i` and the squared compressed variable
`(T_s u')_i^2`. -/
theorem sgsEnergyLoss_sgsSnapshotEnsemble (I : ℕ) {J : ℕ} (hJ : 0 < J) (p : ℕ) {h : ℝ}
    (hh : h ≠ 0) (uSnap : Fin p → Fin (I * J) → ℝ) (tVec : Fin J → ℝ) :
    sgsEnergyLoss (sgsSnapshotEnsemble I J p h uSnap) tVec =
      (1 / ((p * I : ℕ) : ℝ)) *
        ∑ q : Fin p, ∑ i : Fin I,
          |(filterMatrix (uniformOwner I J) (fun _ ↦ h) *ᵥ
              (fun k ↦ sgsContent (uniformOwner I J) (fun _ ↦ h) (uSnap q) k ^ 2)) i -
            (sgsCompressionMatrix I J tVec *ᵥ
              sgsContent (uniformOwner I J) (fun _ ↦ h) (uSnap q)) i ^ 2| := by
  rw [sgsEnergyLoss_def]
  congr 1
  have hsum :
      (∑ m : Fin (p * I),
        |(1 / (J : ℝ)) *
            dotProduct (sgsSnapshotEnsemble I J p h uSnap m)
              (sgsSnapshotEnsemble I J p h uSnap m) -
          dotProduct tVec (sgsSnapshotEnsemble I J p h uSnap m) ^ 2|) =
      ∑ r : Fin p × Fin I,
        |(1 / (J : ℝ)) *
            dotProduct
              (subcellExtract I J
                (sgsContent (uniformOwner I J) (fun _ ↦ h) (uSnap r.1)) r.2)
              (subcellExtract I J
                (sgsContent (uniformOwner I J) (fun _ ↦ h) (uSnap r.1)) r.2) -
          dotProduct tVec
            (subcellExtract I J
              (sgsContent (uniformOwner I J) (fun _ ↦ h) (uSnap r.1)) r.2) ^ 2| := by
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun m ↦ ?_
    simp only [sgsSnapshotEnsemble_def]
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [filterMatrix_uniformOwner_mulVec_sq I hJ hh, sgsCompressionMatrix_mulVec,
    sgsCompressionVec_apply]

end EnergyLossEquivalence

/-! ### Global Rank-1 SVD and POD Optimality -/

section SVDAndPODOptimality

open PaperLib

/-- First left singular vector (column `0` of `D.U`) of a full ordered SVD
`D : Matrix.FullSVD J M`. -/
def firstLeftSingular {J M : ℕ} (hJ : 0 < J) (D : Matrix.FullSVD J M) : Fin J → ℝ :=
  fun j ↦ D.U j ⟨0, hJ⟩

lemma firstLeftSingular_def {J M : ℕ} (hJ : 0 < J) (D : Matrix.FullSVD J M) :
    firstLeftSingular hJ D = fun j ↦ D.U j ⟨0, hJ⟩ := by rfl

@[simp, grind =]
theorem firstLeftSingular_apply {J M : ℕ} (hJ : 0 < J) (D : Matrix.FullSVD J M) (j : Fin J) :
    firstLeftSingular hJ D j = D.U j ⟨0, hJ⟩ := by rfl

/-- The first left singular vector of any full SVD is a unit vector: `u₀ᵀ u₀ = 1`. -/
theorem dotProduct_firstLeftSingular_self {J M : ℕ} (hJ : 0 < J) {D : Matrix.FullSVD J M}
    {Xmat : Matrix (Fin J) (Fin M) ℝ} (hD : D.IsFullSVD Xmat) :
    dotProduct (firstLeftSingular hJ D) (firstLeftSingular hJ D) = 1 := by
  have hU : D.U ∈ Matrix.orthogonalGroup (Fin J) ℝ :=
    ((Matrix.FullSVD.isFullSVD_iff D Xmat).mp hD).1
  have hmul : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin J) ℝ).mp hU
  have hentry := congrArg (fun A : Matrix (Fin J) (Fin J) ℝ ↦ A ⟨0, hJ⟩ ⟨0, hJ⟩) hmul
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, dotProduct,
    firstLeftSingular_apply] using hentry

/-- Captured squared norm along the first left singular vector equals the leading squared
singular value `σ_0^2`. -/
theorem sum_sq_dotProduct_firstLeftSingular {J M : ℕ} (hJ : 0 < J) (hM : 0 < M)
    {Xmat : Matrix (Fin J) (Fin M) ℝ} {D : Matrix.FullSVD J M} (hD : D.IsFullSVD Xmat) :
    ∑ m : Fin M, dotProduct (firstLeftSingular hJ D) (fun j ↦ Xmat j m) ^ 2 =
      D.s ⟨0, Nat.lt_min.2 ⟨hJ, hM⟩⟩ ^ 2 := by
  set k₀ : Fin (min J M) := ⟨0, Nat.lt_min.2 ⟨hJ, hM⟩⟩
  have hComp : D.toThin.IsCompactSVD Xmat :=
    ((Matrix.CompactSVD.isOrderedThinSVD_iff D.toThin Xmat).mp hD.toOrderedThinSVD).1
  have hUcol : (fun j : Fin J ↦ D.toThin.U j k₀) = firstLeftSingular hJ D := by
    ext j
    simp [Matrix.FullSVD.toThin_U, firstLeftSingular_apply, k₀]
  have hXtu : Xmatᵀ *ᵥ firstLeftSingular hJ D = D.s k₀ • (fun m ↦ D.toThin.V m k₀) := by
    rw [← hUcol, ← Matrix.FullSVD.toThin_s]
    exact hComp.transpose_mulVec_col_U k₀
  have hdot : ∀ m : Fin M,
      dotProduct (firstLeftSingular hJ D) (fun j ↦ Xmat j m) =
        (Xmatᵀ *ᵥ firstLeftSingular hJ D) m := fun m ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp_rw [hdot, hXtu, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  have hV : ∑ m : Fin M, D.toThin.V m k₀ ^ 2 = 1 := by
    have hVdot := hComp.dotProduct_col_V k₀ k₀
    simpa only [dotProduct, sq, ite_true] using hVdot
  rw [hV, mul_one]

/-- Variational upper bound from the leading singular value: for every unit vector `t̂ ∈ ℝ^J`,
`∑_m (t̂ᵀ (X_μ)_{:,m})^2 ≤ σ_0^2`. -/
theorem sum_sq_dotProduct_le_firstSingularValue_sq {J M : ℕ} (hJ : 0 < J) (hM : 0 < M)
    {Xmat : Matrix (Fin J) (Fin M) ℝ} {D : Matrix.FullSVD J M} (hD : D.IsFullSVD Xmat)
    {tHat : Fin J → ℝ} (ht : dotProduct tHat tHat = 1) :
    ∑ m : Fin M, dotProduct tHat (fun j ↦ Xmat j m) ^ 2 ≤
      D.s ⟨0, Nat.lt_min.2 ⟨hJ, hM⟩⟩ ^ 2 := by
  set k₀ : Fin (min J M) := ⟨0, Nat.lt_min.2 ⟨hJ, hM⟩⟩
  have h0' : 0 < min M J := Nat.lt_min.2 ⟨hM, hJ⟩
  have hThinT := hD.toOrderedThinSVD.transpose
  have hOp : D.s k₀ = ‖Xmatᵀ.toEuclideanLin.toContinuousLinearMap‖ := by
    have h := hThinT.singularValues_zero_eq_l2_opNorm h0'
    simpa only [Matrix.CompactSVD.castRank_s, Matrix.CompactSVD.transpose_s,
      Matrix.FullSVD.toThin_s, Function.comp_apply, Fin.cast_mk, k₀] using h
  let v : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 tHat
  have hvNormSq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    simpa only [v, dotProduct, sq] using ht
  have hvNorm : ‖v‖ = 1 := by
    nlinarith [norm_nonneg v]
  have hle : ‖Xmatᵀ.toEuclideanLin.toContinuousLinearMap v‖ ≤ D.s k₀ := by
    rw [hOp]
    simpa only [hvNorm, mul_one] using Xmatᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm v
  have hsqLe : ‖Xmatᵀ.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 ≤ D.s k₀ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (Xmatᵀ.toEuclideanLin.toContinuousLinearMap v), hle]) hle
  have hnormEq :
      ‖Xmatᵀ.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 =
        ∑ m : Fin M, dotProduct tHat (fun j ↦ Xmat j m) ^ 2 := by
    rw [LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    have hmv : (Xmatᵀ.toEuclideanLin v) m = (Xmatᵀ *ᵥ tHat) m := by
      simp [v, Matrix.toEuclideanLin]
    rw [hmv]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rwa [hnormEq] at hsqLe

/-- Exact value of the projection loss at the first left singular vector in terms of the singular
values: `(1 / (M * J)) (∑_k σ_k^2 - σ_0^2)`. -/
theorem sgsProjectionLoss_firstLeftSingular_eq {J M : ℕ} (hJ : 0 < J) (hM : 0 < M)
    {Xmat : Matrix (Fin J) (Fin M) ℝ} {D : Matrix.FullSVD J M} (hD : D.IsFullSVD Xmat) :
    sgsProjectionLoss (fun m j ↦ Xmat j m) (firstLeftSingular hJ D) =
      (1 / ((M * J : ℕ) : ℝ)) *
        ((∑ k : Fin (min J M), D.s k ^ 2) - D.s ⟨0, Nat.lt_min.2 ⟨hJ, hM⟩⟩ ^ 2) := by
  have hComp : D.toThin.IsCompactSVD Xmat :=
    ((Matrix.CompactSVD.isOrderedThinSVD_iff D.toThin Xmat).mp hD.toOrderedThinSVD).1
  rw [sgsProjectionLoss_eq_sub _ (dotProduct_firstLeftSingular_self hJ hD),
    sum_sq_dotProduct_firstLeftSingular hJ hM hD]
  congr 2
  have hFrob := hComp.sum_sq_eq_sum_sq_entries
  rw [Matrix.FullSVD.toThin_s] at hFrob
  rw [hFrob, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [sq]

/-- Global rank-1 projection optimality of the first left singular vector `u₀` of `X_μ`: for every
unit vector `t̂ ∈ ℝ^J`, `sgsProjectionLoss X u₀ ≤ sgsProjectionLoss X t̂`. -/
theorem sgsProjectionLoss_firstLeftSingular_le {J M : ℕ} (hJ : 0 < J) (hM : 0 < M)
    {Xmat : Matrix (Fin J) (Fin M) ℝ} {D : Matrix.FullSVD J M} (hD : D.IsFullSVD Xmat)
    {tHat : Fin J → ℝ} (ht : dotProduct tHat tHat = 1) :
    sgsProjectionLoss (fun m j ↦ Xmat j m) (firstLeftSingular hJ D) ≤
      sgsProjectionLoss (fun m j ↦ Xmat j m) tHat := by
  rw [sgsProjectionLoss_eq_sub _ (dotProduct_firstLeftSingular_self hJ hD),
    sgsProjectionLoss_eq_sub _ ht]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (Nat.cast_nonneg (M * J)))
  have hcap := sum_sq_dotProduct_le_firstSingularValue_sq hJ hM hD ht
  rw [sum_sq_dotProduct_firstLeftSingular hJ hM hD]
  linarith

/-- Global optimality of the scaled first left singular vector `t_opt = J^{-1/2} u₀` for the SGS
energy compression loss `ℒ_s`. -/
theorem sgsEnergyLoss_firstLeftSingular_le {J M : ℕ} (hJ : 0 < J) (hM : 0 < M)
    {Xmat : Matrix (Fin J) (Fin M) ℝ} {D : Matrix.FullSVD J M} (hD : D.IsFullSVD Xmat)
    {tHat tVec : Fin J → ℝ} (ht : dotProduct tHat tHat = 1)
    (htVec : tVec = (1 / Real.sqrt J) • tHat) :
    sgsEnergyLoss (fun m j ↦ Xmat j m) ((1 / Real.sqrt J) • firstLeftSingular hJ D) ≤
      sgsEnergyLoss (fun m j ↦ Xmat j m) tVec := by
  rw [sgsEnergyLoss_eq_sgsProjectionLoss hJ _ (dotProduct_firstLeftSingular_self hJ hD) rfl,
    sgsEnergyLoss_eq_sgsProjectionLoss hJ _ ht htVec]
  exact sgsProjectionLoss_firstLeftSingular_le hJ hM hD ht

/-- Existence of a globally optimal scaled unit compression vector `t_opt = J^{-1/2} u₀` for any
snapshot matrix `X_μ ∈ ℝ^{J × M}` (`J > 0`, `M > 0`), obtained via `Matrix.exists_fullSVD`. -/
theorem exists_sgsEnergyLoss_minimizer {J M : ℕ} (hJ : 0 < J) (hM : 0 < M)
    (Xmat : Matrix (Fin J) (Fin M) ℝ) :
    ∃ u₀ : Fin J → ℝ, dotProduct u₀ u₀ = 1 ∧
      ∀ tHat : Fin J → ℝ, dotProduct tHat tHat = 1 →
        sgsEnergyLoss (fun m j ↦ Xmat j m) ((1 / Real.sqrt J) • u₀) ≤
          sgsEnergyLoss (fun m j ↦ Xmat j m) ((1 / Real.sqrt J) • tHat) := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD Xmat
  exact ⟨firstLeftSingular hJ D, dotProduct_firstLeftSingular_self hJ hD,
    fun tHat ht ↦ sgsEnergyLoss_firstLeftSingular_le hJ hM hD ht rfl⟩

/-- Exact identification of `sgsProjectionLoss` with the rank-1 POD snapshot projection residual
in `EuclideanSpace ℝ (Fin J)`. -/
theorem sgsProjectionLoss_eq_podResidual {M J : ℕ} (X : Fin M → Fin J → ℝ) (tHat : Fin J → ℝ) :
    sgsProjectionLoss X tHat =
      ((M : ℝ) * (J : ℝ))⁻¹ *
        ∑ m : Fin M,
          ‖WithLp.toLp 2 (X m) -
            ReducedOrder.podProject (fun _ : Fin 1 ↦ WithLp.toLp 2 tHat)
              (WithLp.toLp 2 (X m))‖ ^ 2 := by
  rw [sgsProjectionLoss_def, one_div, Nat.cast_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner : ⟪WithLp.toLp 2 (X m), WithLp.toLp 2 tHat⟫_ℝ = dotProduct tHat (X m) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]
  have hproj :
      ReducedOrder.podProject (fun _ : Fin 1 ↦ WithLp.toLp 2 tHat) (WithLp.toLp 2 (X m)) =
        dotProduct tHat (X m) • WithLp.toLp 2 tHat := by
    rw [ReducedOrder.podProject_def, Fin.sum_univ_one, hinner]
  rw [hproj, norm_sub_rev, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]
  simp

/-- Any positive-eigenvalue leading Sirovich snapshot POD mode is a unit vector in `ℝ^J`. -/
theorem dotProduct_snapshotPodMode_self {M J : ℕ} (hM : 0 < M) {X : Fin M → Fin J → ℝ}
    {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (fun m ↦ WithLp.toLp 2 (X m)) σ a)
    (hσ : 0 < σ ⟨0, hM⟩) :
    dotProduct
      (WithLp.ofLp (ReducedOrder.snapshotPodMode (fun m ↦ WithLp.toLp 2 (X m)) σ a ⟨0, hM⟩))
      (WithLp.ofLp (ReducedOrder.snapshotPodMode (fun m ↦ WithLp.toLp 2 (X m)) σ a ⟨0, hM⟩)) =
      1 := by
  set ψ₀ := ReducedOrder.snapshotPodMode (fun m ↦ WithLp.toLp 2 (X m)) σ a ⟨0, hM⟩
  have hpos : 0 < (M : ℝ) * σ ⟨0, hM⟩ := mul_pos (Nat.cast_pos.mpr hM) hσ
  have hinner : ⟪ψ₀, ψ₀⟫_ℝ = 1 := by
    rw [ReducedOrder.inner_snapshotPodMode heig ⟨0, hM⟩ ⟨0, hM⟩]
    simp [hpos]
  rw [PiLp.inner_apply] at hinner
  simpa only [dotProduct, RCLike.inner_apply, conj_trivial] using hinner

/-- Rank-1 Sirovich POD global optimality for `sgsProjectionLoss` via
`ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq_le`. -/
theorem sgsProjectionLoss_snapshotPodMode_le {M J : ℕ} (hM : 0 < M) {X : Fin M → Fin J → ℝ}
    {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (fun m ↦ WithLp.toLp 2 (X m)) σ a)
    {tHat : Fin J → ℝ} (ht : dotProduct tHat tHat = 1) :
    sgsProjectionLoss X
      (WithLp.ofLp (ReducedOrder.snapshotPodMode (fun m ↦ WithLp.toLp 2 (X m)) σ a ⟨0, hM⟩)) ≤
      sgsProjectionLoss X tHat := by
  let U : Fin M → EuclideanSpace ℝ (Fin J) := fun m ↦ WithLp.toLp 2 (X m)
  rw [sgsProjectionLoss_eq_podResidual, sgsProjectionLoss_eq_podResidual]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg M)
    (Nat.cast_nonneg J)))
  have hbasis : (fun _ : Fin 1 ↦ WithLp.toLp 2 (WithLp.ofLp
      (ReducedOrder.snapshotPodMode U σ a ⟨0, hM⟩))) =
      ReducedOrder.snapshotPodBasis U σ a 1 hM := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [ReducedOrder.snapshotPodBasis_def]
    rfl
  have hψ : Orthonormal ℝ (fun _ : Fin 1 ↦ WithLp.toLp 2 tHat) := by
    refine ⟨fun _ ↦ ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    have hsq : ‖WithLp.toLp 2 tHat‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      simpa only [dotProduct, sq] using ht
    nlinarith [norm_nonneg (WithLp.toLp 2 tHat)]
  rw [hbasis]
  exact ReducedOrder.sum_norm_sub_podProject_snapshotPodBasis_sq_le heig hM hψ

/-- Rank-1 Sirovich POD global optimality for the SGS energy compression loss `ℒ_s`. -/
theorem sgsEnergyLoss_snapshotPodMode_le {M J : ℕ} (hJ : 0 < J) (hM : 0 < M)
    {X : Fin M → Fin J → ℝ} {σ : Fin M → ℝ} {a : Fin M → Fin M → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (fun m ↦ WithLp.toLp 2 (X m)) σ a)
    {tHat tVec : Fin J → ℝ} (ht : dotProduct tHat tHat = 1)
    (htVec : tVec = (1 / Real.sqrt J) • tHat) :
    sgsEnergyLoss X ((1 / Real.sqrt J) •
        WithLp.ofLp (ReducedOrder.snapshotPodMode (fun m ↦ WithLp.toLp 2 (X m)) σ a ⟨0, hM⟩)) ≤
      sgsEnergyLoss X tVec := by
  set U : Fin M → EuclideanSpace ℝ (Fin J) := fun m ↦ WithLp.toLp 2 (X m)
  have hσ_nn : 0 ≤ σ ⟨0, hM⟩ :=
    ((ReducedOrder.isCorrelationEigenSystem_def U σ a).mp heig).2.1 ⟨0, hM⟩
  rcases hσ_nn.eq_or_lt with hσ0 | hσpos
  · have hσ_all : ∀ j : Fin M, σ j = 0 := fun j ↦ by
      have hanti := ((ReducedOrder.isCorrelationEigenSystem_def U σ a).mp heig).1
      have hnn := ((ReducedOrder.isCorrelationEigenSystem_def U σ a).mp heig).2.1 j
      have hle : σ j ≤ σ ⟨0, hM⟩ := hanti (Nat.zero_le j.val)
      linarith
    have hsumU : ∑ m : Fin M, ‖U m‖ ^ 2 = 0 := by
      rw [ReducedOrder.sum_norm_sq_eq_mul_sum_eigenvalue heig]
      simp [hσ_all]
    have hX0 : ∀ m : Fin M, X m = 0 := fun m ↦ by
      have h0 : ‖U m‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (‖U k‖)).mp hsumU m
          (Finset.mem_univ m)
      have hU0 : U m = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      ext j
      exact congrArg (fun v : EuclideanSpace ℝ (Fin J) ↦ v j) hU0
    have hzero : ∀ v : Fin J → ℝ, sgsEnergyLoss X v = 0 := fun v ↦ by
      simp [sgsEnergyLoss_def, hX0]
    rw [hzero, hzero]
  · have hunit := dotProduct_snapshotPodMode_self hM heig hσpos
    rw [sgsEnergyLoss_eq_sgsProjectionLoss hJ X hunit rfl,
      sgsEnergyLoss_eq_sgsProjectionLoss hJ X ht htVec]
    exact sgsProjectionLoss_snapshotPodMode_le hM heig ht

end SVDAndPODOptimality

end Papers.arxiv_2301_13770
