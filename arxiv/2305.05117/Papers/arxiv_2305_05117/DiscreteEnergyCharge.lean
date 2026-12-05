module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Hong, Baohui Hou, Liying Sun,
   Xiaojing Zhang, "Novel structure-preserving schemes for stochastic
   Klein--Gordon--Schr\"odinger equations with additive noise", arXiv:2305.05117,
   https://arxiv.org/abs/2305.05117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05117.DiscreteEnergyEngine
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete Charge & Energy Evolution Laws for Central Difference KGS Discretizations

Formalization of Section 3 (central difference semi-discrete and fully-discrete schemes,
Theorems 3.1--3.4, and Remark 3.5 counterexample) of Hong, Hou, Sun, and Zhang,
*Novel structure-preserving schemes for stochastic Klein--Gordon--Schr"odinger equations with
additive noise* (`arXiv:2305.05117v1`, lines 364--634):

1. Discrete `l²_h` inner product `l2hInner`, Hadamard product `hadamardMul`, and scaled
   Dirichlet Laplacian `centralDiffMatrix m h = (-(1 / h ^ 2)) • Matrix.poissonTridiag m`.
2. **Theorem 3.1**: `semiDiscreteCD_avg_charge_evolution` (and general
   symmetric-operator `semiDiscrete_avg_charge_evolution_of_isSymm`).
3. **Theorem 3.2**: `semiDiscreteCD_avg_energy_evolution` and
   `semiDiscreteCD_avg_energy_evolution_omega_time` (and general symmetric-operator
   `semiDiscrete_avg_energy_evolution_of_isSymm`).
4. **Theorem 3.3**: `cefd_avg_charge_evolution`.
5. **Theorem 3.4**: `cefd_avg_energy_evolution`.
6. **Remark 3.5**: concrete rational counterexample
   `not_mspRaw_avg_energy_evolution` showing that raw `MSP` violates discrete averaged energy
   evolution on `centralDiffMatrix 1 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_05117

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### 2. Concrete `l²_h` Grid Inner Product, Hadamard Product & Central Difference Operator -/

section ConcreteGrid

/-- Discrete `l²_h` inner product `⟨f, g⟩_h = h ∑_{i=1}^{M-1} f_i g_i` on `Fin m → ℝ`. -/
@[expose] def l2hInner {m : ℕ} (h : ℝ) (x y : Fin m → ℝ) : ℝ := h * ∑ i : Fin m, x i * y i

theorem l2hInner_def {m : ℕ} (h : ℝ) (x y : Fin m → ℝ) :
    l2hInner h x y = h * ∑ i : Fin m, x i * y i := rfl

/-- Componentwise (Hadamard) product `(x · y)_i = x_i y_i` on `Fin m → ℝ`. -/
@[expose] def hadamardMul {m : ℕ} (x y : Fin m → ℝ) : Fin m → ℝ := fun i ↦ x i * y i

@[simp] theorem hadamardMul_apply {m : ℕ} (x y : Fin m → ℝ) (i : Fin m) :
    hadamardMul x y i = x i * y i := rfl

/-- Central difference second-derivative matrix `A = (-1 / h²) T_m` (Eq. (3.5) of `SKGSAdd.tex`),
constructed from `Matrix.poissonTridiag m`. -/
@[expose] def centralDiffMatrix (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (-(1 / h ^ 2)) • Matrix.poissonTridiag m

theorem centralDiffMatrix_def (m : ℕ) (h : ℝ) :
    centralDiffMatrix m h = (-(1 / h ^ 2)) • Matrix.poissonTridiag m := rfl

/-- `centralDiffMatrix m h` is symmetric. -/
theorem isSymm_centralDiffMatrix (m : ℕ) (h : ℝ) : (centralDiffMatrix m h).IsSymm :=
  (Matrix.isSymm_poissonTridiag m).smul _

/-- Discrete charge functional `𝒩(P, Q) = ‖P‖_h² + ‖Q‖_h²` on `Fin m → ℝ`. -/
@[expose] def l2hDiscCharge {m : ℕ} (h : ℝ) (P Q : Fin m → ℝ) : ℝ :=
  l2hInner h P P + l2hInner h Q Q

theorem l2hDiscCharge_def {m : ℕ} (h : ℝ) (P Q : Fin m → ℝ) :
    l2hDiscCharge h P Q = l2hInner h P P + l2hInner h Q Q := rfl

/-- Discrete Hamiltonian energy functional `ℋ(P, Q, U, V)` on `Fin m → ℝ` (Eq. (3.7) of
`SKGSAdd.tex`). -/
@[expose] def l2hDiscEnergy {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (h : ℝ)
    (P Q U V : Fin m → ℝ) : ℝ :=
  2 * l2hInner h U (hadamardMul P P + hadamardMul Q Q) - l2hInner h U U - 4 * l2hInner h V V +
    l2hInner h U (A *ᵥ U) + 2 * l2hInner h P (A *ᵥ P) + 2 * l2hInner h Q (A *ᵥ Q)

theorem l2hDiscEnergy_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (h : ℝ)
    (P Q U V : Fin m → ℝ) :
    l2hDiscEnergy A h P Q U V =
      2 * l2hInner h U (hadamardMul P P + hadamardMul Q Q) - l2hInner h U U - 4 * l2hInner h V V +
        l2hInner h U (A *ᵥ U) + 2 * l2hInner h P (A *ᵥ P) + 2 * l2hInner h Q (A *ᵥ Q) := rfl

/-- Matrix multiplication linear operator `x ↦ A *ᵥ x` on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def euclMatrixLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)
  map_add' x y := by
    ext i; exact congr_fun (Matrix.mulVec_add A (WithLp.ofLp x) (WithLp.ofLp y)) i
  map_smul' r x := by ext i; exact congr_fun (Matrix.mulVec_smul A r (WithLp.ofLp x)) i

@[simp] theorem euclMatrixLM_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    euclMatrixLM A x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) := rfl

/-- Hadamard bilinear multiplication `(x, y) ↦ x · y` on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def euclHadamardLM (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x :=
    { toFun := fun y ↦ WithLp.toLp 2 (hadamardMul (WithLp.ofLp x) (WithLp.ofLp y))
      map_add' := fun y₁ y₂ ↦ by ext i; exact mul_add (WithLp.ofLp x i) _ _
      map_smul' := fun r y ↦ by ext i; exact mul_left_comm (WithLp.ofLp x i) r _ }
  map_add' x₁ x₂ := by ext y i; exact add_mul _ _ (WithLp.ofLp y i)
  map_smul' r x := by ext y i; exact mul_assoc r _ (WithLp.ofLp y i)

@[simp] theorem euclHadamardLM_apply {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    euclHadamardLM m x y = WithLp.toLp 2 (hadamardMul (WithLp.ofLp x) (WithLp.ofLp y)) := rfl

private lemma euclInner_eq {m : ℕ} (x y : Fin m → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = ∑ i : Fin m, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma l2hInner_eq_mul_euclInner {m : ℕ} (h : ℝ) (x y : Fin m → ℝ) :
    l2hInner h x y = h * ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ := by rw [l2hInner_def, euclInner_eq]

private lemma euclInner_mulVec_symm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin m)) : ⟪x, euclMatrixLM A y⟫ = ⟪euclMatrixLM A x, y⟫ := by
  simp only [euclMatrixLM_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hA.apply i j]; ring

private lemma euclInner_hadamard_comm {m : ℕ} (x y z : EuclideanSpace ℝ (Fin m)) :
    ⟪x, euclHadamardLM m y z⟫ = ⟪euclHadamardLM m x y, z⟫ := by
  simp only [euclHadamardLM_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    hadamardMul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end ConcreteGrid

/-! ### 3. Semi-Discrete Central Difference Theorems 3.1 & 3.2 -/

section SemiDiscrete

/-- Coordinatewise $L^2$ multi-Brownian Itô system for the spatial semi-discretization
(Eq. (3.6) of `SKGSAdd.tex`) driven by `W 0 = B₀`, `W 1 = B₁`, `W 2 = B₂`. -/
structure IsSemiDiscreteKGSSystem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (W j) P)
    {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (C₁ C₂ : ℝ) (η₁ η₂ : Fin m → ℝ)
    (P₀ Q₀ U₀ V₀ : Ω → Fin m → ℝ) (P_M Q_M U_M V_M : ℝ≥0 → Ω → Fin m → ℝ) : Prop where
  ito_Q : ∀ i : Fin m,
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ Q_M t ω i) (fun ω ↦ Q₀ ω i)
      (fun s ω ↦ (A *ᵥ P_M s ω + hadamardMul (U_M s ω) (P_M s ω)) i)
      (fun j _ _ ↦ if j = 0 then -C₁ * η₁ i else 0)
  ito_P : ∀ i : Fin m,
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ P_M t ω i) (fun ω ↦ P₀ ω i)
      (fun s ω ↦ -(A *ᵥ Q_M s ω + hadamardMul (U_M s ω) (Q_M s ω)) i)
      (fun j _ _ ↦ if j = 1 then C₁ * η₁ i else 0)
  ito_V : ∀ i : Fin m,
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ V_M t ω i) (fun ω ↦ V₀ ω i)
      (fun s ω ↦ (1 / 2 : ℝ) * (A *ᵥ U_M s ω - U_M s ω +
        hadamardMul (P_M s ω) (P_M s ω) + hadamardMul (Q_M s ω) (Q_M s ω)) i)
      (fun j _ _ ↦ if j = 2 then (1 / 2 : ℝ) * C₂ * η₂ i else 0)
  ito_U : ∀ i : Fin m, IsMultiItoProcess ℱ W P hW (fun t ω ↦ U_M t ω i) (fun ω ↦ U₀ ω i)
    (fun s ω ↦ 2 * V_M s ω i) (fun _ _ _ ↦ 0)

/-- Coordinatewise $L^2$ multi-Brownian Itô representations of `P_i(t)²` and `Q_i(t)²`
obtained from Itô's formula in the proof of Theorem 3.2 of `SKGSAdd.tex`. -/
structure IsSemiDiscreteKGSSqIto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (W j) P)
    {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (C₁ : ℝ) (η₁ : Fin m → ℝ)
    (P₀ Q₀ : Ω → Fin m → ℝ) (P_M Q_M U_M : ℝ≥0 → Ω → Fin m → ℝ) : Prop where
  ito_P_sq : ∀ i : Fin m,
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ P_M t ω i ^ 2) (fun ω ↦ P₀ ω i ^ 2)
      (fun s ω ↦ -2 * P_M s ω i * (A *ᵥ Q_M s ω + hadamardMul (U_M s ω) (Q_M s ω)) i +
        C₁ ^ 2 * η₁ i ^ 2)
      (fun j s ω ↦ if j = 1 then 2 * P_M s ω i * C₁ * η₁ i else 0)
  ito_Q_sq : ∀ i : Fin m,
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ Q_M t ω i ^ 2) (fun ω ↦ Q₀ ω i ^ 2)
      (fun s ω ↦ 2 * Q_M s ω i * (A *ᵥ P_M s ω + hadamardMul (U_M s ω) (P_M s ω)) i +
        C₁ ^ 2 * η₁ i ^ 2)
      (fun j s ω ↦ if j = 0 then -2 * Q_M s ω i * C₁ * η₁ i else 0)

private lemma integral_prod_timeMeasure_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (t : ℝ≥0) (c : ℝ) :
    ∫ _ : ℝ≥0 × Ω, c ∂((timeMeasure t).prod P) = c * (t : ℝ) := by
  have himg : ((↑) : ℝ≥0 → ℝ) '' Set.Ioc (0 : ℝ≥0) t = Set.Ioc (0 : ℝ) (t : ℝ) := by
    ext r; simp only [Set.mem_image, Set.mem_Ioc]
    exact ⟨by rintro ⟨s, ⟨h0, hst⟩, rfl⟩; exact ⟨h0, hst⟩,
      fun ⟨h0, hst⟩ ↦ ⟨⟨r, h0.le⟩, ⟨h0, hst⟩, rfl⟩⟩
  have hemb : MeasurableEmbedding NNReal.toReal :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have htm : timeMeasure t Set.univ = ENNReal.ofReal (t : ℝ) := by
    rw [timeMeasure_def, ← nnvolume_def, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, nnvolume_def, hemb.comap_apply, himg, Real.volume_Ioc, sub_zero]
  rw [MeasureTheory.integral_const, Measure.real, Measure.prod_apply MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, lintegral_one, htm,
    ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul, mul_comm]

private lemma sum_symm_mul_add_swap {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm)
    (c : ℝ) (x y : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, c * A i j * (x i * y j + x j * y i)) =
      ∑ i : Fin m, 2 * c * y i * (A *ᵥ x) i := by
  simp only [mul_add, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin m, ∑ j : Fin m, c * A i j * (x i * y j)) =
      ∑ i : Fin m, c * y i * (A *ᵥ x) i := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hA.apply i j]; ring
  have hs2 : (∑ i : Fin m, ∑ j : Fin m, c * A i j * (x j * y i)) =
      ∑ i : Fin m, c * y i * (A *ᵥ x) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs1, hs2, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integral_l2hDiscEnergy_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (h : ℝ)
    {P_v Q_v U_v V_v : Ω → Fin m → ℝ}
    (hP : ∀ i, MemLp (fun ω ↦ P_v ω i) 2 P) (hQ : ∀ i, MemLp (fun ω ↦ Q_v ω i) 2 P)
    (hU : ∀ i, MemLp (fun ω ↦ U_v ω i) 2 P) (hV : ∀ i, MemLp (fun ω ↦ V_v ω i) 2 P)
    (hP2 : ∀ i, MemLp (fun ω ↦ P_v ω i ^ 2) 2 P) (hQ2 : ∀ i, MemLp (fun ω ↦ Q_v ω i ^ 2) 2 P) :
    ∫ ω, l2hDiscEnergy A h (P_v ω) (Q_v ω) (U_v ω) (V_v ω) ∂P =
      h * ∑ i : Fin m,
        (2 * (∫ ω, U_v ω i * P_v ω i ^ 2 ∂P + ∫ ω, U_v ω i * Q_v ω i ^ 2 ∂P) -
          ∫ ω, U_v ω i * U_v ω i ∂P - 4 * ∫ ω, V_v ω i * V_v ω i ∂P +
          ∑ j : Fin m, A i j * (∫ ω, U_v ω i * U_v ω j ∂P) +
          2 * ∑ j : Fin m, A i j * (∫ ω, P_v ω i * P_v ω j ∂P) +
          2 * ∑ j : Fin m, A i j * (∫ ω, Q_v ω i * Q_v ω j ∂P)) := by
  have hf1 (i) := (((hU i).integrable_mul (hP2 i)).add ((hU i).integrable_mul (hQ2 i))).const_mul 2
  have hf2 (i) := (hU i).integrable_mul (hU i)
  have hf3 (i) := ((hV i).integrable_mul (hV i)).const_mul 4
  have hf4 (i) :=
    integrable_finsetSum Finset.univ fun j _ ↦ ((hU i).integrable_mul (hU j)).const_mul (A i j)
  have hf5 (i) := (integrable_finsetSum Finset.univ fun j _ ↦
    ((hP i).integrable_mul (hP j)).const_mul (A i j)).const_mul 2
  have hf6 (i) := (integrable_finsetSum Finset.univ fun j _ ↦
    ((hQ i).integrable_mul (hQ j)).const_mul (A i j)).const_mul 2
  have hpt (ω : Ω) : l2hDiscEnergy A h (P_v ω) (Q_v ω) (U_v ω) (V_v ω) = h * ∑ i : Fin m,
      (2 * (U_v ω i * P_v ω i ^ 2 + U_v ω i * Q_v ω i ^ 2) - U_v ω i * U_v ω i -
        4 * (V_v ω i * V_v ω i) + (∑ j : Fin m, A i j * (U_v ω i * U_v ω j)) +
        2 * (∑ j : Fin m, A i j * (P_v ω i * P_v ω j)) +
        2 * (∑ j : Fin m, A i j * (Q_v ω i * Q_v ω j))) := by
    have hterm (c : ℝ) (g : Fin m → ℝ) : c * (h * ∑ i, g i) = h * ∑ i, c * g i := by
      rw [← mul_assoc, mul_comm c h, mul_assoc, Finset.mul_sum]
    simp only [l2hDiscEnergy_def, l2hInner_def, Pi.add_apply, hadamardMul_apply, mulVec, dotProduct]
    rw [hterm 2, hterm 4, hterm 2, hterm 2, ← mul_sub, ← mul_sub, ← mul_add, ← mul_add, ← mul_add,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Finset.mul_sum]
    congr 1
    · congr 1
      · congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpt, integral_const_mul]
  rw [integral_finsetSum Finset.univ
    (f := fun i ω ↦ 2 * (U_v ω i * P_v ω i ^ 2 + U_v ω i * Q_v ω i ^ 2) -
      U_v ω i * U_v ω i - 4 * (V_v ω i * V_v ω i) +
      (∑ j : Fin m, A i j * (U_v ω i * U_v ω j)) +
      2 * (∑ j : Fin m, A i j * (P_v ω i * P_v ω j)) +
      2 * (∑ j : Fin m, A i j * (Q_v ω i * Q_v ω j)))
    fun i _ ↦ (((((hf1 i).sub (hf2 i)).sub (hf3 i)).add (hf4 i)).add (hf5 i)).add (hf6 i)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_add (by exact ((((hf1 i).sub (hf2 i)).sub (hf3 i)).add (hf4 i)).add (hf5 i))
      (by exact hf6 i),
    integral_add (by exact (((hf1 i).sub (hf2 i)).sub (hf3 i)).add (hf4 i)) (by exact hf5 i),
    integral_add (by exact ((hf1 i).sub (hf2 i)).sub (hf3 i)) (by exact hf4 i),
    integral_sub (by exact (hf1 i).sub (hf2 i)) (by exact hf3 i),
    integral_sub (by exact hf1 i) (by exact hf2 i), integral_const_mul,
    integral_add (by exact (hU i).integrable_mul (hP2 i))
      (by exact (hU i).integrable_mul (hQ2 i)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (f := fun j ω ↦ A i j * (U_v ω i * U_v ω j))
      (fun j _ ↦ ((hU i).integrable_mul (hU j)).const_mul (A i j)),
    integral_finsetSum Finset.univ (f := fun j ω ↦ A i j * (P_v ω i * P_v ω j))
      (fun j _ ↦ ((hP i).integrable_mul (hP j)).const_mul (A i j)),
    integral_finsetSum Finset.univ (f := fun j ω ↦ A i j * (Q_v ω i * Q_v ω j))
      (fun j _ ↦ ((hQ i).integrable_mul (hQ j)).const_mul (A i j))]
  simp_rw [integral_const_mul]

/-- **Averaged charge evolution law for any symmetric spatial semi-discretization**. -/
theorem semiDiscrete_avg_charge_evolution_of_isSymm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin 3, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm)
    {h C₁ C₂ : ℝ} {η₁ η₂ : Fin m → ℝ}
    {P₀ Q₀ U₀ V₀ : Ω → Fin m → ℝ} {P_M Q_M U_M V_M : ℝ≥0 → Ω → Fin m → ℝ}
    (hsys : IsSemiDiscreteKGSSystem ℱ W P hW A C₁ C₂ η₁ η₂ P₀ Q₀ U₀ V₀ P_M Q_M U_M V_M)
    (t : ℝ≥0) :
    ∫ ω, l2hDiscCharge h (P_M t ω) (Q_M t ω) ∂P =
      ∫ ω, l2hDiscCharge h (P₀ ω) (Q₀ ω) ∂P + 2 * C₁ ^ 2 * l2hInner h η₁ η₁ * (t : ℝ) := by
  let μ := (timeMeasure t).prod P
  have hN (X Y : Ω → Fin m → ℝ) (hX : ∀ i, Integrable (fun ω ↦ X ω i * X ω i) P)
      (hY : ∀ i, Integrable (fun ω ↦ Y ω i * Y ω i) P) :
      ∫ ω, l2hDiscCharge h (X ω) (Y ω) ∂P =
        h * ∑ i : Fin m, (∫ ω, X ω i * X ω i ∂P + ∫ ω, Y ω i * Y ω i ∂P) := by
    simp_rw [show ∀ ω, l2hDiscCharge h (X ω) (Y ω) =
        h * ∑ i : Fin m, (X ω i * X ω i + Y ω i * Y ω i) from fun ω ↦ by
      simp only [l2hDiscCharge_def, l2hInner_def, ← mul_add, ← Finset.sum_add_distrib]]
    rw [integral_const_mul, integral_finsetSum Finset.univ
      (f := fun i ω ↦ X ω i * X ω i + Y ω i * Y ω i) fun i _ ↦ (hX i).add (hY i)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_add (by exact hX i) (by exact hY i)
  let gP (i : Fin m) (p : ℝ≥0 × Ω) : ℝ :=
    P_M p.1 p.2 i * -(A *ᵥ Q_M p.1 p.2 + hadamardMul (U_M p.1 p.2) (Q_M p.1 p.2)) i +
    P_M p.1 p.2 i * -(A *ᵥ Q_M p.1 p.2 + hadamardMul (U_M p.1 p.2) (Q_M p.1 p.2)) i +
    ∑ j : Fin 3, (if j = 1 then C₁ * η₁ i else 0) * (if j = 1 then C₁ * η₁ i else 0)
  let gQ (i : Fin m) (p : ℝ≥0 × Ω) : ℝ :=
    Q_M p.1 p.2 i * (A *ᵥ P_M p.1 p.2 + hadamardMul (U_M p.1 p.2) (P_M p.1 p.2)) i +
    Q_M p.1 p.2 i * (A *ᵥ P_M p.1 p.2 + hadamardMul (U_M p.1 p.2) (P_M p.1 p.2)) i +
    ∑ j : Fin 3, (if j = 0 then -C₁ * η₁ i else 0) * (if j = 0 then -C₁ * η₁ i else 0)
  have h_ibp_P (i) := (hsys.ito_P i).integrable_ibp_integrand hW_cont (hsys.ito_P i) t
  have h_ibp_Q (i) := (hsys.ito_Q i).integrable_ibp_integrand hW_cont (hsys.ito_Q i) t
  have hdiff_sum :
      (∑ i : Fin m, (∫ ω, P_M t ω i * P_M t ω i ∂P + ∫ ω, Q_M t ω i * Q_M t ω i ∂P)) -
      (∑ i : Fin m, (∫ ω, P₀ ω i * P₀ ω i ∂P + ∫ ω, Q₀ ω i * Q₀ ω i ∂P)) =
        ∫ _ : ℝ≥0 × Ω, (∑ i : Fin m, 2 * C₁ ^ 2 * η₁ i ^ 2) ∂μ := by
    have h_sym (p : ℝ≥0 × Ω) : (∑ i : Fin m, (-2 * P_M p.1 p.2 i * (A *ᵥ Q_M p.1 p.2) i +
        2 * Q_M p.1 p.2 i * (A *ᵥ P_M p.1 p.2) i)) = 0 := by
      simp only [mulVec, dotProduct, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← hA.apply i j]; ring
    have h_eq (p : ℝ≥0 × Ω) :
        (∑ i : Fin m, (gP i p + gQ i p)) = ∑ i : Fin m, 2 * C₁ ^ 2 * η₁ i ^ 2 := by
      have ht : (∑ i : Fin m, (gP i p + gQ i p)) = ∑ i : Fin m,
          ((-2 * P_M p.1 p.2 i * (A *ᵥ Q_M p.1 p.2) i +
            2 * Q_M p.1 p.2 i * (A *ᵥ P_M p.1 p.2) i) + 2 * C₁ ^ 2 * η₁ i ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [gP, gQ]; simp [hadamardMul_apply]; ring
      rw [ht, Finset.sum_add_distrib, h_sym p, zero_add]
    rw [← Finset.sum_sub_distrib, ← integral_congr_ae (.of_forall h_eq),
      integral_finsetSum Finset.univ (f := fun i p ↦ gP i p + gQ i p)
        fun i _ ↦ (h_ibp_P i).add (h_ibp_Q i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hPi := (hsys.ito_P i).integral_mul_sub_eq hW_cont hW_orth (hsys.ito_P i) t
    have hQi := (hsys.ito_Q i).integral_mul_sub_eq hW_cont hW_orth (hsys.ito_Q i) t
    rw [integral_add (by exact h_ibp_P i) (by exact h_ibp_Q i)]; dsimp only [gP, gQ]
    rw [← hPi, ← hQi]; ring
  rw [hN _ _ (fun i ↦ ((hsys.ito_P i).memLp_X t).integrable_mul ((hsys.ito_P i).memLp_X t))
      (fun i ↦ ((hsys.ito_Q i).memLp_X t).integrable_mul ((hsys.ito_Q i).memLp_X t)),
    hN _ _ (fun i ↦ (hsys.ito_P i).memLp_init.integrable_mul (hsys.ito_P i).memLp_init)
      (fun i ↦ (hsys.ito_Q i).memLp_init.integrable_mul (hsys.ito_Q i).memLp_init), l2hInner_def]
  have hprod_eq :
      (∑ i : Fin m, (∫ ω, P_M t ω i * P_M t ω i ∂P + ∫ ω, Q_M t ω i * Q_M t ω i ∂P)) -
      (∑ i : Fin m, (∫ ω, P₀ ω i * P₀ ω i ∂P + ∫ ω, Q₀ ω i * Q₀ ω i ∂P)) =
      2 * C₁ ^ 2 * (∑ i : Fin m, η₁ i * η₁ i) * (t : ℝ) := by
    rw [hdiff_sum, integral_prod_timeMeasure_const P t, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linear_combination h * hprod_eq

/-- **Theorem 3.1 (`\label{thm_charge}`, Eq. (3.8) of `SKGSAdd.tex`)**:
The central difference semi-discretization preserves the averaged charge evolution law
`𝔼[𝒩(P_M(t), Q_M(t))] = 𝔼[𝒩(P_M(0), Q_M(0))] + 2 C₁² ‖η₁‖_h² t`. -/
theorem semiDiscreteCD_avg_charge_evolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin 3, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {m : ℕ} {h C₁ C₂ : ℝ} {η₁ η₂ : Fin m → ℝ}
    {P₀ Q₀ U₀ V₀ : Ω → Fin m → ℝ} {P_M Q_M U_M V_M : ℝ≥0 → Ω → Fin m → ℝ}
    (hsys : IsSemiDiscreteKGSSystem ℱ W P hW
      (centralDiffMatrix m h) C₁ C₂ η₁ η₂ P₀ Q₀ U₀ V₀ P_M Q_M U_M V_M) (t : ℝ≥0) :
    ∫ ω, l2hDiscCharge h (P_M t ω) (Q_M t ω) ∂P =
      ∫ ω, l2hDiscCharge h (P₀ ω) (Q₀ ω) ∂P + 2 * C₁ ^ 2 * l2hInner h η₁ η₁ * (t : ℝ) :=
  semiDiscrete_avg_charge_evolution_of_isSymm
    hW_cont hW_orth (isSymm_centralDiffMatrix m h) hsys t

private lemma integrable_l2hInner_hadamard_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin 3, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {h C₁ C₂ : ℝ} {η₁ η₂ : Fin m → ℝ}
    {P₀ Q₀ U₀ V₀ : Ω → Fin m → ℝ} {P_M Q_M U_M V_M : ℝ≥0 → Ω → Fin m → ℝ}
    (hsys : IsSemiDiscreteKGSSystem ℱ W P hW A C₁ C₂ η₁ η₂ P₀ Q₀ U₀ V₀ P_M Q_M U_M V_M)
    (t : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦ l2hInner h (U_M p.1 p.2) (hadamardMul η₁ η₁))
      ((timeMeasure t).prod P) := by
  simp only [l2hInner_def, hadamardMul_apply]
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    (((hsys.ito_U i).memLp_timeMeasure hW_cont t).integrable one_le_two).mul_const
      (η₁ i * η₁ i)).const_mul h

/-- Shared product-measure expectation identity for the semi-discrete Hamiltonian energy. -/
private lemma semiDiscrete_energy_prod_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin 3, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm)
    {h C₁ C₂ : ℝ} {η₁ η₂ : Fin m → ℝ}
    {P₀ Q₀ U₀ V₀ : Ω → Fin m → ℝ} {P_M Q_M U_M V_M : ℝ≥0 → Ω → Fin m → ℝ}
    (hsys : IsSemiDiscreteKGSSystem ℱ W P hW A C₁ C₂ η₁ η₂ P₀ Q₀ U₀ V₀ P_M Q_M U_M V_M)
    (hsq : IsSemiDiscreteKGSSqIto ℱ W P hW A C₁ η₁ P₀ Q₀ P_M Q_M U_M) (t : ℝ≥0) :
    ∫ ω, l2hDiscEnergy A h (P_M t ω) (Q_M t ω) (U_M t ω) (V_M t ω) ∂P =
      ∫ ω, l2hDiscEnergy A h (P₀ ω) (Q₀ ω) (U₀ ω) (V₀ ω) ∂P -
        C₂ ^ 2 * l2hInner h η₂ η₂ * (t : ℝ) +
        4 * C₁ ^ 2 * l2hInner h η₁ (A *ᵥ η₁) * (t : ℝ) +
        4 * C₁ ^ 2 *
          ∫ p, l2hInner h (U_M p.1 p.2) (hadamardMul η₁ η₁) ∂((timeMeasure t).prod P) := by
  let μ := (timeMeasure t).prod P
  let gUP (i : Fin m) (p : ℝ≥0 × Ω) := U_M p.1 p.2 i * (-2 * P_M p.1 p.2 i *
      (A *ᵥ Q_M p.1 p.2 + hadamardMul (U_M p.1 p.2) (Q_M p.1 p.2)) i + C₁ ^ 2 * η₁ i ^ 2) +
    P_M p.1 p.2 i ^ 2 * (2 * V_M p.1 p.2 i) +
    ∑ j : Fin 3, (0 : ℝ) * (if j = 1 then 2 * P_M p.1 p.2 i * C₁ * η₁ i else 0)
  let gUQ (i : Fin m) (p : ℝ≥0 × Ω) := U_M p.1 p.2 i * (2 * Q_M p.1 p.2 i *
      (A *ᵥ P_M p.1 p.2 + hadamardMul (U_M p.1 p.2) (P_M p.1 p.2)) i + C₁ ^ 2 * η₁ i ^ 2) +
    Q_M p.1 p.2 i ^ 2 * (2 * V_M p.1 p.2 i) +
    ∑ j : Fin 3, (0 : ℝ) * (if j = 0 then -2 * Q_M p.1 p.2 i * C₁ * η₁ i else 0)
  let gUU (i : Fin m) (p : ℝ≥0 × Ω) :=
    U_M p.1 p.2 i * (2 * V_M p.1 p.2 i) + U_M p.1 p.2 i * (2 * V_M p.1 p.2 i) +
    ∑ _ : Fin 3, (0 : ℝ) * (0 : ℝ)
  let gVV (i : Fin m) (p : ℝ≥0 × Ω) :=
    V_M p.1 p.2 i * ((1 / 2 : ℝ) * (A *ᵥ U_M p.1 p.2 - U_M p.1 p.2 +
      hadamardMul (P_M p.1 p.2) (P_M p.1 p.2) + hadamardMul (Q_M p.1 p.2) (Q_M p.1 p.2)) i) +
    V_M p.1 p.2 i * ((1 / 2 : ℝ) * (A *ᵥ U_M p.1 p.2 - U_M p.1 p.2 +
      hadamardMul (P_M p.1 p.2) (P_M p.1 p.2) + hadamardMul (Q_M p.1 p.2) (Q_M p.1 p.2)) i) +
    ∑ j : Fin 3, (if j = 2 then (1 / 2 : ℝ) * C₂ * η₂ i else 0) *
      (if j = 2 then (1 / 2 : ℝ) * C₂ * η₂ i else 0)
  let gUij (i j : Fin m) (p : ℝ≥0 × Ω) := U_M p.1 p.2 i * (2 * V_M p.1 p.2 j) +
    U_M p.1 p.2 j * (2 * V_M p.1 p.2 i) + ∑ _ : Fin 3, (0 : ℝ) * (0 : ℝ)
  let gPij (i j : Fin m) (p : ℝ≥0 × Ω) :=
    P_M p.1 p.2 i * -(A *ᵥ Q_M p.1 p.2 + hadamardMul (U_M p.1 p.2) (Q_M p.1 p.2)) j +
    P_M p.1 p.2 j * -(A *ᵥ Q_M p.1 p.2 + hadamardMul (U_M p.1 p.2) (Q_M p.1 p.2)) i +
    ∑ l : Fin 3, (if l = 1 then C₁ * η₁ i else 0) * (if l = 1 then C₁ * η₁ j else 0)
  let gQij (i j : Fin m) (p : ℝ≥0 × Ω) :=
    Q_M p.1 p.2 i * (A *ᵥ P_M p.1 p.2 + hadamardMul (U_M p.1 p.2) (P_M p.1 p.2)) j +
    Q_M p.1 p.2 j * (A *ᵥ P_M p.1 p.2 + hadamardMul (U_M p.1 p.2) (P_M p.1 p.2)) i +
    ∑ l : Fin 3, (if l = 0 then -C₁ * η₁ i else 0) * (if l = 0 then -C₁ * η₁ j else 0)
  have hi_UP2 (i) := (hsys.ito_U i).integrable_ibp_integrand hW_cont (hsq.ito_P_sq i) t
  have hi_UQ2 (i) := (hsys.ito_U i).integrable_ibp_integrand hW_cont (hsq.ito_Q_sq i) t
  have hi_UU (i) := (hsys.ito_U i).integrable_ibp_integrand hW_cont (hsys.ito_U i) t
  have hi_VV (i) := (hsys.ito_V i).integrable_ibp_integrand hW_cont (hsys.ito_V i) t
  have hi_Uij (i j) := (hsys.ito_U i).integrable_ibp_integrand hW_cont (hsys.ito_U j) t
  have hi_Pij (i j) := (hsys.ito_P i).integrable_ibp_integrand hW_cont (hsys.ito_P j) t
  have hi_Qij (i j) := (hsys.ito_Q i).integrable_ibp_integrand hW_cont (hsys.ito_Q j) t
  let G (i : Fin m) (p : ℝ≥0 × Ω) : ℝ :=
    2 * (gUP i p + gUQ i p) - gUU i p - 4 * gVV i p + (∑ j : Fin m, A i j * gUij i j p) +
      2 * (∑ j : Fin m, A i j * gPij i j p) + 2 * (∑ j : Fin m, A i j * gQij i j p)
  have hg1 (i) := ((hi_UP2 i).add (hi_UQ2 i)).const_mul 2
  have hg4 (i) := integrable_finsetSum Finset.univ fun j _ ↦ (hi_Uij i j).const_mul (A i j)
  have hg5 (i) :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hi_Pij i j).const_mul (A i j)).const_mul 2
  have hg6 (i) :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hi_Qij i j).const_mul (A i j)).const_mul 2
  have hG_int (i) : Integrable (G i) μ :=
    (((((hg1 i).sub (hi_UU i)).sub ((hi_VV i).const_mul 4)).add (hg4 i)).add (hg5 i)).add (hg6 i)
  have hHt := integral_l2hDiscEnergy_of_memLp A h
    (fun i ↦ (hsys.ito_P i).memLp_X t) (fun i ↦ (hsys.ito_Q i).memLp_X t)
    (fun i ↦ (hsys.ito_U i).memLp_X t) (fun i ↦ (hsys.ito_V i).memLp_X t)
    (fun i ↦ (hsq.ito_P_sq i).memLp_X t) (fun i ↦ (hsq.ito_Q_sq i).memLp_X t)
  have hH0 := integral_l2hDiscEnergy_of_memLp A h
    (fun i ↦ (hsys.ito_P i).memLp_init) (fun i ↦ (hsys.ito_Q i).memLp_init)
    (fun i ↦ (hsys.ito_U i).memLp_init) (fun i ↦ (hsys.ito_V i).memLp_init)
    (fun i ↦ (hsq.ito_P_sq i).memLp_init) (fun i ↦ (hsq.ito_Q_sq i).memLp_init)
  have hG_sum_eq (p : ℝ≥0 × Ω) : (∑ i : Fin m, G i p) = ∑ i : Fin m,
      (-C₂ ^ 2 * η₂ i ^ 2 + 4 * C₁ ^ 2 * η₁ i * (A *ᵥ η₁) i +
        4 * C₁ ^ 2 * U_M p.1 p.2 i * η₁ i ^ 2) := by
    have hG_simp (i : Fin m) : G i p =
        (-4 * U_M p.1 p.2 i * P_M p.1 p.2 i * (A *ᵥ Q_M p.1 p.2) i +
          4 * U_M p.1 p.2 i * Q_M p.1 p.2 i * (A *ᵥ P_M p.1 p.2) i -
          4 * V_M p.1 p.2 i * (A *ᵥ U_M p.1 p.2) i) +
        (∑ j : Fin m, 2 * A i j * (U_M p.1 p.2 i * V_M p.1 p.2 j +
          U_M p.1 p.2 j * V_M p.1 p.2 i)) +
        (∑ j : Fin m, -2 * A i j * (P_M p.1 p.2 i * (A *ᵥ Q_M p.1 p.2) j +
          P_M p.1 p.2 j * (A *ᵥ Q_M p.1 p.2) i)) +
        (∑ j : Fin m, 2 * A i j * (Q_M p.1 p.2 i * (A *ᵥ P_M p.1 p.2) j +
          Q_M p.1 p.2 j * (A *ᵥ P_M p.1 p.2) i)) +
        (∑ j : Fin m, -2 * A i j * (P_M p.1 p.2 i * (U_M p.1 p.2 j * Q_M p.1 p.2 j) +
          P_M p.1 p.2 j * (U_M p.1 p.2 i * Q_M p.1 p.2 i))) +
        (∑ j : Fin m, 2 * A i j * (Q_M p.1 p.2 i * (U_M p.1 p.2 j * P_M p.1 p.2 j) +
          Q_M p.1 p.2 j * (U_M p.1 p.2 i * P_M p.1 p.2 i))) +
        (∑ j : Fin m, 4 * C₁ ^ 2 * A i j * η₁ i * η₁ j) +
        (-C₂ ^ 2 * η₂ i ^ 2 + 4 * C₁ ^ 2 * U_M p.1 p.2 i * η₁ i ^ 2) := by
      dsimp only [G, gUP, gUQ, gUU, gVV, gUij, gPij, gQij]
      simp only [Pi.add_apply, Pi.sub_apply, hadamardMul_apply, Fin.sum_univ_three,
        Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add]
      have hsums :
          (∑ j : Fin m, A i j * (U_M p.1 p.2 i * (2 * V_M p.1 p.2 j) +
              U_M p.1 p.2 j * (2 * V_M p.1 p.2 i))) +
            2 * (∑ j : Fin m, A i j * (P_M p.1 p.2 i * -((A *ᵥ Q_M p.1 p.2) j +
                U_M p.1 p.2 j * Q_M p.1 p.2 j) +
              P_M p.1 p.2 j * -((A *ᵥ Q_M p.1 p.2) i + U_M p.1 p.2 i * Q_M p.1 p.2 i) +
              C₁ * η₁ i * (C₁ * η₁ j))) +
            2 * (∑ j : Fin m, A i j * (Q_M p.1 p.2 i * ((A *ᵥ P_M p.1 p.2) j +
                U_M p.1 p.2 j * P_M p.1 p.2 j) +
              Q_M p.1 p.2 j * ((A *ᵥ P_M p.1 p.2) i + U_M p.1 p.2 i * P_M p.1 p.2 i) +
              -C₁ * η₁ i * (-C₁ * η₁ j))) =
          (∑ j : Fin m, 2 * A i j * (U_M p.1 p.2 i * V_M p.1 p.2 j +
              U_M p.1 p.2 j * V_M p.1 p.2 i)) +
            (∑ j : Fin m, -2 * A i j * (P_M p.1 p.2 i * (A *ᵥ Q_M p.1 p.2) j +
              P_M p.1 p.2 j * (A *ᵥ Q_M p.1 p.2) i)) +
            (∑ j : Fin m, 2 * A i j * (Q_M p.1 p.2 i * (A *ᵥ P_M p.1 p.2) j +
              Q_M p.1 p.2 j * (A *ᵥ P_M p.1 p.2) i)) +
            (∑ j : Fin m, -2 * A i j * (P_M p.1 p.2 i * (U_M p.1 p.2 j * Q_M p.1 p.2 j) +
              P_M p.1 p.2 j * (U_M p.1 p.2 i * Q_M p.1 p.2 i))) +
            (∑ j : Fin m, 2 * A i j * (Q_M p.1 p.2 i * (U_M p.1 p.2 j * P_M p.1 p.2 j) +
              Q_M p.1 p.2 j * (U_M p.1 p.2 i * P_M p.1 p.2 i))) +
            (∑ j : Fin m, 4 * C₁ ^ 2 * A i j * η₁ i * η₁ j) := by
        calc _ = ∑ j : Fin m,
                (A i j * (U_M p.1 p.2 i * (2 * V_M p.1 p.2 j) +
                  U_M p.1 p.2 j * (2 * V_M p.1 p.2 i)) +
                2 * (A i j * (P_M p.1 p.2 i * -((A *ᵥ Q_M p.1 p.2) j +
                    U_M p.1 p.2 j * Q_M p.1 p.2 j) +
                  P_M p.1 p.2 j * -((A *ᵥ Q_M p.1 p.2) i + U_M p.1 p.2 i * Q_M p.1 p.2 i) +
                  C₁ * η₁ i * (C₁ * η₁ j))) +
                2 * (A i j * (Q_M p.1 p.2 i * ((A *ᵥ P_M p.1 p.2) j +
                    U_M p.1 p.2 j * P_M p.1 p.2 j) +
                  Q_M p.1 p.2 j * ((A *ᵥ P_M p.1 p.2) i + U_M p.1 p.2 i * P_M p.1 p.2 i) +
                  -C₁ * η₁ i * (-C₁ * η₁ j)))) := by
              simp only [Finset.mul_sum, Finset.sum_add_distrib]
            _ = ∑ j : Fin m,
                (2 * A i j * (U_M p.1 p.2 i * V_M p.1 p.2 j +
                  U_M p.1 p.2 j * V_M p.1 p.2 i) +
                -2 * A i j * (P_M p.1 p.2 i * (A *ᵥ Q_M p.1 p.2) j +
                  P_M p.1 p.2 j * (A *ᵥ Q_M p.1 p.2) i) +
                2 * A i j * (Q_M p.1 p.2 i * (A *ᵥ P_M p.1 p.2) j +
                  Q_M p.1 p.2 j * (A *ᵥ P_M p.1 p.2) i) +
                -2 * A i j * (P_M p.1 p.2 i * (U_M p.1 p.2 j * Q_M p.1 p.2 j) +
                  P_M p.1 p.2 j * (U_M p.1 p.2 i * Q_M p.1 p.2 i)) +
                2 * A i j * (Q_M p.1 p.2 i * (U_M p.1 p.2 j * P_M p.1 p.2 j) +
                  Q_M p.1 p.2 j * (U_M p.1 p.2 i * P_M p.1 p.2 i)) +
                4 * C₁ ^ 2 * A i j * η₁ i * η₁ j) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
            _ = _ := by simp only [Finset.sum_add_distrib]
      linear_combination hsums
    simp_rw [hG_simp]; repeat rw [Finset.sum_add_distrib]
    rw [sum_symm_mul_add_swap hA 2 (U_M p.1 p.2) (V_M p.1 p.2),
      sum_symm_mul_add_swap hA (-2) (P_M p.1 p.2) (A *ᵥ Q_M p.1 p.2),
      sum_symm_mul_add_swap hA 2 (Q_M p.1 p.2) (A *ᵥ P_M p.1 p.2),
      sum_symm_mul_add_swap hA (-2) (P_M p.1 p.2) (fun j ↦ U_M p.1 p.2 j * Q_M p.1 p.2 j),
      sum_symm_mul_add_swap hA 2 (Q_M p.1 p.2) (fun j ↦ U_M p.1 p.2 j * P_M p.1 p.2 j)]
    have hc6 : (∑ i : Fin m, ∑ j : Fin m, 4 * C₁ ^ 2 * A i j * η₁ i * η₁ j) =
        ∑ i : Fin m, 4 * C₁ ^ 2 * η₁ i * (A *ᵥ η₁) i := Finset.sum_congr rfl fun i _ ↦ by
      simp only [mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hc6]; simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff_H : (∫ ω, l2hDiscEnergy A h (P_M t ω) (Q_M t ω) (U_M t ω) (V_M t ω) ∂P) -
      (∫ ω, l2hDiscEnergy A h (P₀ ω) (Q₀ ω) (U₀ ω) (V₀ ω) ∂P) = h * ∫ p, (∑ i, G i p) ∂μ := by
    rw [hHt, hH0, ← mul_sub, ← Finset.sum_sub_distrib,
      integral_finsetSum Finset.univ (f := fun i p ↦ G i p) fun i _ ↦ hG_int i]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hUP := (hsys.ito_U i).integral_mul_sub_eq hW_cont hW_orth (hsq.ito_P_sq i) t
    have hUQ := (hsys.ito_U i).integral_mul_sub_eq hW_cont hW_orth (hsq.ito_Q_sq i) t
    have hUU := (hsys.ito_U i).integral_mul_sub_eq hW_cont hW_orth (hsys.ito_U i) t
    have hVV := (hsys.ito_V i).integral_mul_sub_eq hW_cont hW_orth (hsys.ito_V i) t
    have hUij (j) := (hsys.ito_U i).integral_mul_sub_eq hW_cont hW_orth (hsys.ito_U j) t
    have hPij (j) := (hsys.ito_P i).integral_mul_sub_eq hW_cont hW_orth (hsys.ito_P j) t
    have hQij (j) := (hsys.ito_Q i).integral_mul_sub_eq hW_cont hW_orth (hsys.ito_Q j) t
    dsimp only [G]
    rw [integral_add (by exact (((((hg1 i).sub (hi_UU i)).sub ((hi_VV i).const_mul 4)).add
        (hg4 i)).add (hg5 i))) (by exact hg6 i),
      integral_add (by exact (((hg1 i).sub (hi_UU i)).sub ((hi_VV i).const_mul 4)).add (hg4 i))
        (by exact hg5 i),
      integral_add (by exact ((hg1 i).sub (hi_UU i)).sub ((hi_VV i).const_mul 4))
        (by exact hg4 i),
      integral_sub (by exact (hg1 i).sub (hi_UU i)) (by exact (hi_VV i).const_mul 4),
      integral_sub (by exact hg1 i) (by exact hi_UU i),
      integral_const_mul, integral_add (by exact hi_UP2 i) (by exact hi_UQ2 i),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ (f := fun j p ↦ A i j * gUij i j p)
        (fun j _ ↦ (hi_Uij i j).const_mul (A i j)),
      integral_finsetSum Finset.univ (f := fun j p ↦ A i j * gPij i j p)
        (fun j _ ↦ (hi_Pij i j).const_mul (A i j)),
      integral_finsetSum Finset.univ (f := fun j p ↦ A i j * gQij i j p)
        (fun j _ ↦ (hi_Qij i j).const_mul (A i j))]
    simp_rw [integral_const_mul]; dsimp only [gUP, gUQ, gUU, gVV, gUij, gPij, gQij, μ] at *
    rw [← hUP, ← hUQ, ← hUU, ← hVV]; simp_rw [← hUij, ← hPij, ← hQij]
    have hms (f g : Fin m → ℝ) : ∑ j : Fin m, A i j * (f j - g j) =
        (∑ j : Fin m, A i j * f j) - ∑ j : Fin m, A i j * g j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ mul_sub (A i j) (f j) (g j)
    rw [hms, hms, hms]; ring
  have hpt2 (p : ℝ≥0 × Ω) :
      h * ∑ i : Fin m, (-C₂ ^ 2 * η₂ i ^ 2 + 4 * C₁ ^ 2 * η₁ i * (A *ᵥ η₁) i +
        4 * C₁ ^ 2 * U_M p.1 p.2 i * η₁ i ^ 2) =
      (-C₂ ^ 2 * l2hInner h η₂ η₂ + 4 * C₁ ^ 2 * l2hInner h η₁ (A *ᵥ η₁)) +
        (4 * C₁ ^ 2) * l2hInner h (U_M p.1 p.2) (hadamardMul η₁ η₁) := by
    simp only [l2hInner_def, hadamardMul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hprod_rhs : h * ∫ p, (∑ i : Fin m, G i p) ∂μ = -C₂ ^ 2 * l2hInner h η₂ η₂ * (t : ℝ) +
      4 * C₁ ^ 2 * l2hInner h η₁ (A *ᵥ η₁) * (t : ℝ) +
      4 * C₁ ^ 2 * ∫ p, l2hInner h (U_M p.1 p.2) (hadamardMul η₁ η₁) ∂μ := by
    rw [integral_congr_ae (.of_forall hG_sum_eq), ← integral_const_mul]; simp_rw [hpt2]
    rw [integral_add
      (by exact integrable_const (-C₂ ^ 2 * l2hInner h η₂ η₂ +
        4 * C₁ ^ 2 * l2hInner h η₁ (A *ᵥ η₁)))
      (by exact (integrable_l2hInner_hadamard_prod hW_cont hsys t).const_mul (4 * C₁ ^ 2)),
      integral_const_mul, integral_prod_timeMeasure_const P t]; ring
  rw [sub_eq_iff_eq_add.mp hdiff_H, hprod_rhs]; dsimp only [μ]; ring

/-- **Averaged energy evolution law for any symmetric spatial semi-discretization** (time-outer
Fubini form). -/
theorem semiDiscrete_avg_energy_evolution_of_isSymm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin 3, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm)
    {h C₁ C₂ : ℝ} {η₁ η₂ : Fin m → ℝ}
    {P₀ Q₀ U₀ V₀ : Ω → Fin m → ℝ} {P_M Q_M U_M V_M : ℝ≥0 → Ω → Fin m → ℝ}
    (hsys : IsSemiDiscreteKGSSystem ℱ W P hW A C₁ C₂ η₁ η₂ P₀ Q₀ U₀ V₀ P_M Q_M U_M V_M)
    (hsq : IsSemiDiscreteKGSSqIto ℱ W P hW A C₁ η₁ P₀ Q₀ P_M Q_M U_M) (t : ℝ≥0) :
    ∫ ω, l2hDiscEnergy A h (P_M t ω) (Q_M t ω) (U_M t ω) (V_M t ω) ∂P =
      ∫ ω, l2hDiscEnergy A h (P₀ ω) (Q₀ ω) (U₀ ω) (V₀ ω) ∂P -
        C₂ ^ 2 * l2hInner h η₂ η₂ * (t : ℝ) + 4 * C₁ ^ 2 * l2hInner h η₁ (A *ᵥ η₁) * (t : ℝ) +
        4 * C₁ ^ 2 * ∫ s in Set.Ioc 0 t,
          (∫ ω, l2hInner h (U_M s ω) (hadamardMul η₁ η₁) ∂P) ∂nnvolume := by
  rw [semiDiscrete_energy_prod_eq hW_cont hW_orth hA hsys hsq t,
    MeasureTheory.integral_prod _ (integrable_l2hInner_hadamard_prod hW_cont hsys t),
    timeMeasure_def, ← nnvolume_def]

/-- **Theorem 3.2 (`\label{thm_energy}`, Eq. (3.10) of `SKGSAdd.tex`, time-outer Fubini form)**:
The central difference semi-discretization preserves the averaged energy evolution law. -/
theorem semiDiscreteCD_avg_energy_evolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin 3, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {m : ℕ} {h C₁ C₂ : ℝ} {η₁ η₂ : Fin m → ℝ}
    {P₀ Q₀ U₀ V₀ : Ω → Fin m → ℝ} {P_M Q_M U_M V_M : ℝ≥0 → Ω → Fin m → ℝ}
    (hsys : IsSemiDiscreteKGSSystem ℱ W P hW
      (centralDiffMatrix m h) C₁ C₂ η₁ η₂ P₀ Q₀ U₀ V₀ P_M Q_M U_M V_M)
    (hsq : IsSemiDiscreteKGSSqIto ℱ W P hW (centralDiffMatrix m h) C₁ η₁ P₀ Q₀ P_M Q_M U_M)
    (t : ℝ≥0) :
    ∫ ω, l2hDiscEnergy (centralDiffMatrix m h) h (P_M t ω) (Q_M t ω) (U_M t ω) (V_M t ω) ∂P =
      ∫ ω, l2hDiscEnergy (centralDiffMatrix m h) h (P₀ ω) (Q₀ ω) (U₀ ω) (V₀ ω) ∂P -
        C₂ ^ 2 * l2hInner h η₂ η₂ * (t : ℝ) +
        4 * C₁ ^ 2 * l2hInner h η₁ (centralDiffMatrix m h *ᵥ η₁) * (t : ℝ) +
        4 * C₁ ^ 2 * ∫ s in Set.Ioc 0 t,
          (∫ ω, l2hInner h (U_M s ω) (hadamardMul η₁ η₁) ∂P) ∂nnvolume :=
  semiDiscrete_avg_energy_evolution_of_isSymm hW_cont hW_orth
    (isSymm_centralDiffMatrix m h) hsys hsq t

/-- **Theorem 3.2 (expectation-outer Fubini form)** matching `𝔼[∫₀ᵗ ⟨U_M(s), η₁ · η₁⟩_h ds]`
verbatim in Eq. (3.10) of `SKGSAdd.tex`. -/
theorem semiDiscreteCD_avg_energy_evolution_omega_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j : Fin 3, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {m : ℕ} {h C₁ C₂ : ℝ} {η₁ η₂ : Fin m → ℝ}
    {P₀ Q₀ U₀ V₀ : Ω → Fin m → ℝ} {P_M Q_M U_M V_M : ℝ≥0 → Ω → Fin m → ℝ}
    (hsys : IsSemiDiscreteKGSSystem ℱ W P hW
      (centralDiffMatrix m h) C₁ C₂ η₁ η₂ P₀ Q₀ U₀ V₀ P_M Q_M U_M V_M)
    (hsq : IsSemiDiscreteKGSSqIto ℱ W P hW (centralDiffMatrix m h) C₁ η₁ P₀ Q₀ P_M Q_M U_M)
    (t : ℝ≥0) :
    ∫ ω, l2hDiscEnergy (centralDiffMatrix m h) h (P_M t ω) (Q_M t ω) (U_M t ω) (V_M t ω) ∂P =
      ∫ ω, l2hDiscEnergy (centralDiffMatrix m h) h (P₀ ω) (Q₀ ω) (U₀ ω) (V₀ ω) ∂P -
        C₂ ^ 2 * l2hInner h η₂ η₂ * (t : ℝ) +
        4 * C₁ ^ 2 * l2hInner h η₁ (centralDiffMatrix m h *ᵥ η₁) * (t : ℝ) +
        4 * C₁ ^ 2 * ∫ ω, (∫ s in Set.Ioc 0 t,
          l2hInner h (U_M s ω) (hadamardMul η₁ η₁) ∂nnvolume) ∂P := by
  rw [semiDiscrete_energy_prod_eq hW_cont hW_orth (isSymm_centralDiffMatrix m h) hsys hsq t,
    MeasureTheory.integral_prod_symm _ (integrable_l2hInner_hadamard_prod hW_cont hsys t),
    timeMeasure_def, ← nnvolume_def]

end SemiDiscrete

/-! ### 4. Fully-Discrete Central Difference Theorems 3.3 & 3.4 -/

section FullyDiscreteCD

private lemma eucl_step_state_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ}
    {P_k Q_k U_k V_k : Ω → Fin m → ℝ} {ΔB₀ ΔB₁ ΔB₂ : Ω → ℝ}
    (hP : MemLp P_k 2 P) (hQ : MemLp Q_k 2 P) (hU : MemLp U_k 2 P) (hV : MemLp V_k 2 P)
    (hind : IndepFun (fun ω ↦ (P_k ω, Q_k ω, U_k ω, V_k ω))
      (fun ω ↦ (ΔB₀ ω, ΔB₁ ω, ΔB₂ ω)) P) :
    IsStepStateIndep P
      (fun ω ↦ WithLp.toLp 2 (P_k ω)) (fun ω ↦ WithLp.toLp 2 (Q_k ω))
      (fun ω ↦ WithLp.toLp 2 (U_k ω)) (fun ω ↦ WithLp.toLp 2 (V_k ω)) ΔB₀ ΔB₁ ΔB₂ := by
  let e : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let φ : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
    fun z ↦ (e z.1, e z.2.1, e z.2.2.1, e z.2.2.2)
  exact ⟨e.lipschitzWith.comp_memLp (map_zero e) hP, e.lipschitzWith.comp_memLp (map_zero e) hQ,
    e.lipschitzWith.comp_memLp (map_zero e) hU, e.lipschitzWith.comp_memLp (map_zero e) hV,
    hind.comp (φ := φ) (by fun_prop) measurable_id⟩

private lemma l2hDiscCharge_eq_mul_eucl (h : ℝ) {m : ℕ} (P Q : Fin m → ℝ) :
    l2hDiscCharge h P Q = h * discCharge (WithLp.toLp 2 P) (WithLp.toLp 2 Q) := by
  simp only [l2hDiscCharge_def, discCharge_def, l2hInner_eq_mul_euclInner]; ring

private lemma l2hDiscEnergy_eq_mul_eucl {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (h : ℝ)
    (P Q U V : Fin m → ℝ) :
    l2hDiscEnergy A h P Q U V =
      h * discEnergy (euclMatrixLM A) (euclHadamardLM m)
        (WithLp.toLp 2 P) (WithLp.toLp 2 Q) (WithLp.toLp 2 U) (WithLp.toLp 2 V) := by
  simp only [l2hDiscEnergy_def, discEnergy_def, l2hInner_eq_mul_euclInner,
    euclMatrixLM_apply, euclHadamardLM_apply, ← WithLp.toLp_add]; ring

/-- **Theorem 3.3 (`\label{thm5.1}`, Eq. (3.12) of `SKGSAdd.tex`)**:
The central difference fully-discrete scheme `CEFD` preserves the discrete averaged charge
evolution law `𝔼[𝒩(P_M^n, Q_M^n)] = 𝔼[𝒩(P_M^0, Q_M^0)] + 2 C₁² ‖η₁‖_h² t_n` (`t_n = n Δt`). -/
theorem cefd_avg_charge_evolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {h C₁ Δt : ℝ}
    {η₁ : Fin m → ℝ} {P_d Q_d U_d V_d : ℕ → Ω → Fin m → ℝ} {ΔB₀ ΔB₁ ΔB₂ : ℕ → Ω → ℝ} {n : ℕ}
    (hNoise : ∀ k < n, IsStepNoiseIncrements P Δt (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hIndep : ∀ k < n,
      MemLp (P_d k) 2 P ∧ MemLp (Q_d k) 2 P ∧ MemLp (U_d k) 2 P ∧ MemLp (V_d k) 2 P ∧
      IndepFun (fun ω ↦ (P_d k ω, Q_d k ω, U_d k ω, V_d k ω))
        (fun ω ↦ (ΔB₀ k ω, ΔB₁ k ω, ΔB₂ k ω)) P)
    (hstep : ∀ k < n, ∀ ω : Ω,
      P_d (k + 1) ω = P_d k ω -
        Δt • ((centralDiffMatrix m h) *ᵥ ((1 / 2 : ℝ) • (Q_d (k + 1) ω + Q_d k ω)) +
          (1 / 2 : ℝ) • hadamardMul (U_d (k + 1) ω) (Q_d (k + 1) ω + Q_d k ω)) +
        (C₁ * ΔB₁ k ω) • η₁ + ((1 / 2 : ℝ) * Δt * C₁ * ΔB₀ k ω) •
          ((centralDiffMatrix m h) *ᵥ η₁ + hadamardMul (U_d (k + 1) ω) η₁) ∧
      Q_d (k + 1) ω = Q_d k ω +
        Δt • ((centralDiffMatrix m h) *ᵥ ((1 / 2 : ℝ) • (P_d (k + 1) ω + P_d k ω)) +
          (1 / 2 : ℝ) • hadamardMul (U_d (k + 1) ω) (P_d (k + 1) ω + P_d k ω)) -
        (C₁ * ΔB₀ k ω) • η₁ + ((1 / 2 : ℝ) * Δt * C₁ * ΔB₁ k ω) •
          ((centralDiffMatrix m h) *ᵥ η₁ + hadamardMul (U_d (k + 1) ω) η₁)) :
    ∫ ω, l2hDiscCharge h (P_d n ω) (Q_d n ω) ∂P =
      ∫ ω, l2hDiscCharge h (P_d 0 ω) (Q_d 0 ω) ∂P +
        2 * C₁ ^ 2 * l2hInner h η₁ η₁ * ((n : ℝ) * Δt) := by
  have heucl := cefd_avg_charge_general (C₁ := C₁) (Δt := Δt) (η₁ := WithLp.toLp 2 η₁)
    (P_d := fun k ω ↦ WithLp.toLp 2 (P_d k ω)) (Q_d := fun k ω ↦ WithLp.toLp 2 (Q_d k ω))
    (U_d := fun k ω ↦ WithLp.toLp 2 (U_d k ω)) (V_d := fun k ω ↦ WithLp.toLp 2 (V_d k ω))
    hNoise
    (fun k hk ↦
      let ⟨hP, hQ, hU, hV, hind⟩ := hIndep k hk; eucl_step_state_indep hP hQ hU hV hind)
    (fun k hk ω ↦ by
      obtain ⟨hP_eq, hQ_eq⟩ := hstep k hk ω
      have hp := congr_fun hP_eq; have hq := congr_fun hQ_eq
      apply detPQStep_charge_eq (euclMatrixLM (centralDiffMatrix m h)) (euclHadamardLM m)
        (euclInner_mulVec_symm (isSymm_centralDiffMatrix m h))
        (fun x y ↦ by ext i; exact mul_comm (WithLp.ofLp x i) (WithLp.ofLp y i))
        euclInner_hadamard_comm Δt (WithLp.toLp 2 (U_d (k + 1) ω)) <;>
        (ext i; simp only [euclMatrixLM_apply, euclHadamardLM_apply, Matrix.mulVec_add,
           Matrix.mulVec_sub, Matrix.mulVec_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
           WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
           hadamardMul_apply] at hp hq ⊢; linarith [hp i, hq i]))
  simp_rw [l2hDiscCharge_eq_mul_eucl, integral_const_mul, l2hInner_eq_mul_euclInner, heucl]; ring

/-- **Theorem 3.4 (`\label{thm5.2}`, Eq. (3.13) of `SKGSAdd.tex`)**:
The central difference fully-discrete scheme `CEFD` preserves the discrete averaged energy
evolution law `𝔼[ℋ(P_M^n, Q_M^n, U_M^n, V_M^n)] = 𝔼[ℋ(P_M^0, Q_M^0, U_M^0, V_M^0)] - C₂² 𝒬₂ t_n
+ 4 C₁² 𝒬̃₁ t_n + 4 C₁² ∑_{i=0}^{n-1} 𝔼[⟨U_M^i, η₁ · η₁⟩_h] Δt`. -/
theorem cefd_avg_energy_evolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {h C₁ C₂ Δt : ℝ}
    {η₁ η₂ : Fin m → ℝ} {P_d Q_d U_d V_d : ℕ → Ω → Fin m → ℝ} {ΔB₀ ΔB₁ ΔB₂ : ℕ → Ω → ℝ} {n : ℕ}
    (hH0_int : Integrable (fun ω ↦ l2hDiscEnergy (centralDiffMatrix m h) h
      (P_d 0 ω) (Q_d 0 ω) (U_d 0 ω) (V_d 0 ω)) P)
    (hNoise : ∀ k < n, IsStepNoiseIncrements P Δt (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hIndep : ∀ k < n,
      MemLp (P_d k) 2 P ∧ MemLp (Q_d k) 2 P ∧ MemLp (U_d k) 2 P ∧ MemLp (V_d k) 2 P ∧
      IndepFun (fun ω ↦ (P_d k ω, Q_d k ω, U_d k ω, V_d k ω))
        (fun ω ↦ (ΔB₀ k ω, ΔB₁ k ω, ΔB₂ k ω)) P)
    (hstep : ∀ k < n, ∀ ω : Ω,
      P_d (k + 1) ω = P_d k ω -
        Δt • ((centralDiffMatrix m h) *ᵥ ((1 / 2 : ℝ) • (Q_d (k + 1) ω + Q_d k ω)) +
          (1 / 2 : ℝ) • hadamardMul (U_d (k + 1) ω) (Q_d (k + 1) ω + Q_d k ω)) +
        (C₁ * ΔB₁ k ω) • η₁ + ((1 / 2 : ℝ) * Δt * C₁ * ΔB₀ k ω) •
          ((centralDiffMatrix m h) *ᵥ η₁ + hadamardMul (U_d (k + 1) ω) η₁) ∧
      Q_d (k + 1) ω = Q_d k ω +
        Δt • ((centralDiffMatrix m h) *ᵥ ((1 / 2 : ℝ) • (P_d (k + 1) ω + P_d k ω)) +
          (1 / 2 : ℝ) • hadamardMul (U_d (k + 1) ω) (P_d (k + 1) ω + P_d k ω)) -
        (C₁ * ΔB₀ k ω) • η₁ + ((1 / 2 : ℝ) * Δt * C₁ * ΔB₁ k ω) •
          ((centralDiffMatrix m h) *ᵥ η₁ + hadamardMul (U_d (k + 1) ω) η₁) ∧
      V_d (k + 1) ω = V_d k ω + ((1 / 2 : ℝ) * Δt) •
        ((centralDiffMatrix m h) *ᵥ ((1 / 2 : ℝ) • (U_d (k + 1) ω + U_d k ω)) -
          (1 / 2 : ℝ) • (U_d (k + 1) ω + U_d k ω) +
          hadamardMul (P_d k ω) (P_d k ω) + hadamardMul (Q_d k ω) (Q_d k ω)) +
        ((1 / 2 : ℝ) * C₂ * ΔB₂ k ω) • η₂ +
        Δt • ((C₁ * ΔB₁ k ω) • hadamardMul (P_d k ω) η₁ -
          (C₁ * ΔB₀ k ω) • hadamardMul (Q_d k ω) η₁ +
          ((1 / 2 : ℝ) * (ΔB₀ k ω ^ 2 + ΔB₁ k ω ^ 2) * C₁ ^ 2) • hadamardMul η₁ η₁) ∧
      U_d (k + 1) ω = U_d k ω + Δt • (V_d (k + 1) ω + V_d k ω) +
        ((1 / 2 : ℝ) * Δt * C₂ * ΔB₂ k ω) • η₂) :
    ∫ ω, l2hDiscEnergy (centralDiffMatrix m h) h (P_d n ω) (Q_d n ω) (U_d n ω) (V_d n ω) ∂P =
      ∫ ω, l2hDiscEnergy (centralDiffMatrix m h) h (P_d 0 ω) (Q_d 0 ω) (U_d 0 ω) (V_d 0 ω) ∂P -
        C₂ ^ 2 * l2hInner h η₂ η₂ * ((n : ℝ) * Δt) +
        4 * C₁ ^ 2 * l2hInner h η₁ ((centralDiffMatrix m h) *ᵥ η₁) * ((n : ℝ) * Δt) +
        4 * C₁ ^ 2 * ∑ k ∈ Finset.range n,
          (∫ ω, l2hInner h (U_d k ω) (hadamardMul η₁ η₁) ∂P) * Δt := by
  by_cases hh0 : h = 0
  · subst hh0; simp [l2hDiscEnergy_def, l2hInner_def]
  · let A_op := euclMatrixLM (centralDiffMatrix m h)
    let star_op := euclHadamardLM m
    let A_clm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      A_op.toContinuousLinearMap
    let star_blin :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      ({ toFun := fun x ↦ (star_op x).toContinuousLinearMap
         map_add' := fun x₁ x₂ ↦ by ext y; simp [star_op]
         map_smul' := fun r x ↦ by ext y; simp [star_op] } :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))).toContinuousLinearMap
    have hstar_comm : ∀ x y, star_op x y = star_op y x :=
      fun x y ↦ by ext i; exact mul_comm (WithLp.ofLp x i) (WithLp.ofLp y i)
    have hAclm : A_clm.toLinearMap = A_op := by
      ext x i
      exact congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ WithLp.ofLp v i)
        (congr_fun (LinearMap.coe_toContinuousLinearMap' A_op) x)
    have hstar_eq : toBilinLinearMap star_blin = star_op := by
      ext x y
      simp only [toBilinLinearMap_apply, star_blin, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
    have hH0_eucl : Integrable (fun ω ↦
        discEnergy A_clm.toLinearMap (toBilinLinearMap star_blin)
          (WithLp.toLp 2 (P_d 0 ω)) (WithLp.toLp 2 (Q_d 0 ω))
          (WithLp.toLp 2 (U_d 0 ω)) (WithLp.toLp 2 (V_d 0 ω))) P := by
      simp only [hAclm, hstar_eq]
      have hH0' : Integrable (fun ω ↦ h * discEnergy A_op star_op (WithLp.toLp 2 (P_d 0 ω))
          (WithLp.toLp 2 (Q_d 0 ω)) (WithLp.toLp 2 (U_d 0 ω)) (WithLp.toLp 2 (V_d 0 ω))) P := by
        simpa only [l2hDiscEnergy_eq_mul_eucl] using hH0_int
      simpa [hh0] using hH0'.const_mul h⁻¹
    have heucl := cefd_avg_energy_general A_clm star_blin
      (euclInner_mulVec_symm (isSymm_centralDiffMatrix m h)) hstar_comm
      (C₁ := C₁) (C₂ := C₂) (Δt := Δt)
      (η₁ := WithLp.toLp 2 η₁) (η₂ := WithLp.toLp 2 η₂)
      (P_d := fun k ω ↦ WithLp.toLp 2 (P_d k ω)) (Q_d := fun k ω ↦ WithLp.toLp 2 (Q_d k ω))
      (U_d := fun k ω ↦ WithLp.toLp 2 (U_d k ω)) (V_d := fun k ω ↦ WithLp.toLp 2 (V_d k ω))
      hH0_eucl hNoise
      (fun k hk ↦
        let ⟨hP, hQ, hU, hV, hind⟩ := hIndep k hk; eucl_step_state_indep hP hQ hU hV hind)
      (fun k hk ω ↦ by
        obtain ⟨hP_eq, hQ_eq, hV_eq, hU_eq⟩ := hstep k hk ω
        have hfull : IsCEFDFullStep A_op star_op C₁ C₂ Δt (ΔB₀ k ω) (ΔB₁ k ω) (ΔB₂ k ω)
            (WithLp.toLp 2 η₁) (WithLp.toLp 2 η₂)
            (WithLp.toLp 2 (P_d k ω)) (WithLp.toLp 2 (Q_d k ω))
            (WithLp.toLp 2 (U_d k ω)) (WithLp.toLp 2 (V_d k ω))
            (WithLp.toLp 2 (P_d (k + 1) ω)) (WithLp.toLp 2 (Q_d (k + 1) ω))
            (WithLp.toLp 2 (U_d (k + 1) ω)) (WithLp.toLp 2 (V_d (k + 1) ω)) := by
          have hp := congr_fun hP_eq; have hq := congr_fun hQ_eq
          have hv := congr_fun hV_eq; have hu := congr_fun hU_eq
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            (ext i; simp only [A_op, star_op, euclMatrixLM_apply, euclHadamardLM_apply,
               Matrix.mulVec_add, Matrix.mulVec_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
               WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
               hadamardMul_apply] at hp hq hv hu ⊢
             linarith [hp i, hq i, hv i, hu i])
        obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hdet⟩ :=
          (cefdFullStep_iff_split A_op star_op hstar_comm ..).mp hfull
        exact cefdDetStep_energy_eq A_op star_op
          (euclInner_mulVec_symm (isSymm_centralDiffMatrix m h)) hstar_comm
          euclInner_hadamard_comm hdet)
    have hAclm_apply (x) : A_clm x = A_op x :=
      congr_fun (LinearMap.coe_toContinuousLinearMap' A_op) x
    have hstar_apply (x y) : star_blin x y = star_op x y := by
      simp only [star_blin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    simp only [hAclm, hstar_eq, hAclm_apply, hstar_apply] at heucl
    simp only [l2hDiscEnergy_eq_mul_eucl, integral_const_mul, l2hInner_eq_mul_euclInner]
    have heucl' :
        ∫ (ω : Ω), discEnergy A_op star_op (WithLp.toLp 2 (P_d n ω)) (WithLp.toLp 2 (Q_d n ω))
          (WithLp.toLp 2 (U_d n ω)) (WithLp.toLp 2 (V_d n ω)) ∂P =
        ∫ (ω : Ω), discEnergy A_op star_op (WithLp.toLp 2 (P_d 0 ω)) (WithLp.toLp 2 (Q_d 0 ω))
          (WithLp.toLp 2 (U_d 0 ω)) (WithLp.toLp 2 (V_d 0 ω)) ∂P -
          C₂ ^ 2 * ⟪WithLp.toLp 2 η₂, WithLp.toLp 2 η₂⟫ * (↑n * Δt) +
          4 * C₁ ^ 2 * ⟪WithLp.toLp 2 η₁, A_op (WithLp.toLp 2 η₁)⟫ * (↑n * Δt) +
          4 * C₁ ^ 2 * ∑ x ∈ Finset.range n,
            Δt * ∫ (ω : Ω), ⟪WithLp.toLp 2 (U_d x ω),
              (star_op (WithLp.toLp 2 η₁)) (WithLp.toLp 2 η₁)⟫ ∂P := by
      simpa only [mul_comm (∫ ω, _ ∂P) Δt] using heucl
    dsimp only [A_op, star_op, euclMatrixLM_apply, euclHadamardLM_apply] at heucl'
    rw [heucl']; simp only [mul_add, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring

end FullyDiscreteCD


/-- **Remark 3.5 (Counterexample showing raw Eq. (3.15) violates averaged energy evolution)**:
On the 1-point central difference grid (`m = 1, h = 1`, `centralDiffMatrix 1 1 = ![ ![-2] ]`)
with `Δt = 1`, `C₁ = C₂ = 0`, and zero noise, starting from `(P₀, Q₀, U₀, V₀) = (1, 0, 0, 0)`,
the exact rational iterate `(P₁, Q₁, U₁, V₁) = (55/1513, -1512/1513, 1/7, 1/7)` satisfies every
equation of raw `MSP` (`IsMSPRawStep`) and preserves discrete charge (`1`), yet has
`l2hDiscEnergy (centralDiffMatrix 1 1) 1 P₁ Q₁ U₁ V₁ = -27/7 ≠ -4`. -/
theorem not_mspRaw_avg_energy_evolution :
    let h : ℝ := 1; let A := centralDiffMatrix 1 h
    let P₀ : Fin 1 → ℝ := fun _ ↦ 1; let Q₀ : Fin 1 → ℝ := fun _ ↦ 0
    let U₀ : Fin 1 → ℝ := fun _ ↦ 0; let V₀ : Fin 1 → ℝ := fun _ ↦ 0
    let P₁ : Fin 1 → ℝ := fun _ ↦ 55 / 1513; let Q₁ : Fin 1 → ℝ := fun _ ↦ -1512 / 1513
    let U₁ : Fin 1 → ℝ := fun _ ↦ 1 / 7; let V₁ : Fin 1 → ℝ := fun _ ↦ 1 / 7
    IsMSPRawStep (euclMatrixLM A) (euclHadamardLM 1) 0 0 1 0 0 0 0 0
      (WithLp.toLp 2 P₀) (WithLp.toLp 2 Q₀) (WithLp.toLp 2 U₀) (WithLp.toLp 2 V₀)
      (WithLp.toLp 2 P₁) (WithLp.toLp 2 Q₁) (WithLp.toLp 2 U₁) (WithLp.toLp 2 V₁) ∧
    l2hDiscCharge h P₁ Q₁ = l2hDiscCharge h P₀ Q₀ ∧
    l2hDiscEnergy A h P₁ Q₁ U₁ V₁ ≠ l2hDiscEnergy A h P₀ Q₀ U₀ V₀ := by
  intro h A P₀ Q₀ U₀ V₀ P₁ Q₁ U₁ V₁; refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [P₀, Q₀, U₀, V₀, P₁, Q₁, U₁, V₁, h, A, euclMatrixLM_apply, euclHadamardLM_apply,
        centralDiffMatrix_def, mulVec, dotProduct, Matrix.poissonTridiag_apply] <;> norm_num
  · simp [l2hDiscCharge_def, l2hInner_def, P₀, Q₀, P₁, Q₁, h]; norm_num
  · simp [l2hDiscEnergy_def, l2hInner_def, A, P₀, Q₀, U₀, V₀, P₁, Q₁, U₁, V₁, h,
      centralDiffMatrix_def, mulVec, dotProduct, Matrix.poissonTridiag_apply]; norm_num


end Papers.arxiv_2305_05117
