module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dogan Kutay Pekcan, Ender Ayanoglu,
   "Achieving Optimum Received Power with Elementwise Updates in the Least Number of Steps for
   Discrete-Phase RISs", arXiv:2311.07686 (v2), https://arxiv.org/abs/2311.07686, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3386559. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2311_07686.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef

/-!
# System Model, `(P2)` Reformulation, UPA Steering, and MISO Reduction

Formalizes the SISO cascaded channel, the rank-1 `(P2)` reformulation, the uniform planar array
(UPA) Kronecker steering vector, and the MISO Hadamard rank-1 positive semidefinite quadratic form
reduction.

## Main declarations

- `cascadedChannel`, `siso_receivedGain_eq`: SISO RIS cascaded channel $\mathbf{h}_u^* \odot
  \mathbf{h}_b$.
- `p2Vec`, `rankOneMatrix`, `p2Objective`, `p2Objective_conj_eq_receivedPower`, `p2_max_eq_p1_max`:
  equivalence of `(P1)` and `(P2)`.
- `ulaSteeringY`, `ulaSteeringZ`, `upaSteering`, `upaSteering_norm_sq`: UPA steering vector.
- `misoPMatrix`, `misoRMatrix`, `misoQMatrix`, `misoQMatrix_posSemidef`,
  `miso_power_eq_quadForm`, `miso_quadForm_eq_eigenvector_norm_sq`: MISO reduction.

## Source correspondence

- `SystemModel.tex` (`\label{eq:rxSISO}`, `(P2)`,
  `\label{eq:rxMISOangle}`, `\label{eq:MISOpower}`)
- `ChannelModel.tex` (`\label{eq:arrayresp}`)
-/

public section
noncomputable section

namespace Papers.arxiv_2311_07686

open Complex Real
open scoped ComplexOrder Kronecker Matrix

/-- Effective cascaded channel $\mathbf{h} = \mathbf{h}_u^* \odot \mathbf{h}_b$. -/
def cascadedChannel {N : ℕ} (h_u h_b : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ star (h_u n) * h_b n

@[simp]
theorem cascadedChannel_apply {N : ℕ} (h_u h_b : Fin N → ℂ) (n : Fin N) :
    cascadedChannel h_u h_b n = star (h_u n) * h_b n := by
  unfold cascadedChannel; rfl

lemma siso_receivedGain_eq {N : ℕ} (h₀ : ℂ) (h_u h_b : Fin N → ℂ) (θ : Fin N → ℝ) :
    (∑ n : Fin N, star (h_u n) * (unitPhasor (θ n) * h_b n)) + h₀ =
      receivedGain h₀ (cascadedChannel h_u h_b) θ := by
  rw [receivedGain_def, cascadedGain_def, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [cascadedChannel_apply]
  ring

/-- Augmented vector $\mathbf{v} = [\mathbf{h}, h_0]^T \in \mathbb{C}^{N+1}$ for `(P2)`. -/
def p2Vec {N : ℕ} (h : Fin N → ℂ) (h₀ : ℂ) : Fin (N + 1) → ℂ := Fin.snoc h h₀

@[simp]
theorem p2Vec_castSucc {N : ℕ} (h : Fin N → ℂ) (h₀ : ℂ) (n : Fin N) :
    p2Vec h h₀ n.castSucc = h n := by
  unfold p2Vec
  simp

@[simp]
theorem p2Vec_last {N : ℕ} (h : Fin N → ℂ) (h₀ : ℂ) :
    p2Vec h h₀ (Fin.last N) = h₀ := by
  unfold p2Vec
  simp

/-- Rank-$1$ outer product $\mathbf{v} \mathbf{v}^H$. -/
def rankOneMatrix {M : Type*} (v : M → ℂ) : Matrix M M ℂ := Matrix.vecMulVec v (star v)

@[simp]
theorem rankOneMatrix_apply {M : Type*} (v : M → ℂ) (i j : M) :
    rankOneMatrix v i j = v i * star (v j) := by
  unfold rankOneMatrix; rfl

lemma rankOneMatrix_mulVec {N : ℕ} (v : Fin N → ℂ) :
    rankOneMatrix v *ᵥ v = (∑ i : Fin N, (‖v i‖ ^ 2 : ℂ)) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rankOneMatrix_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ j : Fin N, v i * star (v j) * v j
      = v i * ∑ j : Fin N, v j * star (v j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (∑ j : Fin N, (‖v j‖ ^ 2 : ℂ)) * v i := by
        rw [mul_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast

/-- The `(P2)` inner-product objective $|\mathbf{v}^H \bar{\mathbf{w}}|^2$. -/
def p2Objective {N : ℕ} (K : ℕ) (v : Fin (N + 1) → ℂ)
    (k : Fin (N + 1) → Fin K) : ℝ :=
  ‖∑ i : Fin (N + 1), star (v i) * unitPhasor (discretePhase K (k i))‖ ^ 2

theorem p2Objective_def {N : ℕ} (K : ℕ) (v : Fin (N + 1) → ℂ) (k : Fin (N + 1) → Fin K) :
    p2Objective K v k =
      ‖∑ i : Fin (N + 1), star (v i) * unitPhasor (discretePhase K (k i))‖ ^ 2 := by
  unfold p2Objective; rfl

lemma p2Objective_conj_eq_receivedPower {N : ℕ} {K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (k : Fin (N + 1) → Fin K) :
    p2Objective K (star (p2Vec h h₀)) k =
      receivedPower h₀ h (fun n ↦
        discretePhase K ⟨((k n.castSucc : ℕ) + K - (k (Fin.last N) : ℕ)) % K,
          Nat.mod_lt _ hK⟩) := by
  have hsplit := Fin.sum_univ_castSucc (fun i ↦
    star (star (p2Vec h h₀) i) * unitPhasor (discretePhase K (k i)))
  have hunit : ‖unitPhasor (discretePhase K (k (Fin.last N)))‖ = 1 := norm_unitPhasor _
  rw [p2Objective_def, hsplit, receivedPower_def, receivedGain_def, cascadedGain_def]
  have hfactor :
      (∑ i : Fin N, star (star (p2Vec h h₀) i.castSucc) *
          unitPhasor (discretePhase K (k i.castSucc))) +
        star (star (p2Vec h h₀) (Fin.last N)) *
          unitPhasor (discretePhase K (k (Fin.last N))) =
      unitPhasor (discretePhase K (k (Fin.last N))) *
        (h₀ + ∑ n : Fin N, h n * unitPhasor (discretePhase K
          ⟨((k n.castSucc : ℕ) + K - (k (Fin.last N) : ℕ)) % K, Nat.mod_lt _ hK⟩)) := by
    simp only [Pi.star_apply, star_star, p2Vec_castSucc, p2Vec_last]
    rw [mul_add, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hphase : unitPhasor (discretePhase K (k (Fin.last N))) *
          unitPhasor (discretePhase K
            ⟨((k n.castSucc : ℕ) + K - (k (Fin.last N) : ℕ)) % K, Nat.mod_lt _ hK⟩) =
          unitPhasor (discretePhase K (k n.castSucc)) := by
        rw [← unitPhasor_mul_phaseStep_nat K _ hK, ← unitPhasor_add]
        have hle : (k (Fin.last N) : ℕ) ≤ (k n.castSucc : ℕ) + K := by
          have := (k (Fin.last N)).isLt
          omega
        have hsum : discretePhase K (k (Fin.last N)) +
            (((k n.castSucc : ℕ) + K - (k (Fin.last N) : ℕ) : ℕ) : ℝ) * phaseStep K =
            discretePhase K (k n.castSucc) + (1 : ℤ) * (2 * Real.pi) := by
          rw [discretePhase_def, discretePhase_def, Nat.cast_sub hle, Nat.cast_add]
          have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
          rw [phaseStep_def]
          field_simp
          ring
        rw [hsum, unitPhasor_add_int_mul_two_pi]
      calc
        h n * unitPhasor (discretePhase K (k n.castSucc))
          = h n * (unitPhasor (discretePhase K (k (Fin.last N))) *
              unitPhasor (discretePhase K
                ⟨((k n.castSucc : ℕ) + K - (k (Fin.last N) : ℕ)) % K, Nat.mod_lt _ hK⟩)) := by
            rw [hphase]
        _ = unitPhasor (discretePhase K (k (Fin.last N))) *
              (h n * unitPhasor (discretePhase K
                ⟨((k n.castSucc : ℕ) + K - (k (Fin.last N) : ℕ)) % K, Nat.mod_lt _ hK⟩)) := by
            ring
  rw [hfactor, norm_mul, hunit, one_mul]

lemma p2_max_eq_p1_max {N : ℕ} {K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    (∀ k : Fin (N + 1) → Fin K,
        ∃ k₁ : Fin N → Fin K, p2Objective K (star (p2Vec h h₀)) k =
          receivedPower h₀ h (configPhases K k₁)) ∧
      (∀ k₁ : Fin N → Fin K,
        ∃ k : Fin (N + 1) → Fin K, p2Objective K (star (p2Vec h h₀)) k =
          receivedPower h₀ h (configPhases K k₁)) := by
  refine ⟨fun k ↦ ⟨fun n ↦ ⟨((k n.castSucc : ℕ) + K - (k (Fin.last N) : ℕ)) % K,
      Nat.mod_lt _ hK⟩, ?_⟩, ?_⟩
  · convert p2Objective_conj_eq_receivedPower hK h₀ h k using 2
    ext n
    simp [configPhases_apply]
  · intro k₁
    refine ⟨Fin.snoc k₁ ⟨0, hK⟩, ?_⟩
    rw [p2Objective_conj_eq_receivedPower hK h₀ h]
    congr 1
    ext n
    simp [configPhases_apply, Fin.snoc_castSucc, Fin.snoc_last, Nat.mod_eq_of_lt (k₁ n).isLt]

/-! ### Uniform Planar Array (UPA) Steering and MISO Rank-1 Reduction -/

/-- ULA steering vector along the $y$-axis (`ChannelModel.tex`). -/
def ulaSteeringY (N_y : ℕ) (d_y lam ϑ φ : ℝ) : Matrix (Fin N_y) (Fin 1) ℂ :=
  Matrix.of fun m _ ↦
    unitPhasor (-2 * Real.pi * (m : ℝ) * (d_y / lam) * Real.sin ϑ * Real.sin φ)

/-- ULA steering vector along the $z$-axis (`ChannelModel.tex`). -/
def ulaSteeringZ (N_z : ℕ) (d_z lam ϑ : ℝ) : Matrix (Fin N_z) (Fin 1) ℂ :=
  Matrix.of fun m _ ↦ unitPhasor (-2 * Real.pi * (m : ℝ) * (d_z / lam) * Real.cos ϑ)

/-- UPA steering column vector $\mathbf{a}(\vartheta, \varphi) =
$\mathbf{a}_y \otimes \mathbf{a}_z$. -/
def upaSteering (N_y N_z : ℕ) (d_y d_z lam ϑ φ : ℝ) :
    Matrix (Fin N_y × Fin N_z) (Fin 1 × Fin 1) ℂ :=
  ulaSteeringY N_y d_y lam ϑ φ ⊗ₖ ulaSteeringZ N_z d_z lam ϑ

lemma upaSteering_entry_norm {N_y N_z : ℕ} (d_y d_z lam ϑ φ : ℝ)
    (i : Fin N_y × Fin N_z) (j : Fin 1 × Fin 1) :
    ‖upaSteering N_y N_z d_y d_z lam ϑ φ i j‖ = 1 := by
  simp [upaSteering, ulaSteeringY, ulaSteeringZ, norm_unitPhasor]

lemma upaSteering_norm_sq {N_y N_z : ℕ} (d_y d_z lam ϑ φ : ℝ) :
    (∑ i : Fin N_y × Fin N_z, ‖upaSteering N_y N_z d_y d_z lam ϑ φ i (0, 0)‖ ^ 2) =
      (N_y * N_z : ℝ) := by
  simp [upaSteering_entry_norm]

/-- MISO rank-1 matrix $\mathbf{P} = (\mathbf{C}\mathbf{x})(\mathbf{C}\mathbf{x})^H$. -/
def misoPMatrix {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℂ) (x : Fin M → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  rankOneMatrix (C *ᵥ x)

/-- MISO rank-1 matrix $\mathbf{R} = \mathbf{b}^H \mathbf{b}$. -/
def misoRMatrix {N : ℕ} (b : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  rankOneMatrix (star b)

/-- MISO Hadamard product matrix $\mathbf{Q} = \mathbf{P}^T \odot \mathbf{R}$. -/
def misoQMatrix {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℂ) (x : Fin M → ℂ) (b : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (misoPMatrix C x)ᵀ ⊙ misoRMatrix b

lemma misoQMatrix_eq_rankOne {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℂ) (x : Fin M → ℂ)
    (b : Fin N → ℂ) :
    misoQMatrix C x b = rankOneMatrix (fun n ↦ star (b n * (C *ᵥ x) n)) := by
  ext i j
  simp only [misoQMatrix, Matrix.hadamard_apply, Matrix.transpose_apply, misoPMatrix, misoRMatrix,
    rankOneMatrix_apply, Pi.star_apply, star_star, star_mul']
  ring

lemma rankOneMatrix_posSemidef {N : ℕ} (v : Fin N → ℂ) :
    (rankOneMatrix v).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [rankOneMatrix_apply, mul_comm]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hinner : ∀ i : Fin N,
        (x.sum fun j xj ↦ star (x i) * rankOneMatrix v i j * xj) =
          ∑ j : Fin N, star (x i) * rankOneMatrix v i j * x j :=
      fun i ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
    simp_rw [hinner]
    set s : ℂ := ∑ i : Fin N, star (v i) * x i
    have hfactor : (∑ i : Fin N, ∑ j : Fin N,
        star (x i) * rankOneMatrix v i j * x j) = star s * s := by
      simp only [s, rankOneMatrix_apply, star_sum, star_mul', star_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfactor]
    exact star_mul_self_nonneg s

lemma misoQMatrix_posSemidef {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℂ) (x : Fin M → ℂ)
    (b : Fin N → ℂ) : (misoQMatrix C x b).PosSemidef := by
  rw [misoQMatrix_eq_rankOne]
  exact rankOneMatrix_posSemidef _

lemma miso_power_eq_quadForm {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℂ) (x : Fin M → ℂ)
    (b : Fin N → ℂ) (w : Fin N → ℂ) :
    (‖∑ n : Fin N, b n * w n * (C *ᵥ x) n‖ ^ 2 : ℂ) =
      star w ⬝ᵥ (misoQMatrix C x b *ᵥ w) := by
  rw [misoQMatrix_eq_rankOne]
  have hsum :
      star w ⬝ᵥ (rankOneMatrix (fun n ↦ star (b n * (C *ᵥ x) n)) *ᵥ w) =
        (∑ i : Fin N, star (w i) * star (b i * (C *ᵥ x) i)) *
          (∑ j : Fin N, (b j * (C *ᵥ x) j) * w j) := by
    simp only [dotProduct, Matrix.mulVec, rankOneMatrix_apply, star_star, Pi.star_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  have hconj :
      star (∑ j : Fin N, b j * w j * (C *ᵥ x) j) =
        ∑ i : Fin N, star (w i) * star (b i * (C *ᵥ x) i) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [star_mul']
    ring
  have hterm : (∑ j : Fin N, (b j * (C *ᵥ x) j) * w j) =
      ∑ j : Fin N, b j * w j * (C *ᵥ x) j := by
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hconj, hterm]
  have hsq : (‖∑ j : Fin N, b j * w j * (C *ᵥ x) j‖ ^ 2 : ℂ) =
      (∑ j : Fin N, b j * w j * (C *ᵥ x) j) * star (∑ j : Fin N, b j * w j * (C *ᵥ x) j) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [hsq, mul_comm]

lemma miso_quadForm_eq_eigenvector_norm_sq {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℂ)
    (x : Fin M → ℂ) (b : Fin N → ℂ) (w : Fin N → ℂ) :
    let z : Fin N → ℂ := fun n ↦ star (b n * (C *ᵥ x) n)
    (‖star z ⬝ᵥ w‖ ^ 2 : ℂ) = star w ⬝ᵥ (misoQMatrix C x b *ᵥ w) := by
  intro z
  rw [← miso_power_eq_quadForm]
  have hdot : star z ⬝ᵥ w = ∑ n : Fin N, b n * w n * (C *ᵥ x) n := by
    simp only [dotProduct, z, Pi.star_apply, star_star]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hdot]

end Papers.arxiv_2311_07686
