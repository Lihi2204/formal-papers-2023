module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, Tom Gur,
   "Provable Advantage in Quantum PAC Learning", arXiv:2309.10887,
   https://arxiv.org/abs/2309.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for Quantum PAC Learning with State-Preparation Oracles

This module defines the foundational mathematical objects from Sections 2 and 3 of
*Provable Advantage in Quantum PAC Learning* (`arXiv:2309.10887`):

## Main definitions

* `Papers.arxiv_2309_10887.classifierDist`: disagreement probability `d(h₁, h₂)` between two
  Boolean classifiers under a discrete distribution `D : PMF X`.
* `Papers.arxiv_2309_10887.IsApproxCorrect`: `ε`-approximate correctness `d(h, c) ≤ ε`.
* `Papers.arxiv_2309_10887.quantumSample`: coherent quantum sample state
  `|ψ_c⟩ = ∑ x, √(D x) |x, c x⟩`.
* `Papers.arxiv_2309_10887.tensorState`, `liftLeft`, `liftRight`: tensor product of pure states
  and register-lifted unitaries.
* `Papers.arxiv_2309_10887.IsStatePrepOracle`: predicate characterizing a unitary oracle `Q_c`
  mapping a known input state `|IN⟩` to `|ψ_c⟩ ⊗ |anc₀⟩`.
* `Papers.arxiv_2309_10887.QuantumOracleCircuit`: coherent quantum algorithm making `T` calls to
  `Q_c` or `Q_c†` interleaved with oracle-independent unitaries and ending with a classical readout.
* `Papers.arxiv_2309_10887.IsQuantumPACLearner`: `(ε, δ)`-quantum PAC learner in the
  state-preparation oracle model.
* `Papers.arxiv_2309_10887.coordRefl`, `stateRefl`, `groverOp`: reflection operators `I_G`,
  `I_|ψ⟩`, and the Grover iterate `D = -I_|ψ⟩ I_G`.

## Main results

* `Papers.arxiv_2309_10887.classifierDist_eq_toOuterMeasure`: bridge between `classifierDist` and
  `PMF.toOuterMeasure`.
* `Papers.arxiv_2309_10887.norm_quantumSample`: `‖quantumSample D c‖ = 1`.
* `Papers.arxiv_2309_10887.norm_run`: quantum oracle circuits preserve state norm.
* `Papers.arxiv_2309_10887.stateRefl_map_eq`: unitary conjugation law `I_{U v} = U I_v U†`.

## References

* W. Salmon, S. Strelchuk, T. Gur, *Provable Advantage in Quantum PAC Learning*,
  arXiv:2309.10887 (2023).
-/

public section

namespace Papers.arxiv_2309_10887

open Finset Cslib.Quantum Cslib.MachineLearning.PACLearning
open scoped BigOperators ENNReal ComplexConjugate

/-! ### Classifier distance and approximate correctness -/

section ClassifierDist

variable {X : Type*} [Fintype X]

/-- The disagreement probability `d(h₁, h₂) = P_{X ∼ D}[h₁ X ≠ h₂ X]` between two Boolean
classifiers under a discrete probability distribution `D : PMF X`. -/
noncomputable def classifierDist (D : PMF X) (h₁ h₂ : X → Bool) : ℝ :=
  ∑ x : X, if h₁ x ≠ h₂ x then (D x).toReal else 0

theorem classifierDist_nonneg (D : PMF X) (h₁ h₂ : X → Bool) :
    0 ≤ classifierDist D h₁ h₂ := by
  unfold classifierDist
  exact sum_nonneg fun x _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

theorem classifierDist_le_one (D : PMF X) (h₁ h₂ : X → Bool) :
    classifierDist D h₁ h₂ ≤ 1 := by
  unfold classifierDist
  calc
    (∑ x : X, if h₁ x ≠ h₂ x then (D x).toReal else 0)
        ≤ ∑ x : X, (D x).toReal :=
          sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := by
          rw [← ENNReal.toReal_sum (fun x _ => D.apply_ne_top x)]
          have hsum : ∑ x : X, D x = 1 := by
            simpa only [tsum_fintype] using D.tsum_coe
          rw [hsum, ENNReal.toReal_one]

@[simp]
theorem classifierDist_self (D : PMF X) (h : X → Bool) :
    classifierDist D h h = 0 := by
  simp [classifierDist]

theorem classifierDist_comm (D : PMF X) (h₁ h₂ : X → Bool) :
    classifierDist D h₁ h₂ = classifierDist D h₂ h₁ := by
  unfold classifierDist
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : h₁ x = h₂ x <;> simp [hx, ne_comm]

theorem classifierDist_triangle (D : PMF X) (h₁ h₂ h₃ : X → Bool) :
    classifierDist D h₁ h₃ ≤ classifierDist D h₁ h₂ + classifierDist D h₂ h₃ := by
  unfold classifierDist
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  cases h₁ x <;> cases h₂ x <;> cases h₃ x <;> simp [ENNReal.toReal_nonneg]

theorem classifierDist_eq_toOuterMeasure (D : PMF X) (h₁ h₂ : X → Bool) :
    ENNReal.ofReal (classifierDist D h₁ h₂) = D.toOuterMeasure {x | h₁ x ≠ h₂ x} := by
  classical
  unfold classifierDist
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun x _ => ?_
    by_cases hx : h₁ x ≠ h₂ x
    · simp [hx, Set.indicator, ENNReal.ofReal_toReal (D.apply_ne_top x)]
    · simp [hx, Set.indicator]
  · intro x _
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

theorem classifierDist_eq_toReal_toOuterMeasure (D : PMF X) (h₁ h₂ : X → Bool) :
    classifierDist D h₁ h₂ = (D.toOuterMeasure {x | h₁ x ≠ h₂ x}).toReal := by
  rw [← classifierDist_eq_toOuterMeasure, ENNReal.toReal_ofReal (classifierDist_nonneg D h₁ h₂)]

theorem classifierDist_eq_zero_iff (D : PMF X) (h₁ h₂ : X → Bool) :
    classifierDist D h₁ h₂ = 0 ↔ ∀ x ∈ D.support, h₁ x = h₂ x := by
  unfold classifierDist
  rw [sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h x hx
      have h0 := h x (mem_univ x)
      by_contra hne
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at h0
      have hpos : 0 < (D x).toReal :=
        ENNReal.toReal_pos ((D.mem_support_iff x).mp hx) (D.apply_ne_top x)
      linarith
    · intro h x _
      by_cases hx : x ∈ D.support
      · simp [h x hx]
      · have hDx : D x = 0 := not_not.mp (mt (D.mem_support_iff x).mpr hx)
        simp [hDx]
  · intro x _
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- A classifier `h` is `ε`-approximately correct for target concept `c` under `D` if
`d(h, c) ≤ ε`. -/
def IsApproxCorrect (D : PMF X) (c : X → Bool) (ε : ℝ) (h : X → Bool) : Prop :=
  classifierDist D h c ≤ ε

theorem isApproxCorrect_iff (D : PMF X) (c : X → Bool) (ε : ℝ) (h : X → Bool) :
    IsApproxCorrect D c ε h ↔ classifierDist D h c ≤ ε :=
  Iff.rfl

end ClassifierDist

/-! ### Quantum sample states and tensor products -/

section QuantumStates

variable {A B C : Type*}

/-- Tensor product `|ψ⟩ ⊗ |φ⟩` of two finite-dimensional pure states. -/
noncomputable def tensorState (ψ : EuclideanSpace ℂ A) (φ : EuclideanSpace ℂ B) :
    EuclideanSpace ℂ (A × B) :=
  WithLp.toLp 2 fun p => ψ.ofLp p.1 * φ.ofLp p.2

@[simp]
theorem tensorState_apply (ψ : EuclideanSpace ℂ A) (φ : EuclideanSpace ℂ B) (a : A) (b : B) :
    (tensorState ψ φ).ofLp (a, b) = ψ.ofLp a * φ.ofLp b := by
  rfl

theorem norm_sq_tensorState [Fintype A] [Fintype B]
    (ψ : EuclideanSpace ℂ A) (φ : EuclideanSpace ℂ B) :
    ‖tensorState ψ φ‖ ^ 2 = ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, tensorState_apply, norm_mul,
    mul_pow, ← mul_sum, ← sum_mul]

theorem norm_tensorState [Fintype A] [Fintype B]
    (ψ : EuclideanSpace ℂ A) (φ : EuclideanSpace ℂ B) :
    ‖tensorState ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖tensorState ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [norm_sq_tensorState, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

theorem inner_tensorState [Fintype A] [Fintype B]
    (ψ₁ ψ₂ : EuclideanSpace ℂ A) (φ₁ φ₂ : EuclideanSpace ℂ B) :
    inner ℂ (tensorState ψ₁ φ₁) (tensorState ψ₂ φ₂) =
      inner ℂ ψ₁ ψ₂ * inner ℂ φ₁ φ₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_prod_type, tensorState_apply,
    map_mul]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  ring

theorem tensorState_add_left (ψ₁ ψ₂ : EuclideanSpace ℂ A) (φ : EuclideanSpace ℂ B) :
    tensorState (ψ₁ + ψ₂) φ = tensorState ψ₁ φ + tensorState ψ₂ φ := by
  ext ⟨a, b⟩
  change (ψ₁ + ψ₂).ofLp a * φ.ofLp b = ψ₁.ofLp a * φ.ofLp b + ψ₂.ofLp a * φ.ofLp b
  simp only [WithLp.ofLp_add, Pi.add_apply]
  ring

theorem tensorState_add_right (ψ : EuclideanSpace ℂ A) (φ₁ φ₂ : EuclideanSpace ℂ B) :
    tensorState ψ (φ₁ + φ₂) = tensorState ψ φ₁ + tensorState ψ φ₂ := by
  ext ⟨a, b⟩
  change ψ.ofLp a * (φ₁ + φ₂).ofLp b = ψ.ofLp a * φ₁.ofLp b + ψ.ofLp a * φ₂.ofLp b
  simp only [WithLp.ofLp_add, Pi.add_apply]
  ring

theorem tensorState_smul_left (r : ℂ) (ψ : EuclideanSpace ℂ A) (φ : EuclideanSpace ℂ B) :
    tensorState (r • ψ) φ = r • tensorState ψ φ := by
  ext ⟨a, b⟩
  change (r • ψ).ofLp a * φ.ofLp b = r * (ψ.ofLp a * φ.ofLp b)
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem tensorState_smul_right (r : ℂ) (ψ : EuclideanSpace ℂ A) (φ : EuclideanSpace ℂ B) :
    tensorState ψ (r • φ) = r • tensorState ψ φ := by
  ext ⟨a, b⟩
  change ψ.ofLp a * (r • φ).ofLp b = r * (ψ.ofLp a * φ.ofLp b)
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Coherent quantum sample state `|ψ_c⟩ = ∑_{x ∈ X} √(D x) |x, c x⟩`. -/
noncomputable def quantumSample {X : Type*} (D : PMF X) (c : X → Bool) :
    EuclideanSpace ℂ (X × Bool) :=
  WithLp.toLp 2 fun p => if p.2 = c p.1 then (Real.sqrt (D p.1).toReal : ℂ) else 0

@[simp]
theorem quantumSample_apply {X : Type*} (D : PMF X) (c : X → Bool) (x : X) (b : Bool) :
    (quantumSample D c).ofLp (x, b) = if b = c x then (Real.sqrt (D x).toReal : ℂ) else 0 := by
  rfl

theorem norm_sq_quantumSample {X : Type*} [Fintype X] (D : PMF X) (c : X → Bool) :
    ‖quantumSample D c‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hinner : ∀ x : X, ∑ b : Bool, ‖(quantumSample D c).ofLp (x, b)‖ ^ 2 = (D x).toReal := by
    intro x
    rw [Fintype.sum_bool]
    cases hc : c x <;>
      simp [quantumSample_apply, hc, Real.sq_sqrt ENNReal.toReal_nonneg]
  simp_rw [hinner]
  rw [← ENNReal.toReal_sum (fun x _ => D.apply_ne_top x)]
  have hsum : ∑ x : X, D x = 1 := by
    simpa only [tsum_fintype] using D.tsum_coe
  rw [hsum, ENNReal.toReal_one]

@[simp]
theorem norm_quantumSample {X : Type*} [Fintype X] (D : PMF X) (c : X → Bool) :
    ‖quantumSample D c‖ = 1 := by
  have hsq : ‖quantumSample D c‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_quantumSample, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem measureProb_quantumSample {X : Type*} [Finite X]
    (D : PMF X) (c : X → Bool) (G : Finset (X × Bool)) :
    measureProb (quantumSample D c) G = (D.toOuterMeasure {x | (x, c x) ∈ G}).toReal := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  unfold measureProb
  have hG : G = univ.filter (fun p => p ∈ G) := by ext p; simp
  rw [hG, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  cases hc : c x <;> by_cases hmem : (x, c x) ∈ G <;>
    simp [hc, quantumSample_apply, Real.sq_sqrt ENNReal.toReal_nonneg]

/-- Applying a unitary `U` on the left register `A` and the identity on the right register `B`. -/
noncomputable def liftLeft [Fintype A] [Fintype B]
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) :
    EuclideanSpace ℂ (A × B) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × B) where
  toFun ψ := WithLp.toLp 2 fun p => (U (WithLp.toLp 2 fun a => ψ.ofLp (a, p.2))).ofLp p.1
  invFun ψ := WithLp.toLp 2 fun p => (U.symm (WithLp.toLp 2 fun a => ψ.ofLp (a, p.2))).ofLp p.1
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, b⟩
    have hadd : (WithLp.toLp 2 fun a' => (ψ₁ + ψ₂).ofLp (a', b)) =
        (WithLp.toLp 2 fun a' => ψ₁.ofLp (a', b)) + (WithLp.toLp 2 fun a' => ψ₂.ofLp (a', b)) := by
      ext a'; rfl
    change (U _).ofLp a = (U _).ofLp a + (U _).ofLp a
    rw [hadd, map_add]
    rfl
  map_smul' r ψ := by
    ext ⟨a, b⟩
    have hsmul : (WithLp.toLp 2 fun a' => (r • ψ).ofLp (a', b)) =
        r • (WithLp.toLp 2 fun a' => ψ.ofLp (a', b)) := by
      ext a'; rfl
    change (U _).ofLp a = r * (U _).ofLp a
    rw [hsmul, map_smul]
    rfl
  left_inv ψ := by
    ext ⟨a, b⟩
    have heq : (WithLp.toLp 2 fun a' =>
        (U (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b))).ofLp a') =
        U (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b)) := by ext a'; rfl
    change (U.symm _).ofLp a = ψ.ofLp (a, b)
    rw [heq, U.symm_apply_apply]
  right_inv ψ := by
    ext ⟨a, b⟩
    have heq : (WithLp.toLp 2 fun a' =>
        (U.symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b))).ofLp a') =
        U.symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b)) := by ext a'; rfl
    change (U _).ofLp a = ψ.ofLp (a, b)
    rw [heq, U.apply_symm_apply]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun p : A × B =>
        (U (WithLp.toLp 2 fun a => ψ.ofLp (a, p.2))).ofLp p.1 : EuclideanSpace ℂ (A × B))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm,
        sum_comm (s := univ) (t := univ) (f := fun a b => ‖ψ.ofLp (a, b)‖ ^ 2)]
      refine sum_congr rfl fun b _ => ?_
      change ∑ a : A, ‖(U (WithLp.toLp 2 fun a' => ψ.ofLp (a', b))).ofLp a‖ ^ 2 =
        ∑ a : A, ‖ψ.ofLp (a, b)‖ ^ 2
      rw [← EuclideanSpace.norm_sq_eq, U.norm_map, EuclideanSpace.norm_sq_eq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem liftLeft_apply [Fintype A] [Fintype B]
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
    (ψ : EuclideanSpace ℂ (A × B)) (a : A) (b : B) :
    (liftLeft U ψ).ofLp (a, b) = (U (WithLp.toLp 2 fun a' => ψ.ofLp (a', b))).ofLp a := by
  rfl

@[simp]
theorem liftLeft_symm [Fintype A] [Fintype B]
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) :
    (liftLeft (B := B) U).symm = liftLeft U.symm := by
  rfl

@[simp]
theorem liftLeft_tensorState [Fintype A] [Fintype B]
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
    (ψ : EuclideanSpace ℂ A) (φ : EuclideanSpace ℂ B) :
    liftLeft U (tensorState ψ φ) = tensorState (U ψ) φ := by
  ext ⟨a, b⟩
  have hsmul : (WithLp.toLp 2 fun a' => (tensorState ψ φ).ofLp (a', b)) = φ.ofLp b • ψ := by
    ext a'
    simp only [tensorState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [liftLeft_apply, hsmul, map_smul]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, tensorState_apply, mul_comm]

theorem liftLeft_trans [Fintype A] [Fintype B]
    (U V : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) :
    (liftLeft (B := B) U).trans (liftLeft V) = liftLeft (U.trans V) := by
  ext ψ ⟨a, b⟩
  rfl

/-- Applying the identity on the left register `A` and a unitary `V` on the right register `B`. -/
noncomputable def liftRight [Fintype A] [Fintype B]
    (V : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B) :
    EuclideanSpace ℂ (A × B) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × B) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm A B)).trans
    ((liftLeft V).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm A B)).symm)

@[simp]
theorem liftRight_apply [Fintype A] [Fintype B]
    (V : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (ψ : EuclideanSpace ℂ (A × B)) (a : A) (b : B) :
    (liftRight V ψ).ofLp (a, b) = (V (WithLp.toLp 2 fun b' => ψ.ofLp (a, b'))).ofLp b := by
  rfl

@[simp]
theorem liftRight_tensorState [Fintype A] [Fintype B]
    (V : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (ψ : EuclideanSpace ℂ A) (φ : EuclideanSpace ℂ B) :
    liftRight V (tensorState ψ φ) = tensorState ψ (V φ) := by
  ext ⟨a, b⟩
  have hsmul : (WithLp.toLp 2 fun b' => (tensorState ψ φ).ofLp (a, b')) = ψ.ofLp a • φ := by
    ext b'
    simp only [tensorState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [liftRight_apply, hsmul, map_smul]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, tensorState_apply]

end QuantumStates

/-! ### State-preparation oracles and quantum oracle circuits -/

/-- A coherent quantum algorithm making `T` calls to a state-preparation oracle `Q` or its inverse
`Q†`, interleaved with oracle-independent unitaries `step 0, …, step T`, and producing an output
in `O` via a computational-basis measurement followed by a classical readout map `out`. -/
@[ext]
structure QuantumOracleCircuit (X Anc W O : Type*) [Fintype X] [Fintype Anc] [Fintype W]
    (T : ℕ) where
  /-- Initial unit state (independent of the concept and distribution). -/
  init : EuclideanSpace ℂ (((X × Bool) × Anc) × W)
  /-- The initial state has unit norm. -/
  norm_init : ‖init‖ = 1
  /-- Query schedule: `false` calls `Q`, `true` calls `Q†`. -/
  isInv : Fin T → Bool
  /-- Oracle-independent unitaries applied before the first query and after each query. -/
  step : Fin (T + 1) →
    (EuclideanSpace ℂ (((X × Bool) × Anc) × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((X × Bool) × Anc) × W))
  /-- Classical readout function decoding a computational-basis measurement outcome. -/
  out : ((X × Bool) × Anc) × W → O

section QuantumOracleModel

variable {X Anc W O : Type*} [Fintype X] [Fintype Anc] [Fintype W]

/-- A unitary `Q` on `(X × Bool) × Anc` is a valid state-preparation oracle for `(D, c)` with
known input state `inState` and clean ancilla state `anc0` if `Q |IN⟩ = |ψ_c⟩ ⊗ |anc₀⟩`. -/
def IsStatePrepOracle (D : PMF X) (c : X → Bool)
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc))
    (anc0 : EuclideanSpace ℂ Anc)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)) : Prop :=
  Q inState = tensorState (quantumSample D c) anc0

theorem isStatePrepOracle_iff (D : PMF X) (c : X → Bool)
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (anc0 : EuclideanSpace ℂ Anc)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)) :
    IsStatePrepOracle D c inState anc0 Q ↔ Q inState = tensorState (quantumSample D c) anc0 :=
  Iff.rfl

/-- State of `alg` after the first `t ≤ T` oracle queries to `Q` / `Q†`. -/
noncomputable def QuantumOracleCircuit.runPrefix {T : ℕ}
    (alg : QuantumOracleCircuit X Anc W O T)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)) :
    (t : ℕ) → t ≤ T → EuclideanSpace ℂ (((X × Bool) × Anc) × W)
  | 0, _ => alg.step 0 alg.init
  | t + 1, ht =>
      alg.step ⟨t + 1, Nat.lt_succ_of_le ht⟩
        (liftLeft (if alg.isInv ⟨t, ht⟩ then Q.symm else Q)
          (alg.runPrefix Q t (Nat.le_of_succ_le ht)))

/-- Final quantum state produced by `alg` after all `T` queries to `Q` / `Q†`. -/
noncomputable def QuantumOracleCircuit.run {T : ℕ}
    (alg : QuantumOracleCircuit X Anc W O T)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)) :
    EuclideanSpace ℂ (((X × Bool) × Anc) × W) :=
  alg.runPrefix Q T le_rfl

theorem QuantumOracleCircuit.runPrefix_zero {T : ℕ}
    (alg : QuantumOracleCircuit X Anc W O T)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc))
    (h : 0 ≤ T) :
    alg.runPrefix Q 0 h = alg.step 0 alg.init := by
  rfl

theorem QuantumOracleCircuit.runPrefix_succ {T : ℕ}
    (alg : QuantumOracleCircuit X Anc W O T)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc))
    (t : ℕ) (ht : t + 1 ≤ T) :
    alg.runPrefix Q (t + 1) ht =
      alg.step ⟨t + 1, Nat.lt_succ_of_le ht⟩
        (liftLeft (if alg.isInv ⟨t, ht⟩ then Q.symm else Q)
          (alg.runPrefix Q t (Nat.le_of_succ_le ht))) := by
  rfl

theorem QuantumOracleCircuit.run_eq_runPrefix {T : ℕ}
    (alg : QuantumOracleCircuit X Anc W O T)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)) :
    alg.run Q = alg.runPrefix Q T le_rfl := by
  rfl

theorem QuantumOracleCircuit.norm_runPrefix {T : ℕ}
    (alg : QuantumOracleCircuit X Anc W O T)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc))
    (t : ℕ) (ht : t ≤ T) :
    ‖alg.runPrefix Q t ht‖ = 1 := by
  induction t with
  | zero =>
      rw [runPrefix_zero, LinearIsometryEquiv.norm_map, alg.norm_init]
  | succ t ih =>
      rw [runPrefix_succ, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
        ih (Nat.le_of_succ_le ht)]

theorem QuantumOracleCircuit.norm_run {T : ℕ}
    (alg : QuantumOracleCircuit X Anc W O T)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)) :
    ‖alg.run Q‖ = 1 :=
  alg.norm_runPrefix Q T le_rfl

/-- Classical output distribution of `alg` on oracle `Q`. -/
noncomputable def QuantumOracleCircuit.outputPMF {T : ℕ}
    (alg : QuantumOracleCircuit X Anc W O T)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)) :
    PMF O :=
  measureOut (alg.run Q) (alg.norm_run Q) alg.out

theorem QuantumOracleCircuit.outputPMF_eq_measureOut {T : ℕ}
    (alg : QuantumOracleCircuit X Anc W O T)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)) :
    alg.outputPMF Q = measureOut (alg.run Q) (alg.norm_run Q) alg.out := by
  rfl

/-- A `T`-query quantum circuit `alg` is an `(ε, δ)`-quantum PAC learner for concept class `C`
(with respect to oracle input state `inState` and ancilla `anc0`) if for every distribution
`D : PMF X`, every concept `c ∈ C`, and every valid state-preparation oracle `Q` for `(D, c)`,
`alg` outputs an `ε`-approximately correct hypothesis with probability at least `1 - δ`. -/
def IsQuantumPACLearner {T : ℕ} (C : ConceptClass X Bool) (ε δ : ℝ)
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc))
    (anc0 : EuclideanSpace ℂ Anc)
    (alg : QuantumOracleCircuit X Anc W (X → Bool) T) : Prop :=
  ∀ (D : PMF X) (c : X → Bool), c ∈ C →
    ∀ Q, IsStatePrepOracle D c inState anc0 Q →
      ENNReal.ofReal (1 - δ) ≤
        (alg.outputPMF Q).toOuterMeasure {h | IsApproxCorrect D c ε h}

theorem isQuantumPACLearner_iff_failure_le {T : ℕ} {C : ConceptClass X Bool} {ε δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} {anc0 : EuclideanSpace ℂ Anc}
    {alg : QuantumOracleCircuit X Anc W (X → Bool) T} :
    IsQuantumPACLearner C ε δ inState anc0 alg ↔
      ∀ (D : PMF X) (c : X → Bool), c ∈ C →
        ∀ Q, IsStatePrepOracle D c inState anc0 Q →
          (alg.outputPMF Q).toOuterMeasure {h | ε < classifierDist D h c} ≤ ENNReal.ofReal δ := by
  constructor <;> intro h D c hc Q hQ
  · have hgood := h D c hc Q hQ
    have hcompl : {h | ε < classifierDist D h c} = {h | IsApproxCorrect D c ε h}ᶜ := by
      ext f; simp [IsApproxCorrect, not_le]
    rw [hcompl]
    have hsum := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
      (alg.outputPMF Q) {h | IsApproxCorrect D c ε h}
    have h1 : ENNReal.ofReal (1 - δ) +
        (alg.outputPMF Q).toOuterMeasure {h | IsApproxCorrect D c ε h}ᶜ ≤ 1 := by
      calc ENNReal.ofReal (1 - δ) +
            (alg.outputPMF Q).toOuterMeasure {h | IsApproxCorrect D c ε h}ᶜ
          ≤ (alg.outputPMF Q).toOuterMeasure {h | IsApproxCorrect D c ε h} +
            (alg.outputPMF Q).toOuterMeasure {h | IsApproxCorrect D c ε h}ᶜ := by gcongr
        _ = 1 := hsum
    have h1' : ENNReal.ofReal (1 - δ) +
        (alg.outputPMF Q).toOuterMeasure {h | IsApproxCorrect D c ε h}ᶜ ≤
        ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by linarith) hδ0, sub_add_cancel, ENNReal.ofReal_one]
      exact h1
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h1'
  · have hbad := h D c hc Q hQ
    have hcompl : {h | IsApproxCorrect D c ε h}ᶜ = {h | ε < classifierDist D h c} := by
      ext f; simp [IsApproxCorrect, not_le]
    have hsum := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
      (alg.outputPMF Q) {h | IsApproxCorrect D c ε h}
    rw [hcompl] at hsum
    have h1 : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hδ0, sub_add_cancel, ENNReal.ofReal_one]
    have hle : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ ≤
        (alg.outputPMF Q).toOuterMeasure {h | IsApproxCorrect D c ε h} + ENNReal.ofReal δ := by
      rw [h1, ← hsum]
      gcongr
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle

end QuantumOracleModel

/-! ### Reflection operators and the Grover iterate -/

section Reflections

variable {ι : Type*} [Fintype ι]

/-- Reflection `I_S = 1 - 2 Π_S` about the orthogonal complement of `span { |i⟩ : i ∈ S }`. -/
noncomputable def coordRefl [DecidableEq ι] (S : Finset ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 fun i => (if i ∈ S then (-1 : ℂ) else 1) * ψ.ofLp i
  invFun ψ := WithLp.toLp 2 fun i => (if i ∈ S then (-1 : ℂ) else 1) * ψ.ofLp i
  map_add' ψ₁ ψ₂ := by ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; ring
  map_smul' r ψ := by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv ψ := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  right_inv ψ := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun i : ι =>
        (if i ∈ S then (-1 : ℂ) else 1) * ψ.ofLp i : EuclideanSpace ℂ ι)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem coordRefl_apply [DecidableEq ι] (S : Finset ι) (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (coordRefl S ψ).ofLp i = (if i ∈ S then (-1 : ℂ) else 1) * ψ.ofLp i := by
  rfl

/-- Reflection `I_|v⟩ = 1 - 2 |v⟩⟨v|` about the orthogonal complement of a unit vector `v`. -/
noncomputable def stateRefl (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := ψ - (2 * inner ℂ v ψ) • v
  invFun ψ := ψ - (2 * inner ℂ v ψ) • v
  map_add' ψ₁ ψ₂ := by
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' r ψ := by
    rw [inner_smul_right, smul_sub, smul_smul, mul_left_comm, RingHom.id_apply]
  left_inv ψ := by
    dsimp only
    have hvv : inner ℂ v v = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv]
      simp
    rw [inner_sub_right, inner_smul_right, hvv, mul_one]
    have hcoef : (2 : ℂ) * (inner ℂ v ψ - 2 * inner ℂ v ψ) = -(2 * inner ℂ v ψ) := by ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv ψ := by
    dsimp only
    have hvv : inner ℂ v v = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv]
      simp
    rw [inner_sub_right, inner_smul_right, hvv, mul_one]
    have hcoef : (2 : ℂ) * (inner ℂ v ψ - 2 * inner ℂ v ψ) = -(2 * inner ℂ v ψ) := by ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
  norm_map' ψ := by
    have hsq : ‖ψ - (2 * inner ℂ v ψ) • v‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [@norm_sub_sq ℂ, norm_smul, hv, mul_one, norm_mul, RCLike.norm_ofNat, mul_pow,
        inner_smul_right]
      have hconj : inner ℂ ψ v = conj (inner ℂ v ψ) := (inner_conj_symm ψ v).symm
      rw [hconj]
      have hre : RCLike.re ((2 * inner ℂ v ψ) * conj (inner ℂ v ψ)) =
          2 * ‖inner ℂ v ψ‖ ^ 2 := by
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          show (2 : ℂ) * ((‖inner ℂ v ψ‖ ^ 2 : ℝ) : ℂ) = ((2 * ‖inner ℂ v ψ‖ ^ 2 : ℝ) : ℂ) by
            push_cast; rfl]
        exact Complex.ofReal_re _
      rw [hre]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem stateRefl_apply (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) (ψ : EuclideanSpace ℂ ι) :
    stateRefl v hv ψ = ψ - (2 * inner ℂ v ψ) • v := by
  rfl

theorem stateRefl_self (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    stateRefl v hv v = -v := by
  have hvv : inner ℂ v v = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  rw [stateRefl_apply, hvv, mul_one, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]

theorem stateRefl_of_inner_eq_zero (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1)
    {w : EuclideanSpace ℂ ι} (hw : inner ℂ v w = 0) :
    stateRefl v hv w = w := by
  rw [stateRefl_apply, hw, mul_zero, zero_smul, sub_zero]

/-- Unitary conjugation law `I_{U v} = U I_v U†` (the algebraic core of Lemma 3.1). -/
theorem stateRefl_map_eq (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    stateRefl (U v) (by rw [U.norm_map, hv]) = U.symm.trans ((stateRefl v hv).trans U) := by
  ext ψ
  simp only [LinearIsometryEquiv.trans_apply, stateRefl_apply, map_sub, map_smul,
    U.apply_symm_apply]
  have hinner : inner ℂ (U v) ψ = inner ℂ v (U.symm ψ) := by
    conv_lhs => rw [← U.apply_symm_apply ψ]
    exact U.inner_map_map v (U.symm ψ)
  rw [hinner]

/-- Global sign-flip unitary `-1`. -/
noncomputable def negUnit : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := -ψ
  invFun ψ := -ψ
  map_add' _ _ := neg_add _ _
  map_smul' _ _ := (smul_neg _ _).symm
  left_inv := neg_neg
  right_inv := neg_neg
  norm_map' := norm_neg

@[simp]
theorem negUnit_apply (ψ : EuclideanSpace ℂ ι) : negUnit ψ = -ψ := by
  rfl

/-- The Grover iterate `D = -I_|v⟩ I_S` (equation `(10)` of `arXiv:2309.10887`). -/
noncomputable def groverOp [DecidableEq ι] (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1)
    (S : Finset ι) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (coordRefl S).trans ((stateRefl v hv).trans negUnit)

theorem groverOp_apply [DecidableEq ι] (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1)
    (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    groverOp v hv S ψ = -stateRefl v hv (coordRefl S ψ) := by
  rfl

end Reflections

end Papers.arxiv_2309_10887
