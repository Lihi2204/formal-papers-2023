module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RISs: Signal Modeling,
   Asymptotic Analysis, and Beamforming Design", arXiv:2301.00161 (v1),
   https://arxiv.org/abs/2301.00161v1, DOI: https://doi.org/10.1109/GLOBECOM48099.2022.10001687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00161/README.md.
-/

public import Papers.arxiv_2301_00161.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex QCQP Subproblems $\mathcal{P}_2$ and $\mathcal{P}_3$

Formalization of the transmit precoding QCQP subproblem $\mathcal{P}_2$ (Eqs. (13)–(14),
`eqn:varibles`, `eqn:problem_9`) and the active RIS reflect beamforming QCQP subproblem
$\mathcal{P}_3$ (Eqs. (15)–(16), `eqn:problem_10`) from Section IV, Subsubsections 3–4 of
`arXiv:2301.00161v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_00161.stackPrecoding`, `Papers.arxiv_2301_00161.unstackPrecoding`,
  `Papers.arxiv_2301_00161.precodingLinearVec`, `Papers.arxiv_2301_00161.precodingQuadMat`,
  `Papers.arxiv_2301_00161.precodingConstraintMat`,
  `Papers.arxiv_2301_00161.precodingPowerBound`,
  `Papers.arxiv_2301_00161.precodingConstOffset`, `Papers.arxiv_2301_00161.precodingQCQPObj`,
  `Papers.arxiv_2301_00161.IsFeasibleP2`: matrix-vector carriers, concave quadratic objective,
  and quadratic power constraints for BS precoding subproblem $\mathcal{P}_2$.
* `Papers.arxiv_2301_00161.surrogateSumRate_eq_precodingQCQPObj`,
  `Papers.arxiv_2301_00161.isFeasibleMerged_iff_isFeasibleP2`,
  `Papers.arxiv_2301_00161.posSemidef_precodingQuadMat`,
  `Papers.arxiv_2301_00161.posSemidef_precodingConstraintMat`: exact objective and constraint
  equivalence and positive semidefiniteness for $\mathcal{P}_2$.
* `Papers.arxiv_2301_00161.risLinearVec`, `Papers.arxiv_2301_00161.risQuadMat`,
  `Papers.arxiv_2301_00161.risConstraintMat`, `Papers.arxiv_2301_00161.risConstOffset`,
  `Papers.arxiv_2301_00161.risQCQPObj`, `Papers.arxiv_2301_00161.IsFeasibleP3`: matrix-vector
  carriers, concave quadratic objective, and RIS power constraint for subproblem $\mathcal{P}_3$.
* `Papers.arxiv_2301_00161.surrogateSumRate_eq_risQCQPObj`,
  `Papers.arxiv_2301_00161.isFeasibleMerged_iff_isFeasibleP3`,
  `Papers.arxiv_2301_00161.posSemidef_risQuadMat`,
  `Papers.arxiv_2301_00161.posDef_risConstraintMat`: exact objective and constraint equivalence,
  positive semidefiniteness of $\mathbf{\Omega}$, and strict positive definiteness of
  $\mathbf{\Pi}$ when $\sigma_v^2 > 0$.

## Source correspondence

* Section IV, Subsubsection 3 (Eqs. (13)–(14), `eqn:varibles`, `eqn:problem_9`): `stackPrecoding`,
  `unstackPrecoding`, `precodingLinearVec`, `precodingQuadMat`, `precodingConstraintMat`,
  `precodingPowerBound`, `precodingQCQPObj`, `IsFeasibleP2`, `surrogateSumRate_eq_precodingQCQPObj`,
  `isFeasibleMerged_iff_isFeasibleP2`, `posSemidef_precodingQuadMat`,
  `posSemidef_precodingConstraintMat`. (In Eq. (13a), `eqn:varibles`, where $\mathbf{b}_k$ is
  defined for $k \in \{1, \dots, K\}$, `precodingLinearVec` stacks all $K$ user blocks over
  `Fin K × Fin M`, matching $\mathbf{w} \in \mathbb{C}^{KM}$ rather than the printed subscript $N$.)
* Section IV, Subsubsection 4 (Eqs. (15)–(16), `eqn:problem_10`): `risLinearVec`, `risQuadMat`,
  `risConstraintMat`, `risQCQPObj`, `IsFeasibleP3`, `surrogateSumRate_eq_risQCQPObj`,
  `isFeasibleMerged_iff_isFeasibleP3`, `posSemidef_risQuadMat`, `posDef_risConstraintMat`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2301_00161

/-! ### Convex QCQP Subproblem $\mathcal{P}_2$ (Transmit Precoding) -/

/-- Stack user precoding vectors `w : Fin K → Fin M → ℂ` into a vector over `Fin K × Fin M`. -/
def stackPrecoding {M K : ℕ} (w : Fin K → Fin M → ℂ) : Fin K × Fin M → ℂ := fun p ↦ w p.1 p.2

/-- Definitional unfolding of `stackPrecoding`. -/
theorem stackPrecoding_def {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    stackPrecoding w = fun p ↦ w p.1 p.2 := rfl

@[simp, grind =]
theorem stackPrecoding_apply {M K : ℕ} (w : Fin K → Fin M → ℂ) (k : Fin K) (m : Fin M) :
    stackPrecoding w (k, m) = w k m := rfl

/-- Unstack a vector over `Fin K × Fin M` into per-user precoding vectors. -/
def unstackPrecoding {M K : ℕ} (v : Fin K × Fin M → ℂ) : Fin K → Fin M → ℂ := fun k m ↦ v (k, m)

/-- Definitional unfolding of `unstackPrecoding`. -/
theorem unstackPrecoding_def {M K : ℕ} (v : Fin K × Fin M → ℂ) :
    unstackPrecoding v = fun k m ↦ v (k, m) := rfl

@[simp, grind =]
theorem unstackPrecoding_apply {M K : ℕ} (v : Fin K × Fin M → ℂ) (k : Fin K) (m : Fin M) :
    unstackPrecoding v k m = v (k, m) := rfl

@[simp]
theorem unstackPrecoding_stackPrecoding {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    unstackPrecoding (stackPrecoding w) = w := rfl

@[simp]
theorem stackPrecoding_unstackPrecoding {M K : ℕ} (v : Fin K × Fin M → ℂ) :
    stackPrecoding (unstackPrecoding v) = v := rfl

/-- Stacked linear coefficient vector $\mathbf{b}$ in subproblem $\mathcal{P}_2$. -/
def precodingLinearVec {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) : Fin K × Fin M → ℂ :=
  fun (k, m) ↦ (Real.sqrt (1 + ρ k) : ℂ) * ϖ k * equivChannel net (risBeamformingMatrix ψ) k m

/-- Definitional unfolding of `precodingLinearVec`. -/
theorem precodingLinearVec_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) :
    precodingLinearVec net ψ ρ ϖ = fun (k, m) ↦
      (Real.sqrt (1 + ρ k) : ℂ) * ϖ k * equivChannel net (risBeamformingMatrix ψ) k m := rfl

@[simp, grind =]
theorem precodingLinearVec_apply {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) (k : Fin K) (m : Fin M) :
    precodingLinearVec net ψ ρ ϖ (k, m) = (Real.sqrt (1 + ρ k) : ℂ) * ϖ k *
      equivChannel net (risBeamformingMatrix ψ) k m := rfl

/-- Hermitian quadratic objective matrix $\mathbf{A}$ in subproblem $\mathcal{P}_2$. -/
def precodingQuadMat {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ϖ : Fin K → ℂ) : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ :=
  Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ)
    (∑ k : Fin K, ((‖ϖ k‖ ^ 2 : ℝ) : ℂ) •
      Matrix.vecMulVec (equivChannel net (risBeamformingMatrix ψ) k)
        (equivChannelConj net (risBeamformingMatrix ψ) k))

/-- Definitional unfolding of `precodingQuadMat`. -/
theorem precodingQuadMat_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ϖ : Fin K → ℂ) :
    precodingQuadMat net ψ ϖ =
      Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ)
        (∑ k : Fin K, ((‖ϖ k‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (equivChannel net (risBeamformingMatrix ψ) k)
            (equivChannelConj net (risBeamformingMatrix ψ) k)) := rfl

/-- Hermitian quadratic RIS-power constraint matrix $\mathbf{\Xi}$ in subproblem $\mathcal{P}_2$. -/
def precodingConstraintMat {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ :=
  Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ)
    (net.Gᴴ * (risBeamformingMatrix ψ)ᴴ * risBeamformingMatrix ψ * net.G)

/-- Definitional unfolding of `precodingConstraintMat`. -/
theorem precodingConstraintMat_def {M K N : ℕ} (net : ActiveRISNetwork M K N) (ψ : Fin N → ℂ) :
    precodingConstraintMat net ψ =
      Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ)
        (net.Gᴴ * (risBeamformingMatrix ψ)ᴴ * risBeamformingMatrix ψ * net.G) := rfl

/-- Remaining active RIS reflection power budget
$P_{\mathrm{m}}^{\max} = P_{\mathrm{A}}^{\max} - \|\mathbf{\Psi}\|_F^2 \sigma_v^2$. -/
def precodingPowerBound {M K N : ℕ} (net : ActiveRISNetwork M K N) (ψ : Fin N → ℂ) : ℝ :=
  net.pAMax - (∑ n : Fin N, ‖ψ n‖ ^ 2) * net.σvSq

/-- Definitional unfolding of `precodingPowerBound`. -/
theorem precodingPowerBound_def {M K N : ℕ} (net : ActiveRISNetwork M K N) (ψ : Fin N → ℂ) :
    precodingPowerBound net ψ = net.pAMax - (∑ n : Fin N, ‖ψ n‖ ^ 2) * net.σvSq := rfl

/-- Constant offset between `surrogateSumRate` and `precodingQCQPObj`. -/
def precodingConstOffset {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) : ℝ :=
  (∑ k : Fin K, Real.log (1 + ρ k)) - (∑ k : Fin K, ρ k) -
    ∑ k : Fin K, ‖ϖ k‖ ^ 2 *
      (risNoiseGainSq net (risBeamformingMatrix ψ) k * net.σvSq + net.σSq)

/-- Definitional unfolding of `precodingConstOffset`. -/
theorem precodingConstOffset_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) :
    precodingConstOffset net ψ ρ ϖ =
      (∑ k : Fin K, Real.log (1 + ρ k)) - (∑ k : Fin K, ρ k) -
        ∑ k : Fin K, ‖ϖ k‖ ^ 2 *
          (risNoiseGainSq net (risBeamformingMatrix ψ) k * net.σvSq + net.σSq) := rfl

/-- Concave quadratic objective of subproblem $\mathcal{P}_2$. -/
def precodingQCQPObj {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) (w : Fin K → Fin M → ℂ) : ℝ :=
  (2 * (star (precodingLinearVec net ψ ρ ϖ) ⬝ᵥ stackPrecoding w) -
    star (stackPrecoding w) ⬝ᵥ
      (precodingQuadMat net ψ ϖ).mulVec (stackPrecoding w)).re

/-- Definitional unfolding of `precodingQCQPObj`. -/
theorem precodingQCQPObj_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) (w : Fin K → Fin M → ℂ) :
    precodingQCQPObj net ψ ρ ϖ w =
      (2 * (star (precodingLinearVec net ψ ρ ϖ) ⬝ᵥ stackPrecoding w) -
        star (stackPrecoding w) ⬝ᵥ
          (precodingQuadMat net ψ ϖ).mulVec (stackPrecoding w)).re := rfl

/-- Feasibility predicate for subproblem $\mathcal{P}_2$. -/
def IsFeasibleP2 {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (w : Fin K → Fin M → ℂ) : Prop :=
  euclideanNormSq (stackPrecoding w) ≤ net.pBSMax ∧
    (star (stackPrecoding w) ⬝ᵥ
      (precodingConstraintMat net ψ).mulVec (stackPrecoding w)).re ≤
      precodingPowerBound net ψ

/-- Definitional unfolding of `IsFeasibleP2`. -/
theorem isFeasibleP2_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (w : Fin K → Fin M → ℂ) :
    IsFeasibleP2 net ψ w ↔
      euclideanNormSq (stackPrecoding w) ≤ net.pBSMax ∧
        (star (stackPrecoding w) ⬝ᵥ
          (precodingConstraintMat net ψ).mulVec (stackPrecoding w)).re ≤
          precodingPowerBound net ψ := Iff.rfl

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma dotProduct_vecMulVec_mulVec {n : Type*} [Fintype n] (u v x : n → ℂ) :
    star x ⬝ᵥ (Matrix.vecMulVec u v).mulVec x = (star x ⬝ᵥ u) * (v ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset n))]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma kronecker_one_dotProduct_mulVec {K M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℂ) (v : Fin K × Fin M → ℂ) :
    star v ⬝ᵥ (Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B).mulVec v =
      ∑ k : Fin K, star (fun m ↦ v (k, m)) ⬝ᵥ B.mulVec (fun m ↦ v (k, m)) := by
  change star v ⬝ᵥ
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin K) (Fin K) ℂ) B).mulVec v = _
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp [Finset.mul_sum]
  · intro k' _ hk'; simp [hk'.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma precodingLinearVec_dotProduct {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) (w : Fin K → Fin M → ℂ) :
    star (precodingLinearVec net ψ ρ ϖ) ⬝ᵥ stackPrecoding w =
      ∑ k : Fin K, ((Real.sqrt (1 + ρ k) : ℝ) : ℂ) * star (ϖ k) *
        dotProduct (equivChannelConj net (risBeamformingMatrix ψ) k) (w k) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Pi.star_apply, precodingLinearVec_apply, stackPrecoding_apply, star_mul,
    Complex.star_def, Complex.conj_ofReal, star_equivChannel_eq]
  ring

private lemma precodingQuadMat_quadForm {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ϖ : Fin K → ℂ) (w : Fin K → Fin M → ℂ) :
    (star (stackPrecoding w) ⬝ᵥ
        (precodingQuadMat net ψ ϖ).mulVec (stackPrecoding w)).re =
      ∑ k : Fin K, ‖ϖ k‖ ^ 2 * ∑ j : Fin K,
        ‖dotProduct (equivChannelConj net (risBeamformingMatrix ψ) k) (w j)‖ ^ 2 := by
  rw [precodingQuadMat_def, kronecker_one_dotProduct_mulVec]
  have hterm : ∀ j : Fin K,
      star (w j) ⬝ᵥ
        (∑ k : Fin K, ((‖ϖ k‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (equivChannel net (risBeamformingMatrix ψ) k)
            (equivChannelConj net (risBeamformingMatrix ψ) k)).mulVec (w j) =
      ∑ k : Fin K, ((‖ϖ k‖ ^ 2 *
        ‖dotProduct (equivChannelConj net (risBeamformingMatrix ψ) k) (w j)‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_vecMulVec_mulVec]
    have hconj : star (w j) ⬝ᵥ equivChannel net (risBeamformingMatrix ψ) k =
        star (dotProduct (equivChannelConj net (risBeamformingMatrix ψ) k) (w j)) := by
      simp only [dotProduct, star_sum, star_mul, equivChannel_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hconj, star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul]
  simp_rw [stackPrecoding_apply, hterm, Complex.re_sum, Complex.ofReal_re]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin K)))
    (t := (Finset.univ : Finset (Fin K)))]
  simp_rw [Finset.mul_sum]

/-- Exact objective decomposition relating `surrogateSumRate` to `precodingQCQPObj`. -/
theorem surrogateSumRate_eq_precodingQCQPObj {M K N : ℕ}
    (net : ActiveRISNetwork M K N) (w : Fin K → Fin M → ℂ)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) :
    surrogateSumRate net ⟨w, ψ⟩ ρ ϖ =
      precodingQCQPObj net ψ ρ ϖ w + precodingConstOffset net ψ ρ ϖ := by
  rw [surrogateSumRate_def, precodingQCQPObj_def, precodingConstOffset_def,
    Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    precodingLinearVec_dotProduct, precodingQuadMat_quadForm]
  simp_rw [surrogateTerm_def, mul_assoc]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- Equality between `bsPowerUsed w` and `euclideanNormSq (stackPrecoding w)`. -/
theorem bsPowerUsed_eq_stackPrecoding {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    bsPowerUsed w = euclideanNormSq (stackPrecoding w) := by
  rw [bsPowerUsed_def, euclideanNormSq_def, Fintype.sum_prod_type]
  rfl

private lemma precodingConstraintMat_quadForm {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (w : Fin K → Fin M → ℂ) :
    (star (stackPrecoding w) ⬝ᵥ
        (precodingConstraintMat net ψ).mulVec (stackPrecoding w)).re =
      ∑ k : Fin K, euclideanNormSq
        ((risBeamformingMatrix ψ).mulVec (net.G.mulVec (w k))) := by
  rw [precodingConstraintMat_def, kronecker_one_dotProduct_mulVec]
  set Ψ := risBeamformingMatrix ψ
  have hterm : ∀ k : Fin K,
      star (w k) ⬝ᵥ (net.Gᴴ * Ψᴴ * Ψ * net.G).mulVec (w k) =
        ((euclideanNormSq (Ψ.mulVec (net.G.mulVec (w k))) : ℝ) : ℂ) := by
    intro k
    have hmul : (net.Gᴴ * Ψᴴ * Ψ * net.G).mulVec (w k) =
        net.Gᴴ.mulVec (Ψᴴ.mulVec (Ψ.mulVec (net.G.mulVec (w k)))) := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [hmul, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, dotProduct, euclideanNormSq_def]
    simp only [star_star]
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun n _ ↦ star_mul_self_eq_ofReal_norm_sq _
  simp_rw [stackPrecoding_apply, hterm, Complex.re_sum, Complex.ofReal_re]

private lemma risReflectPowerUsed_risBeamformingMatrix {M K N : ℕ}
    (net : ActiveRISNetwork M K N) (w : Fin K → Fin M → ℂ) (ψ : Fin N → ℂ) :
    risReflectPowerUsed net w (risBeamformingMatrix ψ) =
      (∑ k : Fin K, euclideanNormSq ((risBeamformingMatrix ψ).mulVec (net.G.mulVec (w k)))) +
        (∑ n : Fin N, ‖ψ n‖ ^ 2) * net.σvSq := by
  rw [risBeamformingMatrix_def, risReflectPowerUsed_diagonal]
  simp only [norm_star]
  congr 1
  refine congrArg Finset.univ.sum (funext fun k ↦ congrArg euclideanNormSq (funext fun n ↦ ?_))
  rw [Matrix.mulVec_diagonal]

/-- Equivalence between `IsFeasibleMerged net ⟨w, ψ⟩` and feasibility `IsFeasibleP2 net ψ w`. -/
theorem isFeasibleMerged_iff_isFeasibleP2 {M K N : ℕ}
    (net : ActiveRISNetwork M K N) (ψ : Fin N → ℂ) (w : Fin K → Fin M → ℂ) :
    IsFeasibleMerged net ⟨w, ψ⟩ ↔ IsFeasibleP2 net ψ w := by
  rw [isFeasibleMerged_def, isFeasibleP2_def, bsPowerUsed_eq_stackPrecoding,
    precodingPowerBound_def, precodingConstraintMat_quadForm,
    risReflectPowerUsed_risBeamformingMatrix]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

private lemma posSemidef_vecMulVec_self {n : Type*} [Finite n] (u : n → ℂ) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul,
      star_star]
  · rw [dotProduct_vecMulVec_mulVec, show (star u ⬝ᵥ x) = star (star x ⬝ᵥ u) by
      simp [dotProduct, mul_comm], mul_comm]
    exact star_mul_self_nonneg _

private lemma posSemidef_kronecker_one {K M : ℕ} {B : Matrix (Fin M) (Fin M) ℂ}
    (hB : B.PosSemidef) :
    (Matrix.kronecker (1 : Matrix (Fin K) (Fin K) ℂ) B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · change (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin K) (Fin K) ℂ) B).IsHermitian
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul]
    by_cases h : i₁ = j₁ <;> simp [h, eq_comm, hB.isHermitian.apply]
  · rw [kronecker_one_dotProduct_mulVec]
    exact Finset.sum_nonneg fun k _ ↦ hB.dotProduct_mulVec_nonneg (fun m ↦ x (k, m))

/-- Positive semidefiniteness of `precodingQuadMat net ψ ϖ`. -/
theorem posSemidef_precodingQuadMat {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ϖ : Fin K → ℂ) :
    (precodingQuadMat net ψ ϖ).PosSemidef := by
  rw [precodingQuadMat_def]
  refine posSemidef_kronecker_one (Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_)
  have hstar : equivChannelConj net (risBeamformingMatrix ψ) k =
      star (equivChannel net (risBeamformingMatrix ψ) k) := by
    ext m; exact (star_equivChannel_eq net (risBeamformingMatrix ψ) k m).symm
  rw [hstar]
  exact (posSemidef_vecMulVec_self _).smul (by simp [Complex.nonneg_iff])

/-- Positive semidefiniteness of `precodingConstraintMat net ψ`. -/
theorem posSemidef_precodingConstraintMat {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) :
    (precodingConstraintMat net ψ).PosSemidef := by
  rw [precodingConstraintMat_def]
  refine posSemidef_kronecker_one ?_
  have hfact : net.Gᴴ * (risBeamformingMatrix ψ)ᴴ * risBeamformingMatrix ψ * net.G =
      (risBeamformingMatrix ψ * net.G)ᴴ * (risBeamformingMatrix ψ * net.G) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hfact]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-! ### Convex QCQP Subproblem $\mathcal{P}_3$ (RIS Reflect Beamforming) -/

/-- Linear coefficient vector $\bm{\upsilon}$ in the RIS beamforming QCQP $\mathcal{P}_3$. -/
def risLinearVec {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) : Fin N → ℂ :=
  (∑ k : Fin K,
    ((Real.sqrt (1 + ρ k) : ℝ) : ℂ) •
      (Matrix.diagonal (fun n ↦ star (ϖ k) * star (net.f k n))).mulVec
        (net.G.mulVec (w k))) -
    ∑ k : Fin K,
      ((‖ϖ k‖ ^ 2 : ℝ) : ℂ) •
        (Matrix.diagonal (fun n ↦ star (net.f k n))).mulVec
          (net.G.mulVec (∑ j : Fin K,
            (Matrix.vecMulVec (w j) (star (w j))).mulVec (net.h k)))

/-- Definitional unfolding of `risLinearVec`. -/
theorem risLinearVec_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) :
    risLinearVec net w ρ ϖ =
      (∑ k : Fin K,
        ((Real.sqrt (1 + ρ k) : ℝ) : ℂ) •
          (Matrix.diagonal (fun n ↦ star (ϖ k) * star (net.f k n))).mulVec
            (net.G.mulVec (w k))) -
        ∑ k : Fin K,
          ((‖ϖ k‖ ^ 2 : ℝ) : ℂ) •
            (Matrix.diagonal (fun n ↦ star (net.f k n))).mulVec
              (net.G.mulVec (∑ j : Fin K,
                (Matrix.vecMulVec (w j) (star (w j))).mulVec (net.h k))) := rfl

/-- Hermitian quadratic objective matrix $\mathbf{\Omega}$ in subproblem $\mathcal{P}_3$. -/
def risQuadMat {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ϖ : Fin K → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ k : Fin K,
    ((‖ϖ k‖ ^ 2 * net.σvSq : ℝ) : ℂ) •
      (Matrix.diagonal (fun n ↦ star (net.f k n)) * Matrix.diagonal (net.f k))) +
    ∑ k : Fin K,
      ((‖ϖ k‖ ^ 2 : ℝ) : ℂ) •
        ∑ j : Fin K,
          Matrix.vecMulVec
            ((Matrix.diagonal (fun n ↦ star (net.f k n))).mulVec (net.G.mulVec (w j)))
            (star ((Matrix.diagonal (fun n ↦ star (net.f k n))).mulVec (net.G.mulVec (w j))))

/-- Definitional unfolding of `risQuadMat`. -/
theorem risQuadMat_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ϖ : Fin K → ℂ) :
    risQuadMat net w ϖ =
      (∑ k : Fin K,
        ((‖ϖ k‖ ^ 2 * net.σvSq : ℝ) : ℂ) •
          (Matrix.diagonal (fun n ↦ star (net.f k n)) * Matrix.diagonal (net.f k))) +
        ∑ k : Fin K,
          ((‖ϖ k‖ ^ 2 : ℝ) : ℂ) •
            ∑ j : Fin K,
              Matrix.vecMulVec
                ((Matrix.diagonal (fun n ↦ star (net.f k n))).mulVec (net.G.mulVec (w j)))
                (star ((Matrix.diagonal (fun n ↦ star (net.f k n))).mulVec
                  (net.G.mulVec (w j)))) := rfl

/-- Hermitian quadratic RIS-power constraint matrix $\mathbf{\Pi}$ in subproblem $\mathcal{P}_3$. -/
def risConstraintMat {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ k : Fin K,
    Matrix.diagonal (net.G.mulVec (w k)) * (Matrix.diagonal (net.G.mulVec (w k)))ᴴ) +
    ((net.σvSq : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)

/-- Definitional unfolding of `risConstraintMat`. -/
theorem risConstraintMat_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) :
    risConstraintMat net w =
      (∑ k : Fin K,
        Matrix.diagonal (net.G.mulVec (w k)) * (Matrix.diagonal (net.G.mulVec (w k)))ᴴ) +
        ((net.σvSq : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl

/-- Constant offset between `surrogateSumRate` and `risQCQPObj`. -/
def risConstOffset {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) : ℝ :=
  (∑ k : Fin K, Real.log (1 + ρ k)) - (∑ k : Fin K, ρ k) +
    ∑ k : Fin K,
      (2 * Real.sqrt (1 + ρ k) *
          (star (ϖ k) * dotProduct (fun m ↦ star (net.h k m)) (w k)).re -
        ‖ϖ k‖ ^ 2 *
          ((∑ j : Fin K, ‖dotProduct (fun m ↦ star (net.h k m)) (w j)‖ ^ 2) + net.σSq))

/-- Definitional unfolding of `risConstOffset`. -/
theorem risConstOffset_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) :
    risConstOffset net w ρ ϖ =
      (∑ k : Fin K, Real.log (1 + ρ k)) - (∑ k : Fin K, ρ k) +
        ∑ k : Fin K,
          (2 * Real.sqrt (1 + ρ k) *
              (star (ϖ k) * dotProduct (fun m ↦ star (net.h k m)) (w k)).re -
            ‖ϖ k‖ ^ 2 *
              ((∑ j : Fin K, ‖dotProduct (fun m ↦ star (net.h k m)) (w j)‖ ^ 2) + net.σSq)) := rfl

/-- Concave quadratic objective of subproblem $\mathcal{P}_3$. -/
def risQCQPObj {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) (ψ : Fin N → ℂ) : ℝ :=
  (2 * (star (risLinearVec net w ρ ϖ) ⬝ᵥ ψ) -
    star ψ ⬝ᵥ (risQuadMat net w ϖ).mulVec ψ).re

/-- Definitional unfolding of `risQCQPObj`. -/
theorem risQCQPObj_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) (ψ : Fin N → ℂ) :
    risQCQPObj net w ρ ϖ ψ =
      (2 * (star (risLinearVec net w ρ ϖ) ⬝ᵥ ψ) -
        star ψ ⬝ᵥ (risQuadMat net w ϖ).mulVec ψ).re := rfl

/-- Feasibility predicate for subproblem $\mathcal{P}_3$. -/
def IsFeasibleP3 {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ψ : Fin N → ℂ) : Prop :=
  bsPowerUsed w ≤ net.pBSMax ∧
    (star ψ ⬝ᵥ (risConstraintMat net w).mulVec ψ).re ≤ net.pAMax

/-- Definitional unfolding of `IsFeasibleP3`. -/
theorem isFeasibleP3_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ψ : Fin N → ℂ) :
    IsFeasibleP3 net w ψ ↔
      bsPowerUsed w ≤ net.pBSMax ∧
        (star ψ ⬝ᵥ (risConstraintMat net w).mulVec ψ).re ≤ net.pAMax := Iff.rfl

private def risBasisVec {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (k j : Fin K) : Fin N → ℂ :=
  (Matrix.diagonal (fun n ↦ star (net.f k n))).mulVec (net.G.mulVec (w j))

private lemma equivChannelConj_dotProduct_split {M K N : ℕ}
    (net : ActiveRISNetwork M K N) (ψ : Fin N → ℂ) (w : Fin K → Fin M → ℂ) (k j : Fin K) :
    dotProduct (equivChannelConj net (risBeamformingMatrix ψ) k) (w j) =
      dotProduct (fun m ↦ star (net.h k m)) (w j) + star ψ ⬝ᵥ risBasisVec net w k j := by
  rw [risBeamformingMatrix_def, risBasisVec, dotProduct, dotProduct, dotProduct]
  simp_rw [equivChannelConj_diagonal, add_mul, Finset.sum_add_distrib,
    Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct]
  congr 1
  simp_rw [Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M)))
    (t := (Finset.univ : Finset (Fin N)))]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

private lemma norm_sq_add_complex (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (star u * v).re + ‖v‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma risLinearVec_dotProduct {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) (ψ : Fin N → ℂ) :
    (2 * (star (risLinearVec net w ρ ϖ) ⬝ᵥ ψ)).re =
      ∑ k : Fin K,
        (2 * Real.sqrt (1 + ρ k) * (star (ϖ k) * (star ψ ⬝ᵥ risBasisVec net w k k)).re -
          ‖ϖ k‖ ^ 2 * ∑ j : Fin K,
            2 * (star (dotProduct (fun m ↦ star (net.h k m)) (w j)) *
              (star ψ ⬝ᵥ risBasisVec net w k j)).re) := by
  have hinner (k j : Fin K) :
      (Matrix.vecMulVec (w j) (star (w j))).mulVec (net.h k) =
        (star (w j) ⬝ᵥ net.h k) • w j := by
    ext m
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Finset.sum_mul, Pi.star_apply]
    exact Finset.sum_congr rfl fun m' _ ↦ mul_rotate (w j m) (star (w j m')) (net.h k m')
  rw [risLinearVec_def, star_sub, sub_dotProduct, mul_sub, Complex.sub_re]
  have h1_eq : (2 * (star (∑ k : Fin K, ((Real.sqrt (1 + ρ k) : ℝ) : ℂ) •
      (Matrix.diagonal (fun n ↦ star (ϖ k) * star (net.f k n))).mulVec
        (net.G.mulVec (w k))) ⬝ᵥ ψ)).re =
      ∑ k : Fin K, 2 * Real.sqrt (1 + ρ k) *
        (star (ϖ k) * (star ψ ⬝ᵥ risBasisVec net w k k)).re := by
    simp only [star_sum, sum_dotProduct, star_smul, smul_dotProduct, smul_eq_mul, Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : star ((Real.sqrt (1 + ρ k) : ℝ) : ℂ) *
        (star ((Matrix.diagonal (fun n ↦ star (ϖ k) * star (net.f k n))).mulVec
          (net.G.mulVec (w k))) ⬝ᵥ ψ) =
        ((Real.sqrt (1 + ρ k) : ℝ) : ℂ) *
          star (star (ϖ k) * (star ψ ⬝ᵥ risBasisVec net w k k)) := by
      simp only [risBasisVec, dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, star_mul,
        star_sum, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, starRingEnd_self_apply]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [mul_assoc, h1, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
  have h2_eq : (2 * (star (∑ k : Fin K, ((‖ϖ k‖ ^ 2 : ℝ) : ℂ) •
      (Matrix.diagonal (fun n ↦ star (net.f k n))).mulVec
        (net.G.mulVec (∑ j : Fin K,
          (Matrix.vecMulVec (w j) (star (w j))).mulVec (net.h k)))) ⬝ᵥ ψ)).re =
      ∑ k : Fin K, ‖ϖ k‖ ^ 2 * ∑ j : Fin K,
        2 * (star (dotProduct (fun m ↦ star (net.h k m)) (w j)) *
          (star ψ ⬝ᵥ risBasisVec net w k j)).re := by
    simp only [star_sum, sum_dotProduct, star_smul, smul_dotProduct, smul_eq_mul, Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum_vec : (Matrix.diagonal (fun n ↦ star (net.f k n))).mulVec
        (net.G.mulVec (∑ j : Fin K, (Matrix.vecMulVec (w j) (star (w j))).mulVec (net.h k))) =
        ∑ j : Fin K, (star (w j) ⬝ᵥ net.h k) • risBasisVec net w k j := by
      simp_rw [hinner k, Matrix.mulVec_sum, Matrix.mulVec_smul, risBasisVec]
    rw [hsum_vec, star_sum, sum_dotProduct]
    simp only [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hstar_dot : (starRingEnd ℂ) (star (w j) ⬝ᵥ net.h k) =
        dotProduct (fun m ↦ star (net.h k m)) (w j) := by
      rw [← Complex.star_def, Matrix.star_dotProduct, star_star]
      exact Finset.sum_congr rfl fun m _ ↦ rfl
    have hconj : (star (dotProduct (fun m ↦ star (net.h k m)) (w j)) *
        (star ψ ⬝ᵥ risBasisVec net w k j)).re =
        ((dotProduct (fun m ↦ star (net.h k m)) (w j)) *
          (star (risBasisVec net w k j) ⬝ᵥ ψ)).re := by
      rw [← Complex.conj_re, ← Complex.star_def, star_mul, star_star, Matrix.star_dotProduct,
        star_star]
      congr 1; simp [dotProduct, mul_comm]
    have hre2 : ∀ z : ℂ, (2 * (((‖ϖ k‖ ^ 2 : ℝ) : ℂ) * z)).re = ‖ϖ k‖ ^ 2 * (2 * z.re) :=
      fun z ↦ by
        rw [show (2 : ℂ) * (((‖ϖ k‖ ^ 2 : ℝ) : ℂ) * z) =
          (((2 * ‖ϖ k‖ ^ 2 : ℝ) : ℂ) * z) by push_cast; ring, Complex.re_ofReal_mul]
        ring
    rw [hstar_dot, hre2, ← hconj]
    simp only [Complex.star_def]
  rw [h1_eq, h2_eq, ← Finset.sum_sub_distrib]

private lemma risQuadMat_quadForm {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ϖ : Fin K → ℂ) (ψ : Fin N → ℂ) :
    (star ψ ⬝ᵥ (risQuadMat net w ϖ).mulVec ψ).re =
      ∑ k : Fin K, ‖ϖ k‖ ^ 2 *
        ((∑ j : Fin K, ‖star ψ ⬝ᵥ risBasisVec net w k j‖ ^ 2) +
          risNoiseGainSq net (risBeamformingMatrix ψ) k * net.σvSq) := by
  rw [risQuadMat_def, risBeamformingMatrix_def, Matrix.add_mulVec, dotProduct_add,
    Complex.add_re]
  have h1 :
      (star ψ ⬝ᵥ (∑ k : Fin K, ((‖ϖ k‖ ^ 2 * net.σvSq : ℝ) : ℂ) •
        (Matrix.diagonal (fun n ↦ star (net.f k n)) *
          Matrix.diagonal (net.f k))).mulVec ψ).re =
      ∑ k : Fin K, ‖ϖ k‖ ^ 2 *
        (risNoiseGainSq net (Matrix.diagonal (fun n ↦ star (ψ n))) k * net.σvSq) := by
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Matrix.diagonal_mul_diagonal, Complex.re_sum, risNoiseGainSq_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      dotProduct, Complex.re_sum]
    have hfn : ∀ n : Fin N, (star ψ n * ((Matrix.diagonal fun r ↦
        star (net.f k r) * net.f k r).mulVec ψ) n).re =
        ‖net.f k n‖ ^ 2 * ‖star (ψ n)‖ ^ 2 := fun n ↦ by
      simp only [Pi.star_apply, Matrix.mulVec_diagonal]
      have h1' := star_mul_self_eq_ofReal_norm_sq (net.f k n)
      have h2' := star_mul_self_eq_ofReal_norm_sq (ψ n)
      rw [norm_star, show star (ψ n) * (star (net.f k n) * net.f k n * ψ n) =
        (star (net.f k n) * net.f k n) * (star (ψ n) * ψ n) by ring, h1', h2',
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsum : (∑ n : Fin N, (star ψ n * ((Matrix.diagonal fun r ↦
        star (net.f k r) * net.f k r).mulVec ψ) n).re) =
        ∑ n : Fin N, ‖net.f k n‖ ^ 2 * ‖star (ψ n)‖ ^ 2 :=
      Finset.sum_congr rfl fun n _ ↦ hfn n
    rw [hsum]; ring
  have h2 :
      (star ψ ⬝ᵥ (∑ k : Fin K, ((‖ϖ k‖ ^ 2 : ℝ) : ℂ) • ∑ j : Fin K,
        Matrix.vecMulVec (risBasisVec net w k j) (star (risBasisVec net w k j))).mulVec ψ).re =
      ∑ k : Fin K, ‖ϖ k‖ ^ 2 * ∑ j : Fin K, ‖star ψ ⬝ᵥ risBasisVec net w k j‖ ^ 2 := by
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    refine congrArg (‖ϖ k‖ ^ 2 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [dotProduct_vecMulVec_mulVec, show star (risBasisVec net w k j) ⬝ᵥ ψ =
      star (star ψ ⬝ᵥ risBasisVec net w k j) by simp [dotProduct, mul_comm],
      mul_comm (star ψ ⬝ᵥ _), star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  change (star ψ ⬝ᵥ (∑ k : Fin K, ((‖ϖ k‖ ^ 2 * net.σvSq : ℝ) : ℂ) •
      (Matrix.diagonal (fun n ↦ star (net.f k n)) *
        Matrix.diagonal (net.f k))).mulVec ψ).re +
    (star ψ ⬝ᵥ (∑ k : Fin K, ((‖ϖ k‖ ^ 2 : ℝ) : ℂ) • ∑ j : Fin K,
      Matrix.vecMulVec (risBasisVec net w k j) (star (risBasisVec net w k j))).mulVec ψ).re = _
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact objective decomposition relating `surrogateSumRate` to `risQCQPObj`. -/
theorem surrogateSumRate_eq_risQCQPObj {M K N : ℕ}
    (net : ActiveRISNetwork M K N) (w : Fin K → Fin M → ℂ)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) :
    surrogateSumRate net ⟨w, ψ⟩ ρ ϖ =
      risQCQPObj net w ρ ϖ ψ + risConstOffset net w ρ ϖ := by
  rw [surrogateSumRate_def, risQCQPObj_def, risConstOffset_def, Complex.sub_re,
    risLinearVec_dotProduct, risQuadMat_quadForm]
  have hterm : ∀ k : Fin K,
      surrogateTerm net ⟨w, ψ⟩ (ρ k) (ϖ k) k =
        (2 * Real.sqrt (1 + ρ k) * (star (ϖ k) * (star ψ ⬝ᵥ risBasisVec net w k k)).re -
          ‖ϖ k‖ ^ 2 * ∑ j : Fin K,
            2 * (star (dotProduct (fun m ↦ star (net.h k m)) (w j)) *
              (star ψ ⬝ᵥ risBasisVec net w k j)).re) -
        ‖ϖ k‖ ^ 2 *
          ((∑ j : Fin K, ‖star ψ ⬝ᵥ risBasisVec net w k j‖ ^ 2) +
            risNoiseGainSq net (risBeamformingMatrix ψ) k * net.σvSq) +
        (2 * Real.sqrt (1 + ρ k) *
            (star (ϖ k) * dotProduct (fun m ↦ star (net.h k m)) (w k)).re -
          ‖ϖ k‖ ^ 2 *
            ((∑ j : Fin K, ‖dotProduct (fun m ↦ star (net.h k m)) (w j)‖ ^ 2) + net.σSq)) := by
    intro k
    rw [surrogateTerm_def]
    simp_rw [equivChannelConj_dotProduct_split, norm_sq_add_complex, mul_add, Complex.add_re,
      Finset.sum_add_distrib]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma risConstraintMat_quadForm {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ψ : Fin N → ℂ) :
    (star ψ ⬝ᵥ (risConstraintMat net w).mulVec ψ).re =
      risReflectPowerUsed net w (risBeamformingMatrix ψ) := by
  rw [risConstraintMat_def, risBeamformingMatrix_def, risReflectPowerUsed_diagonal,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h1 :
      (star ψ ⬝ᵥ (∑ k : Fin K,
        Matrix.diagonal (net.G.mulVec (w k)) *
          (Matrix.diagonal (net.G.mulVec (w k)))ᴴ).mulVec ψ).re =
      ∑ k : Fin K, euclideanNormSq (fun n ↦ star (ψ n) * (net.G.mulVec (w k)) n) := by
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Complex.re_sum, euclideanNormSq_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Matrix.mulVec_diagonal, Pi.star_apply]
    have h1' := star_mul_self_eq_ofReal_norm_sq (ψ n)
    have h2' := star_mul_self_eq_ofReal_norm_sq ((net.G.mulVec (w k)) n)
    rw [norm_mul, norm_star, mul_pow, show star (ψ n) *
      ((net.G.mulVec (w k)) n * star ((net.G.mulVec (w k)) n) * ψ n) =
      (star (ψ n) * ψ n) * (star ((net.G.mulVec (w k)) n) * (net.G.mulVec (w k)) n) by ring,
      h1', h2', ← Complex.ofReal_mul, Complex.ofReal_re]
  have h2 : (star ψ ⬝ᵥ ψ).re = ∑ n : Fin N, ‖ψ n‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, Complex.re_sum,
      Complex.ofReal_re]
  rw [h1, h2, mul_comm net.σvSq]; simp only [norm_star]

/-- Equivalence between `IsFeasibleMerged net ⟨w, ψ⟩` and feasibility `IsFeasibleP3 net w ψ`. -/
theorem isFeasibleMerged_iff_isFeasibleP3 {M K N : ℕ}
    (net : ActiveRISNetwork M K N) (w : Fin K → Fin M → ℂ) (ψ : Fin N → ℂ) :
    IsFeasibleMerged net ⟨w, ψ⟩ ↔ IsFeasibleP3 net w ψ := by
  rw [isFeasibleMerged_def, isFeasibleP3_def, risConstraintMat_quadForm]

/-- Positive semidefiniteness of `risQuadMat net w ϖ`. -/
theorem posSemidef_risQuadMat {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (ϖ : Fin K → ℂ) :
    (risQuadMat net w ϖ).PosSemidef := by
  rw [risQuadMat_def]
  refine Matrix.PosSemidef.add
    (Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_)
    (Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_)
  · have hdiag : Matrix.diagonal (fun n ↦ star (net.f k n)) * Matrix.diagonal (net.f k) =
        (Matrix.diagonal (net.f k))ᴴ * Matrix.diagonal (net.f k) := by
      rw [Matrix.diagonal_conjTranspose]; rfl
    rw [hdiag]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul
      (by simp [Complex.nonneg_iff, mul_nonneg, net.σvSq_nonneg])
  · exact (Matrix.posSemidef_sum Finset.univ fun j _ ↦
      posSemidef_vecMulVec_self _).smul (by simp [Complex.nonneg_iff])

/-- Strict positive definiteness of `risConstraintMat net w` when `0 < net.σvSq`. -/
theorem posDef_risConstraintMat {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (hσv : 0 < net.σvSq) :
    (risConstraintMat net w).PosDef := by
  rw [risConstraintMat_def]
  refine Matrix.PosDef.posSemidef_add
    (Matrix.posSemidef_sum Finset.univ fun k _ ↦ Matrix.posSemidef_self_mul_conjTranspose _)
    (Matrix.PosDef.one.smul (by simp [Complex.pos_iff, hσv]))

end Papers.arxiv_2301_00161
