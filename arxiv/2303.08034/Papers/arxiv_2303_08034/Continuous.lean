module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, David Martín de
   Diego, Bernhard Maschke, "Discrete gradient methods for irreversible port-Hamiltonian
   systems", arXiv:2303.08034, https://arxiv.org/abs/2303.08034v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08034.Defs
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Continuous Irreversible Port-Hamiltonian Systems and Thermodynamic Balance Laws

Formalization of Section 2.1 of *Discrete gradient methods for irreversible port-Hamiltonian
systems* (`arXiv:2303.08034`), building on the open-domain definitions in
`Papers.arxiv_2303_08034.Defs` to establish skew-symmetry and extended-bracket identities for
port operators, block operator identities, the continuous energy and entropy balance equations, and
the Casimir discrepancy counterexample.

## Main declarations

- **Port & extended bracket identities**:
  `Papers.arxiv_2303_08034.portSkewMatrix_transpose`,
  `Papers.arxiv_2303_08034.portBracket_eq_block_pairing`,
  `Papers.arxiv_2303_08034.portBracket_eq_extended_bracket`.
- **IPHS operator & Casimir properties**:
  `Papers.arxiv_2303_08034.IrreversiblePortHamiltonian.IsReversiblePortCasimir.isReversiblePort`,
  `Papers.arxiv_2303_08034.IrreversiblePortHamiltonian.blockOperator_mulVec_eq`,
  `Papers.arxiv_2303_08034.IrreversiblePortHamiltonian.blockOperator_transpose`.
- **Continuous balance equations & witnesses**:
  `Papers.arxiv_2303_08034.continuous_energy_balance`,
  `Papers.arxiv_2303_08034.continuous_entropy_identity`,
  `Papers.arxiv_2303_08034.continuous_entropy_balance_at`,
  `Papers.arxiv_2303_08034.continuous_entropy_balance`,
  `Papers.arxiv_2303_08034.continuous_iphs_balance_witness`,
  `Papers.arxiv_2303_08034.continuous_entropy_balance_counterexample`.

## Source correspondence

From `main.tex` (Section 2.1, ):
-  and : `portSkewMatrix_transpose`,
  `portBracket_eq_block_pairing`, `portBracket_eq_extended_bracket`,
  `IrreversiblePortHamiltonian.IsReversiblePortCasimir.isReversiblePort`,
  `IrreversiblePortHamiltonian.blockOperator_mulVec_eq`,
  `IrreversiblePortHamiltonian.blockOperator_transpose`.
- Continuous energy and entropy balance equations (Section 2.1):
  `continuous_energy_balance`, `continuous_entropy_identity`,
  `continuous_entropy_balance_at`, `continuous_entropy_balance`.

## Formalization notes

In `main.tex` (Section 2.1, ), the reversible internal structure
matrices $M_\alpha(x)$ are specified via almost-Poisson brackets without explicitly recording the
entropy Casimir condition $M_\alpha(x) \nabla S(x) = 0$. Without this condition, the continuous
entropy balance identity includes an extra $\sum_\alpha \{S, H\}_{M_\alpha}(x)$ term and need
not be non-negative (`continuous_entropy_balance_counterexample`). Including
`IrreversiblePortHamiltonian.IsEntropyCasimir` yields `continuous_entropy_balance`, which is
jointly inhabited with strictly positive entropy production by `continuous_iphs_balance_witness`.
-/

public section

namespace Papers.arxiv_2303_08034

open PaperLib
open scoped Matrix

/-! ### Port Skew-Symmetry and Extended Bracket Identities -/

section Brackets

variable {n m : ℕ}

/-- The block port matrix `portSkewMatrix g` is skew-symmetric. -/
theorem portSkewMatrix_transpose (g : Matrix (Fin n) (Fin m) ℝ) :
    (portSkewMatrix g).transpose = -(portSkewMatrix g) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [portSkewMatrix_def]

/-- Equivalence between `portBracket` and the block pairing with `portSkewMatrix g`. -/
theorem portBracket_eq_block_pairing (g : Matrix (Fin n) (Fin m) ℝ)
    (S H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (u tau : Fin m → ℝ) :
    portBracket g S H x u tau =
      dotProduct (Sum.elim (Dynamics.grad S x) tau)
        ((portSkewMatrix g).mulVec (Sum.elim (Dynamics.grad H x) u)) := by
  rw [portBracket_def, portSkewMatrix_def, Dynamics.interfacePortMatrix_def,
    Dynamics.extendedPortMatrix_def, Matrix.fromBlocks_mulVec]
  have hL : (0 : Matrix (Fin n) (Fin n) ℝ).mulVec (Sum.elim (Dynamics.grad H x) u ∘ Sum.inl) +
      g.mulVec (Sum.elim (Dynamics.grad H x) u ∘ Sum.inr) = g.mulVec u := by
    simp
  have hR : (-g.transpose).mulVec (Sum.elim (Dynamics.grad H x) u ∘ Sum.inl) +
      (0 : Matrix (Fin m) (Fin m) ℝ).mulVec (Sum.elim (Dynamics.grad H x) u ∘ Sum.inr) =
      -(g.transpose.mulVec (Dynamics.grad H x)) := by
    simp [Matrix.neg_mulVec]
  have hsum : dotProduct (Sum.elim (Dynamics.grad S x) tau)
      (Sum.elim (g.mulVec u) (-(g.transpose.mulVec (Dynamics.grad H x)))) =
      dotProduct (Dynamics.grad S x) (g.mulVec u) +
        dotProduct tau (-(g.transpose.mulVec (Dynamics.grad H x))) := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hL, hR, hsum]
  have h1 : dotProduct (Dynamics.grad S x) (g.mulVec u) =
      dotProduct (g.transpose.mulVec (Dynamics.grad S x)) u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : dotProduct tau (-(g.transpose.mulVec (Dynamics.grad H x))) =
      -dotProduct tau (g.transpose.mulVec (Dynamics.grad H x)) := dotProduct_neg _ _
  rw [h1, h2, sub_eq_add_neg]

private lemma grad_extendedPotential {n m : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (v xi : Fin m → ℝ) :
    Dynamics.grad
      (Function.uncurry (fun a b ↦ f a + dotProduct v b) ∘
        Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ∘
        Equiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv.symm)
      (Sum.elim x xi ∘ finSumFinEquiv.symm) =
    Sum.elim (Dynamics.grad f x) v ∘ finSumFinEquiv.symm := by
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  let pi1 : (Fin (n + m) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toFun := fun z i ↦ z (e (Sum.inl i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun i ↦ continuous_apply _ }
  let pi2 : (Fin (n + m) → ℝ) →L[ℝ] (Fin m → ℝ) :=
    { toFun := fun z j ↦ z (e (Sum.inr j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun j ↦ continuous_apply _ }
  let linPort : (Fin m → ℝ) →L[ℝ] ℝ :=
    { toFun := dotProduct v
      map_add' := dotProduct_add v
      map_smul' := fun c w ↦ dotProduct_smul c v w
      cont := continuous_const.dotProduct continuous_id' }
  have hfun :
      (Function.uncurry (fun a b ↦ f a + dotProduct v b) ∘
        Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ∘
        Equiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv.symm) =
      fun z ↦ f (pi1 z) + linPort (pi2 z) := by
    ext z
    simp [Function.comp_def, Equiv.sumArrowEquivProdArrow, Equiv.piCongrLeft, Equiv.piCongrLeft',
      pi1, pi2, linPort, e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  let z0 : Fin (n + m) → ℝ := Sum.elim x xi ∘ finSumFinEquiv.symm
  have hz0_1 : pi1 z0 = x := by
    ext i
    simp [pi1, z0, e]
  have hf1 : HasFDerivAt (fun z ↦ f (pi1 z)) ((fderiv ℝ f x).comp pi1) z0 := by
    have hfx : HasFDerivAt f (fderiv ℝ f (pi1 z0)) (pi1 z0) :=
      (hz0_1 ▸ hf).hasFDerivAt
    convert hfx.comp z0 pi1.hasFDerivAt
    · rfl
    · exact hz0_1.symm
  have hf2 : HasFDerivAt (fun z ↦ linPort (pi2 z)) (linPort.comp pi2) z0 :=
    (linPort.comp pi2).hasFDerivAt
  have hderiv : fderiv ℝ (fun z ↦ f (pi1 z) + linPort (pi2 z)) z0 =
      (fderiv ℝ f x).comp pi1 + linPort.comp pi2 :=
    (hf1.add hf2).fderiv
  ext k
  rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hfun, hderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, linPort]
  rw [← e.apply_symm_apply k]
  rcases e.symm k with i | j
  · have h1 : pi1 (Pi.single (e (Sum.inl i)) (1 : ℝ)) = Pi.single i (1 : ℝ) := by
      ext i'
      simp [pi1, Pi.single_apply, e.injective.eq_iff]
    have h2 : pi2 (Pi.single (e (Sum.inl i)) (1 : ℝ)) = 0 := by
      ext j'
      simp [pi2, e.injective.eq_iff]
    rw [h1, h2, map_zero, add_zero]
    simp [e, Dynamics.grad_apply, Dynamics.partialDeriv_apply]
  · have h1 : pi1 (Pi.single (e (Sum.inr j)) (1 : ℝ)) = 0 := by
      ext i'
      simp [pi1, e.injective.eq_iff]
    have h2 : pi2 (Pi.single (e (Sum.inr j)) (1 : ℝ)) = Pi.single j (1 : ℝ) := by
      ext j'
      simp [pi2, Pi.single_apply, e.injective.eq_iff]
    rw [h1, h2, map_zero, zero_add]
    change dotProduct v (Pi.single j 1) = _
    rw [dotProduct_single, mul_one]
    simp [e]

/-- Connection between `portBracket` and the extended almost-Poisson bracket of
`extendedEntropy S tau` and `extendedHamiltonian H u` under `portSkewMatrix g`. -/
theorem portBracket_eq_extended_bracket (g : Matrix (Fin n) (Fin m) ℝ)
    {S H : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hS : DifferentiableAt ℝ S x) (hH : DifferentiableAt ℝ H x)
    (u tau xi : Fin m → ℝ) :
    almostPoissonBracket
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (portSkewMatrix g))
      (Function.uncurry (extendedEntropy S tau) ∘
        Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ∘
        Equiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv.symm)
      (Function.uncurry (extendedHamiltonian H u) ∘
        Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ∘
        Equiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv.symm)
      (Sum.elim x xi ∘ finSumFinEquiv.symm) =
      portBracket g S H x u tau := by
  rw [almostPoissonBracket_apply, Dynamics.noncanonicalBracket_apply]
  have hgS :
      Dynamics.grad
        (Function.uncurry (extendedEntropy S tau) ∘
          Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ∘
          Equiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv.symm)
        (Sum.elim x xi ∘ finSumFinEquiv.symm) =
      Sum.elim (Dynamics.grad S x) tau ∘ finSumFinEquiv.symm :=
    grad_extendedPotential hS tau xi
  have hgH :
      Dynamics.grad
        (Function.uncurry (extendedHamiltonian H u) ∘
          Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ∘
          Equiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv.symm)
        (Sum.elim x xi ∘ finSumFinEquiv.symm) =
      Sum.elim (Dynamics.grad H x) u ∘ finSumFinEquiv.symm :=
    grad_extendedPotential hH u xi
  rw [hgS, hgH, portBracket_eq_block_pairing]
  have hmul :
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (portSkewMatrix g)).mulVec
        (Sum.elim (Dynamics.grad H x) u ∘ finSumFinEquiv.symm) =
      ((portSkewMatrix g).mulVec (Sum.elim (Dynamics.grad H x) u)) ∘
        finSumFinEquiv.symm := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Function.comp_apply]
    exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun j ↦ rfl
  rw [hmul]
  simp only [dotProduct, Function.comp_apply]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun i ↦ rfl

end Brackets

/-! ### Irreversible Port-Hamiltonian Operator and Casimir Properties -/

namespace IrreversiblePortHamiltonian

variable {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)

/-- The strong reversible port Casimir condition implies `IsReversiblePort`. -/
theorem IsReversiblePortCasimir.isReversiblePort {tau : Fin m → ℝ}
    (h : sys.IsReversiblePortCasimir tau) :
    sys.IsReversiblePort tau := by
  intro β x hx u _
  obtain ⟨h1, h2⟩ := h β x hx
  rw [portBracket_def, h2, zero_dotProduct, zero_sub, neg_eq_zero,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    h1, zero_dotProduct]

private lemma sum_smul_mulVec {ι α β : Type*} [Fintype ι] [Fintype β]
    (c : ι → ℝ) (A : ι → Matrix α β ℝ) (v : β → ℝ) :
    (∑ i : ι, c i • A i).mulVec v = ∑ i : ι, c i • (A i).mulVec v := by
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec]

/-- The block operator matrix applied to $(\nabla H(x), u)^{\mathsf{T}}$ equals
$(\mathrm{stateVecField}, -\mathrm{outputVec})^{\mathsf{T}}$. -/
theorem blockOperator_mulVec_eq (x : Fin n → ℝ) (u tau : Fin m → ℝ) :
    (sys.blockOperator x u tau).mulVec (Sum.elim (Dynamics.grad sys.H x) u) =
      Sum.elim (sys.stateVecField x u tau) (-(sys.outputVec x u tau)) := by
  rw [blockOperator_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec]
  simp_rw [sum_smul_mulVec, Matrix.sum_mulVec, portSkewMatrix_def,
    Dynamics.interfacePortMatrix_def, Dynamics.extendedPortMatrix_def, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, add_zero, zero_add, Matrix.neg_mulVec]
  ext idx
  rcases idx with a | b
  · simp [stateVecField_def]
  · simp [outputVec_def, Finset.sum_neg_distrib, add_comm]

/-- For `x ∈ sys.stateDomain`, the extended block operator `sys.blockOperator x u tau` is
skew-symmetric. -/
theorem blockOperator_transpose {x : Fin n → ℝ} (hx : x ∈ sys.stateDomain)
    (u tau : Fin m → ℝ) :
    (sys.blockOperator x u tau).transpose = -(sys.blockOperator x u tau) := by
  rw [blockOperator_def]
  simp only [Matrix.transpose_add, Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, portSkewMatrix_transpose]
  have hJ : ∀ i : Fin k,
      Matrix.fromBlocks (sys.J i x).transpose (0 : Matrix (Fin n) (Fin m) ℝ) 0
          (0 : Matrix (Fin m) (Fin m) ℝ) =
        -Matrix.fromBlocks (sys.J i x) 0 0 0 := fun i ↦ by
    rw [sys.hJ_skew i x hx]
    simpa only [neg_zero] using
      (Matrix.fromBlocks_neg (sys.J i x) (0 : Matrix (Fin n) (Fin m) ℝ) 0 0).symm
  have hM : ∀ α : Fin l,
      Matrix.fromBlocks (sys.M α x).transpose (0 : Matrix (Fin n) (Fin m) ℝ) 0
          (0 : Matrix (Fin m) (Fin m) ℝ) =
        -Matrix.fromBlocks (sys.M α x) 0 0 0 := fun α ↦ by
    rw [sys.hM_skew α x hx]
    simpa only [neg_zero] using
      (Matrix.fromBlocks_neg (sys.M α x) (0 : Matrix (Fin n) (Fin m) ℝ) 0 0).symm
  simp_rw [hJ, hM, smul_neg, Finset.sum_neg_distrib]
  abel

end IrreversiblePortHamiltonian

/-! ### Continuous Energy and Entropy Balance Equations -/

section ContinuousBalance

variable {n m k l kBar lBar : ℕ} (sys : IrreversiblePortHamiltonian n m k l kBar lBar)

private lemma hasDerivAt_comp_state {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ} (hxt : x t ∈ U) (hx : HasDerivAt x v t) :
    HasDerivAt (f ∘ x) (dotProduct (Dynamics.grad f (x t)) v) t := by
  have hdiff : DifferentiableAt ℝ f (x t) :=
    (hf.contDiffAt (hU.mem_nhds hxt)).differentiableAt (by simp)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hx
  rwa [Dynamics.fderiv_apply_eq_dotProduct_grad] at hcomp

/-- Continuous energy balance equation:
$\frac{d}{dt} H(x(t)) - y(t)^{\mathsf{T}} u(t) = 0$. -/
theorem continuous_energy_balance
    {x : ℝ → Fin n → ℝ} {u y tau : ℝ → Fin m → ℝ} {t : ℝ}
    (hsol : sys.IsSolutionAt x u y tau t) :
    deriv (sys.H ∘ x) t - dotProduct (y t) (u t) = 0 := by
  have hderiv : deriv (sys.H ∘ x) t =
      dotProduct (Dynamics.grad sys.H (x t)) (sys.stateVecField (x t) (u t) (tau t)) :=
    (hasDerivAt_comp_state sys.isOpen_stateDomain sys.hH hsol.1 hsol.2.2.1).deriv
  rw [hderiv, hsol.2.2.2, IrreversiblePortHamiltonian.stateVecField_def,
    IrreversiblePortHamiltonian.outputVec_def]
  simp only [dotProduct_add, add_dotProduct, dotProduct_sum, sum_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hJ : ∀ i : Fin k,
      dotProduct (Dynamics.grad sys.H (x t))
        ((sys.J i (x t)).mulVec (Dynamics.grad sys.H (x t))) = 0 :=
    fun i ↦ Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg
      (sys.hJ_skew i (x t) hsol.1) _
  have hM : ∀ α : Fin l,
      dotProduct (Dynamics.grad sys.H (x t))
        ((sys.M α (x t)).mulVec (Dynamics.grad sys.H (x t))) = 0 :=
    fun α ↦ Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg
      (sys.hM_skew α (x t) hsol.1) _
  have hg : ∀ j : Fin kBar,
      dotProduct (Dynamics.grad sys.H (x t)) ((sys.g j (x t)).mulVec (u t)) =
        dotProduct ((sys.g j (x t)).transpose.mulVec (Dynamics.grad sys.H (x t))) (u t) :=
    fun j ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hgS : ∀ β : Fin lBar,
      dotProduct (Dynamics.grad sys.H (x t)) ((sys.gS β (x t)).mulVec (u t)) =
        dotProduct ((sys.gS β (x t)).transpose.mulVec (Dynamics.grad sys.H (x t))) (u t) :=
    fun β ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp_rw [hJ, hM, hg, hgS, mul_zero, Finset.sum_const_zero, zero_add, sub_self]

/-- Exact continuous entropy rate identity for any IPHS trajectory. -/
theorem continuous_entropy_identity
    {x : ℝ → Fin n → ℝ} {u y tau : ℝ → Fin m → ℝ} {t : ℝ}
    (hsol : sys.IsSolutionAt x u y tau t) :
    deriv (sys.S ∘ x) t - dotProduct (y t) (tau t) =
      (∑ i : Fin k,
        sys.gamma i (x t) * (almostPoissonBracket (sys.J i (x t)) sys.S sys.H (x t)) ^ 2) +
      (∑ α : Fin l,
        almostPoissonBracket (sys.M α (x t)) sys.S sys.H (x t)) +
      (∑ j : Fin kBar,
        sys.gammaPort j (x t) (u t) *
          (portBracket (sys.g j (x t)) sys.S sys.H (x t) (u t) (tau t)) ^ 2) +
      (∑ β : Fin lBar,
        portBracket (sys.gS β (x t)) sys.S sys.H (x t) (u t) (tau t)) := by
  have hderiv : deriv (sys.S ∘ x) t =
      dotProduct (Dynamics.grad sys.S (x t)) (sys.stateVecField (x t) (u t) (tau t)) :=
    (hasDerivAt_comp_state sys.isOpen_stateDomain sys.hS hsol.1 hsol.2.2.1).deriv
  rw [hderiv, hsol.2.2.2, IrreversiblePortHamiltonian.stateVecField_def,
    IrreversiblePortHamiltonian.outputVec_def]
  simp only [dotProduct_add, add_dotProduct, dotProduct_sum, sum_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hJ : ∀ i : Fin k,
      sys.gamma i (x t) * almostPoissonBracket (sys.J i (x t)) sys.S sys.H (x t) *
        dotProduct (Dynamics.grad sys.S (x t))
          ((sys.J i (x t)).mulVec (Dynamics.grad sys.H (x t))) =
      sys.gamma i (x t) * (almostPoissonBracket (sys.J i (x t)) sys.S sys.H (x t)) ^ 2 := by
    intro i
    rw [almostPoissonBracket_apply, Dynamics.noncanonicalBracket_apply]
    ring
  have hM : ∀ α : Fin l,
      dotProduct (Dynamics.grad sys.S (x t))
        ((sys.M α (x t)).mulVec (Dynamics.grad sys.H (x t))) =
      almostPoissonBracket (sys.M α (x t)) sys.S sys.H (x t) :=
    fun α ↦ rfl
  have hg_adj : ∀ (G : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ),
      dotProduct (Dynamics.grad sys.S (x t)) (G.mulVec v) =
        dotProduct (G.transpose.mulVec (Dynamics.grad sys.S (x t))) v :=
    fun G v ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp_rw [hJ, hM, hg_adj]
  have hport_j : (∑ j : Fin kBar,
      sys.gammaPort j (x t) (u t) *
        portBracket (sys.g j (x t)) sys.S sys.H (x t) (u t) (tau t) *
        dotProduct ((sys.g j (x t)).transpose.mulVec (Dynamics.grad sys.S (x t))) (u t)) -
      (∑ j : Fin kBar,
        sys.gammaPort j (x t) (u t) *
          portBracket (sys.g j (x t)) sys.S sys.H (x t) (u t) (tau t) *
          dotProduct ((sys.g j (x t)).transpose.mulVec (Dynamics.grad sys.H (x t))) (tau t)) =
      ∑ j : Fin kBar, sys.gammaPort j (x t) (u t) *
        (portBracket (sys.g j (x t)) sys.S sys.H (x t) (u t) (tau t)) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [portBracket_def, dotProduct_comm (tau t)]
    ring
  have hport_beta : (∑ β : Fin lBar,
      dotProduct ((sys.gS β (x t)).transpose.mulVec (Dynamics.grad sys.S (x t))) (u t)) -
      (∑ β : Fin lBar,
        dotProduct ((sys.gS β (x t)).transpose.mulVec (Dynamics.grad sys.H (x t))) (tau t)) =
      ∑ β : Fin lBar, portBracket (sys.gS β (x t)) sys.S sys.H (x t) (u t) (tau t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [portBracket_def, dotProduct_comm (tau t)]
  linear_combination hport_j + hport_beta

/-- Pointwise continuous entropy balance equation (identity and non-negativity) under pointwise
reversible-port neutrality and internal entropy Casimir conditions at `(x t, u t, tau t)`. -/
theorem continuous_entropy_balance_at
    {x : ℝ → Fin n → ℝ} {u y tau : ℝ → Fin m → ℝ} {t : ℝ}
    (hsol : sys.IsSolutionAt x u y tau t)
    (hRev : ∀ β : Fin lBar,
      portBracket (sys.gS β (x t)) sys.S sys.H (x t) (u t) (tau t) = 0)
    (hCas : ∀ α : Fin l,
      (sys.M α (x t)).mulVec (Dynamics.grad sys.S (x t)) = 0) :
    deriv (sys.S ∘ x) t - dotProduct (y t) (tau t) =
      (∑ i : Fin k,
        sys.gamma i (x t) * (almostPoissonBracket (sys.J i (x t)) sys.S sys.H (x t)) ^ 2) +
      (∑ j : Fin kBar,
        sys.gammaPort j (x t) (u t) *
          (portBracket (sys.g j (x t)) sys.S sys.H (x t) (u t) (tau t)) ^ 2) ∧
    0 ≤ deriv (sys.S ∘ x) t - dotProduct (y t) (tau t) := by
  have hid := continuous_entropy_identity sys hsol
  have hM0 : ∀ α : Fin l, almostPoissonBracket (sys.M α (x t)) sys.S sys.H (x t) = 0 := by
    intro α
    rw [almostPoissonBracket_apply, Dynamics.noncanonicalBracket_apply,
      Dynamics.dotProduct_mulVec_eq_zero_of_mulVec_eq_zero
        (sys.hM_skew α (x t) hsol.1) (hCas α)]
  simp_rw [hM0, hRev, Finset.sum_const_zero, add_zero] at hid
  refine ⟨hid, ?_⟩
  rw [hid]
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (sys.hgamma_pos i (x t) hsol.1).le (sq_nonneg _)
  · refine Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (sys.hgammaPort_pos j (x t) hsol.1 (u t) hsol.2.1).le (sq_nonneg _)

/-- Repaired continuous entropy balance equation (identity and non-negativity) under the
reversible port condition `sys.IsReversiblePort` and the Casimir condition
`sys.IsEntropyCasimir`. -/
theorem continuous_entropy_balance
    {x : ℝ → Fin n → ℝ} {u y tau : ℝ → Fin m → ℝ} {t : ℝ}
    (hsol : sys.IsSolutionAt x u y tau t)
    (hRev : sys.IsReversiblePort (tau t))
    (hCas : sys.IsEntropyCasimir) :
    deriv (sys.S ∘ x) t - dotProduct (y t) (tau t) =
      (∑ i : Fin k,
        sys.gamma i (x t) * (almostPoissonBracket (sys.J i (x t)) sys.S sys.H (x t)) ^ 2) +
      (∑ j : Fin kBar,
        sys.gammaPort j (x t) (u t) *
          (portBracket (sys.g j (x t)) sys.S sys.H (x t) (u t) (tau t)) ^ 2) ∧
    0 ≤ deriv (sys.S ∘ x) t - dotProduct (y t) (tau t) :=
  continuous_entropy_balance_at sys hsol
    (fun β ↦ hRev β (x t) hsol.1 (u t) hsol.2.1)
    (fun α ↦ hCas α (x t) hsol.1)

/-- Non-degenerate joint-hypothesis witness for the continuous energy and entropy balance laws:
there exists a global smooth `IrreversiblePortHamiltonian` with nonzero structure matrices `J`, `M`,
`g`, and `gS`, satisfying `IsEntropyCasimir`, `IsReversiblePort (tau 0)`, and `IsSolutionAt` on all
`t : ℝ`, with exact energy balance `deriv (sys.H ∘ x) 0 - dotProduct (y 0) (u 0) = 0` and strictly
positive entropy production `0 < deriv (sys.S ∘ x) 0 - dotProduct (y 0) (tau 0)`. -/
theorem continuous_iphs_balance_witness :
    ∃ (sys : IrreversiblePortHamiltonian 3 2 1 1 1 1)
      (x : ℝ → Fin 3 → ℝ) (u y tau : ℝ → Fin 2 → ℝ),
      sys.J 0 (x 0) ≠ 0 ∧
      sys.M 0 (x 0) ≠ 0 ∧
      sys.g 0 (x 0) ≠ 0 ∧
      sys.gS 0 (x 0) ≠ 0 ∧
      sys.IsEntropyCasimir ∧
      sys.IsReversiblePort (tau 0) ∧
      (∀ t, sys.IsSolutionAt x u y tau t) ∧
      deriv (sys.H ∘ x) 0 - dotProduct (y 0) (u 0) = 0 ∧
      0 < deriv (sys.S ∘ x) 0 - dotProduct (y 0) (tau 0) := by
  let J0 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
  let M0 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]]
  let g0 : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
  let gS0 : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![0, 0], ![1, 0], ![0, 0]]
  have hJ0_skew : J0.transpose = -J0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [J0]
  have hM0_skew : M0.transpose = -M0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M0]
  let H0 : (Fin 3 → ℝ) → ℝ := fun x ↦ x 1
  let S0 : (Fin 3 → ℝ) → ℝ := fun x ↦ x 0
  let Jf : Fin 1 → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ J0
  let Mf : Fin 1 → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ M0
  let gamma0 : Fin 1 → (Fin 3 → ℝ) → ℝ := fun _ _ ↦ 1
  let gf : Fin 1 → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ ↦ g0
  let gammaPort0 : Fin 1 → (Fin 3 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ _ _ ↦ 1
  let gSf : Fin 1 → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ ↦ gS0
  have hH0 : ContDiff ℝ (⊤ : ℕ∞) H0 := contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
  have hS0 : ContDiff ℝ (⊤ : ℕ∞) S0 := contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
  have hJf_smooth : ∀ i a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Jf i x a b) :=
    fun _ _ _ ↦ contDiff_const
  have hJf_skew : ∀ i x, (Jf i x).transpose = -(Jf i x) := fun _ _ ↦ hJ0_skew
  have hMf_smooth : ∀ α a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Mf α x a b) :=
    fun _ _ _ ↦ contDiff_const
  have hMf_skew : ∀ α x, (Mf α x).transpose = -(Mf α x) := fun _ _ ↦ hM0_skew
  have hgamma0_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (gamma0 i) := fun _ ↦ contDiff_const
  have hgamma0_pos : ∀ i x, 0 < gamma0 i x := fun _ _ ↦ zero_lt_one
  have hgf_smooth : ∀ j a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ gf j x a b) :=
    fun _ _ _ ↦ contDiff_const
  have hgammaPort0_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (gammaPort0 j)) :=
    fun _ ↦ contDiff_const
  have hgammaPort0_pos : ∀ j x u, 0 < gammaPort0 j x u := fun _ _ _ ↦ zero_lt_one
  have hgSf_smooth : ∀ β a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ gSf β x a b) :=
    fun _ _ _ ↦ contDiff_const
  let sys : IrreversiblePortHamiltonian 3 2 1 1 1 1 :=
    IrreversiblePortHamiltonian.ofGlobal H0 S0 Jf Mf gamma0 gf gammaPort0 gSf
      hH0 hS0 hJf_smooth hJf_skew hMf_smooth hMf_skew hgamma0_smooth hgamma0_pos
      hgf_smooth hgammaPort0_smooth hgammaPort0_pos hgSf_smooth
  have hsys_stateDomain : sys.stateDomain = Set.univ := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_stateDomain
  have hsys_inputDomain : sys.inputDomain = Set.univ := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_inputDomain
  have hsys_H : sys.H = H0 := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_H
  have hsys_S : sys.S = S0 := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_S
  have hsys_J : sys.J = Jf := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_J
  have hsys_M : sys.M = Mf := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_M
  have hsys_gamma : sys.gamma = gamma0 := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_gamma
  have hsys_g : sys.g = gf := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_g
  have hsys_gammaPort : sys.gammaPort = gammaPort0 := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_gammaPort
  have hsys_gS : sys.gS = gSf := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_gS
  have hgradH : ∀ z : Fin 3 → ℝ, Dynamics.grad sys.H z = ![0, 1, 0] := by
    intro z
    rw [hsys_H]
    dsimp only [H0]
    ext i; fin_cases i
    · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_of_ne (by decide) z
    · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_self 1 z
    · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_of_ne (by decide) z
  have hgradS : ∀ z : Fin 3 → ℝ, Dynamics.grad sys.S z = ![1, 0, 0] := by
    intro z
    rw [hsys_S]
    dsimp only [S0]
    ext i; fin_cases i
    · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_self 0 z
    · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_of_ne (by decide) z
    · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_of_ne (by decide) z
  let x : ℝ → Fin 3 → ℝ := fun t ↦ ![2 * t, t, -t]
  let u : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let y : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let tau : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  have hJ_ne : sys.J 0 (x 0) ≠ 0 := by
    rw [hsys_J]
    intro h
    have h01 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 0 1) h
    simp [Jf, J0] at h01
  have hM_ne : sys.M 0 (x 0) ≠ 0 := by
    rw [hsys_M]
    intro h
    have h12 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 1 2) h
    simp [Mf, M0] at h12
  have hg_ne : sys.g 0 (x 0) ≠ 0 := by
    rw [hsys_g]
    intro h
    have h00 := congrArg (fun A : Matrix (Fin 3) (Fin 2) ℝ ↦ A 0 0) h
    simp [gf, g0] at h00
  have hgS_ne : sys.gS 0 (x 0) ≠ 0 := by
    rw [hsys_gS]
    intro h
    have h10 := congrArg (fun A : Matrix (Fin 3) (Fin 2) ℝ ↦ A 1 0) h
    simp [gSf, gS0] at h10
  have hcas : sys.IsEntropyCasimir := by
    rw [IrreversiblePortHamiltonian.isEntropyCasimir_iff]
    intro α z _
    rw [hgradS z, hsys_M]
    ext i; fin_cases i <;>
      simp [Mf, M0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrev : sys.IsReversiblePort (tau 0) := by
    rw [IrreversiblePortHamiltonian.isReversiblePort_iff]
    intro β z _ u' _
    rw [portBracket_def, hgradS z, hgradH z, hsys_gS]
    simp [gSf, gS0, tau, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  have hstate : ∀ t, sys.stateVecField (x t) (u t) (tau t) = ![2, 1, -1] := by
    intro t
    rw [IrreversiblePortHamiltonian.stateVecField_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      almostPoissonBracket_apply, Dynamics.noncanonicalBracket_apply, portBracket_def,
      hgradH, hgradS, hsys_J, hsys_M, hsys_gamma, hsys_g, hsys_gammaPort, hsys_gS]
    ext i; fin_cases i <;>
      norm_num [Jf, Mf, gamma0, gf, gammaPort0, gSf, J0, M0, g0, gS0, u, tau,
        dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two]
  have hout : ∀ t, sys.outputVec (x t) (u t) (tau t) = ![1, 0] := by
    intro t
    rw [IrreversiblePortHamiltonian.outputVec_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      portBracket_def, hgradH, hgradS, hsys_g, hsys_gammaPort, hsys_gS]
    ext i; fin_cases i <;>
      norm_num [gf, gammaPort0, gSf, g0, gS0, u, tau, dotProduct, Matrix.mulVec,
        Fin.sum_univ_three, Fin.sum_univ_two]
  have hsol : ∀ t, sys.IsSolutionAt x u y tau t := by
    intro t
    rw [IrreversiblePortHamiltonian.isSolutionAt_def, hsys_stateDomain, hsys_inputDomain]
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, ?_⟩
    · rw [hstate t, hasDerivAt_pi]
      intro i
      rcases i with ⟨_ | _ | _ | _, hi⟩
      · simpa [x] using (hasDerivAt_const_mul (2 : ℝ) : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t)
      · simpa [x] using (hasDerivAt_const_mul (1 : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 * s) 1 t)
      · simpa [x] using hasDerivAt_neg t
      · omega
    · rw [hout t]
  have henergy : deriv (sys.H ∘ x) 0 - dotProduct (y 0) (u 0) = 0 :=
    continuous_energy_balance sys (hsol 0)
  have hScomp : sys.S ∘ x = fun t : ℝ ↦ 2 * t := by
    ext t
    rw [Function.comp_apply, hsys_S]
    rfl
  have hderivS : deriv (sys.S ∘ x) 0 = 2 := by
    rw [hScomp]
    exact (hasDerivAt_const_mul (2 : ℝ) : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0).deriv
  have hent_pos : 0 < deriv (sys.S ∘ x) 0 - dotProduct (y 0) (tau 0) := by
    rw [hderivS]
    norm_num [y, tau, dotProduct, Fin.sum_univ_two]
  exact ⟨sys, x, u, y, tau, hJ_ne, hM_ne, hg_ne, hgS_ne, hcas, hrev, hsol, henergy, hent_pos⟩

/-- Counterexample demonstrating that without the Casimir condition $M_\alpha(x) \nabla S(x) = 0$,
an IPHS satisfying all conditions of the un-repaired definition can violate both the entropy
balance identity and non-negativity of entropy production. -/
theorem continuous_entropy_balance_counterexample :
    ∃ (sys : IrreversiblePortHamiltonian 2 1 1 1 1 1)
      (x : ℝ → Fin 2 → ℝ) (u y tau : ℝ → Fin 1 → ℝ),
      (∀ t, sys.IsSolutionAt x u y tau t) ∧
      (∀ t, sys.IsReversiblePort (tau t)) ∧
      deriv (sys.S ∘ x) 0 - dotProduct (y 0) (tau 0) = -1 ∧
      (∑ i : Fin 1,
        sys.gamma i (x 0) * (almostPoissonBracket (sys.J i (x 0)) sys.S sys.H (x 0)) ^ 2) +
      (∑ j : Fin 1,
        sys.gammaPort j (x 0) (u 0) *
          (portBracket (sys.g j (x 0)) sys.S sys.H (x 0) (u 0) (tau 0)) ^ 2) = 1 := by
  let J0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  let M0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![-2, 0]]
  have hJ0_skew : J0.transpose = -J0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [J0]
  have hM0_skew : M0.transpose = -M0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M0]
  let H0 : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
  let S0 : (Fin 2 → ℝ) → ℝ := fun x ↦ x 1
  let Jf : Fin 1 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ J0
  let Mf : Fin 1 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ M0
  let gamma0 : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 1
  let gf : Fin 1 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ 0
  let gammaPort0 : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ _ ↦ 1
  let gSf : Fin 1 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ 0
  have hH0 : ContDiff ℝ (⊤ : ℕ∞) H0 := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have hS0 : ContDiff ℝ (⊤ : ℕ∞) S0 := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hJf_smooth : ∀ i a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Jf i x a b) :=
    fun _ _ _ ↦ contDiff_const
  have hJf_skew : ∀ i x, (Jf i x).transpose = -(Jf i x) := fun _ _ ↦ hJ0_skew
  have hMf_smooth : ∀ α a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Mf α x a b) :=
    fun _ _ _ ↦ contDiff_const
  have hMf_skew : ∀ α x, (Mf α x).transpose = -(Mf α x) := fun _ _ ↦ hM0_skew
  have hgamma0_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (gamma0 i) := fun _ ↦ contDiff_const
  have hgamma0_pos : ∀ i x, 0 < gamma0 i x := fun _ _ ↦ zero_lt_one
  have hgf_smooth : ∀ j a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ gf j x a b) :=
    fun _ _ _ ↦ contDiff_const
  have hgammaPort0_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (gammaPort0 j)) :=
    fun _ ↦ contDiff_const
  have hgammaPort0_pos : ∀ j x u, 0 < gammaPort0 j x u := fun _ _ _ ↦ zero_lt_one
  have hgSf_smooth : ∀ β a b, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ gSf β x a b) :=
    fun _ _ _ ↦ contDiff_const
  let sys : IrreversiblePortHamiltonian 2 1 1 1 1 1 :=
    IrreversiblePortHamiltonian.ofGlobal H0 S0 Jf Mf gamma0 gf gammaPort0 gSf
      hH0 hS0 hJf_smooth hJf_skew hMf_smooth hMf_skew hgamma0_smooth hgamma0_pos
      hgf_smooth hgammaPort0_smooth hgammaPort0_pos hgSf_smooth
  have hsys_stateDomain : sys.stateDomain = Set.univ := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_stateDomain
  have hsys_inputDomain : sys.inputDomain = Set.univ := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_inputDomain
  have hsys_H : sys.H = H0 := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_H
  have hsys_S : sys.S = S0 := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_S
  have hsys_J : sys.J = Jf := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_J
  have hsys_M : sys.M = Mf := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_M
  have hsys_gamma : sys.gamma = gamma0 := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_gamma
  have hsys_g : sys.g = gf := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_g
  have hsys_gammaPort : sys.gammaPort = gammaPort0 := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_gammaPort
  have hsys_gS : sys.gS = gSf := by
    dsimp only [sys]; exact IrreversiblePortHamiltonian.ofGlobal_gS
  have hgradH : ∀ z : Fin 2 → ℝ, Dynamics.grad sys.H z = ![1, 0] := by
    intro z
    rw [hsys_H]
    dsimp only [H0]
    ext i; fin_cases i
    · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_self 0 z
    · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_of_ne (by decide) z
  have hgradS : ∀ z : Fin 2 → ℝ, Dynamics.grad sys.S z = ![0, 1] := by
    intro z
    rw [hsys_S]
    dsimp only [S0]
    ext i; fin_cases i
    · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_of_ne (by decide) z
    · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_self 1 z
  let x : ℝ → Fin 2 → ℝ := fun t ↦ ![0, -t]
  let u : ℝ → Fin 1 → ℝ := fun _ ↦ 0
  let y : ℝ → Fin 1 → ℝ := fun _ ↦ 0
  let tau : ℝ → Fin 1 → ℝ := fun _ ↦ 0
  have hstate : ∀ z : Fin 2 → ℝ, sys.stateVecField z 0 0 = ![0, -1] := by
    intro z
    rw [IrreversiblePortHamiltonian.stateVecField_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      almostPoissonBracket_apply, Dynamics.noncanonicalBracket_apply, portBracket_def,
      hgradH, hgradS, hsys_J, hsys_M, hsys_gamma, hsys_g, hsys_gammaPort, hsys_gS]
    ext i; fin_cases i
    · norm_num [Jf, Mf, gamma0, gf, gammaPort0, gSf, J0, M0, dotProduct, Matrix.mulVec]
    · norm_num [Jf, Mf, gamma0, gf, gammaPort0, gSf, J0, M0, dotProduct, Matrix.mulVec]
  have hout : ∀ z : Fin 2 → ℝ, sys.outputVec z 0 0 = 0 := by
    intro z
    rw [IrreversiblePortHamiltonian.outputVec_def]
    simp only [hsys_g, hsys_gS, gf, gSf, Matrix.transpose_zero, Matrix.zero_mulVec,
      smul_zero, Finset.sum_const_zero, add_zero]
  have hsol : ∀ t, sys.IsSolutionAt x u y tau t := by
    intro t
    rw [IrreversiblePortHamiltonian.isSolutionAt_def, hsys_stateDomain, hsys_inputDomain]
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, (hout (x t)).symm⟩
    rw [hstate (x t), hasDerivAt_pi]
    intro i
    rcases i with ⟨_ | _ | _, hi⟩
    · simpa [x] using hasDerivAt_const t (0 : ℝ)
    · simpa [x] using hasDerivAt_neg t
    · omega
  have hrev : ∀ t, sys.IsReversiblePort (tau t) := by
    intro t
    rw [IrreversiblePortHamiltonian.isReversiblePort_iff]
    intro β x' _ u' _
    rw [portBracket_def, hsys_gS]
    simp only [gSf, Matrix.transpose_zero, Matrix.zero_mulVec,
      zero_dotProduct, dotProduct_zero, sub_self]
  have hScomp : sys.S ∘ x = fun t : ℝ ↦ -t := by
    ext t
    rw [Function.comp_apply, hsys_S]
    rfl
  have hderivS : deriv (sys.S ∘ x) 0 = -1 := by
    rw [hScomp]
    exact (hasDerivAt_neg (0 : ℝ)).deriv
  refine ⟨sys, x, u, y, tau, hsol, hrev, ?_, ?_⟩
  · rw [hderivS]; simp [y, tau]
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      almostPoissonBracket_apply, Dynamics.noncanonicalBracket_apply, portBracket_def,
      hgradH, hgradS, hsys_J, hsys_gamma, hsys_g, hsys_gammaPort, gf, Matrix.transpose_zero,
      Matrix.zero_mulVec, zero_dotProduct, dotProduct_zero]
    norm_num [Jf, gamma0, gammaPort0, J0, dotProduct, Matrix.mulVec]

end ContinuousBalance

end Papers.arxiv_2303_08034
