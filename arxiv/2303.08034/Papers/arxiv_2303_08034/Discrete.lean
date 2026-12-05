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

public import PaperLib.NumericalAnalysis.TimeIntegration.LocalDiscreteGradient
public import Papers.arxiv_2303_08034.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.VecNotation

/-!
# Discrete Gradient Methods for Irreversible Port-Hamiltonian Systems

Formalization of Sections 2.3 and 2.4 of *Discrete gradient methods for irreversible
port-Hamiltonian systems* (`arXiv:2303.08034`), covering the three canonical discrete gradient
constructions (averaged vector field, Gonzalez midpoint, and Itoh–Abe coordinate increment),
discrete skew-gradient energy preservation on open domains and globally, block-operator matrix
identities for constant-structure irreversible port-Hamiltonian systems (`ConstStructureIPHS`),
exact discrete energy preservation, repaired discrete entropy balance (under midpoint membership or
domain convexity, and for affine entropies with linear-gradient-preserving discrete gradients),
joint-hypothesis and sharpness witnesses, and the Section 2.4 nonlinear entropy Casimir
counterexample.

## Main declarations

- **Section 2.3 discrete gradient recalls**:
  `Papers.arxiv_2303_08034.paper_isDiscreteGradient_avg`,
  `Papers.arxiv_2303_08034.paper_isDiscreteGradient_midpoint`,
  `Papers.arxiv_2303_08034.paper_isDiscreteGradient_coord`,
  `Papers.arxiv_2303_08034.paper_isDiscreteGradientOn_avg`,
  `Papers.arxiv_2303_08034.paper_isDiscreteGradientOn_midpoint`,
  `Papers.arxiv_2303_08034.paper_isDiscreteGradientOn_coord`,
  `Papers.arxiv_2303_08034.paper_isLinearGradientPreserving_avg`,
  `Papers.arxiv_2303_08034.paper_isLinearGradientPreserving_midpoint`,
  `Papers.arxiv_2303_08034.paper_isLinearGradientPreserving_coord`.
- **Skew-gradient step equivalence & energy preservation**:
  `Papers.arxiv_2303_08034.isPaperDiscreteSkewStep_iff`,
  `Papers.arxiv_2303_08034.paperDiscreteSkewStep_preserves_hamiltonian_on`,
  `Papers.arxiv_2303_08034.paperDiscreteSkewStep_preserves_hamiltonian`.
- **Discrete brackets & block operator identities**:
  `Papers.arxiv_2303_08034.discretePortBracket_eq_block_pairing`,
  `Papers.arxiv_2303_08034.ConstStructureIPHS.discreteBlockOperator_mulVec_eq`,
  `ConstStructureIPHS.IsDiscreteReversiblePortCasimir.isDiscreteReversiblePort` (in
  `Papers.arxiv_2303_08034`),
  `Papers.arxiv_2303_08034.ConstStructureIPHS.isDiscreteStep_iff_div`.
- **Discrete IPHS thermodynamic balance laws**:
  `Papers.arxiv_2303_08034.discrete_iphs_energy_balance`,
  `Papers.arxiv_2303_08034.discrete_iphs_entropy_identity`,
  `Papers.arxiv_2303_08034.discrete_iphs_entropy_balance`,
  `Papers.arxiv_2303_08034.discrete_iphs_entropy_balance_of_convex`,
  `Papers.arxiv_2303_08034.linear_entropy_discreteGrad_eq`,
  `Papers.arxiv_2303_08034.discrete_iphs_entropy_balance_of_linear_entropy`.
- **Witnesses & sharpness counterexamples**:
  `Papers.arxiv_2303_08034.discrete_iphs_balance_witness`,
  `Papers.arxiv_2303_08034.exists_discreteGradient_not_linearPreserving`,
  `Papers.arxiv_2303_08034.discrete_entropy_balance_nonlinear_counterexample`,
  `Papers.arxiv_2303_08034.discrete_entropy_balance_reversiblePort_counterexample`.

## Source correspondence

From `main.tex`:
- Section 2.3 (`Discrete gradient methods`, ):
  `paper_isDiscreteGradient_avg`, `paper_isDiscreteGradient_midpoint`,
  `paper_isDiscreteGradient_coord`, `paper_isDiscreteGradientOn_avg`,
  `paper_isDiscreteGradientOn_midpoint`, `paper_isDiscreteGradientOn_coord`,
  `paper_isLinearGradientPreserving_avg`, `paper_isLinearGradientPreserving_midpoint`,
  `paper_isLinearGradientPreserving_coord`, `isPaperDiscreteSkewStep_iff`,
  `paperDiscreteSkewStep_preserves_hamiltonian_on`,
  `paperDiscreteSkewStep_preserves_hamiltonian`.
- Section 2.4 (`Irreversible port-Hamiltonian systems and discrete gradient methods`):
  `discretePortBracket_eq_block_pairing`, `ConstStructureIPHS.discreteBlockOperator_mulVec_eq`,
  `ConstStructureIPHS.IsDiscreteReversiblePortCasimir.isDiscreteReversiblePort`,
  `ConstStructureIPHS.isDiscreteStep_iff_div`, `discrete_iphs_energy_balance`,
  `discrete_iphs_entropy_identity`, `discrete_iphs_entropy_balance`,
  `discrete_iphs_entropy_balance_of_convex`, `linear_entropy_discreteGrad_eq`,
  `discrete_iphs_entropy_balance_of_linear_entropy`, `discrete_iphs_balance_witness`,
  `exists_discreteGradient_not_linearPreserving`,
  `discrete_entropy_balance_nonlinear_counterexample`,
  `discrete_entropy_balance_reversiblePort_counterexample`.

## Formalization notes

In `main.tex` (Section 2.4), the discrete entropy balance inequality
$S(x_{k+1}) - S(x_k) - h y_k^{\mathsf{T}} \tau_k \ge 0$ is stated under the assumptions of
Definition 1 (`def:IPHS-IrrPortMap`), which require $S \in C^\infty(\mathbb{R}^n)$ to be a
continuous Casimir ($M_\alpha \nabla S(x) = 0$) and the reversible port bracket to vanish
($\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}_{J_{\mathrm{port}, g_{S\beta}}} = 0$,
`IsReversiblePort`). When $S$ is nonlinear, even under `IsEntropyCasimir` and
`IsReversiblePortCasimir`, a discrete gradient (such as the Gonzalez midpoint discrete gradient
$\bar{\nabla}_2 S$) need not lie in $\ker M_\alpha$, so discrete entropy production can be strictly
negative (`discrete_entropy_balance_nonlinear_counterexample`). Moreover, even when $S$ is linear
and $\bar{\nabla}$ is linear-gradient preserving, `IsReversiblePort` alone does not guarantee
non-negative discrete entropy creation for nonlinear $H$
(`discrete_entropy_balance_reversiblePort_counterexample`). Strengthening `IsReversiblePort` to
`IsReversiblePortCasimir` (together with `IsDiscreteEntropyCasimir`, which holds automatically for
affine $S$ and linear-gradient-preserving $\bar{\nabla}$, though not for general
non-linear-preserving discrete gradients by `exists_discreteGradient_not_linearPreserving`) yields
`discrete_iphs_entropy_balance` and `discrete_iphs_entropy_balance_of_linear_entropy`.
-/

public section

namespace Papers.arxiv_2303_08034

open PaperLib
open scoped Matrix

/-! ### Skew-Gradient Discrete Step Equivalence and Energy Preservation -/

section SkewStep

variable {n : ℕ}

/-- For nonzero step size `h ≠ 0`, `IsPaperDiscreteSkewStep` is equivalent to
`NumericalAnalysis.IsDiscreteSkewGradientStep`. -/
theorem isPaperDiscreteSkewStep_iff
    {Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {h : ℝ} (hh : h ≠ 0) (x x' : Fin n → ℝ) :
    IsPaperDiscreteSkewStep Jtilde dgH h x x' ↔
      NumericalAnalysis.IsDiscreteSkewGradientStep Jtilde dgH h x x' :=
  (NumericalAnalysis.isDiscreteSkewGradientStep_iff_div hh x x').symm

/-- Exact preservation of the Hamiltonian $H(x') = H(x)$ along `IsPaperDiscreteSkewStep` on a
subset $\Omega \subseteq \mathbb{R}^n$ for nonzero step size `h ≠ 0` and skew-symmetric
`Jtilde x x' h`. -/
theorem paperDiscreteSkewStep_preserves_hamiltonian_on
    {H : (Fin n → ℝ) → ℝ}
    {dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Ω : Set (Fin n → ℝ)} {h : ℝ} (hh : h ≠ 0) {x x' : Fin n → ℝ}
    (hx : x ∈ Ω) (hx' : x' ∈ Ω)
    (hdg : NumericalAnalysis.IsDiscreteGradientOn H dgH Ω)
    (hJ : (Jtilde x x' h).transpose = -(Jtilde x x' h))
    (hstep : IsPaperDiscreteSkewStep Jtilde dgH h x x') :
    H x' = H x :=
  NumericalAnalysis.discreteSkewGradientStep_preserves_hamiltonian_on
    hx hx' hdg hJ ((isPaperDiscreteSkewStep_iff hh x x').mp hstep)

/-- Exact preservation of the Hamiltonian $H(x') = H(x)$ along `IsPaperDiscreteSkewStep`
for nonzero step size `h ≠ 0` and skew-symmetric `Jtilde x x' h`. -/
theorem paperDiscreteSkewStep_preserves_hamiltonian
    {H : (Fin n → ℝ) → ℝ}
    {dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {Jtilde : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {h : ℝ} (hh : h ≠ 0) {x x' : Fin n → ℝ}
    (hdg : NumericalAnalysis.IsDiscreteGradient H dgH)
    (hJ : (Jtilde x x' h).transpose = -(Jtilde x x' h))
    (hstep : IsPaperDiscreteSkewStep Jtilde dgH h x x') :
    H x' = H x :=
  paperDiscreteSkewStep_preserves_hamiltonian_on hh (Set.mem_univ x) (Set.mem_univ x')
    (hdg.isDiscreteGradientOn Set.univ) hJ hstep

end SkewStep

/-! ### Section 2.3 Canonical Discrete Gradients -/

section CanonicalDiscreteGradients

variable {n : ℕ}

/-- Section 2.3 recall: the averaged vector field construction
`NumericalAnalysis.avgDiscreteGradient` ($\bar{\nabla}_1$) is a global discrete gradient for any
$C^1$ potential $H : \mathbb{R}^n \to \mathbb{R}$. -/
theorem paper_isDiscreteGradient_avg {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    NumericalAnalysis.IsDiscreteGradient H (NumericalAnalysis.avgDiscreteGradient H) :=
  NumericalAnalysis.isDiscreteGradient_avgDiscreteGradient hH

/-- Section 2.3 recall: the Gonzalez midpoint construction
`NumericalAnalysis.midpointDiscreteGradient` ($\bar{\nabla}_2$) is a global discrete gradient for
any $C^1$ potential $H : \mathbb{R}^n \to \mathbb{R}$. -/
theorem paper_isDiscreteGradient_midpoint {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    NumericalAnalysis.IsDiscreteGradient H (NumericalAnalysis.midpointDiscreteGradient H) :=
  NumericalAnalysis.isDiscreteGradient_midpointDiscreteGradient hH

/-- Section 2.3 recall: the Itoh–Abe coordinate increment construction
`NumericalAnalysis.coordDiscreteGradient` ($\bar{\nabla}_3$) is a global discrete gradient for any
$C^1$ potential $H : \mathbb{R}^n \to \mathbb{R}$. -/
theorem paper_isDiscreteGradient_coord {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) :
    NumericalAnalysis.IsDiscreteGradient H (NumericalAnalysis.coordDiscreteGradient H) :=
  NumericalAnalysis.isDiscreteGradient_coordDiscreteGradient hH

/-- Section 2.3 recall: `NumericalAnalysis.avgDiscreteGradient` ($\bar{\nabla}_1$) is a discrete
gradient on any open convex domain $\Omega \subseteq \mathbb{R}^n$ with $H \in C^1(\Omega)$. -/
theorem paper_isDiscreteGradientOn_avg {H : (Fin n → ℝ) → ℝ} {Ω : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hH : ContDiffOn ℝ 1 H Ω) :
    NumericalAnalysis.IsDiscreteGradientOn H (NumericalAnalysis.avgDiscreteGradient H) Ω :=
  NumericalAnalysis.isDiscreteGradientOn_avgDiscreteGradient hΩ hconv hH

/-- Section 2.3 recall: `NumericalAnalysis.midpointDiscreteGradient` ($\bar{\nabla}_2$) is a
discrete gradient on any open convex domain $\Omega \subseteq \mathbb{R}^n$ with
$H \in C^1(\Omega)$. -/
theorem paper_isDiscreteGradientOn_midpoint {H : (Fin n → ℝ) → ℝ} {Ω : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hH : ContDiffOn ℝ 1 H Ω) :
    NumericalAnalysis.IsDiscreteGradientOn H (NumericalAnalysis.midpointDiscreteGradient H) Ω :=
  NumericalAnalysis.isDiscreteGradientOn_midpointDiscreteGradient hΩ hconv hH

/-- Section 2.3 recall: `NumericalAnalysis.coordDiscreteGradient` ($\bar{\nabla}_3$) is a
discrete gradient on any open coordinate box $\prod_{i=1}^n I_i$ (with each $I_i$ open and
convex) on which $H$ is $C^1$. -/
theorem paper_isDiscreteGradientOn_coord {H : (Fin n → ℝ) → ℝ} {I : Fin n → Set ℝ}
    (hI_open : ∀ i, IsOpen (I i)) (hI_conv : ∀ i, Convex ℝ (I i))
    (hH : ContDiffOn ℝ 1 H {x : Fin n → ℝ | ∀ i, x i ∈ I i}) :
    NumericalAnalysis.IsDiscreteGradientOn H (NumericalAnalysis.coordDiscreteGradient H)
      {x : Fin n → ℝ | ∀ i, x i ∈ I i} :=
  NumericalAnalysis.isDiscreteGradientOn_coordDiscreteGradient hI_open hI_conv hH

/-- Section 2.3 recall: `NumericalAnalysis.avgDiscreteGradient` preserves affine gradients. -/
theorem paper_isLinearGradientPreserving_avg :
    NumericalAnalysis.IsLinearGradientPreserving
      (NumericalAnalysis.avgDiscreteGradient (n := n)) :=
  NumericalAnalysis.isLinearGradientPreserving_avgDiscreteGradient

/-- Section 2.3 recall: `NumericalAnalysis.midpointDiscreteGradient` preserves affine
gradients. -/
theorem paper_isLinearGradientPreserving_midpoint :
    NumericalAnalysis.IsLinearGradientPreserving
      (NumericalAnalysis.midpointDiscreteGradient (n := n)) :=
  NumericalAnalysis.isLinearGradientPreserving_midpointDiscreteGradient

/-- Section 2.3 recall: `NumericalAnalysis.coordDiscreteGradient` preserves affine gradients. -/
theorem paper_isLinearGradientPreserving_coord :
    NumericalAnalysis.IsLinearGradientPreserving
      (NumericalAnalysis.coordDiscreteGradient (n := n)) :=
  NumericalAnalysis.isLinearGradientPreserving_coordDiscreteGradient

end CanonicalDiscreteGradients

/-! ### Discrete Brackets and Constant-Structure IPHS Operators -/

section DiscreteBrackets

variable {n m : ℕ}

/-- Equivalence between `discretePortBracket` and the block pairing with `portSkewMatrix g`. -/
theorem discretePortBracket_eq_block_pairing (g : Matrix (Fin n) (Fin m) ℝ)
    (dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (x x' : Fin n → ℝ) (u tau : Fin m → ℝ) :
    discretePortBracket g dgS dgH x x' u tau =
      dotProduct (Sum.elim (dgS x x') tau)
        ((portSkewMatrix g).mulVec (Sum.elim (dgH x x') u)) := by
  rw [discretePortBracket_def, portSkewMatrix_def, Dynamics.interfacePortMatrix_def,
    Dynamics.extendedPortMatrix_def, Matrix.fromBlocks_mulVec]
  have hL : (0 : Matrix (Fin n) (Fin n) ℝ).mulVec (Sum.elim (dgH x x') u ∘ Sum.inl) +
      g.mulVec (Sum.elim (dgH x x') u ∘ Sum.inr) = g.mulVec u := by
    simp
  have hR : (-g.transpose).mulVec (Sum.elim (dgH x x') u ∘ Sum.inl) +
      (0 : Matrix (Fin m) (Fin m) ℝ).mulVec (Sum.elim (dgH x x') u ∘ Sum.inr) =
      -(g.transpose.mulVec (dgH x x')) := by
    simp [Matrix.neg_mulVec]
  have hsum : dotProduct (Sum.elim (dgS x x') tau)
      (Sum.elim (g.mulVec u) (-(g.transpose.mulVec (dgH x x')))) =
      dotProduct (dgS x x') (g.mulVec u) +
        dotProduct tau (-(g.transpose.mulVec (dgH x x'))) := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hL, hR, hsum]
  have h1 : dotProduct (dgS x x') (g.mulVec u) =
      dotProduct (g.transpose.mulVec (dgS x x')) u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : dotProduct tau (-(g.transpose.mulVec (dgH x x'))) =
      -dotProduct tau (g.transpose.mulVec (dgH x x')) := dotProduct_neg _ _
  rw [h1, h2, sub_eq_add_neg]

end DiscreteBrackets

namespace ConstStructureIPHS

variable {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)

private lemma sum_smul_mulVec {ι α β : Type*} [Fintype ι] [Fintype β]
    (c : ι → ℝ) (A : ι → Matrix α β ℝ) (v : β → ℝ) :
    (∑ i : ι, c i • A i).mulVec v = ∑ i : ι, c i • (A i).mulVec v := by
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec]

/-- The discrete block operator matrix applied to $(\bar{\nabla} H(x, x'), u)^{\mathsf{T}}$ equals
$(\mathrm{discreteStateRHS}, -\mathrm{discreteOutput})^{\mathsf{T}}$. -/
theorem discreteBlockOperator_mulVec_eq
    {dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (x x' : Fin n → ℝ) (u tau : Fin m → ℝ) :
    (sys.discreteBlockOperator dgS dgH x x' u tau).mulVec (Sum.elim (dgH x x') u) =
      Sum.elim (sys.discreteStateRHS dgS dgH x x' u tau)
        (-(sys.discreteOutput dgS dgH x x' u tau)) := by
  rw [discreteBlockOperator_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec]
  simp_rw [sum_smul_mulVec, Matrix.sum_mulVec, portSkewMatrix_def,
    Dynamics.interfacePortMatrix_def, Dynamics.extendedPortMatrix_def, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, add_zero, zero_add, Matrix.neg_mulVec]
  ext idx
  rcases idx with a | b
  · simp [discreteStateRHS_def]
  · simp [discreteOutput_def, Finset.sum_neg_distrib, add_comm]

/-- The strong discrete reversible port Casimir condition implies `IsDiscreteReversiblePort`
for any discrete gradient `dgH`. -/
theorem IsDiscreteReversiblePortCasimir.isDiscreteReversiblePort
    {dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} {tau : Fin m → ℝ}
    (h : sys.IsDiscreteReversiblePortCasimir dgS tau) :
    sys.IsDiscreteReversiblePort dgS dgH tau := by
  intro β x hx x' hx' u _
  obtain ⟨h1, h2⟩ := h β x hx x' hx'
  rw [discretePortBracket_def, h2, zero_dotProduct, zero_sub, neg_eq_zero,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    h1, zero_dotProduct]

/-- For nonzero step size `h ≠ 0`, `IsDiscreteStep` is equivalent to the divided-difference
equation $h^{-1} (x_{k+1} - x_k) = \mathrm{discreteStateRHS}$. -/
theorem isDiscreteStep_iff_div
    {dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {h : ℝ} (hh : h ≠ 0) (x x' : Fin n → ℝ) (u y tau : Fin m → ℝ) :
    sys.IsDiscreteStep dgS dgH h x x' u y tau ↔
      x ∈ sys.stateDomain ∧ x' ∈ sys.stateDomain ∧ u ∈ sys.inputDomain ∧
        h⁻¹ • (x' - x) = sys.discreteStateRHS dgS dgH x x' u tau ∧
        y = sys.discreteOutput dgS dgH x x' u tau := by
  rw [isDiscreteStep_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left' ?_
  constructor
  · intro hstep
    rw [hstep, smul_smul, inv_mul_cancel₀ hh, one_smul]
  · intro hdiv
    rw [← hdiv, smul_smul, mul_inv_cancel₀ hh, one_smul]

end ConstStructureIPHS

/-! ### Discrete Energy and Entropy Balance Theorems -/

section DiscreteBalance

variable {n m k l kBar lBar : ℕ} (sys : ConstStructureIPHS n m k l kBar lBar)

/-- Exact discrete energy balance equation:
$H(x_{k+1}) - H(x_k) - h \, y_k^{\mathsf{T}} u_k = 0$ for any discrete gradient $\bar{\nabla} H$
of $H$ on `sys.stateDomain`. -/
theorem discrete_iphs_energy_balance
    {dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {h : ℝ} {x x' : Fin n → ℝ} {u y tau : Fin m → ℝ}
    (hdgH : NumericalAnalysis.IsDiscreteGradientOn sys.H dgH sys.stateDomain)
    (hstep : sys.IsDiscreteStep dgS dgH h x x' u y tau) :
    sys.H x' - sys.H x - h * dotProduct y u = 0 := by
  obtain ⟨hx, hx', _, hdiff, hout⟩ := hstep
  rw [← hdgH.meanValue hx hx', hdiff, hout, ConstStructureIPHS.discreteStateRHS_def,
    ConstStructureIPHS.discreteOutput_def, dotProduct_smul, smul_eq_mul, ← mul_sub]
  have hzero :
      dotProduct (dgH x x')
        ((∑ i : Fin k,
          (sys.gamma i (midpointState x x') * discreteBracket (sys.J i) dgS dgH x x') •
            (sys.J i).mulVec (dgH x x')) +
        (∑ α : Fin l, (sys.M α).mulVec (dgH x x')) +
        (∑ j : Fin kBar,
          (sys.gammaPort j (midpointState x x') u *
            discretePortBracket (sys.g j) dgS dgH x x' u tau) •
            (sys.g j).mulVec u) +
        (∑ β : Fin lBar, (sys.gS β).mulVec u)) -
      dotProduct
        ((∑ j : Fin kBar,
          (sys.gammaPort j (midpointState x x') u *
            discretePortBracket (sys.g j) dgS dgH x x' u tau) •
            (sys.g j).transpose.mulVec (dgH x x')) +
        (∑ β : Fin lBar, (sys.gS β).transpose.mulVec (dgH x x'))) u = 0 := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_sum, sum_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hJ : ∀ i : Fin k,
        dotProduct (dgH x x') ((sys.J i).mulVec (dgH x x')) = 0 :=
      fun i ↦ Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg (sys.hJ_skew i) _
    have hM : ∀ α : Fin l,
        dotProduct (dgH x x') ((sys.M α).mulVec (dgH x x')) = 0 :=
      fun α ↦ Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg (sys.hM_skew α) _
    have hg : ∀ j : Fin kBar,
        dotProduct (dgH x x') ((sys.g j).mulVec u) =
          dotProduct ((sys.g j).transpose.mulVec (dgH x x')) u :=
      fun j ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hgS : ∀ β : Fin lBar,
        dotProduct (dgH x x') ((sys.gS β).mulVec u) =
          dotProduct ((sys.gS β).transpose.mulVec (dgH x x')) u :=
      fun β ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp_rw [hJ, hM, hg, hgS, mul_zero, Finset.sum_const_zero, zero_add, sub_self]
  rw [hzero, mul_zero]

/-- Exact discrete entropy balance identity for any discrete gradient $\bar{\nabla} S$ of $S$ on
`sys.stateDomain`. -/
theorem discrete_iphs_entropy_identity
    {dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {h : ℝ} {x x' : Fin n → ℝ} {u y tau : Fin m → ℝ}
    (hdgS : NumericalAnalysis.IsDiscreteGradientOn sys.S dgS sys.stateDomain)
    (hstep : sys.IsDiscreteStep dgS dgH h x x' u y tau) :
    sys.S x' - sys.S x - h * dotProduct y tau =
      h * ((∑ i : Fin k,
          sys.gamma i (midpointState x x') *
            (discreteBracket (sys.J i) dgS dgH x x') ^ 2) +
        (∑ α : Fin l,
          discreteBracket (sys.M α) dgS dgH x x') +
        (∑ j : Fin kBar,
          sys.gammaPort j (midpointState x x') u *
            (discretePortBracket (sys.g j) dgS dgH x x' u tau) ^ 2) +
        (∑ β : Fin lBar,
          discretePortBracket (sys.gS β) dgS dgH x x' u tau)) := by
  obtain ⟨hx, hx', _, hdiff, hout⟩ := hstep
  rw [← hdgS.meanValue hx hx', hdiff, hout, ConstStructureIPHS.discreteStateRHS_def,
    ConstStructureIPHS.discreteOutput_def, dotProduct_smul, smul_eq_mul, ← mul_sub]
  congr 1
  simp only [dotProduct_add, add_dotProduct, dotProduct_sum, sum_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hJ : ∀ i : Fin k,
      sys.gamma i (midpointState x x') * discreteBracket (sys.J i) dgS dgH x x' *
        dotProduct (dgS x x') ((sys.J i).mulVec (dgH x x')) =
      sys.gamma i (midpointState x x') * (discreteBracket (sys.J i) dgS dgH x x') ^ 2 := by
    intro i
    rw [← discreteBracket_def]
    ring
  have hM : ∀ α : Fin l,
      dotProduct (dgS x x') ((sys.M α).mulVec (dgH x x')) =
        discreteBracket (sys.M α) dgS dgH x x' :=
    fun α ↦ rfl
  have hg_adj : ∀ (G : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ),
      dotProduct (dgS x x') (G.mulVec v) =
        dotProduct (G.transpose.mulVec (dgS x x')) v :=
    fun G v ↦ by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp_rw [hJ, hM, hg_adj]
  have hport_j : (∑ j : Fin kBar,
      sys.gammaPort j (midpointState x x') u *
        discretePortBracket (sys.g j) dgS dgH x x' u tau *
        dotProduct ((sys.g j).transpose.mulVec (dgS x x')) u) -
      (∑ j : Fin kBar,
        sys.gammaPort j (midpointState x x') u *
          discretePortBracket (sys.g j) dgS dgH x x' u tau *
          dotProduct ((sys.g j).transpose.mulVec (dgH x x')) tau) =
      ∑ j : Fin kBar, sys.gammaPort j (midpointState x x') u *
        (discretePortBracket (sys.g j) dgS dgH x x' u tau) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [discretePortBracket_def, dotProduct_comm tau]
    ring
  have hport_beta : (∑ β : Fin lBar,
      dotProduct ((sys.gS β).transpose.mulVec (dgS x x')) u) -
      (∑ β : Fin lBar,
        dotProduct ((sys.gS β).transpose.mulVec (dgH x x')) tau) =
      ∑ β : Fin lBar, discretePortBracket (sys.gS β) dgS dgH x x' u tau := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [discretePortBracket_def, dotProduct_comm tau]
  linear_combination hport_j + hport_beta

/-- Repaired discrete entropy balance equation (identity and non-negativity) under the discrete
Casimir condition `sys.IsDiscreteEntropyCasimir dgS`, the discrete reversible port condition
`sys.IsDiscreteReversiblePort dgS dgH tau`, midpoint membership `midpointState x x' ∈
sys.stateDomain`, and non-negative step size `0 ≤ h`. -/
theorem discrete_iphs_entropy_balance
    {dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {h : ℝ} (hh : 0 ≤ h) {x x' : Fin n → ℝ} {u y tau : Fin m → ℝ}
    (hdgS : NumericalAnalysis.IsDiscreteGradientOn sys.S dgS sys.stateDomain)
    (hstep : sys.IsDiscreteStep dgS dgH h x x' u y tau)
    (hRev : sys.IsDiscreteReversiblePort dgS dgH tau)
    (hCas : sys.IsDiscreteEntropyCasimir dgS)
    (hmid : midpointState x x' ∈ sys.stateDomain) :
    sys.S x' - sys.S x - h * dotProduct y tau =
      h * ((∑ i : Fin k,
          sys.gamma i (midpointState x x') *
            (discreteBracket (sys.J i) dgS dgH x x') ^ 2) +
        (∑ j : Fin kBar,
          sys.gammaPort j (midpointState x x') u *
            (discretePortBracket (sys.g j) dgS dgH x x' u tau) ^ 2)) ∧
    0 ≤ sys.S x' - sys.S x - h * dotProduct y tau := by
  have hx : x ∈ sys.stateDomain := hstep.1
  have hx' : x' ∈ sys.stateDomain := hstep.2.1
  have hu : u ∈ sys.inputDomain := hstep.2.2.1
  have hid := discrete_iphs_entropy_identity sys hdgS hstep
  have hM0 : ∀ α : Fin l, discreteBracket (sys.M α) dgS dgH x x' = 0 := by
    intro α
    rw [discreteBracket_def,
      Dynamics.dotProduct_mulVec_eq_zero_of_mulVec_eq_zero (sys.hM_skew α) (hCas α x hx x' hx')]
  have hrev0 : ∀ β : Fin lBar,
      discretePortBracket (sys.gS β) dgS dgH x x' u tau = 0 :=
    fun β ↦ hRev β x hx x' hx' u hu
  simp_rw [hM0, hrev0, Finset.sum_const_zero, add_zero] at hid
  refine ⟨hid, ?_⟩
  rw [hid]
  refine mul_nonneg hh (add_nonneg ?_ ?_)
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (sys.hgamma_pos i (midpointState x x') hmid).le (sq_nonneg _)
  · refine Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (sys.hgammaPort_pos j (midpointState x x') hmid u hu).le (sq_nonneg _)

/-- Repaired discrete entropy balance equation (identity and non-negativity) on a convex state
domain `Convex ℝ sys.stateDomain` under `IsDiscreteEntropyCasimir`, `IsDiscreteReversiblePort`, and
`0 ≤ h`. -/
theorem discrete_iphs_entropy_balance_of_convex
    {dgS dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {h : ℝ} (hh : 0 ≤ h) {x x' : Fin n → ℝ} {u y tau : Fin m → ℝ}
    (hdgS : NumericalAnalysis.IsDiscreteGradientOn sys.S dgS sys.stateDomain)
    (hstep : sys.IsDiscreteStep dgS dgH h x x' u y tau)
    (hRev : sys.IsDiscreteReversiblePort dgS dgH tau)
    (hCas : sys.IsDiscreteEntropyCasimir dgS)
    (hconv : Convex ℝ sys.stateDomain) :
    sys.S x' - sys.S x - h * dotProduct y tau =
      h * ((∑ i : Fin k,
          sys.gamma i (midpointState x x') *
            (discreteBracket (sys.J i) dgS dgH x x') ^ 2) +
        (∑ j : Fin kBar,
          sys.gammaPort j (midpointState x x') u *
            (discretePortBracket (sys.g j) dgS dgH x x' u tau) ^ 2)) ∧
    0 ≤ sys.S x' - sys.S x - h * dotProduct y tau := by
  have hmid : midpointState x x' ∈ sys.stateDomain := by
    have hlin : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x' ∈ sys.stateDomain :=
      hconv hstep.1 hstep.2.1 (by norm_num) (by norm_num) (by norm_num)
    rwa [← smul_add, ← midpointState_def] at hlin
  exact discrete_iphs_entropy_balance sys hh hdgS hstep hRev hCas hmid

/-- For an affine entropy function $S(z) = c \cdot z + d$ and a linear-gradient-preserving
discrete-gradient operator `dg`, the discrete gradient $\bar{\nabla} S(x, x')$ equals $c$
and agrees with $\nabla S(x)$. -/
theorem linear_entropy_discreteGrad_eq
    (dg : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hdgLin : NumericalAnalysis.IsLinearGradientPreserving dg)
    (c : Fin n → ℝ) (d : ℝ) (x x' : Fin n → ℝ) :
    dg (fun z ↦ dotProduct c z + d) x x' = c ∧
      Dynamics.grad (fun z ↦ dotProduct c z + d) x = c := by
  refine ⟨hdgLin c d x x', ?_⟩
  have hlin : (fun z : Fin n → ℝ ↦ dotProduct c z + d) =
      fun z ↦ (∑ i : Fin n, c i * z i) + d := rfl
  ext i
  rw [Dynamics.grad_apply, hlin,
    Dynamics.partialDeriv_add i (Differentiable.differentiableAt (by fun_prop))
      (differentiableAt_const d),
    Dynamics.partialDeriv_const, add_zero,
    Dynamics.partialDeriv_finset_sum Finset.univ i
      (fun k _ ↦ Differentiable.differentiableAt (by fun_prop))]
  rw [Finset.sum_eq_single i]
  · rw [Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_coord_self, mul_one]
  · intro k _ hki
    rw [Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_coord_of_ne hki.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- When the entropy $S(z) = c \cdot z + d$ is affine and `dg` is linear-gradient preserving,
the continuous Casimir conditions (`IsEntropyCasimir` and `IsReversiblePortCasimir`)
automatically imply `IsDiscreteEntropyCasimir` and `IsDiscreteReversiblePortCasimir`,
yielding exact discrete energy balance and non-negative discrete entropy production. -/
theorem discrete_iphs_entropy_balance_of_linear_entropy
    (dg : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hdgLin : NumericalAnalysis.IsLinearGradientPreserving dg)
    {c : Fin n → ℝ} {d : ℝ} (hSlin : sys.S = fun z ↦ dotProduct c z + d)
    {dgH : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    {h : ℝ} (hh : 0 ≤ h) {x x' : Fin n → ℝ} {u y tau : Fin m → ℝ}
    (hdgH : NumericalAnalysis.IsDiscreteGradientOn sys.H dgH sys.stateDomain)
    (hdgS : NumericalAnalysis.IsDiscreteGradientOn sys.S (dg sys.S) sys.stateDomain)
    (hstep : sys.IsDiscreteStep (dg sys.S) dgH h x x' u y tau)
    (hCas : sys.toIrreversiblePortHamiltonian.IsEntropyCasimir)
    (hRevCas : sys.toIrreversiblePortHamiltonian.IsReversiblePortCasimir tau)
    (hmid : midpointState x x' ∈ sys.stateDomain) :
    sys.H x' - sys.H x - h * dotProduct y u = 0 ∧
    sys.S x' - sys.S x - h * dotProduct y tau =
      h * ((∑ i : Fin k,
          sys.gamma i (midpointState x x') *
            (discreteBracket (sys.J i) (dg sys.S) dgH x x') ^ 2) +
        (∑ j : Fin kBar,
          sys.gammaPort j (midpointState x x') u *
            (discretePortBracket (sys.g j) (dg sys.S) dgH x x' u tau) ^ 2)) ∧
    0 ≤ sys.S x' - sys.S x - h * dotProduct y tau := by
  have heq : ∀ z z' : Fin n → ℝ, dg sys.S z z' = Dynamics.grad sys.S z := by
    intro z z'
    rw [hSlin]
    obtain ⟨h1, h2⟩ := linear_entropy_discreteGrad_eq dg hdgLin c d z z'
    rw [h1, h2]
  have hDiscCas : sys.IsDiscreteEntropyCasimir (dg sys.S) := by
    intro α z hz z' _
    rw [heq z z']
    exact hCas α z hz
  have hDiscRevCas : sys.IsDiscreteReversiblePortCasimir (dg sys.S) tau := by
    intro β z hz z' _
    obtain ⟨h1, h2⟩ := hRevCas β z hz
    rw [heq z z']
    exact ⟨h1, h2⟩
  obtain ⟨hent, hnonneg⟩ := discrete_iphs_entropy_balance sys hh hdgS hstep
    (hDiscRevCas.isDiscreteReversiblePort sys) hDiscCas hmid
  exact ⟨discrete_iphs_energy_balance sys hdgH hstep, hent, hnonneg⟩

end DiscreteBalance

/-! ### Nonlinear Entropy Casimir Counterexample -/

section Counterexample

private lemma grad_cubic_sum (z : Fin 3 → ℝ) :
    Dynamics.grad (fun w : Fin 3 → ℝ ↦ (w 0 + w 1) ^ 3) z =
      ![3 * (z 0 + z 1) ^ 2, 3 * (z 0 + z 1) ^ 2, 0] := by
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hd0 : Differentiable ℝ (fun w : Fin 3 → ℝ ↦ w 0) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).differentiable htop
  have hd1 : Differentiable ℝ (fun w : Fin 3 → ℝ ↦ w 1) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).differentiable htop
  have hdf : Differentiable ℝ (fun w : Fin 3 → ℝ ↦ w 0 + w 1) := hd0.add hd1
  have hdf2 : Differentiable ℝ (fun w : Fin 3 → ℝ ↦ (w 0 + w 1) * (w 0 + w 1)) := hdf.mul hdf
  have hcub : (fun w : Fin 3 → ℝ ↦ (w 0 + w 1) ^ 3) =
      fun w ↦ (w 0 + w 1) * ((w 0 + w 1) * (w 0 + w 1)) := by
    ext w; ring
  ext i
  rw [Dynamics.grad_apply, hcub,
    Dynamics.partialDeriv_mul i (hdf z) (hdf2 z),
    Dynamics.partialDeriv_mul i (hdf z) (hdf z),
    Dynamics.partialDeriv_add i (hd0 z) (hd1 z)]
  fin_cases i <;> dsimp
  · rw [Dynamics.partialDeriv_coord_self 0 z,
      Dynamics.partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 1) z]
    ring
  · rw [Dynamics.partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 0) z,
      Dynamics.partialDeriv_coord_self 1 z]
    ring
  · rw [Dynamics.partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 0) z,
      Dynamics.partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 1) z]
    ring

/-- Counterexample showing that for a nonlinear smooth entropy $S \in C^\infty(\mathbb{R}^3)$, even
when $S$ satisfies the continuous Casimir condition $M_0 \nabla S(z) = 0$ everywhere on
$\mathbb{R}^3$, the Gonzalez midpoint discrete gradient $\bar{\nabla}_2 S(x, x')$ need not lie
in $\ker M_0$, and a discrete-gradient step can produce strictly negative entropy change
$S(x') - S(x) - h y^{\mathsf{T}} \tau = -1 < 0$. -/
theorem discrete_entropy_balance_nonlinear_counterexample :
    ∃ (sys : ConstStructureIPHS 3 1 1 1 1 1)
      (h : ℝ) (x x' : Fin 3 → ℝ) (u y tau : Fin 1 → ℝ),
      0 < h ∧
      sys.toIrreversiblePortHamiltonian.IsEntropyCasimir ∧
      sys.toIrreversiblePortHamiltonian.IsReversiblePortCasimir tau ∧
      sys.IsDiscreteStep
        (NumericalAnalysis.midpointDiscreteGradient sys.S)
        (NumericalAnalysis.midpointDiscreteGradient sys.H)
        h x x' u y tau ∧
      (sys.M 0).mulVec (NumericalAnalysis.midpointDiscreteGradient sys.S x x') ≠ 0 ∧
      sys.S x' - sys.S x - h * dotProduct y tau = -1 := by
  let J0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
  let M0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 1], ![0, 0, -1], ![-1, 1, 0]]
  have hJ0_skew : J0.transpose = -J0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [J0]
  have hM0_skew : M0.transpose = -M0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M0]
  let cH : Fin 3 → ℝ := ![-15, -14, -15]
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ dotProduct cH z + 0) := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ z 0) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ z 1) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ z 2) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2
    have heq : (fun z : Fin 3 → ℝ ↦ dotProduct cH z + 0) =
        fun z ↦ cH 0 * z 0 + cH 1 * z 1 + cH 2 * z 2 := by
      ext z
      simp [dotProduct, Fin.sum_univ_three]
    rw [heq]
    exact ((contDiff_const.mul h0).add (contDiff_const.mul h1)).add (contDiff_const.mul h2)
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ (z 0 + z 1) ^ 3) := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ z 0) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ z 1) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
    exact (h0.add h1).pow 3
  let gammaPort : Fin 1 → (Fin 3 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ _ ↦ 1
  have hgammaPort_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (gammaPort j)) :=
    fun _ ↦ contDiff_const
  let sys : ConstStructureIPHS 3 1 1 1 1 1 :=
    ConstStructureIPHS.ofGlobal
      (fun z ↦ dotProduct cH z + 0)
      (fun z ↦ (z 0 + z 1) ^ 3)
      (fun _ ↦ J0)
      (fun _ ↦ M0)
      (fun _ _ ↦ 1)
      (fun _ ↦ 0)
      gammaPort
      (fun _ ↦ 0)
      hH_smooth hS_smooth (fun _ ↦ hJ0_skew) (fun _ ↦ hM0_skew)
      (fun _ ↦ contDiff_const) (fun _ _ ↦ zero_lt_one)
      hgammaPort_smooth (fun _ _ _ ↦ zero_lt_one)
  let x : Fin 3 → ℝ := ![0, 0, 0]
  let x' : Fin 3 → ℝ := ![-1, 0, 1]
  let u : Fin 1 → ℝ := 0
  let y : Fin 1 → ℝ := 0
  let tau : Fin 1 → ℝ := 0
  have hcas : sys.toIrreversiblePortHamiltonian.IsEntropyCasimir := by
    intro α z _
    dsimp only [sys]
    rw [ConstStructureIPHS.toIrreversiblePortHamiltonian_M,
      ConstStructureIPHS.toIrreversiblePortHamiltonian_S,
      ConstStructureIPHS.ofGlobal_M, ConstStructureIPHS.ofGlobal_S, grad_cubic_sum]
    ext i; fin_cases i <;>
      simp [M0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrevcas : sys.toIrreversiblePortHamiltonian.IsReversiblePortCasimir tau := by
    intro β z _
    dsimp only [sys]
    rw [ConstStructureIPHS.toIrreversiblePortHamiltonian_gS,
      ConstStructureIPHS.toIrreversiblePortHamiltonian_S,
      ConstStructureIPHS.ofGlobal_gS]
    simp [tau]
  have hne : x' ≠ x := by
    intro h
    have h0 := congrArg (fun v : Fin 3 → ℝ ↦ v 0) h
    norm_num [x, x'] at h0
  have hdgH : NumericalAnalysis.midpointDiscreteGradient sys.H x x' = cH := by
    dsimp only [sys]
    rw [ConstStructureIPHS.ofGlobal_H]
    exact NumericalAnalysis.isLinearGradientPreserving_midpointDiscreteGradient cH 0 x x'
  have hm_eq : (1 / 2 : ℝ) • (x' + x) = ![-1 / 2, 0, 1 / 2] := by
    ext i; fin_cases i <;> norm_num [x, x']
  have hdgS : NumericalAnalysis.midpointDiscreteGradient sys.S x x' = ![7 / 8, 3 / 4, -1 / 8] := by
    rw [NumericalAnalysis.midpointDiscreteGradient_of_ne sys.S hne, hm_eq]
    dsimp only [sys]
    rw [ConstStructureIPHS.ofGlobal_S, grad_cubic_sum]
    ext i; fin_cases i <;>
      norm_num [x, x', dotProduct, Fin.sum_univ_three]
  have hstep : sys.IsDiscreteStep
      (NumericalAnalysis.midpointDiscreteGradient sys.S)
      (NumericalAnalysis.midpointDiscreteGradient sys.H)
      1 x x' u y tau := by
    rw [ConstStructureIPHS.isDiscreteStep_def]
    refine ⟨Set.mem_univ x, Set.mem_univ x', Set.mem_univ u, ?_⟩
    rw [ConstStructureIPHS.discreteStateRHS_def, ConstStructureIPHS.discreteOutput_def]
    simp only [discreteBracket_def, discretePortBracket_def, hdgH, hdgS,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul]
    dsimp only [sys]
    simp only [ConstStructureIPHS.ofGlobal_J, ConstStructureIPHS.ofGlobal_M,
      ConstStructureIPHS.ofGlobal_gamma, ConstStructureIPHS.ofGlobal_g,
      ConstStructureIPHS.ofGlobal_gammaPort, ConstStructureIPHS.ofGlobal_gS]
    constructor
    · ext i; fin_cases i <;>
        norm_num [J0, M0, cH, x, x', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ext i
      norm_num [y]
  have hM_ne : (sys.M 0).mulVec (NumericalAnalysis.midpointDiscreteGradient sys.S x x') ≠ 0 := by
    rw [hdgS]
    dsimp only [sys]
    rw [ConstStructureIPHS.ofGlobal_M]
    intro h
    have h0 := congrArg (fun v : Fin 3 → ℝ ↦ v 0) h
    norm_num [M0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  have hent_neg : sys.S x' - sys.S x - 1 * dotProduct y tau = -1 := by
    dsimp only [sys]
    rw [ConstStructureIPHS.ofGlobal_S]
    norm_num [x, x', y, tau]
  exact ⟨sys, 1, x, x', u, y, tau, zero_lt_one, hcas, hrevcas, hstep, hM_ne, hent_neg⟩

private lemma grad_cubed_linear (z : Fin 4 → ℝ) :
    Dynamics.grad (fun w : Fin 4 → ℝ ↦ w 1 ^ 3 + (11 / 12 : ℝ) * w 2) z =
      ![0, 3 * z 1 ^ 2, 11 / 12, 0] := by
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hd1 : Differentiable ℝ (fun w : Fin 4 → ℝ ↦ w 1) :=
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1).differentiable htop
  have hd2 : Differentiable ℝ (fun w : Fin 4 → ℝ ↦ w 2) :=
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2).differentiable htop
  have hd1_sq : Differentiable ℝ (fun w : Fin 4 → ℝ ↦ w 1 * w 1) := hd1.mul hd1
  have hd1_cu : Differentiable ℝ (fun w : Fin 4 → ℝ ↦ w 1 * (w 1 * w 1)) := hd1.mul hd1_sq
  have hd2_lin : Differentiable ℝ (fun w : Fin 4 → ℝ ↦ (11 / 12 : ℝ) * w 2) :=
    hd2.const_mul (11 / 12 : ℝ)
  have hcub : (fun w : Fin 4 → ℝ ↦ w 1 ^ 3 + (11 / 12 : ℝ) * w 2) =
      fun w ↦ w 1 * (w 1 * w 1) + (11 / 12 : ℝ) * w 2 := by
    ext w; ring
  ext i
  rw [Dynamics.grad_apply, hcub,
    Dynamics.partialDeriv_add i (hd1_cu z) (hd2_lin z),
    Dynamics.partialDeriv_mul i (hd1 z) (hd1_sq z),
    Dynamics.partialDeriv_mul i (hd1 z) (hd1 z),
    Dynamics.partialDeriv_const_mul i (11 / 12 : ℝ) (fun w : Fin 4 → ℝ ↦ w 2) z]
  fin_cases i <;> dsimp
  · rw [Dynamics.partialDeriv_coord_of_ne (by decide : (0 : Fin 4) ≠ 1) z,
      Dynamics.partialDeriv_coord_of_ne (by decide : (0 : Fin 4) ≠ 2) z]
    ring
  · rw [Dynamics.partialDeriv_coord_self 1 z,
      Dynamics.partialDeriv_coord_of_ne (by decide : (1 : Fin 4) ≠ 2) z]
    ring
  · rw [Dynamics.partialDeriv_coord_of_ne (by decide : (2 : Fin 4) ≠ 1) z,
      Dynamics.partialDeriv_coord_self 2 z]
    ring
  · rw [Dynamics.partialDeriv_coord_of_ne (by decide : (3 : Fin 4) ≠ 1) z,
      Dynamics.partialDeriv_coord_of_ne (by decide : (3 : Fin 4) ≠ 2) z]
    ring

/-- Counterexample showing that even when the entropy $S(x) = x_3$ is linear and the discrete
gradient is `midpointDiscreteGradient` (which is linear-gradient preserving), satisfying only
the weak continuous reversible-port condition `IsReversiblePort` (without `IsReversiblePortCasimir`)
does not imply non-negative discrete entropy creation: the discrete port bracket can be nonzero
and $S(x') - S(x) - h y^{\mathsf{T}} \tau = -1/12 < 0$. -/
theorem discrete_entropy_balance_reversiblePort_counterexample :
    ∃ (sys : ConstStructureIPHS 4 1 0 1 0 1)
      (h : ℝ) (x x' : Fin 4 → ℝ) (u y tau : Fin 1 → ℝ),
      0 < h ∧
      (∃ c : Fin 4 → ℝ, sys.S = fun z ↦ dotProduct c z) ∧
      sys.toIrreversiblePortHamiltonian.IsEntropyCasimir ∧
      sys.IsDiscreteEntropyCasimir (NumericalAnalysis.midpointDiscreteGradient sys.S) ∧
      sys.toIrreversiblePortHamiltonian.IsReversiblePort tau ∧
      sys.IsDiscreteStep
        (NumericalAnalysis.midpointDiscreteGradient sys.S)
        (NumericalAnalysis.midpointDiscreteGradient sys.H)
        h x x' u y tau ∧
      discretePortBracket (sys.gS 0)
        (NumericalAnalysis.midpointDiscreteGradient sys.S)
        (NumericalAnalysis.midpointDiscreteGradient sys.H)
        x x' u tau ≠ 0 ∧
      sys.S x' - sys.S x - h * dotProduct y tau = -(1 / 12) := by
  let M0 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 0, 0], ![0, 0, 6 / 5, 0], ![0, -(6 / 5), 0, 0], ![0, 0, 0, 0]]
  let gS0 : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0], ![0]]
  let cS : Fin 4 → ℝ := ![0, 0, 0, 1]
  have hM0_skew : M0.transpose = -M0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M0]
  have hH_smooth :
      ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℝ ↦ z 1 ^ 3 + (11 / 12 : ℝ) * z 2) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℝ ↦ z 1) :=
      contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℝ ↦ z 2) :=
      contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2
    exact (h1.pow 3).add (contDiff_const.mul h2)
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℝ ↦ dotProduct cS z + 0) := by
    have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℝ ↦ z 3) :=
      contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3
    have heq : (fun z : Fin 4 → ℝ ↦ dotProduct cS z + 0) = fun z ↦ z 3 := by
      ext z; simp [cS, dotProduct, Fin.sum_univ_four]
    rw [heq]; exact h3
  let sys : ConstStructureIPHS 4 1 0 1 0 1 :=
    ConstStructureIPHS.ofGlobal
      (fun z ↦ z 1 ^ 3 + (11 / 12 : ℝ) * z 2)
      (fun z ↦ dotProduct cS z + 0)
      Fin.elim0
      (fun _ ↦ M0)
      Fin.elim0
      Fin.elim0
      Fin.elim0
      (fun _ ↦ gS0)
      hH_smooth hS_smooth (fun i ↦ i.elim0) (fun _ ↦ hM0_skew)
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  let x : Fin 4 → ℝ := ![0, 0, 1, 0]
  let x' : Fin 4 → ℝ := ![1, 1, 0, 0]
  let u : Fin 1 → ℝ := ![1]
  let y : Fin 1 → ℝ := ![1 / 12]
  let tau : Fin 1 → ℝ := ![1]
  have hS_lin : ∃ c : Fin 4 → ℝ, sys.S = fun z ↦ dotProduct c z := by
    refine ⟨cS, ?_⟩
    dsimp only [sys]
    rw [ConstStructureIPHS.ofGlobal_S]
    ext z
    simp
  have hcas : sys.toIrreversiblePortHamiltonian.IsEntropyCasimir := by
    intro α z _
    dsimp only [sys]
    rw [ConstStructureIPHS.toIrreversiblePortHamiltonian_M,
      ConstStructureIPHS.toIrreversiblePortHamiltonian_S,
      ConstStructureIPHS.ofGlobal_M, ConstStructureIPHS.ofGlobal_S]
    have hgradS := (linear_entropy_discreteGrad_eq NumericalAnalysis.avgDiscreteGradient
      NumericalAnalysis.isLinearGradientPreserving_avgDiscreteGradient cS 0 z z).2
    rw [hgradS]
    ext i; fin_cases i <;>
      norm_num [M0, cS, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hdisccas :
      sys.IsDiscreteEntropyCasimir (NumericalAnalysis.midpointDiscreteGradient sys.S) := by
    intro α z _ z' _
    dsimp only [sys]
    rw [ConstStructureIPHS.ofGlobal_M, ConstStructureIPHS.ofGlobal_S,
      NumericalAnalysis.isLinearGradientPreserving_midpointDiscreteGradient]
    ext i; fin_cases i <;>
      norm_num [M0, cS, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hrev : sys.toIrreversiblePortHamiltonian.IsReversiblePort tau := by
    intro β z _ u0 _
    dsimp only [sys]
    rw [portBracket_def, ConstStructureIPHS.toIrreversiblePortHamiltonian_gS,
      ConstStructureIPHS.toIrreversiblePortHamiltonian_S,
      ConstStructureIPHS.toIrreversiblePortHamiltonian_H,
      ConstStructureIPHS.ofGlobal_gS, ConstStructureIPHS.ofGlobal_S,
      ConstStructureIPHS.ofGlobal_H]
    have hgradS := (linear_entropy_discreteGrad_eq NumericalAnalysis.avgDiscreteGradient
      NumericalAnalysis.isLinearGradientPreserving_avgDiscreteGradient cS 0 z z).2
    rw [hgradS, grad_cubed_linear]
    have hgS_S : gS0.transpose.mulVec cS = 0 := by
      ext i; fin_cases i; norm_num [gS0, cS, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hgS_H : gS0.transpose.mulVec ![0, 3 * z 1 ^ 2, 11 / 12, 0] = 0 := by
      ext i; fin_cases i; norm_num [gS0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hgS_S, hgS_H, zero_dotProduct, dotProduct_zero, sub_zero]
  have hne : x' ≠ x := by
    intro h
    have h0 := congrArg (fun v : Fin 4 → ℝ ↦ v 0) h
    norm_num [x, x'] at h0
  have hdgS : NumericalAnalysis.midpointDiscreteGradient sys.S x x' = cS := by
    dsimp only [sys]
    rw [ConstStructureIPHS.ofGlobal_S]
    exact NumericalAnalysis.isLinearGradientPreserving_midpointDiscreteGradient cS 0 x x'
  have hm_eq : (1 / 2 : ℝ) • (x' + x) = ![1 / 2, 1 / 2, 1 / 2, 0] := by
    ext i; fin_cases i <;> norm_num [x, x']
  have hdgH :
      NumericalAnalysis.midpointDiscreteGradient sys.H x x' = ![1 / 12, 5 / 6, 5 / 6, 0] := by
    rw [NumericalAnalysis.midpointDiscreteGradient_of_ne sys.H hne, hm_eq]
    dsimp only [sys]
    rw [ConstStructureIPHS.ofGlobal_H, grad_cubed_linear]
    ext i; fin_cases i <;>
      norm_num [x, x', dotProduct, Fin.sum_univ_four]
  have hstep : sys.IsDiscreteStep
      (NumericalAnalysis.midpointDiscreteGradient sys.S)
      (NumericalAnalysis.midpointDiscreteGradient sys.H)
      1 x x' u y tau := by
    rw [ConstStructureIPHS.isDiscreteStep_def]
    refine ⟨Set.mem_univ x, Set.mem_univ x', Set.mem_univ u, ?_⟩
    rw [ConstStructureIPHS.discreteStateRHS_def, ConstStructureIPHS.discreteOutput_def]
    simp only [Fin.sum_univ_zero, zero_add, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, one_smul]
    dsimp only [sys]
    simp only [ConstStructureIPHS.ofGlobal_M, ConstStructureIPHS.ofGlobal_gS]
    rw [hdgH]
    constructor <;>
      (ext i; fin_cases i <;>
        norm_num [M0, gS0, x, x', u, y, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          Fin.sum_univ_four])
  have hbr_ne : discretePortBracket (sys.gS 0)
      (NumericalAnalysis.midpointDiscreteGradient sys.S)
      (NumericalAnalysis.midpointDiscreteGradient sys.H)
      x x' u tau ≠ 0 := by
    rw [discretePortBracket_def, hdgS, hdgH]
    dsimp only [sys]
    rw [ConstStructureIPHS.ofGlobal_gS]
    norm_num [gS0, cS, u, tau, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_four]
  have hent_neg : sys.S x' - sys.S x - 1 * dotProduct y tau = -(1 / 12) := by
    dsimp only [sys]
    rw [ConstStructureIPHS.ofGlobal_S]
    norm_num [cS, x, x', y, tau, dotProduct, Fin.sum_univ_one, Fin.sum_univ_four]
  exact ⟨sys, 1, x, x', u, y, tau, zero_lt_one, hS_lin, hcas, hdisccas, hrev, hstep,
    hbr_ne, hent_neg⟩

end Counterexample

/-! ### Joint-Hypothesis and Sharpness Witnesses -/

section Witnesses

/-- Non-degenerate joint-hypothesis witness for `discrete_iphs_energy_balance` and
`discrete_iphs_entropy_balance`: there exists a `ConstStructureIPHS` with nonzero `J`, `M`, `g`,
and `gS`, positive step size `0 < h`, nontrivial state step `x' ≠ x`, discrete Casimir and
reversible-port conditions, exact discrete energy balance `= 0`, and strictly positive discrete
entropy creation `0 < sys.S x' - sys.S x - h * dotProduct y tau`. -/
theorem discrete_iphs_balance_witness :
    ∃ (sys : ConstStructureIPHS 3 2 1 1 1 1)
      (dgS dgH : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ)
      (h : ℝ) (x x' : Fin 3 → ℝ) (u y tau : Fin 2 → ℝ),
      0 < h ∧
      x' ≠ x ∧
      sys.J 0 ≠ 0 ∧
      sys.M 0 ≠ 0 ∧
      sys.g 0 ≠ 0 ∧
      sys.gS 0 ≠ 0 ∧
      NumericalAnalysis.IsDiscreteGradientOn sys.H dgH sys.stateDomain ∧
      NumericalAnalysis.IsDiscreteGradientOn sys.S dgS sys.stateDomain ∧
      sys.IsDiscreteEntropyCasimir dgS ∧
      sys.IsDiscreteReversiblePort dgS dgH tau ∧
      sys.IsDiscreteStep dgS dgH h x x' u y tau ∧
      midpointState x x' ∈ sys.stateDomain ∧
      sys.H x' - sys.H x - h * dotProduct y u = 0 ∧
      0 < sys.S x' - sys.S x - h * dotProduct y tau := by
  let cH : Fin 3 → ℝ := ![1, 1, 0]
  let cS : Fin 3 → ℝ := ![0, 0, 1]
  let J0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]
  let M0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
  let g0 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0], ![1, 0]]
  let gS0 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
  have hJ0_skew : J0.transpose = -J0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [J0]
  have hM0_skew : M0.transpose = -M0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M0]
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ dotProduct cH z + 0) := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ z 0) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ z 1) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
    have heq : (fun z : Fin 3 → ℝ ↦ dotProduct cH z + 0) = fun z ↦ z 0 + z 1 := by
      ext z; simp [cH, dotProduct, Fin.sum_univ_three]
    rw [heq]; exact h0.add h1
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ dotProduct cS z + 0) := by
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 3 → ℝ ↦ z 2) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2
    have heq : (fun z : Fin 3 → ℝ ↦ dotProduct cS z + 0) = fun z ↦ z 2 := by
      ext z; simp [cS, dotProduct, Fin.sum_univ_three]
    rw [heq]; exact h2
  let gammaPort : Fin 1 → (Fin 3 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ _ _ ↦ 1
  have hgammaPort_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (gammaPort j)) :=
    fun _ ↦ contDiff_const
  let sys : ConstStructureIPHS 3 2 1 1 1 1 :=
    ConstStructureIPHS.ofGlobal
      (fun z ↦ dotProduct cH z + 0)
      (fun z ↦ dotProduct cS z + 0)
      (fun _ ↦ J0)
      (fun _ ↦ M0)
      (fun _ _ ↦ 1)
      (fun _ ↦ g0)
      gammaPort
      (fun _ ↦ gS0)
      hH_smooth hS_smooth (fun _ ↦ hJ0_skew) (fun _ ↦ hM0_skew)
      (fun _ ↦ contDiff_const) (fun _ _ ↦ zero_lt_one)
      hgammaPort_smooth (fun _ _ _ ↦ zero_lt_one)
  let dgS : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ :=
    NumericalAnalysis.midpointDiscreteGradient sys.S
  let dgH : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ :=
    NumericalAnalysis.midpointDiscreteGradient sys.H
  let x : Fin 3 → ℝ := ![0, 0, 0]
  let x' : Fin 3 → ℝ := ![2, -1, 2]
  let u : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := ![1, 0]
  let tau : Fin 2 → ℝ := ![0, 1]
  have hdgS_val : ∀ z z' : Fin 3 → ℝ, dgS z z' = cS := by
    intro z z'; dsimp only [dgS, sys]; rw [ConstStructureIPHS.ofGlobal_S]
    exact NumericalAnalysis.isLinearGradientPreserving_midpointDiscreteGradient cS 0 z z'
  have hdgH_val : ∀ z z' : Fin 3 → ℝ, dgH z z' = cH := by
    intro z z'; dsimp only [dgH, sys]; rw [ConstStructureIPHS.ofGlobal_H]
    exact NumericalAnalysis.isLinearGradientPreserving_midpointDiscreteGradient cH 0 z z'
  have hdgH_on : NumericalAnalysis.IsDiscreteGradientOn sys.H dgH sys.stateDomain := by
    dsimp only [dgH, sys]; rw [ConstStructureIPHS.ofGlobal_H]
    exact (NumericalAnalysis.isDiscreteGradient_midpointDiscreteGradient
      (hH_smooth.of_le (WithTop.coe_le_coe.mpr le_top))).isDiscreteGradientOn _
  have hdgS_on : NumericalAnalysis.IsDiscreteGradientOn sys.S dgS sys.stateDomain := by
    dsimp only [dgS, sys]; rw [ConstStructureIPHS.ofGlobal_S]
    exact (NumericalAnalysis.isDiscreteGradient_midpointDiscreteGradient
      (hS_smooth.of_le (WithTop.coe_le_coe.mpr le_top))).isDiscreteGradientOn _
  have hne : x' ≠ x := by
    intro h; have h0 := congrArg (fun v : Fin 3 → ℝ ↦ v 0) h; norm_num [x, x'] at h0
  have hJ_ne : sys.J 0 ≠ 0 := by
    dsimp only [sys]; rw [ConstStructureIPHS.ofGlobal_J]
    intro h; have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 2) h
    norm_num [J0] at h02
  have hM_ne : sys.M 0 ≠ 0 := by
    dsimp only [sys]; rw [ConstStructureIPHS.ofGlobal_M]
    intro h; have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) h
    norm_num [M0] at h01
  have hg_ne : sys.g 0 ≠ 0 := by
    dsimp only [sys]; rw [ConstStructureIPHS.ofGlobal_g]
    intro h; have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 2 0) h
    norm_num [g0] at h20
  have hgS_ne : sys.gS 0 ≠ 0 := by
    dsimp only [sys]; rw [ConstStructureIPHS.ofGlobal_gS]
    intro h; have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [gS0] at h00
  have hCas : sys.IsDiscreteEntropyCasimir dgS := by
    intro α z _ z' _
    rw [hdgS_val]
    dsimp only [sys]; rw [ConstStructureIPHS.ofGlobal_M]
    ext i; fin_cases i <;>
      norm_num [M0, cS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hRevCas : sys.IsDiscreteReversiblePortCasimir dgS tau := by
    intro β z _ z' _
    rw [hdgS_val]
    dsimp only [sys]; rw [ConstStructureIPHS.ofGlobal_gS]
    constructor <;>
      (ext i; fin_cases i <;>
        norm_num [gS0, cS, tau, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three])
  have hRev : sys.IsDiscreteReversiblePort dgS dgH tau :=
    hRevCas.isDiscreteReversiblePort sys
  have hstep : sys.IsDiscreteStep dgS dgH 1 x x' u y tau := by
    rw [ConstStructureIPHS.isDiscreteStep_def]
    refine ⟨Set.mem_univ x, Set.mem_univ x', Set.mem_univ u, ?_⟩
    rw [ConstStructureIPHS.discreteStateRHS_def, ConstStructureIPHS.discreteOutput_def]
    simp only [discreteBracket_def, discretePortBracket_def, hdgH_val, hdgS_val,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul]
    dsimp only [sys]
    simp only [ConstStructureIPHS.ofGlobal_J, ConstStructureIPHS.ofGlobal_M,
      ConstStructureIPHS.ofGlobal_gamma, ConstStructureIPHS.ofGlobal_g,
      ConstStructureIPHS.ofGlobal_gammaPort, ConstStructureIPHS.ofGlobal_gS]
    constructor <;>
      (ext i; fin_cases i <;>
        norm_num [J0, M0, g0, gS0, cH, cS, x, x', u, y, tau, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Fin.sum_univ_three])
  have hmid : midpointState x x' ∈ sys.stateDomain := by
    dsimp only [sys]; rw [ConstStructureIPHS.ofGlobal_stateDomain]; exact Set.mem_univ _
  have henergy : sys.H x' - sys.H x - 1 * dotProduct y u = 0 :=
    discrete_iphs_energy_balance sys hdgH_on hstep
  have hentropy : 0 < sys.S x' - sys.S x - 1 * dotProduct y tau := by
    dsimp only [sys]; rw [ConstStructureIPHS.ofGlobal_S]
    norm_num [cS, x, x', y, tau, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  exact ⟨sys, dgS, dgH, 1, x, x', u, y, tau, zero_lt_one, hne, hJ_ne, hM_ne, hg_ne, hgS_ne,
    hdgH_on, hdgS_on, hCas, hRev, hstep, hmid, henergy, hentropy⟩

/-- Sharpness witness for `discrete_iphs_entropy_balance_of_linear_entropy`: there exists a
discrete-gradient operator `dg` that yields a valid `IsDiscreteGradient H (dg H)` for every
$C^1$ potential $H$ on $\mathbb{R}^2$, yet is not linear-gradient preserving and differs from
$\nabla S$ on the linear function $S(z) = c \cdot z = z_0$. -/
theorem exists_discreteGradient_not_linearPreserving :
    ∃ (c : Fin 2 → ℝ)
      (dg : ((Fin 2 → ℝ) → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ),
      (∀ H : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 H → NumericalAnalysis.IsDiscreteGradient H (dg H)) ∧
      NumericalAnalysis.IsDiscreteGradient (fun z ↦ dotProduct c z)
        (dg (fun z ↦ dotProduct c z)) ∧
      ¬ NumericalAnalysis.IsLinearGradientPreserving dg ∧
      ∃ x x' : Fin 2 → ℝ,
        dg (fun z ↦ dotProduct c z) x x' ≠ Dynamics.grad (fun z ↦ dotProduct c z) x := by
  let c : Fin 2 → ℝ := ![1, 0]
  let dg : ((Fin 2 → ℝ) → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun H x x' ↦ NumericalAnalysis.avgDiscreteGradient H x x' + ![-(x' 1 - x 1), x' 0 - x 0]
  have hvalid : ∀ H : (Fin 2 → ℝ) → ℝ, ContDiff ℝ 1 H →
      NumericalAnalysis.IsDiscreteGradient H (dg H) := by
    intro H hH
    have havg := NumericalAnalysis.isDiscreteGradient_avgDiscreteGradient hH
    rw [NumericalAnalysis.isDiscreteGradient_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hpert : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          (![-(p.2 1 - p.1 1), p.2 0 - p.1 0] : Fin 2 → ℝ)) := by
        refine continuous_pi fun i ↦ ?_
        fin_cases i <;> dsimp <;> fun_prop
      exact havg.continuous.add hpert
    · intro x x'
      dsimp only [dg]
      rw [add_dotProduct, havg.meanValue x x']
      have h0 : dotProduct ![-(x' 1 - x 1), x' 0 - x 0] (x' - x) = 0 := by
        simp [dotProduct, Fin.sum_univ_two]; ring
      rw [h0, add_zero]
    · intro x
      dsimp only [dg]
      have h0 : (![-(x 1 - x 1), x 0 - x 0] : Fin 2 → ℝ) = 0 := by
        ext i; fin_cases i <;> simp
      rw [havg.consistent x, h0, add_zero]
  have hS_smooth : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ dotProduct c z) := by
    have h0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).of_le le_top
    have heq : (fun z : Fin 2 → ℝ ↦ dotProduct c z) = fun z ↦ z 0 := by
      ext z; simp [c, dotProduct, Fin.sum_univ_two]
    rw [heq]; exact h0
  let x : Fin 2 → ℝ := ![0, 0]
  let x' : Fin 2 → ℝ := ![1, 0]
  have hlin : (fun z : Fin 2 → ℝ ↦ dotProduct c z) = fun z ↦ dotProduct c z + 0 :=
    funext fun _ ↦ (add_zero _).symm
  have hne : dg (fun z ↦ dotProduct c z) x x' ≠ Dynamics.grad (fun z ↦ dotProduct c z) x := by
    have hgrad := linear_entropy_discreteGrad_eq NumericalAnalysis.avgDiscreteGradient
      NumericalAnalysis.isLinearGradientPreserving_avgDiscreteGradient c 0 x x'
    rw [hlin]
    intro h
    have h1 := congrArg (fun v : Fin 2 → ℝ ↦ v 1) h
    dsimp only [dg] at h1
    rw [Pi.add_apply, hgrad.1, hgrad.2] at h1
    norm_num [c, x, x'] at h1
  have hnotlin : ¬ NumericalAnalysis.IsLinearGradientPreserving dg := by
    intro hlinP
    have h1 := congrArg (fun v : Fin 2 → ℝ ↦ v 1) (hlinP c 0 x x')
    have hgrad := NumericalAnalysis.isLinearGradientPreserving_avgDiscreteGradient c 0 x x'
    dsimp only [dg] at h1
    rw [Pi.add_apply, hgrad] at h1
    norm_num [c, x, x'] at h1
  exact ⟨c, dg, hvalid, hvalid _ hS_smooth, hnotlin, x, x', hne⟩

end Witnesses

end Papers.arxiv_2303_08034
