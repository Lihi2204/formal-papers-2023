module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Geoffrey Wolfer,
   "Systematic Approaches to Generate Reversiblizations of Markov Chains", arXiv:2303.03650
   (arXiv:2303.03650v4), https://arxiv.org/abs/2303.03650,
   DOI: https://doi.org/10.1109/tit.2023.3304685. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.RelaxationTime
public import Papers.arxiv_2303_03650.ContinuousTimeProcess
public import Papers.arxiv_2303_03650.GeneratorDivergence

/-!
# Peskun Off-Diagonal Dominance, Dirichlet Variational Principles, and Mixing Parameters

Peskun off-diagonal ordering $L_1 \succeq L_2$ of continuous-time Markov generators, the reversible
Dirichlet quadratic form $\langle -L f, f \rangle_\pi = \frac{1}{2}\sum_{x, y} \pi(x) L(x, y)
(f(x) - f(y))^2$, the variational principle for hitting-time Laplace transforms, spectral gap
$\lambda_2(L, \pi)$, relaxation time $t_{\mathrm{rel}}(L, \pi)$, and eigentime identity for
stationary average hitting times $t_{\mathrm{av}}(L, \pi)$ for Michael C. H. Choi and
Geoffrey Wolfer, *Systematic Approaches to Generate Reversiblizations of Markov Chains*
(`arXiv:2303.03650v4`). (Asymptotic variance $\sigma^2(h, L, \pi)$ and the Leisen--Mira Peskun
ordering theorem are developed in `Papers.arxiv_2303_03650.AsymptoticVariance`.)

## Main declarations

* `PeskunDominates`: off-diagonal Peskun dominance $L_1 \succeq L_2$
  ($L_2(x, y) \le L_1(x, y)$ for all $x \ne y$), with preorder laws, Markov-generator antisymmetry,
  cone compatibility, and `HasPosOffDiag` transfer.
* `l2Inner_neg_mulVec_eq_half_sum`, `l2Inner_neg_mulVec_nonneg`,
  `l2Inner_neg_mulVec_eq_zero_iff_of_posOffDiag`,
  `l2Inner_neg_mulVec_le_of_peskunDominates`,
  `forall_l2Inner_neg_mulVec_eq_iff`: reversible Dirichlet quadratic-form identity,
  nonnegativity, constant-kernel characterization, Peskun monotonicity, and quadratic-form equality
  rigidity.
* `mul_ctmcHittingLaplace_add_dirichlet_sub_eq`,
  `mul_ctmcHittingLaplace_eq_sInf`,
  `ctmcHittingLaplace_le_of_peskunDominates`,
  `ctmcExpectedHittingTime_ge_of_peskunDominates`,
  `ctmcAvgHittingTime_ge_of_peskunDominates`: exact orthogonal Dirichlet excess
  identity, hitting-time Laplace variational formula, and Peskun monotonicities for Laplace
  transforms, expected hitting times, and average hitting times.
* `genSpectralGap`, `genRelaxationTimeENNReal`, `genRelaxationTime`,
  `symmNegGenerator`, `genMeanZeroEigenvalues`,
  `genMeanZeroEigenvectorBasis`, `genSpectralGap_eq_inf'_genMeanZeroEigenvalues`,
  `genSpectralGap_le_of_peskunDominates`, `genSpectralGap_add_ge`: spectral gap
  variational attainment, Poincaré inequalities, symmetrized negative-generator eigenbasis,
  Peskun monotonicity, and spectral-gap superadditivity.
* `existsUnique_meanZero_poisson`, `existsUnique_meanZero_neg_poisson`,
  `ctmcExpectedHittingTime_eq_ofReal_of_poisson`, `ctmcAvgHittingTime_lt_top`,
  `ctmcAvgHittingTime_toReal_eq_sum_inv_eigenvalues`: Poisson equation well-posedness on
  $\ell^2_0(\pi)$, exact Poisson hitting-time evaluation, and the eigentime identity
  $t_{\mathrm{av}}(L, \pi) = \sum_{j} \lambda_j^{-1}$.

## Source correspondence

* `paper.tex` (`arXiv:2303.03650v4`), Section 3.5
  (Eqs. (3.17)–(3.18) and Theorem 3.7, lines 1063–1169) and Section 4.3 (Eq. (4.10), line 1692).
-/

public section

open scoped BigOperators Matrix ENNReal NNReal Topology

/-! ### 1. Peskun Off-Diagonal Ordering and Reversible Dirichlet Quadratic Form -/

namespace Papers.arxiv_2303_03650

section MatrixBlock1
open Matrix ProbabilityTheory

open ProbabilityTheory

section PeskunOrder

variable {X : Type*}

/-- Off-diagonal Peskun ordering on square real matrices: `(PeskunDominates L₁ L₂)`
($L_1 \succeq L_2$) holds when $L_2(x, y) \le L_1(x, y)$ for every pair of distinct states
$x \ne y$. -/
@[expose] def PeskunDominates (L₁ L₂ : Matrix X X ℝ) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → L₂ x y ≤ L₁ x y

/-- Definitional expansion of `PeskunDominates`. -/
theorem peskunDominates_def (L₁ L₂ : Matrix X X ℝ) :
    PeskunDominates L₁ L₂ ↔ ∀ ⦃x y : X⦄, x ≠ y → L₂ x y ≤ L₁ x y := by rfl
@[simp, grind =]
theorem peskunDominates_iff {L₁ L₂ : Matrix X X ℝ} :
    PeskunDominates L₁ L₂ ↔ ∀ ⦃x y : X⦄, x ≠ y → L₂ x y ≤ L₁ x y := by rfl
/-- Off-diagonal entry comparison extracted from `(PeskunDominates L₁ L₂)`. -/
theorem PeskunDominates.apply {L₁ L₂ : Matrix X X ℝ} (h : PeskunDominates L₁ L₂)
    {x y : X} (hxy : x ≠ y) : L₂ x y ≤ L₁ x y := h hxy
/-- Reflexivity of `PeskunDominates`. -/
theorem PeskunDominates.refl (L : Matrix X X ℝ) : PeskunDominates L L := fun _ _ _ ↦ le_rfl
/-- Transitivity of `PeskunDominates`. -/
theorem PeskunDominates.trans {L₁ L₂ L₃ : Matrix X X ℝ}
    (h₁₂ : PeskunDominates L₁ L₂) (h₂₃ : PeskunDominates L₂ L₃) :
    PeskunDominates L₁ L₃ := fun _ _ hxy ↦ (h₂₃ hxy).trans (h₁₂ hxy)
/-- Antisymmetry of `PeskunDominates` on Markov generators: mutual off-diagonal dominance
and zero row sums force matrix equality. -/
theorem PeskunDominates.antisymm_of_row_sum [Fintype X] {L₁ L₂ : Matrix X X ℝ}
    (hL₁ : L₁.IsMarkovGenerator) (hL₂ : L₂.IsMarkovGenerator)
    (h₁₂ : PeskunDominates L₁ L₂) (h₂₁ : PeskunDominates L₂ L₁) : L₁ = L₂ :=
  eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by rw [hL₁.row_sum x, hL₂.row_sum x])
    (fun _ _ hxy ↦ le_antisymm (h₂₁ hxy) (h₁₂ hxy))
/-- `PeskunDominates` is preserved under matrix addition. -/
theorem PeskunDominates.add {L₁ L₂ M₁ M₂ : Matrix X X ℝ}
    (hL : PeskunDominates L₁ L₂) (hM : PeskunDominates M₁ M₂) :
    PeskunDominates (L₁ + M₁) (L₂ + M₂) := fun _ _ hxy ↦ add_le_add (hL hxy) (hM hxy)
/-- `PeskunDominates` is preserved under nonnegative scalar multiplication. -/
theorem PeskunDominates.smul {L₁ L₂ : Matrix X X ℝ} (h : PeskunDominates L₁ L₂)
    {c : ℝ} (hc : 0 ≤ c) : PeskunDominates (c • L₁) (c • L₂) :=
  fun _ _ hxy ↦ mul_le_mul_of_nonneg_left (h hxy) hc
/-- Strict off-diagonal positivity transfers upward along `PeskunDominates`. -/
theorem HasPosOffDiag.of_peskunDominates {L₁ L₂ : Matrix X X ℝ}
    (h₂ : HasPosOffDiag L₂) (h : PeskunDominates L₁ L₂) : HasPosOffDiag L₁ :=
  fun _ _ hxy ↦ (h₂ hxy).trans_le (h hxy)

end PeskunOrder

section DirichletForm

variable {X : Type*} [Fintype X]
/-- Symmetry of `-L` with respect to `ProbabilityTheory.l2Inner π` when `L ∈ 𝓛(π)`. -/
theorem IsReversibleGenerator.l2Inner_neg_mulVec_eq {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) (f g : X → ℝ) :
    l2Inner π ((-L) *ᵥ f) g = l2Inner π f ((-L) *ᵥ g) := by
  have hneg : ∀ u : X → ℝ, (-L) *ᵥ u = (-1 : ℝ) • (L *ᵥ u) := fun u ↦ by
    rw [neg_mulVec, neg_one_smul]
  rw [hneg f, hneg g, l2Inner_smul_left, l2Inner_comm π f, l2Inner_smul_left, l2Inner_comm π _ f,
    hL.l2Inner_mulVec_eq]
/-- Bilinear pairwise-difference expansion of the reversible Dirichlet form
$\langle -L f, g \rangle_\pi = \frac{1}{2}\sum_{x, y} \pi(x) L(x, y) (f(x) - f(y))(g(x) - g(y))$. -/
theorem l2Inner_neg_mulVec_eq_half_sum_mul {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) (f g : X → ℝ) :
    l2Inner π ((-L) *ᵥ f) g =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, π x * L x y * (f x - f y) * (g x - g y) := by
  have hrow₁ : ∑ x : X, ∑ y : X, π x * L x y * (f x * g x) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    calc ∑ y : X, π x * L x y * (f x * g x)
        = π x * (f x * g x) * ∑ y : X, L x y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hL.isMarkovGenerator.row_sum x, mul_zero]
  have hrow₂ : ∑ x : X, ∑ y : X, π x * L x y * (f y * g y) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    calc ∑ x : X, π x * L x y * (f y * g y)
        = ∑ x : X, π y * L y x * (f y * g y) :=
            Finset.sum_congr rfl fun x _ ↦ by rw [hL.detailed_balance x y]
      _ = π y * (f y * g y) * ∑ x : X, L y x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hL.isMarkovGenerator.row_sum y, mul_zero]
  have hcross₁ : ∑ x : X, ∑ y : X, π x * L x y * (f y * g x) = -l2Inner π ((-L) *ᵥ f) g := by
    rw [l2Inner_def, neg_mulVec, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Pi.neg_apply, Matrix.mulVec, dotProduct, neg_mul, mul_neg, neg_neg, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcross₂ : ∑ x : X, ∑ y : X, π x * L x y * (f x * g y) = -l2Inner π ((-L) *ᵥ f) g := by
    rw [Finset.sum_comm]
    calc ∑ y : X, ∑ x : X, π x * L x y * (f x * g y)
        = ∑ y : X, ∑ x : X, π y * L y x * (f x * g y) :=
            Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
              rw [hL.detailed_balance x y]
      _ = -l2Inner π ((-L) *ᵥ f) g := hcross₁
  have hsplit : ∑ x : X, ∑ y : X, π x * L x y * (f x - f y) * (g x - g y) =
      (∑ x : X, ∑ y : X, π x * L x y * (f x * g x)) -
      (∑ x : X, ∑ y : X, π x * L x y * (f x * g y)) -
      (∑ x : X, ∑ y : X, π x * L x y * (f y * g x)) +
      (∑ x : X, ∑ y : X, π x * L x y * (f y * g y)) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hrow₁, hrow₂, hcross₁, hcross₂]
  ring
/-- Reversible Dirichlet quadratic form identity:
$\langle -L f, f \rangle_\pi = \frac{1}{2}\sum_{x, y} \pi(x) L(x, y) (f(x) - f(y))^2$. -/
theorem l2Inner_neg_mulVec_eq_half_sum {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) (f : X → ℝ) :
    l2Inner π ((-L) *ᵥ f) f =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, π x * L x y * (f x - f y) ^ 2 := by
  rw [l2Inner_neg_mulVec_eq_half_sum_mul hL f f]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Off-diagonal form of the reversible Dirichlet quadratic form identity, summing over
`y ∈ Finset.univ.erase x`. -/
theorem l2Inner_neg_mulVec_eq_half_sum_erase [DecidableEq X] {π : X → ℝ} {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) (f : X → ℝ) :
    l2Inner π ((-L) *ᵥ f) f =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y ∈ Finset.univ.erase x, π x * L x y * (f x - f y) ^ 2 := by
  rw [l2Inner_neg_mulVec_eq_half_sum hL f]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), sub_self, sq, mul_zero, mul_zero, zero_add]
/-- Nonnegativity of the reversible Dirichlet quadratic form $\langle -L f, f \rangle_\pi \ge 0$
for nonnegative weights $\pi$. -/
theorem l2Inner_neg_mulVec_nonneg {π : X → ℝ} {L : Matrix X X ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hL : IsReversibleGenerator π L) (f : X → ℝ) :
    0 ≤ l2Inner π ((-L) *ᵥ f) f := by
  classical
  rw [l2Inner_neg_mulVec_eq_half_sum_erase hL f]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y hy ↦ ?_)
  exact mul_nonneg
    (mul_nonneg (hπ x) (hL.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hy).symm))
    (sq_nonneg _)
/-- For strictly positive $\pi$ and a reversible generator with strictly positive off-diagonal
entries, $\langle -L f, f \rangle_\pi = 0$ if and only if $f$ is constant. -/
theorem l2Inner_neg_mulVec_eq_zero_iff_of_posOffDiag {π : X → ℝ} {L : Matrix X X ℝ}
    (hπ : ∀ x, 0 < π x) (hL : IsPosReversibleGenerator π L) (f : X → ℝ) :
    l2Inner π ((-L) *ᵥ f) f = 0 ↔ ∀ x y, f x = f y := by
  classical
  rw [l2Inner_neg_mulVec_eq_half_sum_erase hL.isReversibleGenerator f]
  constructor
  · intro h0 x y
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hsum0 : ∑ z : X, ∑ w ∈ Finset.univ.erase z, π z * L z w * (f z - f w) ^ 2 = 0 :=
        (mul_eq_zero.mp h0).resolve_left (by norm_num)
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ Finset.sum_nonneg fun w hw ↦
        mul_nonneg (mul_nonneg (hπ z).le
          (hL.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hw).symm))
          (sq_nonneg _)).mp hsum0 x (Finset.mem_univ x)
      have hxy0 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦
        mul_nonneg (mul_nonneg (hπ x).le
          (hL.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hw).symm))
          (sq_nonneg _)).mp hx0 y (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩)
      have hpos : 0 < π x * L x y := mul_pos (hπ x) (hL.hasPosOffDiag hxy)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hxy0).resolve_left hpos.ne'))
  · intro hconst
    suffices ∑ x : X, ∑ y ∈ Finset.univ.erase x, π x * L x y * (f x - f y) ^ 2 = 0 by
      rw [this, mul_zero]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      rw [hconst x y, sub_self, sq, mul_zero, mul_zero]
/-- Peskun dominance implies quadratic-form dominance: if $L_1 \succeq L_2$ in $\mathcal{L}(\pi)$
and $\pi \ge 0$, then $\langle -L_2 f, f \rangle_\pi \le \langle -L_1 f, f \rangle_\pi$. -/
theorem l2Inner_neg_mulVec_le_of_peskunDominates {π : X → ℝ} {L₁ L₂ : Matrix X X ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hL₁ : IsReversibleGenerator π L₁) (hL₂ : IsReversibleGenerator π L₂)
    (hdom : PeskunDominates L₁ L₂) (f : X → ℝ) :
    l2Inner π ((-L₂) *ᵥ f) f ≤ l2Inner π ((-L₁) *ᵥ f) f := by
  classical
  rw [l2Inner_neg_mulVec_eq_half_sum_erase hL₂ f, l2Inner_neg_mulVec_eq_half_sum_erase hL₁ f]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦ ?_)
    (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hdom (Finset.ne_of_mem_erase hy).symm) (hπ x))
    (sq_nonneg _)
/-- Polarization identity recovering every entry of a $\pi$-reversible generator from its Dirichlet
quadratic form when $\pi > 0$. -/
theorem forall_l2Inner_neg_mulVec_eq_iff {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L₁ L₂ : Matrix X X ℝ} (hL₁ : IsReversibleGenerator π L₁) (hL₂ : IsReversibleGenerator π L₂) :
    (∀ f : X → ℝ, l2Inner π ((-L₁) *ᵥ f) f = l2Inner π ((-L₂) *ᵥ f) f) ↔ L₁ = L₂ := by
  classical
  refine ⟨fun heq ↦ ?_, fun h _ ↦ by subst h; rfl⟩
  have hpol : ∀ (L : Matrix X X ℝ), IsReversibleGenerator π L → ∀ x y : X,
      l2Inner π ((-L) *ᵥ (Pi.single x (1 : ℝ) + Pi.single y (1 : ℝ)))
        (Pi.single x (1 : ℝ) + Pi.single y (1 : ℝ)) -
      l2Inner π ((-L) *ᵥ Pi.single x (1 : ℝ)) (Pi.single x (1 : ℝ)) -
      l2Inner π ((-L) *ᵥ Pi.single y (1 : ℝ)) (Pi.single y (1 : ℝ)) =
        -2 * (π x * L x y) := fun L hL x y ↦ by
    have hexp : l2Inner π ((-L) *ᵥ (Pi.single x (1 : ℝ) + Pi.single y (1 : ℝ)))
        (Pi.single x (1 : ℝ) + Pi.single y (1 : ℝ)) =
        l2Inner π ((-L) *ᵥ Pi.single x (1 : ℝ)) (Pi.single x (1 : ℝ)) +
        l2Inner π ((-L) *ᵥ Pi.single y (1 : ℝ)) (Pi.single y (1 : ℝ)) +
        2 * l2Inner π ((-L) *ᵥ Pi.single x (1 : ℝ)) (Pi.single y (1 : ℝ)) := by
      rw [mulVec_add, l2Inner_add_left, l2Inner_comm π _ (_ + _), l2Inner_add_left,
        l2Inner_comm π _ (_ + _), l2Inner_add_left, l2Inner_comm π (Pi.single x 1),
        l2Inner_comm π (Pi.single y 1), l2Inner_comm π (Pi.single x 1),
        l2Inner_comm π (Pi.single y 1), hL.l2Inner_neg_mulVec_eq (Pi.single y 1) (Pi.single x 1),
        l2Inner_comm π (Pi.single y 1)]
      ring
    have hxy_val : l2Inner π ((-L) *ᵥ Pi.single x (1 : ℝ)) (Pi.single y (1 : ℝ)) =
        -(π x * L x y) := by
      rw [neg_mulVec, l2Inner_def]
      simp only [Pi.neg_apply, mulVec_single, MulOpposite.op_one, one_smul, col_apply,
        Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hdb := hL.detailed_balance y x
      linarith
    linarith
  ext x y
  have h₁ := hpol L₁ hL₁ x y
  have h₂ := hpol L₂ hL₂ x y
  rw [heq, heq, heq] at h₁
  have hmul : π x * L₁ x y = π x * L₂ x y := by linarith
  exact mul_left_cancel₀ (hπ x).ne' hmul
/-- Under Peskun dominance $L_1 \succeq L_2$ and $\pi > 0$, equality of the Dirichlet quadratic
forms at any single injective function $f : X \to \mathbb{R}$ already forces $L_1 = L_2$. -/
theorem l2Inner_neg_mulVec_eq_iff_of_peskunDominates_of_injective {π : X → ℝ}
    (hπ : ∀ x, 0 < π x) {L₁ L₂ : Matrix X X ℝ}
    (hL₁ : IsReversibleGenerator π L₁) (hL₂ : IsReversibleGenerator π L₂)
    (hdom : PeskunDominates L₁ L₂) {f : X → ℝ} (hf : Function.Injective f) :
    l2Inner π ((-L₁) *ᵥ f) f = l2Inner π ((-L₂) *ᵥ f) f ↔ L₁ = L₂ := by
  classical
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  rw [l2Inner_neg_mulVec_eq_half_sum_erase hL₁ f, l2Inner_neg_mulVec_eq_half_sum_erase hL₂ f] at heq
  have hsub : ∑ x : X, ∑ y ∈ Finset.univ.erase x,
      π x * (L₁ x y - L₂ x y) * (f x - f y) ^ 2 = 0 := by
    have hdiff : (∑ x : X, ∑ y ∈ Finset.univ.erase x, π x * L₁ x y * (f x - f y) ^ 2) -
        (∑ x : X, ∑ y ∈ Finset.univ.erase x, π x * L₂ x y * (f x - f y) ^ 2) = 0 := by linarith
    rw [← hdiff, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine eq_of_offDiag_eq_of_row_sum_eq
    (fun x ↦ by rw [hL₁.isMarkovGenerator.row_sum x, hL₂.isMarkovGenerator.row_sum x])
    (fun x y hxy ↦ ?_)
  have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ Finset.sum_nonneg fun w hw ↦
    mul_nonneg (mul_nonneg (hπ z).le (sub_nonneg.mpr (hdom (Finset.ne_of_mem_erase hw).symm)))
      (sq_nonneg _)).mp hsub x (Finset.mem_univ x)
  have hxy0 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦
    mul_nonneg (mul_nonneg (hπ x).le (sub_nonneg.mpr (hdom (Finset.ne_of_mem_erase hw).symm)))
      (sq_nonneg _)).mp hx0 y (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩)
  have hsq_pos : 0 < (f x - f y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hf.ne hxy))
  have hmul0 : π x * (L₁ x y - L₂ x y) = 0 := (mul_eq_zero.mp hxy0).resolve_right hsq_pos.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (hπ x).ne')

end DirichletForm

end MatrixBlock1

/-! ### 2. Hitting-Time Variational Principle and Peskun Monotonicity -/

section ProbabilityTheoryBlock2
open ProbabilityTheory

section HittingVariational

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X]
/-- Energy evaluation at the point-started hitting-time Laplace transform vector
$u(x) = \mathbb{E}_x[e^{-\lambda \tau_A(L)}]$:
$\langle -L u, u \rangle_\pi + \lambda \langle u, u \rangle_\pi =
\lambda\,\mathbb{E}_\pi[e^{-\lambda \tau_A(L)}]$. -/
theorem mul_ctmcHittingLaplace_eq_dirichlet {π : X → ℝ} (hπ : IsProbDist π)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (A : Set X) {lam : ℝ} (hlam : 0 < lam) :
    lam * ctmcHittingLaplace π hπ L hL.isMarkovGenerator A lam =
      l2Inner π ((-L) *ᵥ fun x ↦
          ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam)
        (fun x ↦
          ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam) +
      lam * l2Inner π (fun x ↦
          ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam)
        (fun x ↦
          ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam) := by
  let u : X → ℝ := fun x ↦
    ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam
  change lam * ctmcHittingLaplace π hπ L hL.isMarkovGenerator A lam =
    l2Inner π ((-L) *ᵥ u) u + lam * l2Inner π u u
  have hpt : ∀ x : X, π x * (((-L) *ᵥ u) x * u x) + lam * (π x * (u x * u x)) =
      π x * (((-L) *ᵥ u) x * 1) + lam * (π x * u x) := fun x ↦ by
    by_cases hx : x ∈ A
    · have hu1 : u x = 1 := ctmcHittingLaplace_point_of_mem L hL.isMarkovGenerator hx lam
      rw [hu1]; ring
    · have hdir := ctmcHittingLaplace_dirichlet_eq L hL.isMarkovGenerator A hlam hx
      have hneg : ((-L) *ᵥ u) x + lam * u x = 0 := by
        simp only [Matrix.neg_mulVec, Pi.neg_apply]; linarith
      calc π x * (((-L) *ᵥ u) x * u x) + lam * (π x * (u x * u x))
          = π x * (((-L) *ᵥ u) x + lam * u x) * u x := by ring
        _ = 0 := by rw [hneg, mul_zero, zero_mul]
        _ = π x * (((-L) *ᵥ u) x + lam * u x) := by rw [hneg, mul_zero]
        _ = π x * (((-L) *ᵥ u) x * 1) + lam * (π x * u x) := by ring
  have hzero : l2Inner π ((-L) *ᵥ u) (fun _ ↦ 1) = 0 := by
    rw [hL.l2Inner_neg_mulVec_eq, Matrix.neg_mulVec, hL.isMarkovGenerator.mulVec_const 1, neg_zero]
    simp [l2Inner_def]
  calc lam * ctmcHittingLaplace π hπ L hL.isMarkovGenerator A lam
      = 0 + lam * ∑ x : X, π x * u x := by
          rw [zero_add, ctmcHittingLaplace_eq_sum π hπ L hL.isMarkovGenerator A hlam]
    _ = l2Inner π ((-L) *ᵥ u) (fun _ ↦ 1) + lam * ∑ x : X, π x * u x := by rw [hzero]
    _ = ∑ x : X, (π x * (((-L) *ᵥ u) x * 1) + lam * (π x * u x)) := by
          rw [l2Inner_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ x : X, (π x * (((-L) *ᵥ u) x * u x) + lam * (π x * (u x * u x))) :=
          Finset.sum_congr rfl fun x _ ↦ (hpt x).symm
    _ = l2Inner π ((-L) *ᵥ u) u + lam * l2Inner π u u := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← l2Inner_def, ← l2Inner_def]
/-- Exact orthogonal quadratic excess identity for the hitting-time Laplace transform: for any
$v : X \to \mathbb{R}$ equal to $1$ on $A$ and $u(x) = \mathbb{E}_x[e^{-\lambda \tau_A(L)}]$,
$\lambda\,\mathbb{E}_\pi[e^{-\lambda \tau_A(L)}] + \mathcal{E}_\lambda(v - u) =
\mathcal{E}_\lambda(v)$. -/
theorem mul_ctmcHittingLaplace_add_dirichlet_sub_eq {π : X → ℝ} (hπ : IsProbDist π)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (A : Set X) {lam : ℝ} (hlam : 0 < lam)
    {v : X → ℝ} (hv : ∀ x ∈ A, v x = 1) :
    lam * ctmcHittingLaplace π hπ L hL.isMarkovGenerator A lam +
      (l2Inner π ((-L) *ᵥ (v - fun x ↦
          ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam))
        (v - fun x ↦
          ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam) +
      lam * l2Inner π (v - fun x ↦
          ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam)
        (v - fun x ↦
          ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam)) =
      l2Inner π ((-L) *ᵥ v) v + lam * l2Inner π v v := by
  let u : X → ℝ := fun x ↦
    ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam
  let w : X → ℝ := v - u
  change lam * ctmcHittingLaplace π hπ L hL.isMarkovGenerator A lam +
    (l2Inner π ((-L) *ᵥ w) w + lam * l2Inner π w w) =
    l2Inner π ((-L) *ᵥ v) v + lam * l2Inner π v v
  have hv_eq : v = u + w := funext fun x ↦ (add_sub_cancel (u x) (v x)).symm
  have hcross : l2Inner π ((-L) *ᵥ u) w + lam * l2Inner π u w = 0 := by
    rw [l2Inner_def, l2Inner_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ A
    · have hw0 : w x = 0 := by
        dsimp only [w, u, Pi.sub_apply]
        rw [hv x hx, ctmcHittingLaplace_point_of_mem L hL.isMarkovGenerator hx lam, sub_self]
      rw [hw0]; ring
    · have hdir := ctmcHittingLaplace_dirichlet_eq L hL.isMarkovGenerator A hlam hx
      have hneg : ((-L) *ᵥ u) x + lam * u x = 0 := by
        simp only [Matrix.neg_mulVec, Pi.neg_apply]; linarith
      calc π x * (((-L) *ᵥ u) x * w x) + lam * (π x * (u x * w x))
          = π x * (((-L) *ᵥ u) x + lam * u x) * w x := by ring
        _ = 0 := by rw [hneg, mul_zero, zero_mul]
  have hexp₁ : l2Inner π ((-L) *ᵥ (u + w)) (u + w) =
      l2Inner π ((-L) *ᵥ u) u + 2 * l2Inner π ((-L) *ᵥ u) w + l2Inner π ((-L) *ᵥ w) w := by
    rw [Matrix.mulVec_add, l2Inner_add_left, l2Inner_comm π _ (u + w), l2Inner_add_left,
      l2Inner_comm π _ (u + w), l2Inner_add_left, l2Inner_comm π u, l2Inner_comm π w,
      l2Inner_comm π u, l2Inner_comm π w, hL.l2Inner_neg_mulVec_eq w u, l2Inner_comm π w]
    ring
  have hexp₂ : l2Inner π (u + w) (u + w) =
      l2Inner π u u + 2 * l2Inner π u w + l2Inner π w w := by
    rw [l2Inner_add_left, l2Inner_comm π u (u + w), l2Inner_add_left,
      l2Inner_comm π w (u + w), l2Inner_add_left, l2Inner_comm π u w]
    ring
  rw [hv_eq, hexp₁, hexp₂, mul_ctmcHittingLaplace_eq_dirichlet hπ hL A hlam]
  linear_combination -2 * hcross
/-- Upper bound from the hitting-time variational principle: for every $v$ equal to $1$ on $A$,
$\lambda\,\mathbb{E}_\pi[e^{-\lambda \tau_A(L)}] \le \langle -L v, v \rangle_\pi +
\lambda \langle v, v \rangle_\pi$. -/
theorem mul_ctmcHittingLaplace_le_dirichlet {π : X → ℝ} (hπ : IsProbDist π)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (A : Set X) {lam : ℝ} (hlam : 0 < lam)
    {v : X → ℝ} (hv : ∀ x ∈ A, v x = 1) :
    lam * ctmcHittingLaplace π hπ L hL.isMarkovGenerator A lam ≤
      l2Inner π ((-L) *ᵥ v) v + lam * l2Inner π v v := by
  have heq := mul_ctmcHittingLaplace_add_dirichlet_sub_eq hπ hL A hlam hv
  let u : X → ℝ := fun x ↦
    ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam
  have h1 : 0 ≤ l2Inner π ((-L) *ᵥ (v - u)) (v - u) :=
    l2Inner_neg_mulVec_nonneg hπ.nonneg hL (v - u)
  have h2 : 0 ≤ lam * l2Inner π (v - u) (v - u) :=
    mul_nonneg hlam.le (l2Inner_self_nonneg hπ.nonneg (v - u))
  linarith
/-- Variational formula for the hitting-time Laplace transform of a reversible continuous-time
Markov chain: for $\lambda > 0$,
$\lambda\,\mathbb{E}_\pi[e^{-\lambda \tau_A(L)}] =
\inf\{\langle -L v, v \rangle_\pi + \lambda \langle v, v \rangle_\pi : v|_A = 1\}$. -/
theorem mul_ctmcHittingLaplace_eq_sInf {π : X → ℝ} (hπ : IsProbDist π)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (A : Set X) {lam : ℝ} (hlam : 0 < lam) :
    lam * ctmcHittingLaplace π hπ L hL.isMarkovGenerator A lam =
      sInf {r : ℝ | ∃ v : X → ℝ, (∀ x ∈ A, v x = 1) ∧
        r = l2Inner π ((-L) *ᵥ v) v + lam * l2Inner π v v} := by
  refine (IsLeast.csInf_eq ⟨?_, ?_⟩).symm
  · exact ⟨fun x ↦
        ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator A lam,
      fun x hx ↦ ctmcHittingLaplace_point_of_mem L hL.isMarkovGenerator hx lam,
      mul_ctmcHittingLaplace_eq_dirichlet hπ hL A hlam⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact mul_ctmcHittingLaplace_le_dirichlet hπ hL A hlam hv
/-- Peskun monotonicity of the stationary hitting-time Laplace transform: if $L_1 \succeq L_2$ in
$\mathcal{L}(\pi)$ and $\lambda > 0$, then
$\mathbb{E}_\pi[e^{-\lambda \tau_A(L_2)}] \le \mathbb{E}_\pi[e^{-\lambda \tau_A(L_1)}]$. -/
theorem ctmcHittingLaplace_le_of_peskunDominates {π : X → ℝ} (hπ : IsProbDist π)
    {L₁ L₂ : Matrix X X ℝ} (hL₁ : IsReversibleGenerator π L₁) (hL₂ : IsReversibleGenerator π L₂)
    (hdom : PeskunDominates L₁ L₂) (A : Set X) {lam : ℝ} (hlam : 0 < lam) :
    ctmcHittingLaplace π hπ L₂ hL₂.isMarkovGenerator A lam ≤
      ctmcHittingLaplace π hπ L₁ hL₁.isMarkovGenerator A lam := by
  let u₁ : X → ℝ := fun x ↦
    ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L₁ hL₁.isMarkovGenerator A lam
  have hu₁ : ∀ x ∈ A, u₁ x = 1 :=
    fun x hx ↦ ctmcHittingLaplace_point_of_mem L₁ hL₁.isMarkovGenerator hx lam
  have hle : lam * ctmcHittingLaplace π hπ L₂ hL₂.isMarkovGenerator A lam ≤
      lam * ctmcHittingLaplace π hπ L₁ hL₁.isMarkovGenerator A lam :=
    calc lam * ctmcHittingLaplace π hπ L₂ hL₂.isMarkovGenerator A lam
        ≤ l2Inner π ((-L₂) *ᵥ u₁) u₁ + lam * l2Inner π u₁ u₁ :=
            mul_ctmcHittingLaplace_le_dirichlet hπ hL₂ A hlam hu₁
      _ ≤ l2Inner π ((-L₁) *ᵥ u₁) u₁ + lam * l2Inner π u₁ u₁ :=
            add_le_add_left
              (l2Inner_neg_mulVec_le_of_peskunDominates hπ.nonneg hL₁ hL₂ hdom u₁) _
      _ = lam * ctmcHittingLaplace π hπ L₁ hL₁.isMarkovGenerator A lam :=
            (mul_ctmcHittingLaplace_eq_dirichlet hπ hL₁ A hlam).symm
  exact le_of_mul_le_mul_left hle hlam
/-- Peskun monotonicity of expected hitting times: if $L_1 \succeq L_2$ in $\mathcal{L}(\pi)$, then
$\mathbb{E}_\pi[\tau_A(L_1)] \le \mathbb{E}_\pi[\tau_A(L_2)]$. -/
theorem ctmcExpectedHittingTime_ge_of_peskunDominates {π : X → ℝ} (hπ : IsProbDist π)
    {L₁ L₂ : Matrix X X ℝ} (hL₁ : IsReversibleGenerator π L₁) (hL₂ : IsReversibleGenerator π L₂)
    (hdom : PeskunDominates L₁ L₂) (A : Set X) :
    ctmcExpectedHittingTime π hπ L₁ hL₁.isMarkovGenerator A ≤
      ctmcExpectedHittingTime π hπ L₂ hL₂.isMarkovGenerator A := by
  rw [ctmcExpectedHittingTime_eq_iSup_laplace, ctmcExpectedHittingTime_eq_iSup_laplace]
  refine iSup_mono fun n ↦ ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (by positivity)
  exact ctmcHittingLaplace_le_of_peskunDominates hπ hL₁ hL₂ hdom A (by positivity)
/-- Peskun monotonicity of the stationary-weighted average hitting time: if $L_1 \succeq L_2$ in
$\mathcal{L}(\pi)$, then $t_{\mathrm{av}}(L_1, \pi) \le t_{\mathrm{av}}(L_2, \pi)$. -/
theorem ctmcAvgHittingTime_ge_of_peskunDominates {π : X → ℝ} (hπ : IsProbDist π)
    {L₁ L₂ : Matrix X X ℝ} (hL₁ : IsReversibleGenerator π L₁) (hL₂ : IsReversibleGenerator π L₂)
    (hdom : PeskunDominates L₁ L₂) :
    ctmcAvgHittingTime π hπ L₁ hL₁.isMarkovGenerator ≤
      ctmcAvgHittingTime π hπ L₂ hL₂.isMarkovGenerator := by
  rw [ctmcAvgHittingTime_eq_sum_expected, ctmcAvgHittingTime_eq_sum_expected]
  exact Finset.sum_le_sum fun y _ ↦
    mul_le_mul_right (ctmcExpectedHittingTime_ge_of_peskunDominates hπ hL₁ hL₂ hdom {y}) _

end HittingVariational

end ProbabilityTheoryBlock2

/-! ### 3. Spectral Gap, Relaxation Time, Symmetrized Operator, and Eigentime Identity -/

section MatrixBlock3
open Matrix ProbabilityTheory

open ProbabilityTheory Filter
open scoped RealInnerProductSpace

section SpectralGap

variable {X : Type*} [Fintype X]
/-- Spectral gap $\lambda_2(L, \pi) = \inf\{\langle -L f, f \rangle_\pi :
\pi(f) = 0, \pi(f^2) = 1\}$ of a finite-state Markov generator $L$ with respect to $\pi$. -/
noncomputable def genSpectralGap (π : X → ℝ) (L : Matrix X X ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : X → ℝ, (∑ x, π x * f x = 0) ∧ (∑ x, π x * f x ^ 2 = 1) ∧
    r = l2Inner π ((-L) *ᵥ f) f}
/-- Definitional expansion of `genSpectralGap`. -/
theorem genSpectralGap_def (π : X → ℝ) (L : Matrix X X ℝ) :
    genSpectralGap π L = sInf {r : ℝ | ∃ f : X → ℝ, (∑ x, π x * f x = 0) ∧
      (∑ x, π x * f x ^ 2 = 1) ∧ r = l2Inner π ((-L) *ᵥ f) f} := by rfl
/-- Relaxation time $t_{\mathrm{rel}}(L, \pi) = \lambda_2(L, \pi)^{-1}$ in `ℝ≥0∞` (equal to `⊤`
when `genSpectralGap π L ≤ 0`). -/
noncomputable def genRelaxationTimeENNReal (π : X → ℝ) (L : Matrix X X ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (genSpectralGap π L))⁻¹
/-- Definitional expansion of `genRelaxationTimeENNReal`. -/
theorem genRelaxationTimeENNReal_def (π : X → ℝ) (L : Matrix X X ℝ) :
    genRelaxationTimeENNReal π L = (ENNReal.ofReal (genSpectralGap π L))⁻¹ := by rfl
/-- Real relaxation time $t_{\mathrm{rel}}(L, \pi) = 1 / \lambda_2(L, \pi)$ (guard with
`0 < genSpectralGap π L`). -/
noncomputable def genRelaxationTime (π : X → ℝ) (L : Matrix X X ℝ) : ℝ :=
  1 / genSpectralGap π L
/-- Definitional expansion of `genRelaxationTime`. -/
theorem genRelaxationTime_def (π : X → ℝ) (L : Matrix X X ℝ) :
    genRelaxationTime π L = 1 / genSpectralGap π L := by rfl
private lemma exists_unit_meanZero_vec [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) :
    ∃ f : X → ℝ, (∑ x, π x * f x = 0) ∧ (∑ x, π x * f x ^ 2 = 1) := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let g : X → ℝ := fun x ↦ if x = x₀ then 1 / π x₀ else if x = x₁ then -(1 / π x₁) else 0
  have hmean : ∑ x : X, π x * g x = 0 := by
    have hite : ∀ x : X, π x * g x = (if x = x₀ then 1 else 0) - (if x = x₁ then 1 else 0) :=
      fun x ↦ by
        by_cases hx0 : x = x₀
        · subst hx0; simp [g, hne, (hπ_pos x).ne']
        · by_cases hx1 : x = x₁
          · subst hx1; simp [g, hx0, (hπ_pos x).ne']
          · simp [g, hx0, hx1]
    simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
  have hsq_pos : 0 < ∑ x : X, π x * g x ^ 2 := by
    have hle := Finset.single_le_sum (f := fun x : X ↦ π x * g x ^ 2)
      (fun x _ ↦ mul_nonneg (hπ.nonneg x) (sq_nonneg _)) (Finset.mem_univ x₀)
    have hx0_pos : 0 < π x₀ * g x₀ ^ 2 := by
      simp only [g, ↓reduceIte]
      exact mul_pos (hπ_pos x₀) (sq_pos_of_pos (one_div_pos.mpr (hπ_pos x₀)))
    exact lt_of_lt_of_le hx0_pos hle
  let c : ℝ := 1 / Real.sqrt (∑ x : X, π x * g x ^ 2)
  refine ⟨fun x ↦ c * g x, ?_, ?_⟩
  · simp_rw [← mul_assoc, mul_comm (π _) c, mul_assoc, ← Finset.mul_sum, hmean, mul_zero]
  · have hsum_c : ∑ x : X, π x * (c * g x) ^ 2 = c ^ 2 * ∑ x : X, π x * g x ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_c]; dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt hsq_pos.le]
    exact one_div_mul_cancel hsq_pos.ne'
private lemma isCompact_meanZeroUnitSphere [Nonempty X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) :
    IsCompact {f : X → ℝ | (∑ x, π x * f x = 0) ∧ (∑ x, π x * f x ^ 2 = 1)} := by
  let S : Set (X → ℝ) := {f : X → ℝ | (∑ x, π x * f x = 0) ∧ (∑ x, π x * f x ^ 2 = 1)}
  have hclosed : IsClosed S :=
    (isClosed_eq (continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x))
      continuous_const).inter
      (isClosed_eq (continuous_finsetSum _ fun x _ ↦
        continuous_const.mul ((continuous_apply x).pow 2)) continuous_const)
  obtain ⟨y₀, -, hπ_min_le⟩ := Finset.exists_min_image Finset.univ π Finset.univ_nonempty
  let π_min : ℝ := π y₀
  have hbdd : S ⊆ Metric.closedBall (0 : X → ℝ) (1 / Real.sqrt π_min) := fun f hf ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      (div_nonneg zero_le_one (Real.sqrt_nonneg _))]
    intro x
    have hle := Finset.single_le_sum (f := fun y : X ↦ π y * f y ^ 2)
      (fun y _ ↦ mul_nonneg (hπ_pos y).le (sq_nonneg _)) (Finset.mem_univ x)
    rw [hf.2] at hle
    have hsq : f x ^ 2 ≤ 1 / π_min := (le_div_iff₀' (hπ_pos y₀)).mpr
      ((mul_le_mul_of_nonneg_right (hπ_min_le x (Finset.mem_univ x)) (sq_nonneg _)).trans hle)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
  exact (isCompact_closedBall (0 : X → ℝ) (1 / Real.sqrt π_min)).of_isClosed_subset hclosed hbdd
private lemma continuous_l2Inner_neg_mulVec (π : X → ℝ) (L : Matrix X X ℝ) :
    Continuous (fun f : X → ℝ ↦ l2Inner π ((-L) *ᵥ f) f) := by
  simp only [l2Inner_def, neg_mulVec]
  refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul <| Continuous.mul
    (continuous_neg.comp (continuous_finsetSum _ fun y _ ↦
      continuous_const.mul (continuous_apply y))) (continuous_apply x)
/-- Attainment of the spectral gap $\lambda_2(L, \pi)$ on the unit sphere of $\ell^2_0(\pi)$. -/
theorem exists_eq_genSpectralGap [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (L : Matrix X X ℝ) :
    ∃ f : X → ℝ, (∑ x, π x * f x = 0) ∧ (∑ x, π x * f x ^ 2 = 1) ∧
      l2Inner π ((-L) *ᵥ f) f = genSpectralGap π L := by
  let S : Set (X → ℝ) := {f : X → ℝ | (∑ x, π x * f x = 0) ∧ (∑ x, π x * f x ^ 2 = 1)}
  obtain ⟨f, hfS, hfmin⟩ := (isCompact_meanZeroUnitSphere hπ_pos).exists_isMinOn
    (exists_unit_meanZero_vec hπ hπ_pos) (continuous_l2Inner_neg_mulVec π L).continuousOn
  refine ⟨f, hfS.1, hfS.2, ?_⟩
  let φ : (X → ℝ) → ℝ := fun g ↦ l2Inner π ((-L) *ᵥ g) g
  have hset : {r : ℝ | ∃ g : X → ℝ, (∑ x, π x * g x = 0) ∧ (∑ x, π x * g x ^ 2 = 1) ∧
      r = φ g} = φ '' S := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨g, h1, h2, hr⟩ ↦ hr ▸ ⟨g, ⟨h1, h2⟩, rfl⟩,
      fun ⟨g, hg, hr⟩ ↦ hr ▸ ⟨g, hg.1, hg.2, rfl⟩⟩
  rw [genSpectralGap_def]; change φ f = sInf {r : ℝ | _}; rw [hset]
  refine (IsLeast.csInf_eq (a := φ f) (s := φ '' S) ?_).symm
  exact ⟨⟨f, hfS, rfl⟩, fun r hr ↦ by rcases hr with ⟨g, hg, rfl⟩; exact hfmin hg⟩
/-- Nonnegativity of the spectral gap $\lambda_2(L, \pi) \ge 0$ for $\pi$-reversible generators
with $\pi > 0$. -/
theorem genSpectralGap_nonneg [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) :
    0 ≤ genSpectralGap π L := by
  obtain ⟨f, -, -, hf⟩ := exists_eq_genSpectralGap hπ hπ_pos L
  exact hf ▸ l2Inner_neg_mulVec_nonneg hπ.nonneg hL f
/-- Poincaré inequality on $\ell^2_0(\pi)$: for any $f$ with $\pi(f) = 0$,
$\lambda_2(L, \pi) \langle f, f \rangle_\pi \le \langle -L f, f \rangle_\pi$. -/
theorem genSpectralGap_mul_l2Inner_le [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (L : Matrix X X ℝ) {f : X → ℝ} (hf : ∑ x, π x * f x = 0) :
    genSpectralGap π L * l2Inner π f f ≤ l2Inner π ((-L) *ᵥ f) f := by
  have hsq : l2Inner π f f = ∑ x : X, π x * f x ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
  rcases eq_or_lt_of_le (l2Inner_self_nonneg hπ.nonneg f) with h0 | hpos
  · have hf0 : f = 0 := funext fun x ↦ by
      have hx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
        mul_nonneg (hπ.nonneg y) (sq_nonneg (f y))).mp (hsq ▸ h0.symm) x (Finset.mem_univ x)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (hπ_pos x).ne')
    simp [hf0, l2Inner_def]
  · set normf : ℝ := Real.sqrt (l2Inner π f f)
    let g : X → ℝ := (normf⁻¹) • f
    have hg_mean : ∑ x : X, π x * g x = 0 := by
      have hsum : ∑ x : X, π x * g x = normf⁻¹ * ∑ x : X, π x * f x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [g]; ring
      rw [hsum, hf, mul_zero]
    have hg_sq : ∑ x : X, π x * g x ^ 2 = 1 := by
      have hsum : ∑ x : X, π x * g x ^ 2 = (normf⁻¹) ^ 2 * ∑ x : X, π x * f x ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [g]; ring
      rw [hsum, ← hsq, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hinf : genSpectralGap π L ≤ l2Inner π ((-L) *ᵥ g) g := by
      have hbdd : BddBelow {r : ℝ | ∃ v : X → ℝ, (∑ x, π x * v x = 0) ∧
          (∑ x, π x * v x ^ 2 = 1) ∧ r = l2Inner π ((-L) *ᵥ v) v} := by
        refine ((isCompact_meanZeroUnitSphere hπ_pos).image
          (continuous_l2Inner_neg_mulVec π L)).bddBelow.mono ?_
        rintro _ ⟨v, hv1, hv2, rfl⟩; exact ⟨v, ⟨hv1, hv2⟩, rfl⟩
      exact csInf_le hbdd ⟨g, hg_mean, hg_sq, rfl⟩
    have hscale : l2Inner π ((-L) *ᵥ g) g = (l2Inner π f f)⁻¹ * l2Inner π ((-L) *ᵥ f) f := by
      dsimp only [g]
      rw [Matrix.mulVec_smul, l2Inner_smul_left, l2Inner_comm π, l2Inner_smul_left,
        l2Inner_comm π, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hpos.le]
    rw [hscale] at hinf
    have hmul := mul_le_mul_of_nonneg_left hinf hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at hmul
/-- General Poincaré inequality on $\ell^2(\pi)$: for every $f : X \to \mathbb{R}$ with
mean $c = \sum_x \pi(x) f(x)$,
$\lambda_2(L, \pi) \langle f - c, f - c \rangle_\pi \le \langle -L f, f \rangle_\pi$. -/
theorem genSpectralGap_mul_var_le [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (f : X → ℝ) :
    genSpectralGap π L * l2Inner π (f - fun _ ↦ ∑ x, π x * f x)
        (f - fun _ ↦ ∑ x, π x * f x) ≤
      l2Inner π ((-L) *ᵥ f) f := by
  let c : ℝ := ∑ x, π x * f x
  let f₀ : X → ℝ := f - fun _ ↦ c
  have hf₀_mean : ∑ x, π x * f₀ x = 0 := by
    simp only [f₀, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hπ.sum_eq_one, one_mul, sub_self, c]
  have hE : l2Inner π ((-L) *ᵥ f₀) f₀ = l2Inner π ((-L) *ᵥ f) f := by
    rw [l2Inner_neg_mulVec_eq_half_sum hL f₀, l2Inner_neg_mulVec_eq_half_sum hL f]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by simp [f₀]
  exact hE ▸ genSpectralGap_mul_l2Inner_le hπ hπ_pos L hf₀_mean
/-- Strict positivity of $\lambda_2(L, \pi)$ holds iff the kernel of $L$ consists only of
constant vectors. -/
theorem genSpectralGap_pos_iff [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) :
    0 < genSpectralGap π L ↔ ∀ f : X → ℝ, L *ᵥ f = 0 → ∀ x y, f x = f y := by
  constructor
  · intro hgap f hf0 x y
    let c : ℝ := ∑ z, π z * f z
    have hE0 : l2Inner π ((-L) *ᵥ f) f = 0 := by
      rw [neg_mulVec, hf0, neg_zero]; simp [l2Inner_def]
    have hvar := genSpectralGap_mul_var_le hπ hπ_pos hL f
    rw [hE0] at hvar
    have hnn := mul_nonneg hgap.le (l2Inner_self_nonneg hπ.nonneg (f - fun _ ↦ c))
    have hvar0 : l2Inner π (f - fun _ ↦ c) (f - fun _ ↦ c) = 0 :=
      (mul_eq_zero.mp (le_antisymm hvar hnn)).resolve_left hgap.ne'
    have hconst : ∀ z, f z = c := fun z ↦ by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        mul_nonneg (hπ.nonneg w) (mul_self_nonneg _)).mp hvar0 z (Finset.mem_univ z)
      have hz0 : f z - c = 0 :=
        mul_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hπ_pos z).ne')
      linarith
    rw [hconst x, hconst y]
  · intro hker
    rcases (genSpectralGap_nonneg hπ hπ_pos hL).eq_or_lt with h0 | hpos
    · exfalso
      obtain ⟨f, hf_mean, hf_sq, hf_val⟩ := exists_eq_genSpectralGap hπ hπ_pos L
      have hf_E0 : l2Inner π ((-L) *ᵥ f) f = 0 := hf_val.trans h0.symm
      rw [l2Inner_neg_mulVec_eq_half_sum hL f] at hf_E0
      have hsum0 : ∑ x : X, ∑ y : X, π x * L x y * (f x - f y) ^ 2 = 0 :=
        (mul_eq_zero.mp hf_E0).resolve_left (by norm_num)
      have hpair : ∀ x y : X, x ≠ y → L x y * (f x - f y) = 0 := fun x y hxy ↦ by
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ Finset.sum_nonneg fun w _ ↦ by
          by_cases hzw : z = w
          · subst hzw; simp
          · exact mul_nonneg (mul_nonneg (hπ.nonneg z) (hL.isMarkovGenerator.offDiag hzw))
              (sq_nonneg _)).mp hsum0 x (Finset.mem_univ x)
        have hxy0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by
          by_cases hxw : x = w
          · subst hxw; simp
          · exact mul_nonneg (mul_nonneg (hπ.nonneg x) (hL.isMarkovGenerator.offDiag hxw))
              (sq_nonneg _)).mp hx0 y (Finset.mem_univ y)
        have hLxy0 : L x y * (f x - f y) ^ 2 = 0 :=
          (mul_eq_zero.mp (by rw [mul_assoc] at hxy0; exact hxy0)).resolve_left (hπ_pos x).ne'
        rcases mul_eq_zero.mp hLxy0 with hL0 | hdiff0
        · rw [hL0, zero_mul]
        · rw [sq_eq_zero_iff.mp hdiff0, mul_zero]
      have hLf0 : L *ᵥ f = 0 := by
        classical
        ext x; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hrow : ∑ y : X, L x y * f x = 0 := by
          rw [← Finset.sum_mul, hL.isMarkovGenerator.row_sum x, zero_mul]
        have hdiff : ∑ y : X, L x y * (f x - f y) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), sub_self, mul_zero, zero_add]
          exact Finset.sum_eq_zero fun y hy ↦ hpair x y (Finset.ne_of_mem_erase hy).symm
        simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff; linarith
      have hconst := hker f hLf0
      obtain ⟨x₀⟩ := Finset.univ_nonempty (α := X)
      have hfx0 : f x₀ = 0 := by
        have hsum_c : ∑ x : X, π x * f x = f x₀ * ∑ x : X, π x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hconst x x₀]; ring
        rw [hπ.sum_eq_one, mul_one] at hsum_c; linarith [hf_mean]
      have hf_all0 : ∀ x, f x = 0 := fun x ↦ (hconst x x₀).trans hfx0
      simp [hf_all0] at hf_sq
    · exact hpos
/-- Every $\pi$-reversible generator with strictly positive off-diagonal entries ($\pi > 0$) on a
nontrivial finite space has strictly positive spectral gap $\lambda_2(L, \pi) > 0$. -/
theorem genSpectralGap_pos_of_posOffDiag [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsPosReversibleGenerator π L) :
    0 < genSpectralGap π L := by
  rw [genSpectralGap_pos_iff hπ hπ_pos hL.isReversibleGenerator]
  intro f hf0
  rw [← l2Inner_neg_mulVec_eq_zero_iff_of_posOffDiag hπ_pos hL f, neg_mulVec, hf0, neg_zero]
  simp [l2Inner_def]
/-- Superadditivity of the spectral gap under generator addition:
$\lambda_2(L_1, \pi) + \lambda_2(L_2, \pi) \le \lambda_2(L_1 + L_2, \pi)$. -/
theorem genSpectralGap_add_ge [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (L₁ L₂ : Matrix X X ℝ) :
    genSpectralGap π L₁ + genSpectralGap π L₂ ≤ genSpectralGap π (L₁ + L₂) := by
  obtain ⟨f, hf_mean, hf_sq, hf_val⟩ := exists_eq_genSpectralGap hπ hπ_pos (L₁ + L₂)
  have hf_l2 : l2Inner π f f = 1 := (Finset.sum_congr rfl fun _ _ ↦ by ring).trans hf_sq
  have h1 := genSpectralGap_mul_l2Inner_le hπ hπ_pos L₁ hf_mean
  have h2 := genSpectralGap_mul_l2Inner_le hπ hπ_pos L₂ hf_mean
  rw [hf_l2, mul_one] at h1 h2
  have hadd : l2Inner π ((-(L₁ + L₂)) *ᵥ f) f =
      l2Inner π ((-L₁) *ᵥ f) f + l2Inner π ((-L₂) *ᵥ f) f := by
    rw [neg_add, Matrix.add_mulVec, l2Inner_add_left]
  linarith
/-- Peskun monotonicity of the spectral gap: if $L_1 \succeq L_2$ in $\mathcal{L}(\pi)$, then
$\lambda_2(L_2, \pi) \le \lambda_2(L_1, \pi)$. -/
theorem genSpectralGap_le_of_peskunDominates [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L₁ L₂ : Matrix X X ℝ} (hL₁ : IsReversibleGenerator π L₁)
    (hL₂ : IsReversibleGenerator π L₂) (hdom : PeskunDominates L₁ L₂) :
    genSpectralGap π L₂ ≤ genSpectralGap π L₁ := by
  obtain ⟨f, hf_mean, hf_sq, hf_val⟩ := exists_eq_genSpectralGap hπ hπ_pos L₁
  have hf_l2 : l2Inner π f f = 1 := (Finset.sum_congr rfl fun _ _ ↦ by ring).trans hf_sq
  have h2 := genSpectralGap_mul_l2Inner_le hπ hπ_pos L₂ hf_mean
  rw [hf_l2, mul_one] at h2
  exact h2.trans ((l2Inner_neg_mulVec_le_of_peskunDominates hπ.nonneg hL₁ hL₂ hdom f).trans_eq
    hf_val)
/-- Unconditional Peskun monotonicity of the extended-real relaxation time: if $L_1 \succeq L_2$
in $\mathcal{L}(\pi)$, then $t_{\mathrm{rel}}(L_1, \pi) \le t_{\mathrm{rel}}(L_2, \pi)$ in
`ℝ≥0∞`. -/
theorem genRelaxationTimeENNReal_ge_of_peskunDominates [Nontrivial X] {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {L₁ L₂ : Matrix X X ℝ}
    (hL₁ : IsReversibleGenerator π L₁) (hL₂ : IsReversibleGenerator π L₂)
    (hdom : PeskunDominates L₁ L₂) :
    genRelaxationTimeENNReal π L₁ ≤ genRelaxationTimeENNReal π L₂ := by
  rw [genRelaxationTimeENNReal_def, genRelaxationTimeENNReal_def]
  exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal
    (genSpectralGap_le_of_peskunDominates hπ hπ_pos hL₁ hL₂ hdom))
/-- Peskun monotonicity of the real relaxation time when $\lambda_2(L_2, \pi) > 0$:
$t_{\mathrm{rel}}(L_1, \pi) \le t_{\mathrm{rel}}(L_2, \pi)$. -/
theorem genRelaxationTime_ge_of_peskunDominates [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L₁ L₂ : Matrix X X ℝ} (hL₁ : IsReversibleGenerator π L₁)
    (hL₂ : IsReversibleGenerator π L₂) (hdom : PeskunDominates L₁ L₂)
    (hpos : 0 < genSpectralGap π L₂) :
    genRelaxationTime π L₁ ≤ genRelaxationTime π L₂ := by
  rw [genRelaxationTime_def, genRelaxationTime_def]
  exact one_div_le_one_div_of_le hpos (genSpectralGap_le_of_peskunDominates hπ hπ_pos hL₁ hL₂ hdom)

end SpectralGap

section SymmetrizedNegGenerator

variable {X : Type*}
/-- The symmetrized negative generator $S_{x, y} = \sqrt{\pi(x)}\,(-L(x, y)) / \sqrt{\pi(y)}$. -/
noncomputable def symmNegGenerator (π : X → ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ √(π x) * (-L x y) / √(π y)
/-- Definitional expansion of `symmNegGenerator`. -/
theorem symmNegGenerator_def (π : X → ℝ) (L : Matrix X X ℝ) :
    symmNegGenerator π L = Matrix.of fun x y ↦ √(π x) * (-L x y) / √(π y) := by rfl
@[simp, grind =]
theorem symmNegGenerator_apply (π : X → ℝ) (L : Matrix X X ℝ) (x y : X) :
    symmNegGenerator π L x y = √(π x) * (-L x y) / √(π y) := by rfl
/-- When $\pi > 0$ and $L \in \mathcal{L}(\pi)$, `symmNegGenerator π L` is symmetric. -/
theorem isSymm_symmNegGenerator [Fintype X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) : (symmNegGenerator π L).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, symmNegGenerator_apply]
  rw [div_eq_div_iff (Real.sqrt_pos.mpr (hπ_pos x)).ne' (Real.sqrt_pos.mpr (hπ_pos y)).ne']
  calc √(π y) * (-L y x) * √(π y) = -(√(π y) * √(π y) * L y x) := by ring
    _ = -(π y * L y x) := by rw [Real.mul_self_sqrt (hπ_pos y).le]
    _ = -(π x * L x y) := by rw [hL.detailed_balance x y]
    _ = -(√(π x) * √(π x) * L x y) := by rw [Real.mul_self_sqrt (hπ_pos x).le]
    _ = √(π x) * (-L x y) * √(π x) := by ring

variable [Fintype X]

/-- Action of `symmNegGenerator π L` on $\sqrt{\pi} \cdot f$ equals $\sqrt{\pi} \cdot ((-L) *ᵥ f)$
when $\pi > 0$. -/
theorem symmNegGenerator_mulVec_sqrt_mul {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) (L : Matrix X X ℝ)
    (f : X → ℝ) :
    symmNegGenerator π L *ᵥ (fun x ↦ √(π x) * f x) = fun x ↦ √(π x) * ((-L) *ᵥ f) x := by
  ext x
  simp only [Matrix.mulVec, dotProduct, symmNegGenerator_apply, Matrix.neg_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos y)).ne'; field_simp [hsy]

/-- When $L$ has zero row sums and $\pi > 0$, `sqrtVec π` lies in the kernel of
`symmNegGenerator π L`. -/
theorem toEuclideanLin_symmNegGenerator_sqrtVec [DecidableEq X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    (symmNegGenerator π L).toEuclideanLin (sqrtVec π) = 0 := by
  have h1 : (-L) *ᵥ (fun _ : X ↦ (1 : ℝ)) = 0 := by
    rw [Matrix.neg_mulVec, hL.mulVec_const 1, neg_zero]
  have hm := symmNegGenerator_mulVec_sqrt_mul hπ_pos L (fun _ ↦ 1)
  rw [h1] at hm; ext x
  simpa [Matrix.toLpLin_apply, sqrtVec_def] using congrFun hm x

/-- `symmNegGenerator π L` preserves `meanZeroSubmodule π` when $\pi > 0$ and
$L \in \mathcal{L}(\pi)$. -/
theorem symmNegGenerator_mapsTo_meanZeroSubmodule [DecidableEq X] {π : X → ℝ}
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) :
    ∀ v ∈ meanZeroSubmodule π,
      (symmNegGenerator π L).toEuclideanLin v ∈ meanZeroSubmodule π := fun v _ ↦ by
  have hsymm : (symmNegGenerator π L).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmNegGenerator hπ_pos hL))
  rw [mem_meanZeroSubmodule_iff, ← hsymm (sqrtVec π) v,
    toEuclideanLin_symmNegGenerator_sqrtVec hπ_pos hL.isMarkovGenerator, inner_zero_left]

/-- Restriction of `(symmNegGenerator π L).toEuclideanLin` to `meanZeroSubmodule π`. -/
noncomputable def symmNegGeneratorRestrict [DecidableEq X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) :
    meanZeroSubmodule π →ₗ[ℝ] meanZeroSubmodule π :=
  (symmNegGenerator π L).toEuclideanLin.restrict
    (symmNegGenerator_mapsTo_meanZeroSubmodule hπ_pos hL)

@[simp, grind =]
theorem coe_symmNegGeneratorRestrict_apply [DecidableEq X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (v : meanZeroSubmodule π) :
    ((symmNegGeneratorRestrict hπ_pos hL v : meanZeroSubmodule π) : EuclideanSpace ℝ X) =
      (symmNegGenerator π L).toEuclideanLin (v : EuclideanSpace ℝ X) := by rfl

/-- The restriction of `symmNegGenerator π L` to `meanZeroSubmodule π` is symmetric. -/
theorem isSymmetric_symmNegGeneratorRestrict [DecidableEq X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) :
    (symmNegGeneratorRestrict hπ_pos hL).IsSymmetric :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmNegGenerator hπ_pos hL))).restrict_invariant
    (symmNegGenerator_mapsTo_meanZeroSubmodule hπ_pos hL)

/-- Real eigenvalues of `symmNegGenerator π L` restricted to `meanZeroSubmodule π`. -/
noncomputable def genMeanZeroEigenvalues [DecidableEq X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) :
    Fin (Module.finrank ℝ (meanZeroSubmodule π)) → ℝ :=
  (isSymmetric_symmNegGeneratorRestrict hπ_pos hL).eigenvalues rfl

/-- Orthonormal eigenbasis of `symmNegGenerator π L` restricted to `meanZeroSubmodule π`. -/
noncomputable def genMeanZeroEigenvectorBasis [DecidableEq X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) :
    OrthonormalBasis (Fin (Module.finrank ℝ (meanZeroSubmodule π))) ℝ (meanZeroSubmodule π) :=
  (isSymmetric_symmNegGeneratorRestrict hπ_pos hL).eigenvectorBasis rfl

/-- Eigenvector equation for `symmNegGeneratorRestrict` on `genMeanZeroEigenvectorBasis`. -/
theorem apply_genMeanZeroEigenvectorBasis [DecidableEq X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    symmNegGeneratorRestrict hπ_pos hL (genMeanZeroEigenvectorBasis hπ_pos hL j) =
      genMeanZeroEigenvalues hπ_pos hL j • genMeanZeroEigenvectorBasis hπ_pos hL j :=
  (isSymmetric_symmNegGeneratorRestrict hπ_pos hL).apply_eigenvectorBasis rfl j

/-- Rayleigh quotient of `symmNegGenerator π L` on $\sqrt{\pi} \cdot f$ equals
$\langle -L f, f \rangle_\pi$ when $\pi > 0$. -/
theorem inner_symmNegGenerator_sqrt_mul [DecidableEq X] {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (L : Matrix X X ℝ) (f : X → ℝ) :
    ⟪(symmNegGenerator π L).toEuclideanLin (WithLp.toLp 2 (fun x ↦ √(π x) * f x)),
        (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ X)⟫ =
      l2Inner π ((-L) *ᵥ f) f := by
  have heq : (symmNegGenerator π L).toEuclideanLin (WithLp.toLp 2 (fun x ↦ √(π x) * f x)) =
      WithLp.toLp 2 (fun x ↦ √(π x) * ((-L) *ᵥ f) x) := by
    ext x
    simpa [Matrix.toLpLin_apply] using congrFun (symmNegGenerator_mulVec_sqrt_mul hπ_pos L f) x
  rw [heq, ← l2Inner_eq_inner_mul_sqrt (fun x ↦ (hπ_pos x).le)]

/-- `genSpectralGap π L` equals the minimum Rayleigh quotient of `symmNegGenerator π L` on the
unit sphere of `meanZeroSubmodule π`. -/
theorem genSpectralGap_eq_sInf_symmNegGenerator [DecidableEq X] {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (L : Matrix X X ℝ) :
    genSpectralGap π L =
      sInf {r : ℝ | ∃ v : EuclideanSpace ℝ X, v ∈ meanZeroSubmodule π ∧ ‖v‖ = 1 ∧
        r = ⟪(symmNegGenerator π L).toEuclideanLin v, v⟫} := by
  have hset : {r : ℝ | ∃ f : X → ℝ, (∑ x, π x * f x = 0) ∧ (∑ x, π x * f x ^ 2 = 1) ∧
        r = l2Inner π ((-L) *ᵥ f) f} =
      {r : ℝ | ∃ v : EuclideanSpace ℝ X, v ∈ meanZeroSubmodule π ∧ ‖v‖ = 1 ∧
        r = ⟪(symmNegGenerator π L).toEuclideanLin v, v⟫} := by
    ext r; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨f, hf_mean, hf_sq, rfl⟩
      refine ⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
        (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mpr (by simpa [l2Inner_def] using hf_mean),
        ?_, (inner_symmNegGenerator_sqrt_mul hπ_pos L f).symm⟩
      have hnormsq : ‖(WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ X)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, ← l2Inner_eq_inner_mul_sqrt hπ.nonneg, l2Inner_def]
        simpa [sq] using hf_sq
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ X)]
    · rintro ⟨v, hv_mem, hv_norm, rfl⟩
      let f : X → ℝ := fun x ↦ v x / √(π x)
      have hv_eq : (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ X) = v := by
        ext x; exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ_pos x)).ne'
      refine ⟨f, by simpa [l2Inner_def] using
          (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mp (hv_eq.symm ▸ hv_mem), ?_, ?_⟩
      · have hl2 : l2Inner π f f = 1 := by
          rw [l2Inner_eq_inner_mul_sqrt hπ.nonneg, hv_eq, real_inner_self_eq_norm_sq, hv_norm,
            one_pow]
        simpa [l2Inner_def, sq] using hl2
      · rw [← inner_symmNegGenerator_sqrt_mul hπ_pos L f, hv_eq]
  rw [genSpectralGap_def, hset]

/-- All eigenvalues of `symmNegGeneratorRestrict hπ_pos hL` are bounded below by
`genSpectralGap π L`. -/
theorem genSpectralGap_le_genMeanZeroEigenvalues [Nontrivial X] [DecidableEq X] {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    genSpectralGap π L ≤ genMeanZeroEigenvalues hπ_pos hL j := by
  let b := genMeanZeroEigenvectorBasis hπ_pos hL
  let f : X → ℝ := fun x ↦ (b j : EuclideanSpace ℝ X) x / √(π x)
  have hmul : (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ X) =
      (b j : EuclideanSpace ℝ X) := by
    ext x; exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ_pos x)).ne'
  have hf_mean : ∑ x, π x * f x = 0 := by
    simpa [l2Inner_def] using
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mp (hmul.symm ▸ (b j).2)
  have hb : ‖(b j : EuclideanSpace ℝ X)‖ = 1 := b.orthonormal.norm_eq_one j
  have hf_l2 : l2Inner π f f = 1 := by
    rw [l2Inner_eq_inner_mul_sqrt hπ.nonneg, hmul, real_inner_self_eq_norm_sq, hb, one_pow]
  have hpoinc := genSpectralGap_mul_l2Inner_le hπ hπ_pos L hf_mean
  rw [hf_l2, mul_one] at hpoinc
  refine hpoinc.trans_eq ?_
  rw [← inner_symmNegGenerator_sqrt_mul hπ_pos L f, hmul]
  have hact := congrArg (fun u : meanZeroSubmodule π ↦ (u : EuclideanSpace ℝ X))
    (apply_genMeanZeroEigenvectorBasis hπ_pos hL j)
  rw [coe_symmNegGeneratorRestrict_apply] at hact
  rw [hact, Submodule.coe_smul, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
    hb, one_pow, mul_one]

/-- On a nontrivial finite space, `genSpectralGap π L` equals the minimum eigenvalue of
`symmNegGeneratorRestrict hπ_pos hL` on `meanZeroSubmodule π`. -/
theorem genSpectralGap_eq_inf'_genMeanZeroEigenvalues [Nontrivial X] [DecidableEq X] {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) :
    genSpectralGap π L = Finset.univ.inf' (meanZeroFin_nonempty hπ)
      (genMeanZeroEigenvalues hπ_pos hL) := by
  refine le_antisymm (Finset.le_inf' _ _ fun j _ ↦
    genSpectralGap_le_genMeanZeroEigenvalues hπ hπ_pos hL j) ?_
  obtain ⟨f, hf_mean, hf_sq, hf_val⟩ := exists_eq_genSpectralGap hπ hπ_pos L
  let v : meanZeroSubmodule π :=
    ⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg f).mpr (by simpa [l2Inner_def] using hf_mean)⟩
  let b := genMeanZeroEigenvectorBasis hπ_pos hL
  have hv_norm : ‖v‖ ^ 2 = 1 := by
    change ‖(v : EuclideanSpace ℝ X)‖ ^ 2 = 1
    rw [← real_inner_self_eq_norm_sq, ← l2Inner_eq_inner_mul_sqrt hπ.nonneg, l2Inner_def]
    simpa [sq] using hf_sq
  have hsum_sq : ∑ j, ‖⟪b j, v⟫‖ ^ 2 = 1 := by rw [b.sum_sq_norm_inner_right v, hv_norm]
  have hray : l2Inner π ((-L) *ᵥ f) f =
      ∑ j, genMeanZeroEigenvalues hπ_pos hL j * ‖⟪b j, v⟫‖ ^ 2 := by
    rw [← inner_symmNegGenerator_sqrt_mul hπ_pos L f]
    change ⟪(symmNegGeneratorRestrict hπ_pos hL v : EuclideanSpace ℝ X),
      (v : EuclideanSpace ℝ X)⟫ = _
    have hexp : v = ∑ j, ⟪b j, v⟫ • b j := (b.sum_repr' v).symm
    conv_lhs => rw [hexp]
    rw [map_sum, Submodule.coe_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, apply_genMeanZeroEigenvectorBasis, Submodule.coe_smul, Submodule.coe_smul,
      inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    have hbj : ⟪(b j : EuclideanSpace ℝ X),
        ((∑ k, ⟪b k, v⟫ • b k : meanZeroSubmodule π) : EuclideanSpace ℝ X)⟫ = ⟪b j, v⟫ := by
      rw [← hexp]; rfl
    rw [hbj, Real.norm_eq_abs, sq_abs]; ring
  rw [← hf_val, hray]
  calc Finset.univ.inf' (meanZeroFin_nonempty hπ) (genMeanZeroEigenvalues hπ_pos hL)
      = (Finset.univ.inf' (meanZeroFin_nonempty hπ) (genMeanZeroEigenvalues hπ_pos hL)) *
          ∑ j, ‖⟪b j, v⟫‖ ^ 2 := by rw [hsum_sq, mul_one]
    _ = ∑ j, Finset.univ.inf' (meanZeroFin_nonempty hπ) (genMeanZeroEigenvalues hπ_pos hL) *
          ‖⟪b j, v⟫‖ ^ 2 := Finset.mul_sum ..
    _ ≤ ∑ j, genMeanZeroEigenvalues hπ_pos hL j * ‖⟪b j, v⟫‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)

end SymmetrizedNegGenerator

section PoissonAndEigentime

variable {X : Type*} [Fintype X]

/-- $\ell^2(\pi)$-orthogonal decomposition onto the constant line $\mathbb{R} \mathbf{1}$ and the
$\pi$-mean-zero subspace $\{f : \sum_x \pi(x) f(x) = 0\}$: whenever $L \in \mathcal{L}(\pi)$,
$\pi > 0$, $\lambda_2(L, \pi) > 0$, and $\sum_x \pi(x) h(x) = 0$, there exists a unique
$\pi$-mean-zero solution $g$ to $L *ᵥ g = h$. -/
theorem existsUnique_meanZero_poisson [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) {h : X → ℝ} (hh : ∑ x, π x * h x = 0) :
    ∃! g : X → ℝ, (∑ x, π x * g x = 0) ∧ L *ᵥ g = h := by
  classical
  let M : Submodule ℝ (X → ℝ) :=
    { carrier := {f : X → ℝ | ∑ x, π x * f x = 0}
      zero_mem' := by simp
      add_mem' := fun {f₁ f₂} h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h₁, h₂, add_zero]
      smul_mem' := fun c {f} hf ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hf ⊢
        calc ∑ x, π x * (c * f x) = c * ∑ x, π x * f x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hf, mul_zero] }
  have hmaps : ∀ f ∈ M, L *ᵥ f ∈ M := fun f _ ↦ by
    change ∑ x, π x * (L *ᵥ f) x = 0
    have hl2 : l2Inner π (L *ᵥ f) (fun _ ↦ 1) = 0 := by
      rw [hL.l2Inner_mulVec_eq, hL.isMarkovGenerator.mulVec_const 1]; simp [l2Inner_def]
    simpa [l2Inner_def] using hl2
  let T : M →ₗ[ℝ] M := L.mulVecLin.restrict hmaps
  have hT_inj : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro f₁ f₂ heq
    have hdiff : L *ᵥ (f₁.1 - f₂.1) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact congrArg Subtype.val heq
    have hconst := (genSpectralGap_pos_iff hπ hπ_pos hL).mp hgap (f₁.1 - f₂.1) hdiff
    have hmean : ∑ x, π x * (f₁.1 x - f₂.1 x) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ x, π x * f₁.1 x = 0 := f₁.2
      have h2 : ∑ x, π x * f₂.1 x = 0 := f₂.2
      rw [h1, h2, sub_zero]
    obtain ⟨x₀⟩ := Finset.univ_nonempty (α := X)
    have hfx₀ : f₁.1 x₀ - f₂.1 x₀ = 0 := by
      have hs : ∑ x, π x * (f₁.1 x - f₂.1 x) = (f₁.1 x₀ - f₂.1 x₀) * ∑ x, π x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by
          have hc : f₁.1 x - f₂.1 x = f₁.1 x₀ - f₂.1 x₀ := hconst x x₀; rw [hc]; ring
      rw [hπ.sum_eq_one, mul_one] at hs; linarith
    apply Subtype.ext; ext x
    exact sub_eq_zero.mp ((hconst x x₀).trans hfx₀)
  obtain ⟨g, hg⟩ := (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hT_inj)) ⟨h, hh⟩
  refine ⟨g.1, ⟨g.2, congrArg Subtype.val hg⟩, fun g' ⟨hg'_mean, hg'_eq⟩ ↦ ?_⟩
  exact congrArg Subtype.val (LinearMap.ker_eq_bot.mp hT_inj (a₁ := ⟨g', hg'_mean⟩) (a₂ := g)
    (Subtype.ext (hg'_eq.trans (congrArg Subtype.val hg).symm)))

/-- Existence and uniqueness of the $\pi$-mean-zero solution to $(-L) *ᵥ g = h$ when
$\lambda_2(L, \pi) > 0$ and $\sum_x \pi(x) h(x) = 0$. -/
theorem existsUnique_meanZero_neg_poisson [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) {h : X → ℝ} (hh : ∑ x, π x * h x = 0) :
    ∃! g : X → ℝ, (∑ x, π x * g x = 0) ∧ (-L) *ᵥ g = h := by
  have hh_neg : ∑ x, π x * (-h) x = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hh, neg_zero]
  obtain ⟨g, ⟨hg_mean, hg_eq⟩, huniq⟩ := existsUnique_meanZero_poisson hπ hπ_pos hL hgap hh_neg
  refine ⟨g, ⟨hg_mean, ?_⟩, fun g' ⟨hg'_mean, hg'_eq⟩ ↦ huniq g' ⟨hg'_mean, ?_⟩⟩
  · rw [Matrix.neg_mulVec, hg_eq, neg_neg]
  · rw [Matrix.neg_mulVec] at hg'_eq; exact neg_eq_iff_eq_neg.mp hg'_eq

private lemma mulVec_le_zero_of_max {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    {r : X → ℝ} {w₀ : X} (hw₀_max : ∀ y ∈ Finset.univ, r y ≤ r w₀) : (L *ᵥ r) w₀ ≤ 0 := by
  classical
  have hsplit : (L *ᵥ r) w₀ = L w₀ w₀ * r w₀ + ∑ y ∈ Finset.univ.erase w₀, L w₀ y * r y := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
  have hdiag : L w₀ w₀ = -L.departureRate w₀ := hL.diag_eq_neg_departureRate w₀
  have hrhs : ∑ y ∈ Finset.univ.erase w₀, L w₀ y * r y ≤ L.departureRate w₀ * r w₀ :=
    (Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hw₀_max y (Finset.mem_univ y))
      (hL.offDiag (Finset.ne_of_mem_erase hy).symm)).trans_eq
      (by rw [← Finset.sum_mul, Matrix.departureRate_def])
  rw [hsplit, hdiag]; linarith

private lemma ctmcExpectedHittingTime_le_of_hitting_bound [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (A : Set X) {h : X → ℝ}
    (hh_mem : ∀ x ∈ A, h x = 0) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_eq : ∀ x ∉ A, ((-L) *ᵥ h) x = 1) (x : X) :
    ctmcExpectedHittingTime (Pi.single x 1) (diracProbDist x) L hL A ≤ ENNReal.ofReal (h x) := by
  rw [ctmcExpectedHittingTime_eq_iSup_laplace]
  refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
  let lam : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
  have hlam : 0 < lam := by positivity
  let u : X → ℝ := fun z ↦ ctmcHittingLaplace (Pi.single z 1) (diracProbDist z) L hL A lam
  let w : X → ℝ := fun z ↦ (1 - lam * h z) - u z
  obtain ⟨z₀, -, hz₀_max⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hz₀_le : w z₀ ≤ 0 := by
    by_cases hz₀ : z₀ ∈ A
    · simp [w, u, hh_mem z₀ hz₀, ctmcHittingLaplace_point_of_mem L hL hz₀ lam]
    · have hLu := ctmcHittingLaplace_dirichlet_eq L hL A hlam hz₀
      have hLh : (L *ᵥ (fun z ↦ 1 - lam * h z)) z₀ = lam := by
        have h1 : (L *ᵥ (fun _ : X ↦ (1 : ℝ))) z₀ = 0 := by rw [hL.mulVec_const 1, Pi.zero_apply]
        have hLhz₀ : (L *ᵥ h) z₀ = -1 := by
          have := hh_eq z₀ hz₀; rw [Matrix.neg_mulVec, Pi.neg_apply] at this; linarith
        rw [show (fun z : X ↦ 1 - lam * h z) = (fun _ ↦ 1) - lam • h from by ext; simp,
          Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          h1, hLhz₀]; ring
      have hLw : lam * w z₀ - (L *ᵥ w) z₀ = -lam ^ 2 * h z₀ := by
        rw [show w = (fun z ↦ 1 - lam * h z) - u from rfl, Matrix.mulVec_sub, Pi.sub_apply,
          Pi.sub_apply, hLh]; linarith [hLu]
      have hLw_le := mulVec_le_zero_of_max hL hz₀_max
      exact nonpos_of_mul_nonpos_right
        ((by linarith : lam * w z₀ ≤ -lam ^ 2 * h z₀).trans
          (by nlinarith [sq_nonneg lam, hh_nonneg z₀])) hlam
  have h1 : 1 - u x ≤ lam * h x := by
    linarith [(hz₀_max x (Finset.mem_univ x)).trans hz₀_le, show w x = 1 - lam * h x - u x from rfl]
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
  have hcancel : ((n + 1 : ℕ) : ℝ) * (lam * h x) = h x := by
    change ((n + 1 : ℕ) : ℝ) * ((1 / ((n + 1 : ℕ) : ℝ)) * h x) = h x; field_simp
  simpa [lam, u] using hmul.trans_eq hcancel

private lemma hittingLaplace_diff_quot_le [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (A : Set X) {C : X → ℝ} (hC_nn : ∀ z, 0 ≤ C z)
    (hC_ub : ∀ z, ctmcExpectedHittingTime (Pi.single z 1) (diracProbDist z) L hL A ≤
      ENNReal.ofReal (C z)) {lam : ℝ} (hlam : 0 < lam) (z : X) :
    (1 - ctmcHittingLaplace (Pi.single z 1) (diracProbDist z) L hL A lam) / lam ≤ C z := by
  let P := ctmcLaw (Pi.single z 1) (diracProbDist z) L hL
  have hlt_top : ctmcExpectedHittingTime (Pi.single z 1) (diracProbDist z) L hL A < ⊤ :=
    (hC_ub z).trans_lt ENNReal.ofReal_lt_top
  have hae_lt : ∀ᵐ ω ∂P, ctmcHittingTime A ω < ⊤ := MeasureTheory.ae_lt_top
    (measurable_ctmcHittingTime A) (by simpa [ctmcExpectedHittingTime_def, P] using hlt_top.ne)
  have hint_exp : MeasureTheory.Integrable (fun ω ↦ expNegENNReal lam (ctmcHittingTime A ω)) P :=
    (MeasureTheory.integrable_const (1 : ℝ)).mono'
      ((measurable_expNegENNReal lam).comp (measurable_ctmcHittingTime A)).aestronglyMeasurable
      (MeasureTheory.ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (expNegENNReal_nonneg lam _)]; exact expNegENNReal_le_one hlam.le _)
  have hint := MeasureTheory.integral_mono_ae ((MeasureTheory.integrable_const 1).sub hint_exp)
    ((MeasureTheory.integrable_toReal_of_lintegral_ne_top
      (measurable_ctmcHittingTime A).aemeasurable
      (by simpa [ctmcExpectedHittingTime_def, P] using hlt_top.ne)).const_mul lam)
    (hae_lt.mono fun ω hω ↦ by
      simp only [Pi.sub_apply]
      rw [expNegENNReal_def, ite_eq_right hω.ne]
      linarith [Real.add_one_le_exp (-lam * (ctmcHittingTime A ω).toReal)])
  have hLHS : ∫ ω, (1 - expNegENNReal lam (ctmcHittingTime A ω)) ∂P =
      1 - ctmcHittingLaplace (Pi.single z 1) (diracProbDist z) L hL A lam := by
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hint_exp,
      MeasureTheory.integral_const,
      show P.real Set.univ = 1 from by simp [MeasureTheory.measureReal_def], one_smul,
      ctmcHittingLaplace_def]
  have hRHS : ∫ ω, lam * (ctmcHittingTime A ω).toReal ∂P =
      lam * (ctmcExpectedHittingTime (Pi.single z 1) (diracProbDist z) L hL A).toReal := by
    rw [MeasureTheory.integral_const_mul, ctmcExpectedHittingTime_def,
      ← MeasureTheory.integral_toReal (measurable_ctmcHittingTime A).aemeasurable hae_lt]
  have hint' : ∫ ω, (1 - expNegENNReal lam (ctmcHittingTime A ω)) ∂P ≤
      ∫ ω, lam * (ctmcHittingTime A ω).toReal ∂P := hint
  have htoReal : (ctmcExpectedHittingTime (Pi.single z 1) (diracProbDist z) L hL A).toReal ≤ C z :=
    (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hC_ub z)).trans_eq
      (ENNReal.toReal_ofReal (hC_nn z))
  rw [div_le_iff₀ hlam]; nlinarith [hLHS, hRHS, hint', htoReal, hlam]

private lemma ctmcExpectedHittingTime_ge_of_hitting_bound [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (A : Set X) {h : X → ℝ}
    (hh_mem : ∀ x ∈ A, h x = 0) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_eq : ∀ x ∉ A, ((-L) *ᵥ h) x = 1) (x : X) :
    ENNReal.ofReal (h x) ≤ ctmcExpectedHittingTime (Pi.single x 1) (diracProbDist x) L hL A := by
  have hC_ub := ctmcExpectedHittingTime_le_of_hitting_bound hL A hh_mem hh_nonneg hh_eq
  obtain ⟨z_max, -, hz_max⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  let M : ℝ := max 0 (h z_max)
  have hh_le_M : ∀ z : X, h z ≤ M := fun z ↦ (hz_max z (Finset.mem_univ z)).trans (le_max_right _ _)
  have hlow_lam : ∀ {lam : ℝ}, 0 < lam → ∀ z : X, (1 - lam * (M + 1)) * h z ≤
      (1 - ctmcHittingLaplace (Pi.single z 1) (diracProbDist z) L hL A lam) / lam := by
    intro lam hlam z
    let u : X → ℝ := fun w ↦ ctmcHittingLaplace (Pi.single w 1) (diracProbDist w) L hL A lam
    let q : X → ℝ := fun w ↦ (1 - u w) / lam
    let r : X → ℝ := fun w ↦ (1 - lam * (M + 1)) * h w - q w
    obtain ⟨w₀, -, hw₀_max⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
    have hw₀_le : r w₀ ≤ 0 := by
      by_cases hw₀ : w₀ ∈ A
      · simp [r, q, u, hh_mem w₀ hw₀, ctmcHittingLaplace_point_of_mem L hL hw₀ lam]
      · exfalso
        have hLu := ctmcHittingLaplace_dirichlet_eq L hL A hlam hw₀
        have hLq : (-L *ᵥ q) w₀ = 1 - lam * q w₀ := by
          have h1 : (L *ᵥ (fun _ : X ↦ (1 : ℝ))) w₀ = 0 := by rw [hL.mulVec_const 1, Pi.zero_apply]
          have hq_vec : q = (lam⁻¹) • ((fun _ : X ↦ (1 : ℝ)) - u) := by
            ext w; simp [q, smul_eq_mul, div_eq_inv_mul]
          rw [neg_mulVec, hq_vec, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.neg_apply,
            Pi.smul_apply, Pi.sub_apply, h1, zero_sub, smul_eq_mul,
            show (L *ᵥ u) w₀ = lam * u w₀ from by linarith, ← hq_vec]
          change -(lam⁻¹ * -(lam * u w₀)) = 1 - lam * ((1 - u w₀) / lam)
          field_simp [hlam.ne']; ring
        have hLh : (L *ᵥ h) w₀ = -1 := by
          have := hh_eq w₀ hw₀; rw [Matrix.neg_mulVec, Pi.neg_apply] at this; linarith
        have hLq' : (L *ᵥ q) w₀ = -(1 - lam * q w₀) := by
          rw [Matrix.neg_mulVec, Pi.neg_apply] at hLq; linarith
        have hcalc : (L *ᵥ r) w₀ = lam * ((M + 1) - q w₀) := by
          change (L *ᵥ ((1 - lam * (M + 1)) • h - q)) w₀ = _
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, hLh, hLq']; ring
        have hq_le := (hittingLaplace_diff_quot_le hL A hh_nonneg hC_ub hlam w₀).trans (hh_le_M w₀)
        exact absurd (mulVec_le_zero_of_max hL hw₀_max)
          (hcalc ▸ mul_pos hlam (by linarith)).not_ge
    linarith [(hw₀_max z (Finset.mem_univ z)).trans hw₀_le,
      show r z = (1 - lam * (M + 1)) * h z - q z from rfl]
  have hE_top := (hC_ub x).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hgap_n : ∀ n : ℕ, (1 - (1 / ((n + 1 : ℕ) : ℝ)) * (M + 1)) * h x ≤
      (ctmcExpectedHittingTime (Pi.single x 1) (diracProbDist x) L hL A).toReal := fun n ↦ by
    have hl := hlow_lam (by positivity : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ)) x
    have hsup := le_iSup (fun m : ℕ ↦ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) *
        (1 - ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL A
          (1 / ((m + 1 : ℕ) : ℝ))))) n
    rw [← ctmcExpectedHittingTime_eq_iSup_laplace] at hsup
    have hlim := ENNReal.ofReal_le_iff_le_toReal hE_top |>.mp hsup
    have hq_eq : (1 - ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL A
        (1 / ((n + 1 : ℕ) : ℝ))) / (1 / ((n + 1 : ℕ) : ℝ)) =
        ((n + 1 : ℕ) : ℝ) * (1 - ctmcHittingLaplace (Pi.single x 1) (diracProbDist x) L hL A
          (1 / ((n + 1 : ℕ) : ℝ))) := by rw [one_div, div_inv_eq_mul, mul_comm]
    linarith
  have hc_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have htend :
      Tendsto (fun n : ℕ ↦ (1 - (1 / ((n + 1 : ℕ) : ℝ)) * (M + 1)) * h x) atTop (𝓝 (h x)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hc_top).mul_const (M + 1))).mul_const (h x)
  exact (ENNReal.ofReal_le_ofReal (le_of_tendsto htend (Eventually.of_forall hgap_n))).trans_eq
    (ENNReal.ofReal_toReal hE_top)

/-- Exact Poisson hitting-time formula: if `h : X → ℝ` vanishes on `A`, is nonnegative everywhere,
and solves `((-L) *ᵥ h) x = 1` outside `A`, then
`ctmcExpectedHittingTime (Pi.single x 1) (diracProbDist x) L hL A = ENNReal.ofReal (h x)`. -/
theorem ctmcExpectedHittingTime_eq_ofReal_of_poisson [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (A : Set X) {h : X → ℝ}
    (hh_mem : ∀ x ∈ A, h x = 0) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_eq : ∀ x ∉ A, ((-L) *ᵥ h) x = 1) (x : X) :
    ctmcExpectedHittingTime (Pi.single x 1) (diracProbDist x) L hL A = ENNReal.ofReal (h x) :=
  le_antisymm (ctmcExpectedHittingTime_le_of_hitting_bound hL A hh_mem hh_nonneg hh_eq x)
    (ctmcExpectedHittingTime_ge_of_hitting_bound hL A hh_mem hh_nonneg hh_eq x)

/-- Whenever $\lambda_2(L, \pi) > 0$, every eigenvalue of `symmNegGeneratorRestrict hπ_pos hL` on
`meanZeroSubmodule π` is strictly positive. -/
theorem genMeanZeroEigenvalues_pos [Nontrivial X] [DecidableEq X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    0 < genMeanZeroEigenvalues hπ_pos hL j :=
  lt_of_lt_of_le hgap (genSpectralGap_le_genMeanZeroEigenvalues hπ hπ_pos hL j)

private lemma sum_mul_targetBasis_eq_zero [DecidableEq X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (y : X) :
    ∑ x : X, π x * ((if x = y then 1 / π y else 0) - 1) = 0 := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hπ.sum_eq_one]
  have hite : ∀ x : X, π x * (if x = y then 1 / π y else 0) = if x = y then 1 else 0 := fun x ↦ by
    by_cases hxy : x = y <;> simp [hxy, (hπ_pos y).ne']
  simp_rw [hite]; rw [Finset.sum_ite_eq']; simp

private lemma exists_hittingPotential [Nontrivial X] [DecidableEq X] {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) (hgap : 0 < genSpectralGap π L) (y : X) :
    ∃ h_y : X → ℝ, h_y y = 0 ∧ (∀ x, 0 ≤ h_y x) ∧ (∀ x ≠ y, ((-L) *ᵥ h_y) x = 1) ∧
      ∃ g_y : X → ℝ, (∑ x, π x * g_y x = 0) ∧
        ((-L) *ᵥ g_y = fun x ↦ (if x = y then 1 / π y else 0) - 1) ∧
        h_y = fun x ↦ g_y y - g_y x := by
  obtain ⟨g_y, ⟨hg_mean, hg_eq⟩, -⟩ :=
    existsUnique_meanZero_neg_poisson hπ hπ_pos hL hgap (sum_mul_targetBasis_eq_zero hπ hπ_pos y)
  let h_y : X → ℝ := fun x ↦ g_y y - g_y x
  have hh_y : h_y y = 0 := sub_self _
  have hh_eq : ∀ x ≠ y, ((-L) *ᵥ h_y) x = 1 := fun x hxy ↦ by
    have hconst : (-L) *ᵥ (fun _ : X ↦ g_y y) = 0 := by
      rw [Matrix.neg_mulVec, hL.isMarkovGenerator.mulVec_const (g_y y), neg_zero]
    rw [show h_y = (fun _ ↦ g_y y) - g_y from rfl, Matrix.mulVec_sub, Pi.sub_apply, hconst,
      Pi.zero_apply, zero_sub, congrFun hg_eq x]
    simp [hxy]
  have hh_nonneg : ∀ x : X, 0 ≤ h_y x := by
    obtain ⟨z₀, -, hz₀_min⟩ := Finset.exists_min_image Finset.univ h_y Finset.univ_nonempty
    have hz₀_ge : 0 ≤ h_y z₀ := by
      by_cases hz₀ : z₀ = y
      · subst hz₀; exact hh_y.ge
      · have hL1 : ((-L) *ᵥ h_y) z₀ = 1 := hh_eq z₀ hz₀
        have hL_le := mulVec_le_zero_of_max hL.isMarkovGenerator
          (r := -h_y) fun w hw ↦ neg_le_neg (hz₀_min w hw)
        rw [Matrix.mulVec_neg, Pi.neg_apply, Left.neg_nonpos_iff] at hL_le
        have hLw_neg : (L *ᵥ h_y) z₀ = -1 := by
          rw [Matrix.neg_mulVec, Pi.neg_apply] at hL1; linarith
        linarith
    exact fun x ↦ hz₀_ge.trans (hz₀_min x (Finset.mem_univ x))
  exact ⟨h_y, hh_y, hh_nonneg, hh_eq, g_y, hg_mean, hg_eq, rfl⟩

/-- Finiteness of the stationary-weighted average hitting time $t_{\mathrm{av}}(L, \pi) < \infty$
whenever $\pi > 0$ and $\lambda_2(L, \pi) > 0$. -/
theorem ctmcAvgHittingTime_lt_top [Nontrivial X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (hgap : 0 < genSpectralGap π L) :
    ctmcAvgHittingTime π hπ L hL.isMarkovGenerator < ⊤ := by
  rw [ctmcAvgHittingTime_def]
  refine ENNReal.sum_lt_top.mpr fun x _ ↦ ENNReal.sum_lt_top.mpr fun y _ ↦ ?_
  obtain ⟨h_y, hh_y, hh_nn, hh_eq, _⟩ := exists_hittingPotential hπ hπ_pos hL hgap y
  have hE := ctmcExpectedHittingTime_eq_ofReal_of_poisson hL.isMarkovGenerator {y}
    (fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hh_y) hh_nn
    (fun z hz ↦ hh_eq z (by simpa [Set.mem_singleton_iff] using hz)) x
  rw [hE]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Eigentime identity (random target lemma)** for finite-state $\pi$-reversible continuous-time
Markov chains: when $\pi > 0$ and $\lambda_2(L, \pi) > 0$,
$(t_{\mathrm{av}}(L, \pi)).\mathrm{toReal} = \sum_j \lambda_j^{-1}$, the sum of reciprocals of the
$|X| - 1$ eigenvalues of `symmNegGeneratorRestrict` on `meanZeroSubmodule π`. -/
theorem ctmcAvgHittingTime_toReal_eq_sum_inv_eigenvalues [Nontrivial X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (hgap : 0 < genSpectralGap π L) :
    (ctmcAvgHittingTime π hπ L hL.isMarkovGenerator).toReal =
      ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        (genMeanZeroEigenvalues hπ_pos hL j)⁻¹ := by
  let e_target : X → (X → ℝ) := fun y x ↦ (if x = y then 1 / π y else 0) - 1
  have he_mean : ∀ y : X, ∑ x : X, π x * e_target y x = 0 :=
    fun y ↦ sum_mul_targetBasis_eq_zero hπ hπ_pos y
  choose h_target hh_y hh_nn hh_eq g hg_mean hg_eq hh_def using
    fun y : X ↦ exists_hittingPotential hπ hπ_pos hL hgap y
  have hE_exact : ∀ x y : X,
      ctmcExpectedHittingTime (Pi.single x 1) (diracProbDist x) L hL.isMarkovGenerator {y} =
        ENNReal.ofReal (h_target y x) := fun x y ↦
    ctmcExpectedHittingTime_eq_ofReal_of_poisson hL.isMarkovGenerator {y}
      (fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hh_y y) (hh_nn y)
      (fun z hz ↦ hh_eq y z (by simpa [Set.mem_singleton_iff] using hz)) x
  have havg_eq : (ctmcAvgHittingTime π hπ L hL.isMarkovGenerator).toReal =
      ∑ y : X, π y * g y y := by
    rw [ctmcAvgHittingTime_def]
    simp_rw [hE_exact, ← ENNReal.ofReal_mul (mul_nonneg (hπ.nonneg _) (hπ.nonneg _))]
    have hnn : ∀ x y : X, 0 ≤ π x * π y * h_target y x :=
      fun x y ↦ mul_nonneg (mul_nonneg (hπ.nonneg x) (hπ.nonneg y)) (hh_nn y x)
    have h1 : ∑ x : X, ∑ y : X, ENNReal.ofReal (π x * π y * h_target y x) =
        ENNReal.ofReal (∑ x : X, ∑ y : X, π x * π y * h_target y x) := by
      simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hnn _ y)]
      exact (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn x y).symm
    rw [h1, ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn x y),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hinner : ∑ x : X, π x * π y * h_target y x =
        π y * (g y y * ∑ x : X, π x) - π y * ∑ x : X, π x * g y x := by
      calc ∑ x : X, π x * π y * h_target y x
          = ∑ x : X, (π y * (g y y * π x) - π y * (π x * g y x)) :=
              Finset.sum_congr rfl fun x _ ↦ by rw [hh_def y]; ring
        _ = (∑ x : X, π y * (g y y * π x)) - ∑ x : X, π y * (π x * g y x) :=
              Finset.sum_sub_distrib _ _
        _ = π y * (g y y * ∑ x : X, π x) - π y * ∑ x : X, π x * g y x := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hinner, hg_mean y, hπ.sum_eq_one, mul_one, mul_zero, sub_zero]
  let b := genMeanZeroEigenvectorBasis hπ_pos hL
  let u_vec : X → meanZeroSubmodule π := fun y ↦
    ⟨WithLp.toLp 2 (fun x ↦ √(π x) * (√(π y) * e_target y x)),
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg _).mpr (by
        simp only [l2Inner_def, mul_one]
        calc ∑ x, π x * (√(π y) * e_target y x) = √(π y) * ∑ x, π x * e_target y x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [he_mean y, mul_zero])⟩
  let v_vec : X → meanZeroSubmodule π := fun y ↦
    ⟨WithLp.toLp 2 (fun x ↦ √(π x) * (√(π y) * g y x)),
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg _).mpr (by
        simp only [l2Inner_def, mul_one]
        calc ∑ x, π x * (√(π y) * g y x) = √(π y) * ∑ x, π x * g y x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hg_mean y, mul_zero])⟩
  have hS_act : ∀ y : X, symmNegGeneratorRestrict hπ_pos hL (v_vec y) = u_vec y := fun y ↦ by
    apply Subtype.ext; ext x; rw [coe_symmNegGeneratorRestrict_apply]
    have hm := congrFun (symmNegGenerator_mulVec_sqrt_mul hπ_pos L (fun z ↦ √(π y) * g y z)) x
    have hLg : ((-L) *ᵥ (fun z ↦ √(π y) * g y z)) x = √(π y) * e_target y x := by
      have hsm : (fun z ↦ √(π y) * g y z) = √(π y) • g y := by rfl
      rw [hsm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, congrFun (hg_eq y) x]
    rw [hLg] at hm; simpa [Matrix.toLpLin_apply, u_vec, v_vec] using hm
  have hinner_b : ∀ j (y : X),
      ⟪b j, v_vec y⟫ = (genMeanZeroEigenvalues hπ_pos hL j)⁻¹ * ⟪b j, u_vec y⟫ := fun j y ↦ by
    have h1 : genMeanZeroEigenvalues hπ_pos hL j * ⟪b j, v_vec y⟫ = ⟪b j, u_vec y⟫ := by
      calc genMeanZeroEigenvalues hπ_pos hL j * ⟪b j, v_vec y⟫
          = ⟪genMeanZeroEigenvalues hπ_pos hL j • b j, v_vec y⟫ := by
              rw [inner_smul_left, conj_trivial]
        _ = ⟪symmNegGeneratorRestrict hπ_pos hL (b j), v_vec y⟫ := by
              rw [apply_genMeanZeroEigenvectorBasis]
        _ = ⟪b j, symmNegGeneratorRestrict hπ_pos hL (v_vec y)⟫ :=
              isSymmetric_symmNegGeneratorRestrict hπ_pos hL (b j) (v_vec y)
        _ = ⟪b j, u_vec y⟫ := by rw [hS_act]
    exact (eq_inv_mul_iff_mul_eq₀ (genMeanZeroEigenvalues_pos hπ hπ_pos hL hgap j).ne').mpr h1
  have hgyy : ∀ y : X, π y * g y y = ⟪u_vec y, v_vec y⟫ := fun y ↦ by
    symm; change ⟪(u_vec y : EuclideanSpace ℝ X), (v_vec y : EuclideanSpace ℝ X)⟫ = _
    rw [← l2Inner_eq_inner_mul_sqrt hπ.nonneg, l2Inner_def]
    have h1 : ∀ x : X, π x * ((√(π y) * e_target y x) * (√(π y) * g y x)) =
        (if x = y then π y * g y y else 0) - π x * (π y * g y x) := fun x ↦ by
      have hsq : √(π y) * √(π y) = π y := Real.mul_self_sqrt (hπ.nonneg y)
      by_cases hxy : x = y
      · subst hxy; simp only [e_target, ↓reduceIte, one_div]
        calc π x * (√(π x) * ((π x)⁻¹ - 1) * (√(π x) * g x x))
            = π x * ((√(π x) * √(π x)) * g x x * ((π x)⁻¹ - 1)) := by ring
          _ = π x * (π x * g x x * ((π x)⁻¹ - 1)) := by rw [hsq]
          _ = π x * g x x - π x * (π x * g x x) := by field_simp [(hπ_pos x).ne']
      · simp only [e_target, hxy, ↓reduceIte, zero_sub]
        have hstep : π x * (√(π y) * (-1) * (√(π y) * g y x)) = -(π x * (π y * g y x)) := by
          calc π x * (√(π y) * (-1) * (√(π y) * g y x))
              = -(π x * (√(π y) * √(π y)) * g y x) := by ring
            _ = -(π x * (π y * g y x)) := by rw [hsq]; ring
        linarith
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ x : X, π x * (π y * g y x) = 0 := by
      calc ∑ x : X, π x * (π y * g y x) = π y * ∑ x : X, π x * g y x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hg_mean y, mul_zero]
    rw [h2, sub_zero]
  have hsum_u : ∀ j, ∑ y : X, ⟪b j, u_vec y⟫ ^ 2 = 1 := fun j ↦ by
    let φ : X → ℝ := fun y ↦ (b j : EuclideanSpace ℝ X) y
    have hinner_eval : ∀ y : X, ⟪b j, u_vec y⟫ = φ y := fun y ↦ by
      change ⟪(b j : EuclideanSpace ℝ X), (u_vec y : EuclideanSpace ℝ X)⟫ = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [star_trivial, u_vec]
      have hterm : ∀ x : X, (√(π x) * (√(π y) * e_target y x)) * φ x =
          (if x = y then φ y else 0) - √(π y) * (√(π x) * φ x) := fun x ↦ by
        by_cases hxy : x = y
        · subst hxy; have hsq : √(π x) * √(π x) = π x := Real.mul_self_sqrt (hπ.nonneg x)
          simp only [e_target, ↓reduceIte, one_div]
          calc (√(π x) * (√(π x) * ((π x)⁻¹ - 1))) * φ x
              = (√(π x) * √(π x)) * φ x * (π x)⁻¹ - √(π x) * (√(π x) * φ x) := by ring
            _ = π x * φ x * (π x)⁻¹ - √(π x) * (√(π x) * φ x) := by rw [hsq]
            _ = φ x - √(π x) * (√(π x) * φ x) := by field_simp [(hπ_pos x).ne']
        · simp [e_target, hxy]; ring
      have hzero : ∑ x : X, √(π x) * φ x = 0 := by
        simpa [φ] using mem_meanZeroSubmodule_iff_sum.mp (b j).2
      change ∑ x : X, (√(π x) * (√(π y) * e_target y x)) * φ x = φ y
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp [← Finset.mul_sum, hzero]
    simp_rw [hinner_eval]
    have hnormsq : ‖(b j : EuclideanSpace ℝ X)‖ ^ 2 = 1 := by
      have hb : ‖(b j : EuclideanSpace ℝ X)‖ = 1 := b.orthonormal.norm_eq_one j; rw [hb, one_pow]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      at hnormsq
    simpa [φ, sq] using hnormsq
  rw [havg_eq]; simp_rw [hgyy]
  have hparseval : ∀ y : X,
      ⟪u_vec y, v_vec y⟫ = ∑ j, ⟪b j, u_vec y⟫ * ⟪b j, v_vec y⟫ := fun y ↦ by
    conv_lhs => rw [(b.sum_repr' (u_vec y)).symm]
    rw [sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_left, conj_trivial]
  simp_rw [hparseval, hinner_b]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ∑ y : X, ⟪b j, u_vec y⟫ *
        ((genMeanZeroEigenvalues hπ_pos hL j)⁻¹ * ⟪b j, u_vec y⟫)
      = (genMeanZeroEigenvalues hπ_pos hL j)⁻¹ * ∑ y : X, ⟪b j, u_vec y⟫ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (genMeanZeroEigenvalues hπ_pos hL j)⁻¹ := by rw [hsum_u j, mul_one]

end PoissonAndEigentime

end MatrixBlock3

end Papers.arxiv_2303_03650

end

