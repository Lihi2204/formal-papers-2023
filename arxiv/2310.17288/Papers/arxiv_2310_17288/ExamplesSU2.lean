module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duván Cardona, André Pedroso Kowacs,
   "Global hypoellipticity of $G$-invariant operators on homogeneous vector bundles",
   arXiv:2310.17288, https://arxiv.org/abs/2310.17288. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SU2.FrobeniusSchur
public import Mathlib.Analysis.PSeries
public import Papers.arxiv_2310_17288.CompactLieGroup
public import Papers.arxiv_2310_17288.HomogeneousHypoellipticity

/-!
# Concrete $SU(2)$ and $\mathbb{S}^2$ Examples (Examples 3.2 and 3.5) and Erratum Analysis

This module formalizes the concrete $SU(2)$ and $\mathbb{S}^2 = SU(2)/\mathbb{T}^1$ examples of
Section 3.1 (`\label{Main:results}`, `main.tex:781-798, 893-930`) together with the
counterexample and row-restricted bundle symbol unification documented in
`README.md#formalization-notes`, from
Duván Cardona and André Pedroso Kowacs, *Global hypoellipticity of $G$-invariant operators on
homogeneous vector bundles* (`arXiv:2310.17288v1`):

1. **Concrete $SU(2)$ spectral data and Weyl counting formula (`main.tex:459-460, 781-788`)**:
   On the canonical unitary irreducible skeleton
   `TauCeti.SU2.su2IrrepModel : ℕ → TauCeti.IrrepModel ℂ TauCeti.SU2` (where $n = 2\ell \in
   \mathbb{N}$ parametrizes spin $\ell = n/2 \in \frac{1}{2}\mathbb{N}_0$ of dimension
   $d_n = n + 1 = 2\ell + 1$), the Casimir eigenvalue `su2Eigenvalue n = n * (n + 2)` yields
   Japanese bracket $\langle n \rangle = n + 1 = 2\ell + 1$ (`spectralBracket_su2Eigenvalue`) and
   satisfies the Weyl counting equivalence
   $\sum_{n=0}^\infty d_n^2 \langle n \rangle^{-2t} < \infty \iff t > 3/2 = \dim(SU(2))/2$
   (`hasWeylCountingBound_su2`).
2. **Example 3.2 (`main.tex:781-798`): perturbed neutral operator $D = \partial_0 + c$ on
   $SU(2)$**:
   With diagonal symbol $\sigma_{\partial_0 + c}(\ell)_{i j} = (c + i) \delta_{i j}$ for
   $i \in \{-\ell, -\ell + 1, \dots, \ell\}$ (`su2PerturbedNeutralDiag`,
   `su2PerturbedNeutralSymbol`), if $c \in \frac{1}{2}\mathbb{Z}$ (`IsHalfInt c`) then
   $\lambda_{\min}[\sigma_{\partial_0 + c}(\ell)] = 0$ for infinitely many $\ell \in
   \frac{1}{2}\mathbb{N}_0$ (`infinite_smallestSingularValue_eq_zero_of_isHalfInt`) and
   $\partial_0 + c$ is not globally hypoelliptic
   (`not_isGloballyHypoellipticG_su2PerturbedNeutral_of_isHalfInt`); if
   $c \notin \frac{1}{2}\mathbb{Z}$ then $|\sigma_{\partial_0 + c}(\ell)_{j j}| \ge \varepsilon > 0$
   uniformly (`exists_pos_lower_bound_su2PerturbedNeutral_of_not_isHalfInt`) and $\partial_0 + c$
   is globally hypoelliptic (`isGloballyHypoellipticG_su2PerturbedNeutral_of_not_isHalfInt`,
   `isGloballyHypoellipticG_su2PerturbedNeutral_iff`).
3. **Example 3.5 (`main.tex:893-930`): homogeneous space $\mathbb{S}^2 = SU(2)/\mathbb{T}^1$ and
   sphere Laplacian $\Delta_{\mathbb{S}^2}$**:
   With active dual $\widehat{\mathbb{S}^2} = \{n = 2\ell \mid \ell \in \mathbb{N}_0\}$
   (`sphereActiveDual`) and $d_\xi^K = 1$ (`sphereKInvariantDim`), Corollary 3.1 reduces to the
   Euclidean norm of the $K$-invariant column (`smallestSingularValue_middleColMatrix`,
   `smallestSingularValue_upperLeftBlock_one`, `isGloballyHypoellipticSphere_iff`), and the sphere
   Laplacian $\Delta_{\mathbb{S}^2}$ with symbol entry $\ell^2 + \ell \ge 1 + \ell$ for $\ell \ne 0$
   (`sphereLaplacianEigenvalue`, `sphereLaplacian_lower_bound`) is globally hypoelliptic on
   $\mathbb{S}^2$ (`isGloballyHypoellipticHomogeneous_sphereLaplacian`).
4. **Unrestricted-minimum counterexample to Theorem 3.2 on $\mathbb{S}^2$ and row-restricted
   unification (`README.md#formalization-notes`)**:
   For the trivial line bundle over $\mathbb{S}^2 = SU(2)/\mathbb{T}^1$, the unrestricted fiberwise
   minimum $m_\xi(\Delta_{\mathbb{S}^2})$ of equation (3.6) vanishes for all $\ell \ge 1$
   (`bundleSymbolMin_sphereLaplacian_eq_zero`, `theorem_3_2_unrestricted_min_counterexample`),
   whereas restricting the test-vector domain to the $K$-invariant block
   (`restrictedBundleSymbolMin`, and more generally `subspaceBundleSymbolMin` in
   `HomogeneousHypoellipticity.lean`) recovers
   $\lambda_{\min}[[\sigma_{\tilde{D}}(\xi)]_{d_\xi \times d_\xi^K}]$ when $d_\tau = d_\omega = 1$
   (`restrictedBundleSymbolMin_one_eq_upperLeftBlock`).
-/

public section

noncomputable section

open Filter Finset Matrix
open scoped BigOperators ComplexOrder InnerProductSpace Topology

namespace Papers.arxiv_2310_17288

/-! ### 1. Concrete $SU(2)$ Spectral Data and Weyl Counting Formula -/

section SU2SpectralData

/-- Casimir eigenvalue parameter $\nu_n = n(n + 2) = 4\ell(\ell + 1)$ for the $n$-th irreducible
unitary representation `TauCeti.SU2.su2IrrepModel n` of $SU(2)$ (where $n = 2\ell \in \mathbb{N}$
parametrizes spin $\ell = n/2 \in \frac{1}{2}\mathbb{N}_0$ of dimension $n + 1 = 2\ell + 1$), so
that $\langle n \rangle = \sqrt{1 + \nu_n} = n + 1 = 2\ell + 1$ (`main.tex:459-460, 782`). -/
def su2Eigenvalue (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 2)

/-- Definitional expansion of `su2Eigenvalue`. -/
theorem su2Eigenvalue_def (n : ℕ) :
    su2Eigenvalue n = (n : ℝ) * ((n : ℝ) + 2) := by
  rfl

/-- Nonnegativity of `su2Eigenvalue n`. -/
theorem su2Eigenvalue_nonneg (n : ℕ) : 0 ≤ su2Eigenvalue n := by
  rw [su2Eigenvalue_def]
  positivity

/-- The spectral Japanese bracket $\langle n \rangle = \sqrt{1 + \nu_n}$ of `su2Eigenvalue` equals
$n + 1 = d_n$ (`main.tex:459-460`). -/
theorem spectralBracket_su2Eigenvalue (n : ℕ) :
    TauCeti.spectralBracket su2Eigenvalue n = (n : ℝ) + 1 := by
  rw [TauCeti.spectralBracket_apply, su2Eigenvalue_def]
  have hsq : 1 + (n : ℝ) * ((n : ℝ) + 2) = ((n : ℝ) + 1) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- **Weyl eigenvalue counting convergence on $SU(2)$** (`main.tex:460` with $\dim(SU(2)) = 3$):
$$\sum_{n=0}^\infty d_n^2 \langle n \rangle^{-2t} = \sum_{n=0}^\infty (n + 1)^{2 - 2t} < \infty
  \iff t > \frac{3}{2}.$$ -/
theorem hasWeylCountingBound_su2 :
    HasWeylCountingBound TauCeti.SU2.su2IrrepModel su2Eigenvalue 3 := by
  rw [hasWeylCountingBound_iff]
  intro t
  have hcongr :
      (fun n : ℕ ↦
          ((TauCeti.SU2.su2IrrepModel n).dim : ℝ) ^ 2 *
            TauCeti.spectralBracket su2Eigenvalue n ^ (-2 * t)) =
        fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (2 - 2 * t) := by
    ext n
    rw [TauCeti.SU2.su2IrrepModel_dim, spectralBracket_su2Eigenvalue, Nat.cast_add, Nat.cast_one]
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_add hpos]
    congr 1
    ring
  rw [hcongr,
    summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (2 - 2 * t)) 1,
    Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

end SU2SpectralData

/-! ### 2. Example 3.2: Perturbed Neutral Operator $D = \partial_0 + c$ on $SU(2)$ -/

section Example3_2

/-- Diagonal entries $c + i = c + \frac{2j - n}{2}$ (where $i = -\ell + j \in
\{-\ell, -\ell + 1, \dots, \ell\}$ for spin $\ell = n/2$ and $0 \le j \le n = 2\ell$) of the
symbol of the perturbed neutral operator $D = \partial_0 + c$ on $SU(2)$ (`main.tex:786-788`). -/
def su2PerturbedNeutralDiag (c : ℂ) (n : ℕ)
    (j : Fin (TauCeti.SU2.su2IrrepModel n).dim) : ℂ :=
  c + ((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) / 2

/-- Pointwise evaluation of `su2PerturbedNeutralDiag`. -/
@[simp, grind =]
theorem su2PerturbedNeutralDiag_apply (c : ℂ) (n : ℕ)
    (j : Fin (TauCeti.SU2.su2IrrepModel n).dim) :
    su2PerturbedNeutralDiag c n j = c + ((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) / 2 := by
  rfl

/-- Diagonal matrix symbol $\sigma_{\partial_0 + c}(n) = \mathrm{diag}(c - \ell, c - \ell + 1,
\dots, c + \ell)$ of $D = \partial_0 + c$ on $SU(2)$ (`main.tex:786`). -/
def su2PerturbedNeutralSymbol (c : ℂ) (n : ℕ) :
    Matrix (Fin (TauCeti.SU2.su2IrrepModel n).dim) (Fin (TauCeti.SU2.su2IrrepModel n).dim) ℂ :=
  Matrix.diagonal (su2PerturbedNeutralDiag c n)

/-- Definitional expansion of `su2PerturbedNeutralSymbol`. -/
theorem su2PerturbedNeutralSymbol_def (c : ℂ) (n : ℕ) :
    su2PerturbedNeutralSymbol c n = Matrix.diagonal (su2PerturbedNeutralDiag c n) := by
  rfl

/-- Membership of $c \in \mathbb{C}$ in the half-integer lattice $\frac{1}{2}\mathbb{Z}$
(`main.tex:789`). -/
def IsHalfInt (c : ℂ) : Prop :=
  ∃ m : ℤ, c = (m : ℂ) / 2

/-- Unfolding of `IsHalfInt`. -/
@[simp, grind =]
theorem isHalfInt_iff (c : ℂ) :
    IsHalfInt c ↔ ∃ m : ℤ, c = (m : ℂ) / 2 :=
  Iff.rfl

/-- **Example 3.2 (infinitely many zero singular values when $c \in \frac{1}{2}\mathbb{Z}$)**
(`main.tex:789-793`): if $c \in \frac{1}{2}\mathbb{Z}$, then
$\lambda_{\min}[\sigma_{\partial_0 + c}(n)] = 0$ for infinitely many $n \in \mathbb{N}$
(corresponding to $\ell = n/2 \in \frac{1}{2}\mathbb{N}_0$). -/
theorem infinite_smallestSingularValue_eq_zero_of_isHalfInt {c : ℂ} (hc : IsHalfInt c) :
    {n : ℕ | smallestSingularValue (su2PerturbedNeutralSymbol c n) = 0}.Infinite := by
  rcases hc with ⟨m, rfl⟩
  let f : ℕ → ℕ := fun k ↦ m.natAbs + 2 * k
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    dsimp [f] at h
    omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun k ↦ ?_
  dsimp [f]
  let j_val : ℕ := if 0 ≤ m then k else m.natAbs + k
  have hj_lt : j_val < (TauCeti.SU2.su2IrrepModel (m.natAbs + 2 * k)).dim := by
    rw [TauCeti.SU2.su2IrrepModel_dim]
    dsimp [j_val]
    split_ifs <;> omega
  let j : Fin (TauCeti.SU2.su2IrrepModel (m.natAbs + 2 * k)).dim := ⟨j_val, hj_lt⟩
  have hint : 2 * (j : ℤ) - ((m.natAbs + 2 * k : ℕ) : ℤ) = -m := by
    change 2 * (j_val : ℤ) - ((m.natAbs + 2 * k : ℕ) : ℤ) = -m
    dsimp [j_val]
    split_ifs with hm <;> omega
  have hdiag : su2PerturbedNeutralDiag ((m : ℂ) / 2) (m.natAbs + 2 * k) j = 0 := by
    rw [su2PerturbedNeutralDiag_apply, hint]
    push_cast
    ring
  rw [su2PerturbedNeutralSymbol_def]
  exact smallestSingularValue_diagonal_eq_zero_of_eq_zero _ j hdiag

/-- **Example 3.2 (failure of global hypoellipticity when $c \in \frac{1}{2}\mathbb{Z}$)**
(`main.tex:789-793`): if $c \in \frac{1}{2}\mathbb{Z}$, then $D = \partial_0 + c$ is not globally
hypoelliptic on $SU(2)$. -/
theorem not_isGloballyHypoellipticG_su2PerturbedNeutral_of_isHalfInt {c : ℂ} (hc : IsHalfInt c) :
    ¬ IsGloballyHypoellipticG TauCeti.SU2.su2IrrepModel su2Eigenvalue
        (su2PerturbedNeutralSymbol c) := by
  intro hgh
  rw [isGloballyHypoellipticG_iff TauCeti.SU2.su2IrrepModel su2Eigenvalue 3
    (su2PerturbedNeutralSymbol c) su2Eigenvalue_nonneg hasWeylCountingBound_su2] at hgh
  rcases hgh with ⟨C, hC, k, hev⟩
  have hfin :
      {n : ℕ |
        ¬ C * TauCeti.spectralBracket su2Eigenvalue n ^ k ≤
          smallestSingularValue (su2PerturbedNeutralSymbol c n)}.Finite :=
    Filter.eventually_cofinite.mp hev
  have hsub :
      {n : ℕ | smallestSingularValue (su2PerturbedNeutralSymbol c n) = 0} ⊆
        {n : ℕ |
          ¬ C * TauCeti.spectralBracket su2Eigenvalue n ^ k ≤
            smallestSingularValue (su2PerturbedNeutralSymbol c n)} := by
    intro n hn hle
    rw [Set.mem_ofPred_eq] at hn
    rw [hn] at hle
    have hpos : 0 < C * TauCeti.spectralBracket su2Eigenvalue n ^ k :=
      mul_pos hC (Real.rpow_pos_of_pos (TauCeti.spectralBracket_pos (su2Eigenvalue_nonneg n)) k)
    linarith
  exact infinite_smallestSingularValue_eq_zero_of_isHalfInt hc (hfin.subset hsub)

/-- **Example 3.2 (uniform positive lower bound when $c \notin \frac{1}{2}\mathbb{Z}$)**
(`main.tex:793-796`): if $c \notin \frac{1}{2}\mathbb{Z}$, there exists $\varepsilon > 0$ such
that $|\sigma_{\partial_0 + c}(n)_{j j}| \ge \varepsilon$ for all $n \in \mathbb{N}$ and
$1 \le j \le d_n$. -/
theorem exists_pos_lower_bound_su2PerturbedNeutral_of_not_isHalfInt {c : ℂ}
    (hc : ¬ IsHalfInt c) :
    ∃ ε > (0 : ℝ), ∀ (n : ℕ) (j : Fin (TauCeti.SU2.su2IrrepModel n).dim),
      ε ≤ ‖su2PerturbedNeutralDiag c n j‖ := by
  have hne : ∀ m : ℤ, 2 * c + (m : ℂ) ≠ 0 := by
    intro m hm
    apply hc
    refine ⟨-m, ?_⟩
    push_cast
    linear_combination hm / 2
  let m₀ : ℤ := ⌊-(2 * c).re⌋
  let δ : ℝ := min 1 (min ‖2 * c + (m₀ : ℂ)‖ ‖2 * c + ((m₀ + 1 : ℤ) : ℂ)‖)
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one
      (lt_min (norm_pos_iff.mpr (hne m₀)) (norm_pos_iff.mpr (hne (m₀ + 1))))
  refine ⟨δ / 2, half_pos hδ_pos, fun n j ↦ ?_⟩
  let m : ℤ := 2 * (j : ℤ) - (n : ℤ)
  have hrew : su2PerturbedNeutralDiag c n j = (2 * c + (m : ℂ)) / 2 := by
    rw [su2PerturbedNeutralDiag_apply]
    dsimp [m]
    ring
  rw [hrew, norm_div, Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  by_cases hm0 : m = m₀
  · rw [hm0]
    exact (min_le_right 1 _).trans (min_le_left _ _)
  · by_cases hm1 : m = m₀ + 1
    · rw [hm1]
      exact (min_le_right 1 _).trans (min_le_right _ _)
    · have hfloor_le : (m₀ : ℝ) ≤ -(2 * c).re := Int.floor_le (-(2 * c).re)
      have hlt_floor : -(2 * c).re < (m₀ : ℝ) + 1 := Int.lt_floor_add_one (-(2 * c).re)
      have hre_ge_one : 1 ≤ |(2 * c + (m : ℂ)).re| := by
        rw [Complex.add_re, Complex.intCast_re]
        rcases lt_or_gt_of_ne hm0 with hlt | hgt
        · have hm_le : m ≤ m₀ - 1 := by omega
          have hm_le_real : (m : ℝ) ≤ (m₀ : ℝ) - 1 := by exact_mod_cast hm_le
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hm_ge : m₀ + 2 ≤ m := by omega
          have hm_ge_real : (m₀ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_ge
          rw [abs_of_nonneg (by linarith)]
          linarith
      exact (min_le_left 1 _).trans
        (hre_ge_one.trans (Complex.abs_re_le_norm (2 * c + (m : ℂ))))

/-- **Example 3.2 (global hypoellipticity when $c \notin \frac{1}{2}\mathbb{Z}$)**
(`main.tex:796-798`): if $c \notin \frac{1}{2}\mathbb{Z}$, then $D = \partial_0 + c$ is globally
hypoelliptic on $SU(2)$. -/
theorem isGloballyHypoellipticG_su2PerturbedNeutral_of_not_isHalfInt {c : ℂ}
    (hc : ¬ IsHalfInt c) :
    IsGloballyHypoellipticG TauCeti.SU2.su2IrrepModel su2Eigenvalue
      (su2PerturbedNeutralSymbol c) := by
  obtain ⟨ε, hε, hbound⟩ := exists_pos_lower_bound_su2PerturbedNeutral_of_not_isHalfInt hc
  have hdiag :
      su2PerturbedNeutralSymbol c = fun n ↦ Matrix.diagonal (su2PerturbedNeutralDiag c n) := by
    ext n i j
    rfl
  rw [hdiag, isGloballyHypoellipticG_diagonal_iff TauCeti.SU2.su2IrrepModel su2Eigenvalue 3
    (su2PerturbedNeutralDiag c) su2Eigenvalue_nonneg hasWeylCountingBound_su2]
  refine ⟨ε, hε, 0, Filter.Eventually.of_forall fun n j ↦ ?_⟩
  rw [Real.rpow_zero, mul_one]
  exact hbound n j

/-- **Example 3.2 (complete characterization)** (`main.tex:781-798`): the perturbed neutral
operator $D = \partial_0 + c$ on $SU(2)$ is globally hypoelliptic if and only if
$c \notin \frac{1}{2}\mathbb{Z}$. -/
theorem isGloballyHypoellipticG_su2PerturbedNeutral_iff (c : ℂ) :
    IsGloballyHypoellipticG TauCeti.SU2.su2IrrepModel su2Eigenvalue
      (su2PerturbedNeutralSymbol c) ↔ ¬ IsHalfInt c :=
  ⟨fun hgh hc ↦ not_isGloballyHypoellipticG_su2PerturbedNeutral_of_isHalfInt hc hgh,
    isGloballyHypoellipticG_su2PerturbedNeutral_of_not_isHalfInt⟩

end Example3_2

/-! ### 3. Example 3.5: Homogeneous Space $\mathbb{S}^2 = SU(2)/\mathbb{T}^1$ -/

section Example3_5

/-- Active representation set $\widehat{\mathbb{S}^2} = \{n \in \mathbb{N} \mid \mathrm{Even}\;n\}
\cong \mathbb{N}_0$ of the homogeneous space $\mathbb{S}^2 = SU(2)/\mathbb{T}^1$ inside
$\widehat{SU(2)} \cong \mathbb{N}$ (parametrizing integer spins $\ell = n/2 \in \mathbb{N}_0$ of
dimension $2\ell + 1$, `main.tex:901`). -/
def sphereActiveDual : Set ℕ :=
  {n : ℕ | Even n}

/-- Membership in `sphereActiveDual`. -/
@[simp, grind =]
theorem mem_sphereActiveDual_iff (n : ℕ) :
    n ∈ sphereActiveDual ↔ Even n :=
  Iff.rfl

/-- Multiplicity $d_\xi^K = 1$ of the $\mathbb{T}^1$-invariant subspace in each integer-spin
representation of $SU(2)$ (`main.tex:901`). -/
def sphereKInvariantDim (_n : ℕ) : ℕ :=
  1

/-- Evaluation of `sphereKInvariantDim`. -/
@[simp, grind =]
theorem sphereKInvariantDim_apply (n : ℕ) :
    sphereKInvariantDim n = 1 := by
  rfl

/-- Extraction of the middle column (index $\ell$, corresponding to magnetic weight $0 \in
\{-\ell, \dots, \ell\}$) of a $(2\ell + 1) \times (2\ell + 1)$ matrix (`main.tex:908`). -/
def middleColMatrix {ℓ : ℕ} (A : Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℂ) :
    Matrix (Fin (2 * ℓ + 1)) (Fin 1) ℂ :=
  fun i _ ↦ A i ⟨ℓ, by omega⟩

/-- Entrywise evaluation of `middleColMatrix`. -/
@[simp, grind =]
theorem middleColMatrix_apply {ℓ : ℕ} (A : Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℂ)
    (i : Fin (2 * ℓ + 1)) (j : Fin 1) :
    middleColMatrix A i j = A i ⟨ℓ, by omega⟩ := by
  rfl

/-- **Example 3.5 (middle-column singular value identity)** (`main.tex:908`):
$$\lambda_{\min}[\text{middle column of } A] = \sqrt{\sum_{i} |A_{i, \ell}|^2}.$$ -/
theorem smallestSingularValue_middleColMatrix {ℓ : ℕ}
    (A : Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℂ) :
    smallestSingularValue (middleColMatrix A) =
      Real.sqrt (∑ i : Fin (2 * ℓ + 1), ‖A i ⟨ℓ, by omega⟩‖ ^ 2) :=
  smallestSingularValue_singleCol_eq_sqrt_sum (middleColMatrix A)

/-- For any square matrix $A \in \mathbb{C}^{d \times d}$ with $d > 0$ and $d_\xi^K = 1$ (under the
basis convention of Section 2.0.5 and Corollary 3.1 placing the $K$-invariant vector first at index
`0`, `main.tex:570`), $\lambda_{\min}[[A]_{d \times 1}] = \sqrt{\sum_{i=1}^d |A_{i, 0}|^2}$. -/
theorem smallestSingularValue_upperLeftBlock_one {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℂ) :
    smallestSingularValue (upperLeftBlock 1 A) =
      Real.sqrt (∑ i : Fin d, ‖A i ⟨0, NeZero.pos d⟩‖ ^ 2) := by
  have hd : 0 < d := NeZero.pos d
  let j₀ : Fin (min d 1) := ⟨0, lt_min hd Nat.one_pos⟩
  have hj_uniq : ∀ j : Fin (min d 1), j = j₀ := by
    intro j
    ext
    have hj_lt : (j : ℕ) < 1 := lt_of_lt_of_le j.2 (min_le_right d 1)
    omega
  have : Nonempty (Fin (min d 1)) := ⟨j₀⟩
  let e0 : EuclideanSpace ℂ (Fin (min d 1)) := EuclideanSpace.single j₀ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hnorm_e0 :
      ‖(upperLeftBlock 1 A).toEuclideanLin e0‖ =
        Real.sqrt (∑ i : Fin d, ‖A i ⟨0, hd⟩‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg ((upperLeftBlock 1 A).toEuclideanLin e0)),
      EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toLpLin_apply, e0, upperLeftBlock_apply, j₀]
  apply le_antisymm
  · rw [← hnorm_e0]
    exact smallestSingularValue_le_of_unit (upperLeftBlock 1 A) he0
  · rw [le_smallestSingularValue_iff]
    intro v
    have hv_eq : v = v.ofLp j₀ • e0 := by
      ext j
      rw [hj_uniq j]
      simp [e0]
    have hv_norm : ‖v‖ = ‖v.ofLp j₀‖ := by
      calc ‖v‖ = ‖v.ofLp j₀ • e0‖ := congrArg norm hv_eq
        _ = ‖v.ofLp j₀‖ := by rw [norm_smul, he0, mul_one]
    have hAv_norm :
        ‖(upperLeftBlock 1 A).toEuclideanLin v‖ =
          ‖v.ofLp j₀‖ * Real.sqrt (∑ i : Fin d, ‖A i ⟨0, hd⟩‖ ^ 2) := by
      calc ‖(upperLeftBlock 1 A).toEuclideanLin v‖
          = ‖(upperLeftBlock 1 A).toEuclideanLin (v.ofLp j₀ • e0)‖ := by rw [← hv_eq]
        _ = ‖v.ofLp j₀‖ * Real.sqrt (∑ i : Fin d, ‖A i ⟨0, hd⟩‖ ^ 2) := by
          rw [map_smul, norm_smul, hnorm_e0]
    rw [hv_norm, hAv_norm, mul_comm]

private lemma eventually_cofinite_even_iff {P : ℕ → Prop} :
    (∀ᶠ n : ℕ in Filter.cofinite, n ∈ sphereActiveDual → P n) ↔
      ∀ᶠ ℓ : ℕ in Filter.cofinite, P (2 * ℓ) := by
  rw [Filter.eventually_cofinite, Filter.eventually_cofinite]
  constructor
  · intro hfin
    have hpre : ((fun ℓ : ℕ ↦ 2 * ℓ) ⁻¹' {n : ℕ | ¬ (n ∈ sphereActiveDual → P n)}).Finite :=
      hfin.preimage fun _ _ _ _ h ↦ Nat.mul_left_cancel two_pos h
    refine hpre.subset fun ℓ hℓ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_sphereActiveDual_iff]
    exact fun h ↦ hℓ (h (even_two_mul ℓ))
  · intro hfin
    refine (hfin.image fun ℓ : ℕ ↦ 2 * ℓ).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, mem_sphereActiveDual_iff, not_imp] at hn
    rcases hn.1 with ⟨ℓ, rfl⟩
    exact ⟨ℓ, by simpa [two_mul] using hn.2, by ring⟩

private lemma rpow_two_mul_add_one_ge (k : ℝ) (ℓ : ℕ) :
    min 1 ((2 : ℝ) ^ k) * (1 + (ℓ : ℝ)) ^ k ≤ (2 * (ℓ : ℝ) + 1) ^ k := by
  have h1 : 0 < 1 + (ℓ : ℝ) := by positivity
  have h2 : 1 + (ℓ : ℝ) ≤ 2 * (ℓ : ℝ) + 1 := by linarith
  have h3 : 2 * (ℓ : ℝ) + 1 ≤ 2 * (1 + (ℓ : ℝ)) := by linarith
  by_cases hk : 0 ≤ k
  · calc
      min 1 ((2 : ℝ) ^ k) * (1 + (ℓ : ℝ)) ^ k
        ≤ 1 * (1 + (ℓ : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right (min_le_left 1 _) (Real.rpow_nonneg (le_of_lt h1) k)
      _ = (1 + (ℓ : ℝ)) ^ k := one_mul _
      _ ≤ (2 * (ℓ : ℝ) + 1) ^ k := Real.rpow_le_rpow (le_of_lt h1) h2 hk
  · push Not at hk
    calc
      min 1 ((2 : ℝ) ^ k) * (1 + (ℓ : ℝ)) ^ k
        ≤ (2 : ℝ) ^ k * (1 + (ℓ : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right (min_le_right 1 _) (Real.rpow_nonneg (le_of_lt h1) k)
      _ = (2 * (1 + (ℓ : ℝ))) ^ k := (Real.mul_rpow zero_le_two (le_of_lt h1)).symm
      _ ≤ (2 * (ℓ : ℝ) + 1) ^ k :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h3 (le_of_lt hk)

private lemma rpow_one_add_ge (k : ℝ) (ℓ : ℕ) :
    min 1 ((2 : ℝ) ^ (-k)) * (2 * (ℓ : ℝ) + 1) ^ k ≤ (1 + (ℓ : ℝ)) ^ k := by
  have h1 : 0 < 1 + (ℓ : ℝ) := by positivity
  have h2 : 1 + (ℓ : ℝ) ≤ 2 * (ℓ : ℝ) + 1 := by linarith
  have h3 : 2 * (ℓ : ℝ) + 1 ≤ 2 * (1 + (ℓ : ℝ)) := by linarith
  by_cases hk : 0 ≤ k
  · have hinv : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    calc
      min 1 ((2 : ℝ) ^ (-k)) * (2 * (ℓ : ℝ) + 1) ^ k
        ≤ (2 : ℝ) ^ (-k) * (2 * (ℓ : ℝ) + 1) ^ k :=
          mul_le_mul_of_nonneg_right (min_le_right 1 _) (Real.rpow_nonneg (by positivity) k)
      _ ≤ (2 : ℝ) ^ (-k) * (2 * (1 + (ℓ : ℝ))) ^ k :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h3 hk)
            (Real.rpow_nonneg zero_le_two _)
      _ = ((2 : ℝ) ^ (-k) * (2 : ℝ) ^ k) * (1 + (ℓ : ℝ)) ^ k := by
          rw [Real.mul_rpow zero_le_two (le_of_lt h1), mul_assoc]
      _ = (1 + (ℓ : ℝ)) ^ k := by rw [hinv, one_mul]
  · push Not at hk
    calc
      min 1 ((2 : ℝ) ^ (-k)) * (2 * (ℓ : ℝ) + 1) ^ k
        ≤ 1 * (2 * (ℓ : ℝ) + 1) ^ k :=
          mul_le_mul_of_nonneg_right (min_le_left 1 _) (Real.rpow_nonneg (by positivity) k)
      _ = (2 * (ℓ : ℝ) + 1) ^ k := one_mul _
      _ ≤ (1 + (ℓ : ℝ)) ^ k :=
          Real.rpow_le_rpow_of_nonpos h1 h2 (le_of_lt hk)

/-- **Example 3.5 (global hypoellipticity criterion on $\mathbb{S}^2 = SU(2)/\mathbb{T}^1$)**
(`main.tex:906-910`): a homogeneous Fourier multiplier $D$ on $\mathbb{S}^2$ with lifted symbol
$\sigma_{\tilde{D}}$ is globally hypoelliptic if and only if there exist $C > 0$ and
$k \in \mathbb{R}$ such that
$$\sqrt{\sum_{i=1}^{2\ell + 1} |\sigma_{\tilde{D}}(2\ell)_{i, 0}|^2} \ge C (1 + \ell)^k$$
for all but finitely many $\ell \in \mathbb{N}_0$. -/
theorem isGloballyHypoellipticSphere_iff
    (σ_D : ∀ n : ℕ,
      Matrix (Fin (TauCeti.SU2.su2IrrepModel n).dim) (Fin (TauCeti.SU2.su2IrrepModel n).dim) ℂ) :
    IsGloballyHypoellipticHomogeneous TauCeti.SU2.su2IrrepModel su2Eigenvalue
        sphereActiveDual sphereKInvariantDim σ_D ↔
      ∃ C > 0, ∃ k : ℝ, ∀ᶠ ℓ : ℕ in Filter.cofinite,
        C * (1 + (ℓ : ℝ)) ^ k ≤
          Real.sqrt
            (∑ i : Fin (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim,
              ‖σ_D (2 * ℓ) i ⟨0, (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim_pos⟩‖ ^ 2) := by
  rw [isGloballyHypoellipticHomogeneous_iff sphereActiveDual sphereKInvariantDim σ_D
    su2Eigenvalue_nonneg hasWeylCountingBound_su2 (fun _ _ ↦ Nat.one_pos)]
  simp_rw [eventually_cofinite_even_iff]
  constructor
  · rintro ⟨C, hC, k, hev⟩
    let c₀ : ℝ := min 1 ((2 : ℝ) ^ k)
    have hc₀ : 0 < c₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos k)
    refine ⟨C * c₀, mul_pos hC hc₀, k, ?_⟩
    filter_upwards [hev] with ℓ hℓ
    have : NeZero (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim :=
      ⟨ne_of_gt (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim_pos⟩
    rw [sphereKInvariantDim_apply, smallestSingularValue_upperLeftBlock_one,
      spectralBracket_su2Eigenvalue, Nat.cast_mul, Nat.cast_ofNat] at hℓ
    calc
      C * c₀ * (1 + (ℓ : ℝ)) ^ k
        = C * (c₀ * (1 + (ℓ : ℝ)) ^ k) := mul_assoc C c₀ _
      _ ≤ C * (2 * (ℓ : ℝ) + 1) ^ k :=
          mul_le_mul_of_nonneg_left (rpow_two_mul_add_one_ge k ℓ) (le_of_lt hC)
      _ ≤ Real.sqrt
            (∑ i : Fin (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim,
              ‖σ_D (2 * ℓ) i ⟨0, (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim_pos⟩‖ ^ 2) := hℓ
  · rintro ⟨C, hC, k, hev⟩
    let c₁ : ℝ := min 1 ((2 : ℝ) ^ (-k))
    have hc₁ : 0 < c₁ := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos (-k))
    refine ⟨C * c₁, mul_pos hC hc₁, k, ?_⟩
    filter_upwards [hev] with ℓ hℓ
    have : NeZero (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim :=
      ⟨ne_of_gt (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim_pos⟩
    rw [sphereKInvariantDim_apply, smallestSingularValue_upperLeftBlock_one,
      spectralBracket_su2Eigenvalue, Nat.cast_mul, Nat.cast_ofNat]
    calc
      C * c₁ * (2 * (ℓ : ℝ) + 1) ^ k
        = C * (c₁ * (2 * (ℓ : ℝ) + 1) ^ k) := mul_assoc C c₁ _
      _ ≤ C * (1 + (ℓ : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left (rpow_one_add_ge k ℓ) (le_of_lt hC)
      _ ≤ Real.sqrt
            (∑ i : Fin (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim,
              ‖σ_D (2 * ℓ) i ⟨0, (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim_pos⟩‖ ^ 2) := hℓ

/-- Eigenvalue $\ell^2 + \ell = \ell(\ell + 1)$ of the positive sphere Laplacian
$\Delta_{\mathbb{S}^2}$ on the $\ell$-th spherical-harmonic eigenspace (`main.tex:922, 926`). -/
def sphereLaplacianEigenvalue (ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) ^ 2 + (ℓ : ℝ)

/-- Definitional expansion of `sphereLaplacianEigenvalue`. -/
theorem sphereLaplacianEigenvalue_def (ℓ : ℕ) :
    sphereLaplacianEigenvalue ℓ = (ℓ : ℝ) ^ 2 + (ℓ : ℝ) := by
  rfl

/-- Nonnegativity of `sphereLaplacianEigenvalue ℓ`. -/
theorem sphereLaplacianEigenvalue_nonneg (ℓ : ℕ) :
    0 ≤ sphereLaplacianEigenvalue ℓ := by
  rw [sphereLaplacianEigenvalue_def]
  positivity

/-- **Example 3.5 (polynomial lower bound for $\Delta_{\mathbb{S}^2}$)** (`main.tex:926-928`):
for every $\ell \in \mathbb{N}_0$ with $\ell \ne 0$,
$\ell^2 + \ell \ge C (1 + \ell)^k$ holds with $C = k = 1$. -/
theorem sphereLaplacian_lower_bound (ℓ : ℕ) (hℓ : ℓ ≠ 0) :
    (1 : ℝ) * (1 + (ℓ : ℝ)) ^ (1 : ℝ) ≤ sphereLaplacianEigenvalue ℓ := by
  rw [sphereLaplacianEigenvalue_def, Real.rpow_one, one_mul]
  have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hℓ)
  nlinarith

/-- Matrix symbol $\sigma_{\widetilde{\Delta_{\mathbb{S}^2}}}(\ell) =
\mathrm{diag}(0, \dots, 0, \ell^2 + \ell, 0, \dots, 0) \in \mathbb{C}^{(2\ell+1) \times (2\ell+1)}$
in the Euler-angle basis indexed by $\{-\ell, \dots, 0, \dots, \ell\}$ where the $\mathbb{T}^1$-
invariant entry lies at the middle index $\ell$ (`main.tex:922`). -/
def sphereLaplacianMiddleSymbol (ℓ : ℕ) :
    Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℂ :=
  Matrix.diagonal fun j ↦ if (j : ℕ) = ℓ then ((sphereLaplacianEigenvalue ℓ : ℝ) : ℂ) else 0

/-- The smallest singular value of the middle column of `sphereLaplacianMiddleSymbol ℓ` equals
`sphereLaplacianEigenvalue ℓ = ℓ^2 + ℓ` (`main.tex:908, 922-926`). -/
@[simp, grind =]
theorem smallestSingularValue_middleColMatrix_sphereLaplacianMiddleSymbol (ℓ : ℕ) :
    smallestSingularValue (middleColMatrix (sphereLaplacianMiddleSymbol ℓ)) =
      sphereLaplacianEigenvalue ℓ := by
  rw [smallestSingularValue_middleColMatrix]
  let idx : Fin (2 * ℓ + 1) := ⟨ℓ, by omega⟩
  rw [Finset.sum_eq_single idx]
  · simp [sphereLaplacianMiddleSymbol, idx,
      Real.sqrt_sq (sphereLaplacianEigenvalue_nonneg ℓ),
      abs_of_nonneg (sphereLaplacianEigenvalue_nonneg ℓ)]
  · intro i _ hi
    have hne : i ≠ idx := hi
    simp [sphereLaplacianMiddleSymbol, idx, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ idx))

/-- Lifted symbol $\sigma_{\widetilde{\Delta_{\mathbb{S}^2}}}(n)$ on $\widehat{SU(2)}$ in the
basis convention of Section 2.0.5 and Corollary 3.1 placing the $\mathbb{T}^1$-invariant basis
vector first at index `0` (`main.tex:570, 922`). -/
def sphereLaplacianSymbol (n : ℕ) :
    Matrix (Fin (TauCeti.SU2.su2IrrepModel n).dim) (Fin (TauCeti.SU2.su2IrrepModel n).dim) ℂ :=
  Matrix.diagonal fun j ↦
    if (j : ℕ) = 0 then ((sphereLaplacianEigenvalue (n / 2) : ℝ) : ℂ) else 0

/-- Euclidean norm of the first ($K$-invariant) column of `sphereLaplacianSymbol (2 * ℓ)`. -/
@[simp]
theorem sqrt_sum_firstCol_sphereLaplacianSymbol (ℓ : ℕ) :
    Real.sqrt
        (∑ i : Fin (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim,
          ‖sphereLaplacianSymbol (2 * ℓ) i
            ⟨0, (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim_pos⟩‖ ^ 2) =
      sphereLaplacianEigenvalue ℓ := by
  let idx0 : Fin (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim :=
    ⟨0, (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim_pos⟩
  change Real.sqrt
      (∑ i : Fin (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim,
        ‖sphereLaplacianSymbol (2 * ℓ) i idx0‖ ^ 2) =
    sphereLaplacianEigenvalue ℓ
  rw [Finset.sum_eq_single idx0]
  · have hdiv : 2 * ℓ / 2 = ℓ := Nat.mul_div_right ℓ two_pos
    simp [sphereLaplacianSymbol, idx0, hdiv,
      Real.sqrt_sq (sphereLaplacianEigenvalue_nonneg ℓ),
      abs_of_nonneg (sphereLaplacianEigenvalue_nonneg ℓ)]
  · intro i _ hi
    simp [sphereLaplacianSymbol, idx0, hi]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ idx0))

/-- The smallest singular value of the upper-left $d_{2\ell} \times 1$ block of
`sphereLaplacianSymbol (2 * ℓ)` equals `sphereLaplacianEigenvalue ℓ = ℓ^2 + ℓ`. -/
@[simp, grind =]
theorem smallestSingularValue_upperLeftBlock_sphereLaplacianSymbol (ℓ : ℕ) :
    smallestSingularValue (upperLeftBlock 1 (sphereLaplacianSymbol (2 * ℓ))) =
      sphereLaplacianEigenvalue ℓ := by
  have : NeZero (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim :=
    ⟨ne_of_gt (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim_pos⟩
  rw [smallestSingularValue_upperLeftBlock_one, sqrt_sum_firstCol_sphereLaplacianSymbol]

/-- **Example 3.5 (global hypoellipticity of the sphere Laplacian $\Delta_{\mathbb{S}^2}$)**
(`main.tex:912-929`): the Laplacian $\Delta_{\mathbb{S}^2}$ on the homogeneous manifold
$\mathbb{S}^2 = SU(2)/\mathbb{T}^1$ is globally hypoelliptic. -/
theorem isGloballyHypoellipticHomogeneous_sphereLaplacian :
    IsGloballyHypoellipticHomogeneous TauCeti.SU2.su2IrrepModel su2Eigenvalue
      sphereActiveDual sphereKInvariantDim sphereLaplacianSymbol := by
  rw [isGloballyHypoellipticSphere_iff]
  refine ⟨1, zero_lt_one, 1, ?_⟩
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton 0).subset fun ℓ hℓ ↦ ?_
  by_contra hne
  apply hℓ
  rw [sqrt_sum_firstCol_sphereLaplacianSymbol]
  exact sphereLaplacian_lower_bound ℓ hne

end Example3_5

/-! ### 4. Theorem 3.2 Unrestricted-Minimum Counterexample and Row-Restricted Unification -/

section ErratumCounterexampleAndRepair

/-- For every integer spin $\ell \ge 1$ ($n = 2\ell \in \widehat{\mathbb{S}^2}$), the unrestricted
fiberwise minimum $m_{2\ell}(\Delta_{\mathbb{S}^2})$ defined in equation (3.6) (`main.tex:552`)
vanishes because $d_{2\ell} = 2\ell + 1 \ge 3 > 1 = d_{2\ell}^K$ and the lifted symbol
`sphereLaplacianSymbol (2 * ℓ)` vanishes on the $(2\ell)$-dimensional complement of the
$\mathbb{T}^1$-invariant subspace (`README.md#formalization-notes`). -/
theorem bundleSymbolMin_sphereLaplacian_eq_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    bundleSymbolMin (fun _ _ : Fin 1 ↦ sphereLaplacianSymbol) (2 * ℓ) = 0 := by
  rw [bundleSymbolMin_def]
  apply le_antisymm
  · have hlt : 1 < (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim := by
      rw [TauCeti.SU2.su2IrrepModel_dim]
      omega
    let j₁ : Fin (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim := ⟨1, hlt⟩
    let e : EuclideanSpace ℂ (Fin 1 × Fin (TauCeti.SU2.su2IrrepModel (2 * ℓ)).dim) :=
      EuclideanSpace.single (0, j₁) 1
    have he1 : ‖e‖ = 1 := by simp [e]
    have hle :=
      smallestSingularValue_le_of_unit
        (bundleSymbolBlockMatrix (fun _ _ : Fin 1 ↦ sphereLaplacianSymbol) (2 * ℓ)) he1
    have hzero :
        (bundleSymbolBlockMatrix
          (fun _ _ : Fin 1 ↦ sphereLaplacianSymbol) (2 * ℓ)).toEuclideanLin e = 0 := by
      ext ⟨r, a⟩
      rw [WithLp.ofLp_zero, Pi.zero_apply]
      have hvec :
          (bundleSymbolBlockMatrix
              (fun _ _ : Fin 1 ↦ sphereLaplacianSymbol) (2 * ℓ)).toEuclideanLin e (r, a) =
            sphereLaplacianSymbol (2 * ℓ) a j₁ := by
        simp [Matrix.toLpLin_apply, e]
      rw [hvec]
      by_cases haj : a = j₁
      · subst haj
        simp [sphereLaplacianSymbol, j₁]
      · simp [sphereLaplacianSymbol, Matrix.diagonal_apply_ne _ haj]
    simpa [hzero] using hle
  · exact smallestSingularValue_nonneg _

/-- **Genuine-carrier counterexample to the unrestricted minimum in Theorem 3.2**
(`README.md#formalization-notes`):
on the trivial homogeneous line bundle $E = F = SU(2) \times_{\mathbb{T}^1} \mathbb{C} \cong
\mathbb{S}^2 \times \mathbb{C}$ ($d_\tau = d_\omega = 1$, $d_\xi^K = 1$), the sphere Laplacian
$\Delta_{\mathbb{S}^2}$ is globally hypoelliptic on $\Gamma^\infty(E) \cong C^\infty(\mathbb{S}^2)$,
yet the unrestricted fiberwise minimum $m_\xi(\Delta_{\mathbb{S}^2})$ of equation (3.6) vanishes
for all $\xi = 2\ell \in \widehat{\mathbb{S}^2}$ with $\ell \ge 1$ and therefore cannot satisfy
$m_\xi(\Delta_{\mathbb{S}^2}) \ge C \langle \xi \rangle^k$ for all but finitely many
$\xi \in \widehat{\mathbb{S}^2}$. -/
theorem theorem_3_2_unrestricted_min_counterexample :
    IsGloballyHypoellipticHomogeneous TauCeti.SU2.su2IrrepModel su2Eigenvalue
        sphereActiveDual sphereKInvariantDim sphereLaplacianSymbol ∧
      ¬ (∃ C > 0, ∃ k : ℝ, ∀ᶠ ξ in Filter.cofinite, ξ ∈ sphereActiveDual →
          C * TauCeti.spectralBracket su2Eigenvalue ξ ^ k ≤
            bundleSymbolMin (fun _ _ : Fin 1 ↦ sphereLaplacianSymbol) ξ) := by
  refine ⟨isGloballyHypoellipticHomogeneous_sphereLaplacian, ?_⟩
  rintro ⟨C, hC, k, hev⟩
  rw [eventually_cofinite_even_iff] at hev
  have hfin :
      {ℓ : ℕ |
        ¬ C * TauCeti.spectralBracket su2Eigenvalue (2 * ℓ) ^ k ≤
          bundleSymbolMin (fun _ _ : Fin 1 ↦ sphereLaplacianSymbol) (2 * ℓ)}.Finite :=
    Filter.eventually_cofinite.mp hev
  have hinf : (Set.Ici (1 : ℕ)).Infinite := Set.Ici_infinite 1
  refine hinf (hfin.subset fun ℓ hℓ hle ↦ ?_)
  rw [Set.mem_Ici] at hℓ
  rw [bundleSymbolMin_sphereLaplacian_eq_zero hℓ] at hle
  have hpos : 0 < C * TauCeti.spectralBracket su2Eigenvalue (2 * ℓ) ^ k :=
    mul_pos hC
      (Real.rpow_pos_of_pos (TauCeti.spectralBracket_pos (su2Eigenvalue_nonneg (2 * ℓ))) k)
  linarith

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-- Row-restricted ($K$-equivariant) block matrix
$[[\sigma_D(i, r, \xi)]_{d_\xi \times d_\xi^K}]_{r, i} \in
\mathbb{C}^{(d_\omega d_\xi) \times (d_\tau \min(d_\xi, d_\xi^K))}$ restricting each $(r, i)$
block to the first $\min(d_\xi, d_\xi^K)$ columns that act on the nonzero rows of
$\widehat{\chi_\tau u}(i, \xi)$ (`main.tex:570, 580-582, 723-725`,
`README.md#formalization-notes`). -/
def restrictedBundleSymbolBlockMatrix {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (d_K : ι → ℕ)
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) :
    Matrix (Fin d_ω × Fin (models ξ).dim)
      (Fin d_τ × Fin (min (models ξ).dim (d_K ξ))) ℂ :=
  fun p q ↦ upperLeftBlock (d_K ξ) (σ_D q.1 p.1 ξ) p.2 q.2

/-- Entrywise evaluation of `restrictedBundleSymbolBlockMatrix`. -/
@[simp, grind =]
theorem restrictedBundleSymbolBlockMatrix_apply {models : ι → TauCeti.IrrepModel ℂ G}
    {d_τ d_ω : ℕ} (d_K : ι → ℕ)
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) (r : Fin d_ω) (a : Fin (models ξ).dim)
    (i : Fin d_τ) (b : Fin (min (models ξ).dim (d_K ξ))) :
    restrictedBundleSymbolBlockMatrix d_K σ_D ξ (r, a) (i, b) =
      upperLeftBlock (d_K ξ) (σ_D i r ξ) a b := by
  rfl

/-- Row-restricted ($K$-equivariant) minimum singular value $m_\xi^K(D)$ of a homogeneous bundle
operator $D$, restricting equation (3.6) to the $K$-equivariant subspace of each representation
space (`README.md#formalization-notes`). -/
def restrictedBundleSymbolMin {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (d_K : ι → ℕ)
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) : ℝ :=
  smallestSingularValue (restrictedBundleSymbolBlockMatrix d_K σ_D ξ)

/-- Definitional expansion of `restrictedBundleSymbolMin`. -/
theorem restrictedBundleSymbolMin_def {models : ι → TauCeti.IrrepModel ℂ G} {d_τ d_ω : ℕ}
    (d_K : ι → ℕ)
    (σ_D : Fin d_τ → Fin d_ω → ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (ξ : ι) :
    restrictedBundleSymbolMin d_K σ_D ξ =
      smallestSingularValue (restrictedBundleSymbolBlockMatrix d_K σ_D ξ) := by
  rfl

/-- **Unification of Theorem 3.2 and Corollary 3.1 (`README.md#formalization-notes`)**: for scalar
homogeneous bundles
($d_\tau = d_\omega = 1$), the row-restricted bundle minimum `restrictedBundleSymbolMin` coincides
with $\lambda_{\min}[[\sigma_{\tilde{D}}(\xi)]_{d_\xi \times d_\xi^K}]$ from Corollary 3.1
(equation (3.9), `main.tex:580-582`). -/
theorem restrictedBundleSymbolMin_one_eq_upperLeftBlock
    {models : ι → TauCeti.IrrepModel ℂ G} (d_K : ι → ℕ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) :
    restrictedBundleSymbolMin d_K (fun _ _ : Fin 1 ↦ σ_D) ξ =
      smallestSingularValue (upperLeftBlock (d_K ξ) (σ_D ξ)) := by
  rw [restrictedBundleSymbolMin_def]
  let m := min (models ξ).dim (d_K ξ)
  let A := restrictedBundleSymbolBlockMatrix d_K (fun _ _ : Fin 1 ↦ σ_D) ξ
  let B := upperLeftBlock (d_K ξ) (σ_D ξ)
  change smallestSingularValue A = smallestSingularValue B
  by_cases hm : Nonempty (Fin m)
  · have : Nonempty (Fin 1 × Fin m) := ⟨(0, Classical.arbitrary (Fin m))⟩
    let toProd : EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin 1 × Fin m) :=
      fun v ↦ WithLp.toLp 2 fun q : Fin 1 × Fin m ↦ v q.2
    let ofProd : EuclideanSpace ℂ (Fin 1 × Fin m) → EuclideanSpace ℂ (Fin m) :=
      fun w ↦ WithLp.toLp 2 fun b : Fin m ↦ w (0, b)
    have hnorm_toProd : ∀ v : EuclideanSpace ℂ (Fin m), ‖toProd v‖ = ‖v‖ := by
      intro v
      rw [← Real.sqrt_sq (norm_nonneg (toProd v)), ← Real.sqrt_sq (norm_nonneg v),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fin.sum_univ_one]
    have happly_toProd :
        ∀ v : EuclideanSpace ℂ (Fin m), ‖A.toEuclideanLin (toProd v)‖ = ‖B.toEuclideanLin v‖ := by
      intro v
      rw [← Real.sqrt_sq (norm_nonneg (A.toEuclideanLin (toProd v))),
        ← Real.sqrt_sq (norm_nonneg (B.toEuclideanLin v)),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fin.sum_univ_one]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      simp [A, B, toProd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
    have hto_of : ∀ w : EuclideanSpace ℂ (Fin 1 × Fin m), toProd (ofProd w) = w := by
      intro w
      ext ⟨i, b⟩
      fin_cases i
      rfl
    apply le_antisymm
    · rw [le_smallestSingularValue_iff]
      intro v
      rw [← hnorm_toProd v, ← happly_toProd v]
      exact smallestSingularValue_mul_norm_le A (toProd v)
    · rw [le_smallestSingularValue_iff]
      intro w
      rw [← hto_of w, hnorm_toProd, happly_toProd]
      exact smallestSingularValue_mul_norm_le B (ofProd w)
  · have : IsEmpty (Fin m) := not_nonempty_iff.mp hm
    have : IsEmpty (Fin 1 × Fin m) := ⟨fun q ↦ isEmptyElim q.2⟩
    simp [A, B]

end ErratumCounterexampleAndRepair

end Papers.arxiv_2310_17288
