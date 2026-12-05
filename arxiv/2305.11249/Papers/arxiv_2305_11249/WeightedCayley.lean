module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernat Bassols-Cornudella, Francesco
   Viganò, "Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces",
   arXiv:2305.11249, https://arxiv.org/abs/2305.11249, DOI: https://doi.org/10.5802/alco.361.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import PaperLib.RepresentationTheory.Character.NormalCayleySpectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.RingTheory.Binomial

import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Weighted Normal Cayley Graphs, Binomial Cayley Graphs, and Their Spectral Theory

Formalization of Sections 2, 6.1, and 6.2 of Bernat Bassols-Cornudella and Francesco Viganò,
*Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces*
(`accepted_arxiv.tex`), over Mathlib, `TauCeti`,
`PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph`, and
`PaperLib.RepresentationTheory.Character.NormalCayleySpectrum`.

## Main declarations

- Weights, Cayley graphs, normality: `cayleyIndicator`, `rightCayley_adjMatrix_eq_rightWalkMatrix`,
  `rightCayley_isRegularOfDegree`, `IsNormalWeight`, `binomialWeight`, `complexBinomialWeight`,
  `cayleyInner` (all in `Papers.«arxiv-2305.11249»`).
- Spectral theorems & multiplicities: `hasEigenvalue_rightWalkMatrix_of_isNormalWeight`,
  `hasEigenvalue_realRightWalkMatrix_of_isNormalWeight`,
  `finrank_sq_le_finrank_eigenspace_rightWalkMatrix_of_isNormalWeight`,
  `finrank_sq_le_finrank_eigenspace_realRightWalkMatrix_of_isNormalWeight`,
  `finrank_eigenspace_rightWalkMatrix_of_isNormalWeight`,
  `finrank_eigenspace_realRightWalkMatrix_of_isNormalWeight`.
- Binomial character expansion: `weightClassFunction`, `shiftedBinomialCoeff`,
  `weight_eq_sum_cayleyInner_mul_character`,
  `cayleyInner_eq_finrank_div_card_mul_cayleyEigenvalue_dual`,
  `sub_natCast_eq_sum_shiftedBinomialCoeff`, `cayleyInner_binomialWeight_eq`,
  `cayleyEigenvalue_binomialWeight_eq`.
- Simultaneous eigenbases & reality: `leftRegularFunRep`, `groupAlgebraEquivFun`,
  `leftRegularEquivLeftRegularFunRep`, `weightGroupAlgebra`, `unitaryMatrixCoeffBasis`,
  `rockmorePeterWeylBasis`, `eigenspaceBasisRightWalkMatrix`,
  `exists_real_eigenbasis_binomialWeight`.
- Witness: `permFinThreeFixedPointWeight`, `witness_permFinThree_binomial_cayley`.

## Source correspondence

- `accepted_arxiv.tex`:
  - Section 2 (lines 208–286): `rightWalkMatrix_mulRight`, `rightWalkMatrix_reindex_mulRight`,
    `sum_rightWalkMatrix_eq_weightedDegree`, `sum_realRightWalkMatrix_eq_weightedDegree`,
    `cayleyIndicator`, `rightCayley_adj_of_one_notMem`,
    `rightCayley_adjMatrix_eq_rightWalkMatrix`,
    `rightCayley_adjMatrix_eq_realRightWalkMatrix`, `rightCayley_isRegularOfDegree`,
    `binomialWeight`, `complexBinomialWeight`, `complexBinomialWeight_eq_prod_div_factorial`,
    `IsNormalWeight`, `IsNormalWeight.binomialWeight`,
    `isHermitian_realRightWalkMatrix_of_isNormalWeight`,
    `isSymm_realRightWalkMatrix_of_isNormalWeight`, `cayleyInner`,
    `cayleyEigenvalue_eq_card_div_char_one_mul_cayleyInner`,
    `hasEigenvalue_rightWalkMatrix_of_isNormalWeight`,
    `hasEigenvalue_realRightWalkMatrix_of_isNormalWeight`,
    `finrank_sq_le_finrank_eigenspace_rightWalkMatrix_of_isNormalWeight`,
    `finrank_sq_le_finrank_eigenspace_realRightWalkMatrix_of_isNormalWeight`,
    `finrank_eigenspace_rightWalkMatrix_of_isNormalWeight`,
    `finrank_eigenspace_realRightWalkMatrix_of_isNormalWeight`.
  - Section 6.1 (lines 891–921): `weightClassFunction`,
    `weight_eq_sum_cayleyInner_mul_character`,
    `cayleyInner_eq_finrank_div_card_mul_cayleyEigenvalue_dual`, `shiftedBinomialCoeff`,
    `sub_natCast_eq_sum_shiftedBinomialCoeff`, `cayleyInner_binomialWeight_eq`,
    `cayleyEigenvalue_binomialWeight_eq`.
  - Section 6.2 (lines 923–958): `leftRegularFunRep`,
    `regularWalkOp_eq_fourierTransform_leftRegularFunRep`, `toMatrix_regularWalkOp_piBasisFun`,
    `toMatrix_regularWalkOp_piBasisFun_of_symmetric`, `groupAlgebraEquivFun`, `weightGroupAlgebra`,
    `groupAlgebraEquivFun_weightGroupAlgebra_mul`, `rockmorePeterWeylBasis`,
    `rockmorePeterWeylBasis_apply_rightWalkMatrix`, `rockmorePeterWeylBasis_apply_binomialWeight`,
    `eigenspaceBasisRightWalkMatrix`, `cayleyEigenvalue_dual_eq_of_isSymmetric`,
    `cayleyEigenvalue_dual_eq_star_of_real`, `star_mem_eigenspace_rightWalkMatrix_of_real`,
    `re_mem_eigenspace_realRightWalkMatrix`, `im_mem_eigenspace_realRightWalkMatrix`,
    `exists_real_eigenbasis_binomialWeight`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2305_11249

open RepresentationTheory

/-! ### 1. Weighted Cayley Graphs, Non-Weighted Cayley Graphs, and Binomial Weights -/

section WeightedCayleyBasics
variable {G : Type*} [Group G]

/-- Right multiplication by `k : G` preserves all edge weights of `TauCeti.rightWalkMatrix ω`. -/
@[scoped grind =]
theorem rightWalkMatrix_mulRight (ω : G → ℂ) (g h k : G) :
    TauCeti.rightWalkMatrix ω (g * k) (h * k) = TauCeti.rightWalkMatrix ω g h := by
  simp [TauCeti.rightWalkMatrix_apply, mul_assoc]

/-- Right multiplication by `k : G` preserves all edge weights of `realRightWalkMatrix ω`. -/
@[scoped grind =]
theorem realRightWalkMatrix_mulRight (ω : G → ℝ) (g h k : G) :
    realRightWalkMatrix ω (g * k) (h * k) = realRightWalkMatrix ω g h := by
  simp [realRightWalkMatrix_apply, mul_assoc]

/-- Reindexing `TauCeti.rightWalkMatrix ω` by `Equiv.mulRight k` leaves the matrix unchanged. -/
theorem rightWalkMatrix_reindex_mulRight (ω : G → ℂ) (k : G) :
    (TauCeti.rightWalkMatrix ω).reindex (Equiv.mulRight k) (Equiv.mulRight k) =
      TauCeti.rightWalkMatrix ω := by ext g h; simp [TauCeti.rightWalkMatrix_apply, mul_assoc]

/-- Reindexing `realRightWalkMatrix ω` by `Equiv.mulRight k` leaves the matrix unchanged. -/
theorem realRightWalkMatrix_reindex_mulRight (ω : G → ℝ) (k : G) :
    (realRightWalkMatrix ω).reindex (Equiv.mulRight k) (Equiv.mulRight k) =
      realRightWalkMatrix ω := by
  ext g h; simp [realRightWalkMatrix_apply, mul_assoc]

/-- Every complex weighted Cayley graph is regular with row sum `weightedDegree ω`. -/
theorem sum_rightWalkMatrix_eq_weightedDegree [Fintype G] (ω : G → ℂ) (g : G) :
    ∑ h : G, TauCeti.rightWalkMatrix ω g h = weightedDegree ω := by
  rw [weightedDegree_def]
  exact Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun h ↦ by simp [TauCeti.rightWalkMatrix_apply]

/-- Every real weighted Cayley graph is regular with row sum `weightedDegree ω`. -/
theorem sum_realRightWalkMatrix_eq_weightedDegree [Fintype G] (ω : G → ℝ) (g : G) :
    ∑ h : G, realRightWalkMatrix ω g h = weightedDegree ω := by
  rw [weightedDegree_def]
  exact Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _
    fun h ↦ by simp [realRightWalkMatrix_apply]

/-- Applying `TauCeti.rightWalkMatrix ω` to a constant vector multiplies it by
`weightedDegree ω`. -/
theorem rightWalkMatrix_mulVec_const [Fintype G] (ω : G → ℂ) (c : ℂ) :
    (TauCeti.rightWalkMatrix ω).mulVec (fun _ ↦ c) = fun _ ↦ weightedDegree ω * c := by
  funext g
  change ∑ h : G, TauCeti.rightWalkMatrix ω g h * c = weightedDegree ω * c
  rw [← Finset.sum_mul, sum_rightWalkMatrix_eq_weightedDegree]

/-- Applying `realRightWalkMatrix ω` to a constant vector multiplies it by `weightedDegree ω`. -/
theorem realRightWalkMatrix_mulVec_const [Fintype G] (ω : G → ℝ) (c : ℝ) :
    (realRightWalkMatrix ω).mulVec (fun _ ↦ c) =
      fun _ ↦ weightedDegree ω * c := by
  funext g
  change ∑ h : G, realRightWalkMatrix ω g h * c = weightedDegree ω * c
  rw [← Finset.sum_mul, sum_realRightWalkMatrix_eq_weightedDegree]

end WeightedCayleyBasics

section SimpleCayley

/-- The `ℕ`-valued indicator weight `1` on `S` and `0` outside `S`. -/
def cayleyIndicator {G : Type*} (S : Set G) [DecidablePred (· ∈ S)] : G → ℕ :=
  fun g ↦ if g ∈ S then 1 else 0

theorem cayleyIndicator_def {G : Type*} (S : Set G) [DecidablePred (· ∈ S)] :
    cayleyIndicator S = fun g ↦ if g ∈ S then 1 else 0 := (rfl)

@[simp, grind =]
theorem cayleyIndicator_apply {G : Type*} (S : Set G) [DecidablePred (· ∈ S)] (g : G) :
    cayleyIndicator S g = if g ∈ S then 1 else 0 := (rfl)

variable {G : Type*} [Group G]

/-- For an inversion-closed subset `S : Set G` with `(1 : G) ∉ S`, two vertices `g, h : G` are
adjacent in `SimpleGraph.rightCayley S` if and only if `h * g⁻¹ ∈ S`. -/
theorem rightCayley_adj_of_one_notMem (S : Set G) (hinv : ∀ s : G, s⁻¹ ∈ S ↔ s ∈ S)
    (h1 : (1 : G) ∉ S) (g h : G) : (SimpleGraph.rightCayley S).Adj g h ↔ h * g⁻¹ ∈ S := by
  have hsymm : S⁻¹ = S := Set.ext fun s ↦ by simpa using hinv s
  rw [SimpleGraph.rightCayley_adj_of_symm hsymm]
  exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨fun heq ↦ h1 (by simpa [heq] using hm), hm⟩⟩

/-- Complex adjacency matrix of `SimpleGraph.rightCayley S` equals `TauCeti.rightWalkMatrix` of
`cayleyIndicator S` when `S` is inversion-closed and `1 ∉ S`. -/
theorem rightCayley_adjMatrix_eq_rightWalkMatrix (S : Set G)
    (hinv : ∀ s : G, s⁻¹ ∈ S ↔ s ∈ S) (h1 : (1 : G) ∉ S)
    [DecidableRel (SimpleGraph.rightCayley S).Adj] [DecidablePred (· ∈ S)] :
    (SimpleGraph.rightCayley S).adjMatrix ℂ =
      TauCeti.rightWalkMatrix (fun g ↦ (cayleyIndicator S g : ℂ)) := by
  ext g h; rw [SimpleGraph.adjMatrix_apply, TauCeti.rightWalkMatrix_apply, cayleyIndicator_apply]
  have hadj := rightCayley_adj_of_one_notMem S hinv h1 g h
  by_cases hmem : h * g⁻¹ ∈ S
  · rw [ite_eq_left (hadj.mpr hmem), ite_eq_left hmem, Nat.cast_one]
  · rw [ite_eq_right (mt hadj.mp hmem), ite_eq_right hmem, Nat.cast_zero]

/-- Real adjacency matrix of `SimpleGraph.rightCayley S` equals `realRightWalkMatrix` of
`cayleyIndicator S` when `S` is inversion-closed and `1 ∉ S`. -/
theorem rightCayley_adjMatrix_eq_realRightWalkMatrix (S : Set G)
    (hinv : ∀ s : G, s⁻¹ ∈ S ↔ s ∈ S) (h1 : (1 : G) ∉ S)
    [DecidableRel (SimpleGraph.rightCayley S).Adj] [DecidablePred (· ∈ S)] :
    (SimpleGraph.rightCayley S).adjMatrix ℝ =
      realRightWalkMatrix (fun g ↦ (cayleyIndicator S g : ℝ)) := by
  ext g h
  rw [SimpleGraph.adjMatrix_apply, realRightWalkMatrix_apply, cayleyIndicator_apply]
  have hadj := rightCayley_adj_of_one_notMem S hinv h1 g h
  by_cases hmem : h * g⁻¹ ∈ S
  · rw [ite_eq_left (hadj.mpr hmem), ite_eq_left hmem, Nat.cast_one]
  · rw [ite_eq_right (mt hadj.mp hmem), ite_eq_right hmem, Nat.cast_zero]

/-- Regularity of `SimpleGraph.rightCayley S` with degree `weightedDegree (cayleyIndicator S)`
when `S` is inversion-closed and `1 ∉ S`. -/
theorem rightCayley_isRegularOfDegree [Fintype G] (S : Set G)
    (hinv : ∀ s : G, s⁻¹ ∈ S ↔ s ∈ S) (h1 : (1 : G) ∉ S)
    [DecidableRel (SimpleGraph.rightCayley S).Adj] [DecidablePred (· ∈ S)] :
    (SimpleGraph.rightCayley S).IsRegularOfDegree
      (weightedDegree (cayleyIndicator S)) := by
  intro g; rw [← SimpleGraph.card_neighborFinset_eq_degree, weightedDegree_def]
  have hsum : (SimpleGraph.rightCayley S).neighborFinset g =
      Finset.univ.filter fun h : G ↦ h * g⁻¹ ∈ S := by
    ext h; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact rightCayley_adj_of_one_notMem S hinv h1 g h
  rw [hsum, Finset.card_filter]
  exact (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun s ↦ by simp [cayleyIndicator_apply]).symm

end SimpleCayley

section BinomialAndNormalWeights

/-- The `k`-th binomial weight `ω_k(g) = Nat.choose (ω g) k` associated with `ω : G → ℕ`. -/
def binomialWeight {G : Type*} (ω : G → ℕ) (k : ℕ) (g : G) : ℕ := Nat.choose (ω g) k

theorem binomialWeight_def {G : Type*} (ω : G → ℕ) (k : ℕ) :
    binomialWeight ω k = fun g ↦ Nat.choose (ω g) k := (rfl)

@[simp, grind =] theorem binomialWeight_apply {G : Type*} (ω : G → ℕ) (k : ℕ) (g : G) :
    binomialWeight ω k g = Nat.choose (ω g) k := (rfl)

@[simp, grind =] theorem binomialWeight_zero {G : Type*} (ω : G → ℕ) :
    binomialWeight ω 0 = fun _ ↦ 1 := by funext g; simp [binomialWeight_apply]

@[simp, grind =] theorem binomialWeight_one {G : Type*} (ω : G → ℕ) :
    binomialWeight ω 1 = ω := by funext g; simp [binomialWeight_apply]

theorem binomialWeight_eq_zero_of_lt {G : Type*} {ω : G → ℕ} {k : ℕ} {g : G} (h : ω g < k) :
    binomialWeight ω k g = 0 := by simp [binomialWeight_apply, Nat.choose_eq_zero_of_lt h]

/-- Generalized complex binomial weight `Ring.choose (ω g) k` on `G → ℂ`. -/
noncomputable def complexBinomialWeight {G : Type*} (ω : G → ℂ) (k : ℕ) (g : G) : ℂ :=
  Ring.choose (ω g) k

theorem complexBinomialWeight_def {G : Type*} (ω : G → ℂ) (k : ℕ) :
    complexBinomialWeight ω k = fun g ↦ Ring.choose (ω g) k := (rfl)

@[simp, grind =] theorem complexBinomialWeight_apply {G : Type*} (ω : G → ℂ) (k : ℕ) (g : G) :
    complexBinomialWeight ω k g = Ring.choose (ω g) k := (rfl)

@[simp, grind =] theorem complexBinomialWeight_zero {G : Type*} (ω : G → ℂ) :
    complexBinomialWeight ω 0 = fun _ ↦ 1 := by funext g; simp [complexBinomialWeight_apply]

@[simp, grind =] theorem complexBinomialWeight_one {G : Type*} (ω : G → ℂ) :
    complexBinomialWeight ω 1 = ω := by funext g; simp [complexBinomialWeight_apply]

theorem coe_binomialWeight_eq_complexBinomialWeight {G : Type*} (ω : G → ℕ) (k : ℕ) (g : G) :
    ((binomialWeight ω k g : ℕ) : ℂ) = complexBinomialWeight (fun x ↦ (ω x : ℂ)) k g := by
  rw [binomialWeight_apply, complexBinomialWeight_apply, Ring.choose_natCast]

/-- Falling-factorial expansion $\binom{\omega(g)}{k} = \frac{1}{k!}\prod_{j=0}^{k-1}(\omega(g)-j)$
for `complexBinomialWeight`. -/
theorem complexBinomialWeight_eq_prod_div_factorial {G : Type*} (ω : G → ℂ) (k : ℕ) (g : G) :
    complexBinomialWeight ω k g = (∏ j ∈ Finset.range k, (ω g - (j : ℂ))) / (k.factorial : ℂ) := by
  rw [complexBinomialWeight_apply]
  have h2 : (descPochhammer ℤ k).smeval (ω g) = (descPochhammer ℂ k).eval (ω g) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_eq_mul,
        mul_one, ih, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast]
  have h1 : (k.factorial : ℂ) * Ring.choose (ω g) k = (descPochhammer ℤ k).smeval (ω g) := by
    rw [← nsmul_eq_mul, Ring.descPochhammer_eq_factorial_smul_choose]
  rw [h2, descPochhammer_eval_eq_prod_range] at h1
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))).mpr (by rw [mul_comm, h1])

variable {G : Type*} [Group G]

/-- Normality typeclass for `ω : G → ℕ`: `ω g⁻¹ = ω g` and `ω (t * s * t⁻¹) = ω s`. -/
class IsNormalWeight (ω : G → ℕ) : Prop where
  /-- Inversion invariance: `ω g⁻¹ = ω g`. -/
  inv_eq : ∀ g : G, ω g⁻¹ = ω g
  /-- Conjugation invariance: `ω (t * s * t⁻¹) = ω s`. -/
  conj_eq : ∀ s t : G, ω (t * s * t⁻¹) = ω s

/-- Conjugation by `t⁻¹` leaves a normal weight unchanged. -/
theorem IsNormalWeight.conj_inv_eq {ω : G → ℕ} (hω : IsNormalWeight ω) (s t : G) :
    ω (t⁻¹ * s * t) = ω s := by simpa using hω.conj_eq s t⁻¹

/-- An inversion-closed, conjugation-invariant subset `S : Set G` has normal indicator weight. -/
theorem isNormalWeight_cayleyIndicator (S : Set G) [DecidablePred (· ∈ S)]
    (hinv : ∀ s : G, s⁻¹ ∈ S ↔ s ∈ S) (hconj : ∀ s t : G, t * s * t⁻¹ ∈ S ↔ s ∈ S) :
    IsNormalWeight (cayleyIndicator S) where
  inv_eq g := by simp [cayleyIndicator_apply, hinv g]
  conj_eq s t := by simp [cayleyIndicator_apply, hconj s t]

/-- `realRightWalkMatrix` of a normal weight is Hermitian. -/
theorem isHermitian_realRightWalkMatrix_of_isNormalWeight (ω : G → ℕ) [hω : IsNormalWeight ω] :
    (realRightWalkMatrix (fun g ↦ (ω g : ℝ))).IsHermitian :=
  isHermitian_realRightWalkMatrix fun g ↦ congrArg Nat.cast (hω.inv_eq g)

/-- `realRightWalkMatrix` of a normal weight is symmetric. -/
theorem isSymm_realRightWalkMatrix_of_isNormalWeight (ω : G → ℕ) [hω : IsNormalWeight ω] :
    (realRightWalkMatrix (fun g ↦ (ω g : ℝ))).IsSymm := by
  ext g h; simp only [Matrix.transpose_apply, realRightWalkMatrix_apply]
  rw [show h * g⁻¹ = (g * h⁻¹)⁻¹ by group, hω.inv_eq]

/-- `TauCeti.rightWalkMatrix` of a normal weight is Hermitian. -/
theorem isHermitian_rightWalkMatrix_of_isNormalWeight (ω : G → ℕ) [hω : IsNormalWeight ω] :
    (TauCeti.rightWalkMatrix (fun g ↦ (ω g : ℂ))).IsHermitian :=
  isHermitian_rightWalkMatrix_of_star_inv fun g ↦ by simp [hω.inv_eq g]

/-- `TauCeti.rightWalkMatrix` of a normal weight is symmetric. -/
theorem isSymm_rightWalkMatrix_of_isNormalWeight (ω : G → ℕ) [hω : IsNormalWeight ω] :
    (TauCeti.rightWalkMatrix (fun g ↦ (ω g : ℂ))).IsSymm := by
  ext g h; simp only [Matrix.transpose_apply, TauCeti.rightWalkMatrix_apply]
  rw [show h * g⁻¹ = (g * h⁻¹)⁻¹ by group, hω.inv_eq]

/-- Left multiplication by `k : G` preserves all edge weights of `TauCeti.rightWalkMatrix` for a
normal weight `ω`. -/
theorem rightWalkMatrix_mulLeft_of_isNormalWeight (ω : G → ℕ) [hω : IsNormalWeight ω]
    (g h k : G) : TauCeti.rightWalkMatrix (fun x ↦ (ω x : ℂ)) (k * g) (k * h) =
      TauCeti.rightWalkMatrix (fun x ↦ (ω x : ℂ)) g h := by
  simp only [TauCeti.rightWalkMatrix_apply, mul_inv_rev]
  rw [show k * h * (g⁻¹ * k⁻¹) = k * (h * g⁻¹) * k⁻¹ by group, hω.conj_eq]

/-- Passing from `ω` to `binomialWeight ω k` preserves `IsNormalWeight`. -/
theorem IsNormalWeight.binomialWeight {ω : G → ℕ} (hω : IsNormalWeight ω) (k : ℕ) :
    IsNormalWeight (binomialWeight ω k) where
  inv_eq g := by simp [binomialWeight_apply, hω.inv_eq g]
  conj_eq s t := by simp [binomialWeight_apply, hω.conj_eq s t]

/-- Typeclass instance propagating `IsNormalWeight` from `ω` to `binomialWeight ω k`. -/
instance instIsNormalWeightBinomialWeight (ω : G → ℕ) (k : ℕ) [hω : IsNormalWeight ω] :
    IsNormalWeight (binomialWeight ω k) := hω.binomialWeight k

end BinomialAndNormalWeights

/-! ### 2. Inner Product on $G \to \mathbb{C}$ and Normal Cayley Spectra -/

section InnerProduct
variable {G : Type*} [Fintype G]

/-- Normalized inner product $\langle \alpha, \beta \rangle = |G|^{-1} \sum_{g \in G}
\alpha(g)\,\overline{\beta(g)}$ on `G → ℂ`. -/
noncomputable def cayleyInner (α β : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, α g * star (β g)

theorem cayleyInner_def (α β : G → ℂ) :
    cayleyInner α β = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, α g * star (β g) := (rfl)

@[simp, grind =] theorem cayleyInner_zero_left (β : G → ℂ) :
    cayleyInner (0 : G → ℂ) β = 0 := by simp [cayleyInner_def]

@[simp, grind =] theorem cayleyInner_zero_right (α : G → ℂ) :
    cayleyInner α (0 : G → ℂ) = 0 := by simp [cayleyInner_def]

theorem cayleyInner_add_left (α₁ α₂ β : G → ℂ) :
    cayleyInner (α₁ + α₂) β = cayleyInner α₁ β + cayleyInner α₂ β := by
  simp [cayleyInner_def, add_mul, Finset.sum_add_distrib, mul_add]

theorem cayleyInner_add_right (α β₁ β₂ : G → ℂ) :
    cayleyInner α (β₁ + β₂) = cayleyInner α β₁ + cayleyInner α β₂ := by
  simp [cayleyInner_def, mul_add, Finset.sum_add_distrib]

theorem cayleyInner_smul_left (c : ℂ) (α β : G → ℂ) :
    cayleyInner (c • α) β = c * cayleyInner α β := by
  simp only [cayleyInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem cayleyInner_smul_right (c : ℂ) (α β : G → ℂ) :
    cayleyInner α (c • β) = star c * cayleyInner α β := by
  simp only [cayleyInner_def, Pi.smul_apply, smul_eq_mul, star_mul']
  rw [mul_left_comm (star c)]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by ring

theorem cayleyInner_sum_left {κ : Type*} (s : Finset κ) (α : κ → G → ℂ) (β : G → ℂ) :
    cayleyInner (∑ k ∈ s, α k) β = ∑ k ∈ s, cayleyInner (α k) β := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, cayleyInner_add_left, ih, Finset.sum_insert ha]

theorem cayleyInner_conj_symm (α β : G → ℂ) : cayleyInner β α = star (cayleyInner α β) := by
  simp only [cayleyInner_def, star_mul', star_inv₀, star_sum, star_natCast]
  congr 1; exact Finset.sum_congr rfl fun g _ ↦ by rw [star_star, mul_comm]

end InnerProduct

section InnerProductAndSpectra
variable {G : Type*} [Group G] [Fintype G]

/-- `cayleyInner f.1 (ofCharacter ρ).1` coincides with
`TauCeti.ClassFunction.characterPairing (ofCharacter ρ) f`. -/
theorem cayleyInner_eq_characterPairing_ofCharacter {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : TauCeti.ClassFunction ℂ G) (ρ : Representation ℂ G V) :
    cayleyInner f.1 (TauCeti.ClassFunction.ofCharacter ρ).1 =
      TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofCharacter ρ) f := by
  rw [TauCeti.ClassFunction.characterPairing_symm, TauCeti.ClassFunction.characterPairing_apply,
    cayleyInner_def, Nat.card_eq_fintype_card]
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [TauCeti.ClassFunction.ofCharacter_apply ρ g, TauCeti.ClassFunction.ofCharacter_apply ρ g⁻¹,
    RCLike.star_def, Representation.conj_char]

@[simp] theorem cayleyInner_character_self {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] : cayleyInner ρ.character ρ.character = 1 := by
  have hinv : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hcoe : (TauCeti.ClassFunction.ofCharacter ρ).1 = ρ.character :=
    funext fun g ↦ TauCeti.ClassFunction.ofCharacter_apply ρ g
  have h := cayleyInner_eq_characterPairing_ofCharacter (TauCeti.ClassFunction.ofCharacter ρ) ρ
  rw [hcoe] at h; rw [h, TauCeti.ClassFunction.characterPairing_ofCharacter_self]

theorem cayleyInner_character_eq_zero {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] (h : IsEmpty (ρ.Equiv σ)) :
    cayleyInner ρ.character σ.character = 0 := by
  have h1 : (TauCeti.ClassFunction.ofCharacter ρ).1 = ρ.character :=
    funext fun g ↦ TauCeti.ClassFunction.ofCharacter_apply ρ g
  have h2 : (TauCeti.ClassFunction.ofCharacter σ).1 = σ.character :=
    funext fun g ↦ TauCeti.ClassFunction.ofCharacter_apply σ g
  have hcp := cayleyInner_eq_characterPairing_ofCharacter (TauCeti.ClassFunction.ofCharacter ρ) σ
  rw [h1, h2] at hcp; rw [hcp, TauCeti.ClassFunction.characterPairing_ofCharacter_eq_zero σ ρ h]

/-- Formula $\lambda_\rho(\omega) = \frac{|G|}{\dim_{\mathbb{C}} V}
\langle \omega, \overline{\chi_\rho} \rangle$ relating `cayleyEigenvalue` and `cayleyInner`. -/
theorem cayleyEigenvalue_eq_card_div_finrank_mul_cayleyInner {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ω : G → ℂ) (ρ : Representation ℂ G V) :
    cayleyEigenvalue ω ρ = ((Fintype.card G : ℂ) / (Module.finrank ℂ V : ℂ)) *
      cayleyInner ω (fun g ↦ star (ρ.character g)) := by
  rw [cayleyEigenvalue_def, cayleyInner_def]
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [star_star]; field_simp [hG]

/-- Formula $\lambda_\rho(\omega) = \frac{|G|}{\chi_\rho(1)}
\langle \omega, \overline{\chi_\rho} \rangle$ for finite-dimensional representations. -/
theorem cayleyEigenvalue_eq_card_div_char_one_mul_cayleyInner {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ω : G → ℂ) (ρ : Representation ℂ G V) :
    cayleyEigenvalue ω ρ =
      ((Fintype.card G : ℂ) / ρ.character 1) * cayleyInner ω (fun g ↦ star (ρ.character g)) := by
  rw [Representation.char_one]; exact cayleyEigenvalue_eq_card_div_finrank_mul_cayleyInner ω ρ

/-- Complex eigenvalue theorem for normal weights on `TauCeti.rightWalkMatrix`. -/
theorem hasEigenvalue_rightWalkMatrix_of_isNormalWeight [DecidableEq G] (ω : G → ℕ)
    [hω : IsNormalWeight ω] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    Module.End.HasEigenvalue (Matrix.toLin' (TauCeti.rightWalkMatrix (fun g ↦ (ω g : ℂ))))
      (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ) := by
  have hFT := fourierTransform_of_isConjInvariant_eq_cayleyEigenvalue
    (f := fun g ↦ (ω g : ℂ)) (fun s t ↦ by simp [hω.conj_eq s t]) ρ
  have hnt : Nontrivial V := hρ.nontrivial; obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact TauCeti.hasEigenvalue_rightWalkMatrix_of_fourierTransform _ ρ
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨by rw [hFT]; simp, hv⟩)

/-- Every normal weight `ω : G → ℕ` produces real Cayley eigenvalues (`im = 0`). -/
theorem cayleyEigenvalue_im_eq_zero_of_isNormalWeight (ω : G → ℕ) [hω : IsNormalWeight ω]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ).im = 0 :=
  cayleyEigenvalue_im_eq_zero (ω := fun g ↦ (ω g : ℝ)) (fun g ↦ by simp [hω.inv_eq g]) ρ

/-- Real eigenvalue theorem for normal weights on `realRightWalkMatrix`. -/
theorem hasEigenvalue_realRightWalkMatrix_of_isNormalWeight [DecidableEq G] (ω : G → ℕ)
    [hω : IsNormalWeight ω] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    Module.End.HasEigenvalue (Matrix.toLin' (realRightWalkMatrix (fun g ↦ (ω g : ℝ))))
      (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ).re := by
  rw [Module.End.hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot,
    ← Module.finrank_pos_iff (R := ℝ), ← finrank_eigenspace_realMatrix_map_ofReal,
    map_realRightWalkMatrix_ofReal]
  have hre : ((cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ).re : ℂ) =
      cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ := by
    simpa only [Complex.ofReal_natCast] using ofReal_re_cayleyEigenvalue
      (ω := fun g ↦ (ω g : ℝ)) (fun g ↦ by simp [hω.inv_eq g]) ρ
  simp only [Complex.ofReal_natCast]; rw [hre]
  have heig := hasEigenvalue_rightWalkMatrix_of_isNormalWeight ω ρ
  rwa [Module.End.hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot,
    ← Module.finrank_pos_iff (R := ℂ)] at heig

/-- Multiplicity lower bound `(Module.finrank ℂ V) ^ 2` for complex normal Cayley eigenspaces. -/
theorem finrank_sq_le_finrank_eigenspace_rightWalkMatrix_of_isNormalWeight [DecidableEq G]
    (ω : G → ℕ) [hω : IsNormalWeight ω] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    (Module.finrank ℂ V) ^ 2 ≤ Module.finrank ℂ (Module.End.eigenspace
      (Matrix.toLin' (TauCeti.rightWalkMatrix (fun g ↦ (ω g : ℂ))))
      (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ)) := by
  classical
  have hinv : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hne : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨d, σ, hσirr, hind, _⟩ := TauCeti.exists_irreducible_family_conjClasses ℂ G
  obtain ⟨C, ⟨e⟩⟩ := TauCeti.ClassFunction.exists_nonempty_equiv σ hind rfl ρ
  rw [cayleyEigenvalue_eq_of_equiv _ e,
    finrank_eigenspace_rightWalkMatrix σ hind rfl (fun s t ↦ by simp [hω.conj_eq s t]),
    e.toLinearEquiv.finrank_eq]
  exact Finset.single_le_sum (f := fun i ↦ (Module.finrank ℂ (Fin (d i) → ℂ)) ^ 2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, rfl⟩)

/-- Multiplicity lower bound `(Module.finrank ℂ V) ^ 2` for real normal Cayley eigenspaces. -/
theorem finrank_sq_le_finrank_eigenspace_realRightWalkMatrix_of_isNormalWeight [DecidableEq G]
    (ω : G → ℕ) [hω : IsNormalWeight ω] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    (Module.finrank ℂ V) ^ 2 ≤ Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' (realRightWalkMatrix (fun g ↦ (ω g : ℝ))))
      (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ).re) := by
  have hle := finrank_sq_le_finrank_eigenspace_rightWalkMatrix_of_isNormalWeight ω ρ
  have hre : ((cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ).re : ℂ) =
      cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ := by
    simpa only [Complex.ofReal_natCast] using ofReal_re_cayleyEigenvalue
      (ω := fun g ↦ (ω g : ℝ)) (fun g ↦ by simp [hω.inv_eq g]) ρ
  rw [← finrank_eigenspace_realMatrix_map_ofReal,
    map_realRightWalkMatrix_ofReal, hre]
  simpa only [Complex.ofReal_natCast] using hle

/-- Exact complex eigenspace multiplicity formula for a normal weight `ω : G → ℕ`. -/
theorem finrank_eigenspace_rightWalkMatrix_of_isNormalWeight [DecidableEq G] (ω : G → ℕ)
    [hω : IsNormalWeight ω] {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace
        (Matrix.toLin' (TauCeti.rightWalkMatrix (fun g ↦ (ω g : ℂ)))) μ) =
      ∑ i ∈ Finset.univ.filter
          (fun i ↦ cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i) = μ),
        (Module.finrank ℂ (V i)) ^ 2 :=
  finrank_eigenspace_rightWalkMatrix ρ hind hcard
    (fun s t ↦ congrArg Nat.cast (hω.conj_eq s t)) μ

/-- Exact real eigenspace multiplicity formula for a normal weight `ω : G → ℕ`. -/
theorem finrank_eigenspace_realRightWalkMatrix_of_isNormalWeight [DecidableEq G] (ω : G → ℕ)
    [hω : IsNormalWeight ω] {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix (fun g ↦ (ω g : ℝ)))) μ) =
      ∑ i ∈ Finset.univ.filter
          (fun i ↦ (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) (ρ i)).re = μ),
        (Module.finrank ℂ (V i)) ^ 2 :=
  finrank_eigenspace_realRightWalkMatrix ρ hind hcard
    (fun g ↦ congrArg Nat.cast (hω.inv_eq g)) (fun s t ↦ congrArg Nat.cast (hω.conj_eq s t)) μ

end InnerProductAndSpectra

/-! ### 3. Character-Basis Decomposition of Binomial Weights (Section 6.1) -/

section BinomialCharacterExpansion
variable {G : Type*} [Group G]

/-- Package a conjugation-invariant `ℕ`-valued weight as a `TauCeti.ClassFunction ℂ G`. -/
def weightClassFunction (ω : G → ℕ) (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) :
    TauCeti.ClassFunction ℂ G :=
  ⟨fun g ↦ (ω g : ℂ), TauCeti.ClassFunction.mem_iff.mpr fun g h ↦ by simp [hconj g h]⟩

@[simp, grind =]
theorem weightClassFunction_apply (ω : G → ℕ) (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s)
    (g : G) : (weightClassFunction ω hconj).1 g = (ω g : ℂ) := (rfl)

private lemma isIrreducible_dual [Finite G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    ρ.dual.IsIrreducible := by
  let _ : Fintype G := Fintype.ofFinite G
  have hinv : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hpair : TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofCharacter ρ.dual)
      (TauCeti.ClassFunction.ofCharacter ρ.dual) = 1 := by
    rw [TauCeti.ClassFunction.characterPairing_ofCharacter, Nat.card_eq_fintype_card]
    have hid : (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ρ.dual.character g * ρ.dual.character g⁻¹ =
        (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g⁻¹ * ρ.character g := by
      congr 1; exact Finset.sum_congr rfl fun g _ ↦ by simp [Representation.char_dual]
    rw [hid, ← Nat.card_eq_fintype_card (α := G)]
    have hself := TauCeti.ClassFunction.characterPairing_ofCharacter_self ρ
    rw [TauCeti.ClassFunction.characterPairing_ofCharacter] at hself
    simpa [mul_comm] using hself
  have hc := TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank ρ.dual ρ.dual
  rw [hpair] at hc
  exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    (Nat.cast_injective (hc.symm.trans Nat.cast_one.symm))

/-- Unique-trivial-character existence in any complete family `{ρ_i}` of irreducibles. -/
theorem exists_unique_trivial_of_complete_family [Finite G]
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    ∃! i₀ : ι, (ρ i₀).character = fun _ ↦ 1 := by
  let _ : Fintype G := Fintype.ofFinite G
  have hinv : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i₀, ⟨e⟩⟩ := TauCeti.ClassFunction.exists_nonempty_equiv ρ hind hcard
    (Representation.trivial ℂ G ℂ)
  have htriv_i₀ : (ρ i₀).character = fun _ ↦ 1 := by
    funext g; have hc := congrFun (Representation.char_iso e) g
    have hid : (Representation.trivial ℂ G ℂ) g = LinearMap.id := LinearMap.ext fun _ ↦ rfl
    simpa [Representation.character, hid] using hc.symm
  refine ⟨i₀, htriv_i₀, fun j hj ↦ ?_⟩; by_contra hne
  have hzero := cayleyInner_character_eq_zero (ρ j) (ρ i₀) (hind hne)
  have hone : cayleyInner (ρ j).character (ρ i₀).character = 1 := by
    rw [hj, htriv_i₀, cayleyInner_def]; simp [Fintype.card_ne_zero]
  rw [hone] at hzero; exact one_ne_zero hzero

variable [Fintype G]

/-- Dual-eigenvalue formula $a_\rho = \frac{\dim_{\mathbb{C}} V}{|G|} \lambda_{\rho^*}(\omega)$
for the character-expansion coefficient $a_\rho = \langle \omega, \chi_\rho \rangle$. -/
theorem cayleyInner_eq_finrank_div_card_mul_cayleyEigenvalue_dual
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ω : G → ℂ) (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    cayleyInner ω ρ.character =
      ((Module.finrank ℂ V : ℂ) / (Fintype.card G : ℂ)) * cayleyEigenvalue ω ρ.dual := by
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := hρ.natCast_finrank_ne_zero
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cayleyEigenvalue_def, Subspace.dual_finrank_eq, cayleyInner_def]
  have hsum : ∑ g : G, ω g * ρ.dual.character g = ∑ g : G, ω g * star (ρ.character g) :=
    Finset.sum_congr rfl fun g _ ↦ by
      rw [Representation.char_dual ρ g, ← Representation.conj_char ρ g, RCLike.star_def]
  rw [hsum]; field_simp [hd, hG]

/-- Shifted character coefficient $a_\rho^{-j}$: equals $\langle \omega, \chi_\rho \rangle - j$
when $\chi_\rho = \mathbf{1}$ and $\langle \omega, \chi_\rho \rangle$ otherwise. -/
noncomputable def shiftedBinomialCoeff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : G → ℕ) (ρ : Representation ℂ G V) (j : ℕ) : ℂ := by
  classical
  exact if ρ.character = fun _ ↦ 1 then
    cayleyInner (fun g ↦ (ω g : ℂ)) ρ.character - (j : ℂ)
  else cayleyInner (fun g ↦ (ω g : ℂ)) ρ.character

theorem shiftedBinomialCoeff_of_trivial {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : G → ℕ) (ρ : Representation ℂ G V) (j : ℕ) (htriv : ρ.character = fun _ ↦ 1) :
    shiftedBinomialCoeff ω ρ j = cayleyInner (fun g ↦ (ω g : ℂ)) ρ.character - (j : ℂ) := by
  classical
  simp [shiftedBinomialCoeff, htriv]

theorem shiftedBinomialCoeff_of_ne_trivial {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : G → ℕ) (ρ : Representation ℂ G V) (j : ℕ) (hne : ρ.character ≠ fun _ ↦ 1) :
    shiftedBinomialCoeff ω ρ j = cayleyInner (fun g ↦ (ω g : ℂ)) ρ.character := by
  classical
  simp [shiftedBinomialCoeff, hne]

theorem shiftedBinomialCoeff_eq_ite {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : G → ℕ) (ρ : Representation ℂ G V) (j : ℕ) [Decidable (ρ.character = fun _ ↦ 1)] :
    shiftedBinomialCoeff ω ρ j =
      if ρ.character = fun _ ↦ 1 then
        cayleyInner (fun g ↦ (ω g : ℂ)) ρ.character - (j : ℂ)
      else cayleyInner (fun g ↦ (ω g : ℂ)) ρ.character := by
  split_ifs with h
  · exact shiftedBinomialCoeff_of_trivial ω ρ j h
  · exact shiftedBinomialCoeff_of_ne_trivial ω ρ j h

section CompleteFamily
variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]

/-- Character-basis expansion `ω(g) = ∑ i, ⟨ω, χ_i⟩ · χ_i(g)` for conjugation-invariant `ω`. -/
theorem weight_eq_sum_cayleyInner_mul_character
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℕ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (g : G) :
    (ω g : ℂ) = ∑ i : ι, cayleyInner (fun x ↦ (ω x : ℂ)) (ρ i).character * (ρ i).character g := by
  have hinv : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hexp := congrArg (fun F : TauCeti.ClassFunction ℂ G ↦ F.1 g)
    (TauCeti.ClassFunction.sum_characterPairing_smul_ofCharacter
      ρ hind hcard (weightClassFunction ω hconj))
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    TauCeti.ClassFunction.ofCharacter_apply, weightClassFunction_apply] at hexp
  rw [← hexp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoe : (TauCeti.ClassFunction.ofCharacter (ρ i)).1 = (ρ i).character :=
    funext fun x ↦ TauCeti.ClassFunction.ofCharacter_apply (ρ i) x
  have hcp := cayleyInner_eq_characterPairing_ofCharacter (weightClassFunction ω hconj) (ρ i)
  rw [hcoe] at hcp; rw [← hcp]; rfl

/-- Shifted factor expansion $\omega(g) - j = \sum_i a_{\chi_i}^{-j} \chi_i(g)$. -/
theorem sub_natCast_eq_sum_shiftedBinomialCoeff
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℕ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (j : ℕ) (g : G) :
    (ω g : ℂ) - (j : ℂ) = ∑ i : ι, shiftedBinomialCoeff ω (ρ i) j * (ρ i).character g := by
  classical
  obtain ⟨i₀, hi₀, hi₀_uniq⟩ := exists_unique_trivial_of_complete_family ρ hind hcard
  have hω := weight_eq_sum_cayleyInner_mul_character ρ hind hcard hconj g
  have hsplit : ∑ i : ι, shiftedBinomialCoeff ω (ρ i) j * (ρ i).character g =
      (∑ i : ι, cayleyInner (fun x ↦ (ω x : ℂ)) (ρ i).character * (ρ i).character g) -
        (j : ℂ) * (ρ i₀).character g := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ : Finset ι)
        (fun i ↦ cayleyInner (fun x ↦ (ω x : ℂ)) (ρ i).character * (ρ i).character g)
        (Finset.mem_univ i₀)]
    have hother : ∑ i ∈ Finset.univ.erase i₀,
          shiftedBinomialCoeff ω (ρ i) j * (ρ i).character g =
        ∑ i ∈ Finset.univ.erase i₀,
          cayleyInner (fun x ↦ (ω x : ℂ)) (ρ i).character * (ρ i).character g :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [shiftedBinomialCoeff_of_ne_trivial ω (ρ i) j
          (fun h ↦ (Finset.mem_erase.mp hi).1 (hi₀_uniq i h))]
    rw [hother, shiftedBinomialCoeff_of_trivial ω (ρ i₀) j hi₀]; ring
  rw [hsplit, ← hω, hi₀, mul_one]

/-- Product-inner-product formula for the character-expansion coefficient
$\langle \omega_k, \chi_i \rangle$ of `binomialWeight ω k`. -/
theorem cayleyInner_binomialWeight_eq
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℕ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (k : ℕ) (i : ι) :
    cayleyInner (fun g ↦ (binomialWeight ω k g : ℂ)) (ρ i).character =
      (k.factorial : ℂ)⁻¹ * ∑ f : Fin k → ι,
        (∏ j : Fin k, shiftedBinomialCoeff ω (ρ (f j)) j) *
          cayleyInner (fun g ↦ ∏ j : Fin k, (ρ (f j)).character g) (ρ i).character := by
  classical
  have hpoint : ∀ g : G, ((binomialWeight ω k g : ℕ) : ℂ) =
      (k.factorial : ℂ)⁻¹ * ∑ f : Fin k → ι,
        (∏ j : Fin k, shiftedBinomialCoeff ω (ρ (f j)) j) *
          (∏ j : Fin k, (ρ (f j)).character g) := fun g ↦ by
    rw [coe_binomialWeight_eq_complexBinomialWeight, complexBinomialWeight_eq_prod_div_factorial,
      div_eq_inv_mul]
    congr 1; rw [← Fin.prod_univ_eq_prod_range (fun j ↦ (ω g : ℂ) - (j : ℂ))]
    calc ∏ j : Fin k, ((ω g : ℂ) - (j : ℂ))
        = ∏ j : Fin k, ∑ idx : ι, shiftedBinomialCoeff ω (ρ idx) j * (ρ idx).character g :=
          Finset.prod_congr rfl fun j _ ↦
            sub_natCast_eq_sum_shiftedBinomialCoeff ρ hind hcard hconj j g
      _ = ∑ f : Fin k → ι, ∏ j : Fin k,
            shiftedBinomialCoeff ω (ρ (f j)) j * (ρ (f j)).character g :=
          Fintype.prod_sum fun (j : Fin k) (idx : ι) ↦
            shiftedBinomialCoeff ω (ρ idx) j * (ρ idx).character g
      _ = ∑ f : Fin k → ι, (∏ j : Fin k, shiftedBinomialCoeff ω (ρ (f j)) j) *
            (∏ j : Fin k, (ρ (f j)).character g) :=
          Finset.sum_congr rfl fun f _ ↦ Finset.prod_mul_distrib
  have hfun : (fun g ↦ (binomialWeight ω k g : ℂ)) =
      (k.factorial : ℂ)⁻¹ • ∑ f : Fin k → ι,
        (∏ j : Fin k, shiftedBinomialCoeff ω (ρ (f j)) j) •
          (fun g ↦ ∏ j : Fin k, (ρ (f j)).character g) := by
    funext g; simp only [hpoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, cayleyInner_smul_left, cayleyInner_sum_left]
  exact congrArg _ (Finset.sum_congr rfl fun f _ ↦ cayleyInner_smul_left ..)

/-- Eigenvalue product expansion for `binomialWeight ω k` via dual characters. -/
theorem cayleyEigenvalue_binomialWeight_eq [∀ i, FiniteDimensional ℂ (V i)]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℕ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (k : ℕ) (i : ι) :
    cayleyEigenvalue (fun g ↦ (binomialWeight ω k g : ℂ)) (ρ i) =
      ((Fintype.card G : ℂ) / (Module.finrank ℂ (V i) : ℂ)) *
        ((k.factorial : ℂ)⁻¹ * ∑ f : Fin k → ι,
          (∏ j : Fin k, shiftedBinomialCoeff ω (ρ (f j)) j) *
            cayleyInner (fun g ↦ ∏ j : Fin k, (ρ (f j)).character g) (ρ i).dual.character) := by
  have hinv : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hdual_irr : (ρ i).dual.IsIrreducible := isIrreducible_dual (ρ i)
  obtain ⟨i_dual, ⟨ed⟩⟩ := TauCeti.ClassFunction.exists_nonempty_equiv ρ hind hcard (ρ i).dual
  have hchar_dual : (ρ i_dual).character = (ρ i).dual.character := (Representation.char_iso ed).symm
  have hstar_dual : (fun g ↦ star ((ρ i).character g)) = (ρ i_dual).character := by
    funext g; rw [hchar_dual, Representation.char_dual, ← Representation.conj_char, RCLike.star_def]
  rw [cayleyEigenvalue_eq_card_div_finrank_mul_cayleyInner, hstar_dual,
    cayleyInner_binomialWeight_eq ρ hind hcard hconj k i_dual]
  simp only [hchar_dual]

end CompleteFamily
end BinomialCharacterExpansion

/-! ### 4. Regular Representation, Simultaneous Eigenbases, and Conjugation Invariance -/

section RegularRepresentationOps

/-- Left regular representation of `G` on `G → ℂ`, `(leftRegularFunRep G s f) g = f (s⁻¹ * g)`. -/
def leftRegularFunRep (G : Type*) [Group G] : Representation ℂ G (G → ℂ) where
  toFun s := { toFun f g := f (s⁻¹ * g), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  map_one' := by ext f g; simp
  map_mul' s t := by ext f g; simp [mul_assoc]

@[simp, grind =] theorem leftRegularFunRep_apply {G : Type*} [Group G] (s : G) (f : G → ℂ)
    (g : G) : leftRegularFunRep G s f g = f (s⁻¹ * g) := (rfl)

/-- Canonical `ℂ`-linear equivalence between `MonoidAlgebra ℂ G` and `G → ℂ`. -/
noncomputable def groupAlgebraEquivFun (G : Type*) [Fintype G] :
    MonoidAlgebra ℂ G ≃ₗ[ℂ] (G → ℂ) :=
  (MonoidAlgebra.coeffLinearEquiv ℂ (M := G)).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ G)

@[simp, grind =] theorem groupAlgebraEquivFun_apply {G : Type*} [Fintype G]
    (x : MonoidAlgebra ℂ G) (g : G) : groupAlgebraEquivFun G x g = x.coeff g := (rfl)

/-- Equivariant equivalence between `Representation.leftRegular ℂ G` and `leftRegularFunRep G`. -/
noncomputable def leftRegularEquivLeftRegularFunRep (G : Type*) [Group G] [Fintype G] :
    (Representation.leftRegular ℂ G).Equiv (leftRegularFunRep G) :=
  Representation.Equiv.mk (groupAlgebraEquivFun G) fun s ↦ by
    refine LinearMap.ext fun x ↦ funext fun g ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, groupAlgebraEquivFun_apply,
      leftRegularFunRep_apply]
    exact Representation.coeff_ofMulAction s x g

/-- Group-algebra element `∑ s : G, MonoidAlgebra.single s (ω s)` representing `ω` in `ℂ[G]`. -/
noncomputable def weightGroupAlgebra {G : Type*} [Fintype G] (ω : G → ℂ) : MonoidAlgebra ℂ G :=
  ∑ s : G, MonoidAlgebra.single s (ω s)

theorem weightGroupAlgebra_def {G : Type*} [Fintype G] (ω : G → ℂ) :
    weightGroupAlgebra ω = ∑ s : G, MonoidAlgebra.single s (ω s) := (rfl)

section
variable {G : Type*} [Group G]

/-- `regularWalkOp ω` equals `TauCeti.fourierTransform ω (leftRegularFunRep G)`. -/
theorem regularWalkOp_eq_fourierTransform_leftRegularFunRep [Fintype G] (ω : G → ℂ) :
    regularWalkOp ω = TauCeti.fourierTransform ω (leftRegularFunRep G) := by
  ext f g; rw [regularWalkOp_apply, TauCeti.fourierTransform_apply]; simp [Finset.sum_apply]

theorem regularWalkOp_single_apply [Fintype G] [DecidableEq G] (ω : G → ℂ) (h g : G) :
    regularWalkOp ω (Pi.single h (1 : ℂ)) g = ω (g * h⁻¹) := by
  rw [regularWalkOp_apply, Finset.sum_eq_single (g * h⁻¹)]
  · simp
  · intro s _ hs; simp [show s⁻¹ * g ≠ h from fun heq ↦ hs (by rw [← heq]; group)]
  · intro hg; exact absurd (Finset.mem_univ (g * h⁻¹)) hg

/-- Expansion of `regularWalkOp ω (Pi.single h 1)` in the standard indicator basis `{δ_g}`. -/
theorem regularWalkOp_single [Fintype G] [DecidableEq G] (ω : G → ℂ) (h : G) :
    regularWalkOp ω (Pi.single h (1 : ℂ)) =
      ∑ g : G, ω (g * h⁻¹) • Pi.single g (1 : ℂ) := by
  funext x; rw [regularWalkOp_single_apply, Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro g _ hg; simp [hg.symm]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Matrix of `regularWalkOp ω` in `Pi.basisFun ℂ G` is `(TauCeti.rightWalkMatrix ω)ᵀ`. -/
theorem toMatrix_regularWalkOp_piBasisFun [Fintype G] [DecidableEq G] (ω : G → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ G) (Pi.basisFun ℂ G) (regularWalkOp ω) =
      (TauCeti.rightWalkMatrix ω)ᵀ := by
  ext g h
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, regularWalkOp_single_apply,
    Matrix.transpose_apply, TauCeti.rightWalkMatrix_apply]

/-- When `∀ s, ω s⁻¹ = ω s`, the matrix of `regularWalkOp ω` in `Pi.basisFun ℂ G` equals
`TauCeti.rightWalkMatrix ω`. -/
theorem toMatrix_regularWalkOp_piBasisFun_of_symmetric [Fintype G] [DecidableEq G] {ω : G → ℂ}
    (hinv : ∀ s : G, ω s⁻¹ = ω s) :
    LinearMap.toMatrix (Pi.basisFun ℂ G) (Pi.basisFun ℂ G) (regularWalkOp ω) =
      TauCeti.rightWalkMatrix ω := by
  rw [toMatrix_regularWalkOp_piBasisFun]; ext g h
  simp only [Matrix.transpose_apply, TauCeti.rightWalkMatrix_apply]
  rw [show g * h⁻¹ = (h * g⁻¹)⁻¹ by group, hinv]

/-- Left multiplication by `weightGroupAlgebra ω` in `ℂ[G]` intertwines
`regularWalkOp ω`. -/
theorem groupAlgebraEquivFun_weightGroupAlgebra_mul [Fintype G] (ω : G → ℂ)
    (x : MonoidAlgebra ℂ G) : groupAlgebraEquivFun G (weightGroupAlgebra ω * x) =
      regularWalkOp ω (groupAlgebraEquivFun G x) := by
  classical
  funext g
  rw [groupAlgebraEquivFun_apply, regularWalkOp_apply, weightGroupAlgebra_def,
    Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [groupAlgebraEquivFun_apply]
  exact MonoidAlgebra.coeff_single_mul_eq_mul_coeff (s⁻¹ * g) fun m _ ↦
    ⟨fun hm ↦ by rw [← hm, inv_mul_cancel_left], fun hm ↦ by rw [hm, mul_inv_cancel_left]⟩

/-- For symmetric `ω : G → ℂ`, left multiplication by `weightGroupAlgebra ω` in `ℂ[G]` corresponds
under `groupAlgebraEquivFun` to `Matrix.toLin' (TauCeti.rightWalkMatrix ω)`. -/
theorem groupAlgebraEquivFun_weightGroupAlgebra_mul_of_symmetric [Fintype G] [DecidableEq G]
    {ω : G → ℂ} (hinv : ∀ s : G, ω s⁻¹ = ω s) (x : MonoidAlgebra ℂ G) :
    groupAlgebraEquivFun G (weightGroupAlgebra ω * x) =
      Matrix.toLin' (TauCeti.rightWalkMatrix ω) (groupAlgebraEquivFun G x) := by
  rw [groupAlgebraEquivFun_weightGroupAlgebra_mul,
    regularWalkOp_eq_toLin'_rightWalkMatrix hinv]

end
end RegularRepresentationOps

section SimultaneousEigenbasis
variable {G : Type*} [Group G]

private lemma exists_unitary_equiv [Finite G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    ∃ σ : Representation ℂ G (EuclideanSpace ℂ (Fin (Module.finrank ℂ V))),
      σ.IsIrreducible ∧ (∀ g u v, ⟪σ g u, σ g v⟫_ℂ = ⟪u, v⟫_ℂ) ∧ Nonempty (ρ.Equiv σ) := by
  let _ : Fintype G := Fintype.ofFinite G; let d := Module.finrank ℂ V
  let e₀ : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d) :=
    (Module.finBasis ℂ V).equiv (EuclideanSpace.basisFun (Fin d) ℂ).toBasis (Equiv.refl _)
  let π₀ : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin d)) :=
    ContRepresentation.ofMonoidHom
      { toFun g := LinearMap.toContinuousLinearMap (e₀.conj (ρ g))
        map_one' := by ext x; simp
        map_mul' g h := by ext x; simp }
  obtain ⟨e₁, he₁⟩ := ContRepresentation.exists_isUnitary_congr_of_finite π₀
  let σ : Representation ℂ G (EuclideanSpace ℂ (Fin d)) :=
    (ContinuousLinearEquiv.congr e₁ π₀).toRepresentation
  have hσ_eq : ∀ g v, e₁ (e₀ (ρ g v)) = σ g (e₁ (e₀ v)) := fun g v ↦ by
    have hint := (π₀.congrEquiv e₁).toContIntertwiningMap.isIntertwining g (e₀ v)
    simp only [ContRepresentation.Equiv.coe_toContIntertwiningMap,
      ContRepresentation.congrEquiv_apply] at hint
    change e₁ (e₀ (ρ g v)) = (e₁.congr π₀) g (e₁ (e₀ v)); rw [← hint]; congr 1
    change e₀ (ρ g v) = LinearMap.toContinuousLinearMap (e₀.conj (ρ g)) (e₀ v); simp
  let φ : ρ.Equiv σ := Representation.Equiv.mk (e₀.trans e₁.toLinearEquiv)
    fun g ↦ LinearMap.ext fun v ↦ hσ_eq g v
  exact ⟨σ, Representation.isIrreducible_of_linearEquiv φ.toLinearEquiv hσ_eq hρ,
    fun g u v ↦ he₁.inner_map_map g u v, ⟨φ⟩⟩

private lemma sum_finrank_sq_eq_card [Fintype G] {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) :
    ∑ i : ι, (Module.finrank ℂ (V i)) ^ 2 = Fintype.card G := by
  have hinv : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h1 := TauCeti.ClassFunction.card_conjClass_mul_sum_char_mul_char_inv
    ρ hind hcard (1 : G) (1 : G)
  have hcarrier : (ConjClasses.mk (1 : G)).carrier = {1} := by ext y; simp
  have hcard1 : (Nat.card (ConjClasses.mk (1 : G)).carrier : ℂ) = 1 := by rw [hcarrier]; simp
  rw [hcard1, one_mul, inv_one, ite_eq_left (IsConj.refl 1), Nat.card_eq_fintype_card] at h1
  have hsum : ((∑ i : ι, (Module.finrank ℂ (V i)) ^ 2 : ℕ) : ℂ) = (Fintype.card G : ℂ) := by
    simp only [Nat.cast_sum, sq]; simpa [Representation.char_one] using h1
  exact Nat.cast_injective hsum

private noncomputable def unitaryMatrixCoeffBasisAux [Finite G]
    {ι : Type*} [Finite ι] {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (σ : ∀ i, Representation ℂ G (W i)) [hσ : ∀ i, (σ i).IsIrreducible]
    (hσ_ind : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (hσ_unit : ∀ i g u v, ⟪σ i g u, σ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (d : ι → ℕ) (hd : ∀ i, Module.finrank ℂ (W i) = d i)
    (eb : ∀ i, OrthonormalBasis (Fin (d i)) ℂ (W i)) :
    Module.Basis (Σ i : ι, Fin (d i) × Fin (d i)) ℂ (G → ℂ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G; let _ : Fintype ι := Fintype.ofFinite ι
  let ψ (x : Σ i : ι, Fin (d i) × Fin (d i)) : G → ℂ :=
    fun g ↦ star ⟪σ x.1 g (eb x.1 x.2.1), eb x.1 x.2.2⟫_ℂ
  have hψ_entry (i : ι) (a c : Fin (d i)) (s : G) :
      ψ ⟨i, a, c⟩ s = LinearMap.toMatrix (eb i).toBasis (eb i).toBasis (σ i s) c a := by
    simp only [ψ, RCLike.star_def, inner_conj_symm, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
  have hli : LinearIndependent ℂ ψ := by
    rw [Fintype.linearIndependent_iff]; intro c hc ⟨i, a, b⟩
    have hpair : (Fintype.card G : ℂ)⁻¹ *
        ∑ s : G, (∑ y : Σ j : ι, Fin (d j) × Fin (d j), c y * ψ y s) *
          star (ψ ⟨i, a, b⟩ s) = 0 := by
      have hzero : ∀ s : G, (∑ y, c y * ψ y s) = 0 := fun s ↦ by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc s
      simp [hzero]
    rw [Finset.sum_congr rfl fun s _ ↦ Finset.sum_mul .., Finset.sum_comm, Finset.mul_sum] at hpair
    have hterm : ∀ y : Σ j : ι, Fin (d j) × Fin (d j),
        (Fintype.card G : ℂ)⁻¹ * ∑ s : G, c y * ψ y s * star (ψ ⟨i, a, b⟩ s) =
          if y = ⟨i, a, b⟩ then c ⟨i, a, b⟩ * (d i : ℂ)⁻¹ else 0 := by
      rintro ⟨j, c', d'⟩
      have hmul : ∑ s : G, c ⟨j, c', d'⟩ * ψ ⟨j, c', d'⟩ s * star (ψ ⟨i, a, b⟩ s) =
          c ⟨j, c', d'⟩ * ∑ s : G, ψ ⟨j, c', d'⟩ s * star (ψ ⟨i, a, b⟩ s) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hmul, mul_left_comm]
      have horth := TauCeti.schur_orthogonality_matrix_entry_unitary (G := G) σ hσ_ind hσ_unit eb
        (i := j) (j := i) d' c' b a
      rw [Finset.sum_congr rfl fun s _ ↦ by rw [← hψ_entry, ← hψ_entry]] at horth; rw [horth]
      by_cases hji : j = i
      · subst hji; simp only [dite_true]
        by_cases hbd : d' = b ∧ c' = a
        · obtain ⟨rfl, rfl⟩ := hbd; simp [hd j]
        · have hne : (⟨j, c', d'⟩ : Σ k : ι, Fin (d k) × Fin (d k)) ≠ ⟨j, a, b⟩ := fun heq ↦
            have hp := eq_of_heq (Sigma.ext_iff.mp heq).2
            hbd ⟨(Prod.ext_iff.mp hp).2, (Prod.ext_iff.mp hp).1⟩
          rw [ite_eq_right hbd, ite_eq_right hne, mul_zero]
      · have hne : (⟨j, c', d'⟩ : Σ k : ι, Fin (d k) × Fin (d k)) ≠ ⟨i, a, b⟩ :=
          fun heq ↦ hji (Sigma.ext_iff.mp heq).1
        rw [dite_eq_right hji, ite_eq_right hne, mul_zero]
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)] at hpair
    have hd_ne : (d i : ℂ) ≠ 0 := by
      rw [← hd i]; exact Representation.IsIrreducible.natCast_finrank_ne_zero (ρ := σ i) (hσ i)
    exact (mul_eq_zero.mp hpair).resolve_right (inv_ne_zero hd_ne)
  have hcard_eq : Fintype.card (Σ i : ι, Fin (d i) × Fin (d i)) = Module.finrank ℂ (G → ℂ) := by
    rw [Module.finrank_pi, Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin, ← sq, ← hd]
    exact sum_finrank_sq_eq_card σ hσ_ind hcard
  exact basisOfLinearIndependentOfCardEqFinrank' ψ hli hcard_eq

section UnitaryBasis
variable {ι : Type*} [Finite ι] {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))
  (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
  (eb : ∀ i, OrthonormalBasis (Fin (Module.finrank ℂ (V i))) ℂ (V i))

/-- Explicit matrix-coefficient basis of `G → ℂ` for a complete unitary family of irreducible
representations `{ρ_i}` and orthonormal bases `{eb_i}`. -/
@[no_expose] noncomputable def unitaryMatrixCoeffBasis [Finite G] :
    Module.Basis (Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i)))
      ℂ (G → ℂ) :=
  unitaryMatrixCoeffBasisAux ρ hind hcard hunit (fun i ↦ Module.finrank ℂ (V i)) (fun _ ↦ rfl) eb

@[simp, grind =] theorem unitaryMatrixCoeffBasis_apply [Finite G]
    (i : ι) (a c : Fin (Module.finrank ℂ (V i))) (g : G) :
    unitaryMatrixCoeffBasis ρ hind hcard hunit eb ⟨i, a, c⟩ g =
      star ⟪ρ i g (eb i a), eb i c⟫_ℂ := by
  classical
  simp [unitaryMatrixCoeffBasis, unitaryMatrixCoeffBasisAux,
    coe_basisOfLinearIndependentOfCardEqFinrank']

/-- Every vector of `unitaryMatrixCoeffBasis` is an eigenvector of `rightWalkMatrix ω` for any
conjugation-invariant `ω : G → ℂ`. -/
theorem unitaryMatrixCoeffBasis_apply_rightWalkMatrix [Fintype G] [DecidableEq G]
    {ω : G → ℂ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s)
    (i : ι) (a c : Fin (Module.finrank ℂ (V i))) :
    Matrix.toLin' (TauCeti.rightWalkMatrix ω)
        (unitaryMatrixCoeffBasis ρ hind hcard hunit eb ⟨i, a, c⟩) =
      cayleyEigenvalue ω (ρ i) •
        unitaryMatrixCoeffBasis ρ hind hcard hunit eb ⟨i, a, c⟩ := by
  have hmem := star_matrixCoeff_mem_eigenspace_rightWalkMatrix (ρ i) hconj (eb i a) (eb i c)
  rw [Module.End.mem_eigenspace_iff] at hmem
  rw [show unitaryMatrixCoeffBasis ρ hind hcard hunit eb ⟨i, a, c⟩ =
    fun g ↦ star ⟪ρ i g (eb i a), eb i c⟫_ℂ from
      funext fun g ↦ unitaryMatrixCoeffBasis_apply ρ hind hcard hunit eb i a c g]
  exact hmem

end UnitaryBasis

private noncomputable def unitaryModelRep [Finite G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    Representation ℂ G (EuclideanSpace ℂ (Fin (Module.finrank ℂ V))) :=
  (exists_unitary_equiv ρ).choose

section RockmorePeterWeyl
variable {ι : Type*} [Finite ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

/-- The **$\omega$-independent Rockmore–Peter–Weyl eigenbasis** of `G → ℂ` attached to a complete
family `{ρ_i}` of pairwise inequivalent irreducible complex representations. -/
@[no_expose] noncomputable def rockmorePeterWeylBasis [Finite G] :
    Module.Basis (Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i)))
      ℂ (G → ℂ) := by
  let σ : ∀ i, Representation ℂ G (EuclideanSpace ℂ (Fin (Module.finrank ℂ (V i)))) :=
    fun i ↦ unitaryModelRep (ρ i)
  have hσ_irr : ∀ i, (σ i).IsIrreducible := fun i ↦ (exists_unitary_equiv (ρ i)).choose_spec.1
  have hσ_ind : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)) := fun i j hij ↦
    ⟨fun e ↦ (hind hij).elim ((exists_unitary_equiv (ρ i)).choose_spec.2.2.some.trans
      (e.trans (exists_unitary_equiv (ρ j)).choose_spec.2.2.some.symm))⟩
  exact unitaryMatrixCoeffBasisAux σ hσ_ind hcard
    (fun i g u v ↦ (exists_unitary_equiv (ρ i)).choose_spec.2.1 g u v)
    (fun i ↦ Module.finrank ℂ (V i)) (fun _ ↦ finrank_euclideanSpace_fin)
    (fun i ↦ EuclideanSpace.basisFun (Fin (Module.finrank ℂ (V i))) ℂ)

/-- Simultaneous diagonalization: `rockmorePeterWeylBasis ρ hind hcard` diagonalizes
`Matrix.toLin' (TauCeti.rightWalkMatrix ω)` for every conjugation-invariant `ω : G → ℂ`. -/
theorem rockmorePeterWeylBasis_apply_rightWalkMatrix [Fintype G] [DecidableEq G]
    {ω : G → ℂ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s)
    (i : ι) (a c : Fin (Module.finrank ℂ (V i))) :
    Matrix.toLin' (TauCeti.rightWalkMatrix ω) (rockmorePeterWeylBasis ρ hind hcard ⟨i, a, c⟩) =
      cayleyEigenvalue ω (ρ i) • rockmorePeterWeylBasis ρ hind hcard ⟨i, a, c⟩ := by
  classical
  let σ : ∀ j, Representation ℂ G (EuclideanSpace ℂ (Fin (Module.finrank ℂ (V j)))) :=
    fun j ↦ unitaryModelRep (ρ j)
  have hσ_irr : ∀ j, (σ j).IsIrreducible := fun j ↦ (exists_unitary_equiv (ρ j)).choose_spec.1
  let eb (j : ι) := EuclideanSpace.basisFun (Fin (Module.finrank ℂ (V j))) ℂ
  have hval : rockmorePeterWeylBasis ρ hind hcard ⟨i, a, c⟩ =
      fun g ↦ star ⟪σ i g (eb i a), eb i c⟫_ℂ := by
    funext g; simp only [rockmorePeterWeylBasis, unitaryMatrixCoeffBasisAux,
      coe_basisOfLinearIndependentOfCardEqFinrank']; rfl
  rw [hval]
  have heq : Nonempty ((ρ i).Equiv (σ i)) := (exists_unitary_equiv (ρ i)).choose_spec.2.2
  have hmem := star_matrixCoeff_mem_eigenspace_rightWalkMatrix (σ i) hconj (eb i a) (eb i c)
  rw [Module.End.mem_eigenspace_iff, ← cayleyEigenvalue_eq_of_equiv ω heq.some] at hmem
  exact hmem

/-- Simultaneous diagonalization of `rightWalkMatrix` and `regularWalkOp` on `binomialWeight ω k`
for all `k : ℕ` using `rockmorePeterWeylBasis ρ hind hcard`. -/
theorem rockmorePeterWeylBasis_apply_binomialWeight [Fintype G] [DecidableEq G]
    (ω : G → ℕ) [hω : IsNormalWeight ω] (k : ℕ) (i : ι) (a c : Fin (Module.finrank ℂ (V i))) :
    Matrix.toLin' (TauCeti.rightWalkMatrix (fun g ↦ (binomialWeight ω k g : ℂ)))
        (rockmorePeterWeylBasis ρ hind hcard ⟨i, a, c⟩) =
      cayleyEigenvalue (fun g ↦ (binomialWeight ω k g : ℂ)) (ρ i) •
        rockmorePeterWeylBasis ρ hind hcard ⟨i, a, c⟩ ∧
    regularWalkOp (fun g ↦ (binomialWeight ω k g : ℂ))
        (rockmorePeterWeylBasis ρ hind hcard ⟨i, a, c⟩) =
      cayleyEigenvalue (fun g ↦ (binomialWeight ω k g : ℂ)) (ρ i) •
        rockmorePeterWeylBasis ρ hind hcard ⟨i, a, c⟩ := by
  have hbin : IsNormalWeight (binomialWeight ω k) := hω.binomialWeight k
  have heig := rockmorePeterWeylBasis_apply_rightWalkMatrix ρ hind hcard
    (ω := fun g ↦ (binomialWeight ω k g : ℂ))
    (fun s t ↦ congrArg (Nat.cast (R := ℂ)) (hbin.conj_eq s t)) i a c
  refine ⟨heig, ?_⟩
  rw [regularWalkOp_eq_toLin'_rightWalkMatrix
    (fun (g : G) ↦ congrArg (Nat.cast (R := ℂ)) (hbin.inv_eq g))]
  exact heig

end RockmorePeterWeyl

/-- Explicit `Module.Basis` of the `μ`-eigenspace of `Matrix.toLin' (TauCeti.rightWalkMatrix ω)`
obtained by restricting `rockmorePeterWeylBasis`. -/
@[no_expose] noncomputable def eigenspaceBasisRightWalkMatrix [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℂ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (μ : ℂ) :
    Module.Basis
      {x : Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i)) //
        cayleyEigenvalue ω (ρ x.1) = μ}
      ℂ (Module.End.eigenspace (Matrix.toLin' (TauCeti.rightWalkMatrix ω)) μ) := by
  classical
  let b := rockmorePeterWeylBasis ρ hind hcard
  let hb := fun (x : Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i))) ↦
    rockmorePeterWeylBasis_apply_rightWalkMatrix ρ hind hcard hconj x.1 x.2.1 x.2.2
  let bSub (x : {x : Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i)) //
      cayleyEigenvalue ω (ρ x.1) = μ}) :
      Module.End.eigenspace (Matrix.toLin' (TauCeti.rightWalkMatrix ω)) μ :=
    ⟨b x.1, by rw [Module.End.mem_eigenspace_iff, hb x.1, x.2]⟩
  have hli : LinearIndependent ℂ bSub :=
    (b.linearIndependent.comp Subtype.val Subtype.coe_injective).of_comp
      (Module.End.eigenspace (Matrix.toLin' (TauCeti.rightWalkMatrix ω)) μ).subtype
  refine Module.Basis.mk hli fun v _ ↦ ?_
  have hv := Module.End.mem_eigenspace_iff.mp v.2
  have hcoeff : ∀ x, b.repr v.1 x * cayleyEigenvalue ω (ρ x.1) = b.repr v.1 x * μ := by
    have hT : Matrix.toLin' (TauCeti.rightWalkMatrix ω) v.1 =
        ∑ x, (b.repr v.1 x * cayleyEigenvalue ω (ρ x.1)) • b x := by
      conv_lhs => rw [← b.sum_repr v.1]
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, hb, smul_smul]
    have hμ : μ • v.1 = ∑ x, (b.repr v.1 x * μ) • b x := by
      conv_lhs => rw [← b.sum_repr v.1]
      simp_rw [Finset.smul_sum, smul_smul, mul_comm μ]
    have hdiff : ∑ x, (b.repr v.1 x * cayleyEigenvalue ω (ρ x.1) -
        b.repr v.1 x * μ) • b x = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hT, ← hμ, hv, sub_self]
    exact fun x ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ hdiff x)
  have hzero : ∀ x, cayleyEigenvalue ω (ρ x.1) ≠ μ → b.repr v.1 x = 0 := fun x hx ↦
    (mul_eq_zero.mp (by linear_combination hcoeff x)).resolve_right (sub_ne_zero.mpr hx)
  have hv_sum : v = ∑ x : {x // cayleyEigenvalue ω (ρ x.1) = μ},
      b.repr v.1 x.1 • bSub x := by
    apply Subtype.ext; simp only [Submodule.coe_sum, SetLike.val_smul, bSub]
    calc v.1 = ∑ x, b.repr v.1 x • b x := (b.sum_repr v.1).symm
      _ = ∑ x ∈ Finset.univ.filter (fun x ↦ cayleyEigenvalue ω (ρ x.1) = μ),
            b.repr v.1 x • b x := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by
            split_ifs with hx <;> [rfl; simp [hzero x hx]]
      _ = ∑ x : {x // cayleyEigenvalue ω (ρ x.1) = μ}, b.repr v.1 x.1 • b x.1 :=
        Finset.sum_subtype _ (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
          (fun x ↦ b.repr v.1 x • b x)
  rw [hv_sum]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

@[simp] theorem eigenspaceBasisRightWalkMatrix_apply [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℂ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) (μ : ℂ)
    (x : {x : Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i)) //
      cayleyEigenvalue ω (ρ x.1) = μ}) :
    (eigenspaceBasisRightWalkMatrix ρ hind hcard hconj μ x : G → ℂ) =
      rockmorePeterWeylBasis ρ hind hcard x.1 := by
  classical
  simp [eigenspaceBasisRightWalkMatrix]

end SimultaneousEigenbasis

section ConjugationInvarianceAndRealBasis
variable {G : Type*} [Group G] [Fintype G]

/-- Inversion invariance of `ω` implies $\lambda_{\rho^*}(\omega) = \lambda_\rho(\omega)$. -/
theorem cayleyEigenvalue_dual_eq_of_isSymmetric (ω : G → ℂ) (hinv : ∀ g : G, ω g⁻¹ = ω g)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    cayleyEigenvalue ω ρ.dual = cayleyEigenvalue ω ρ := by
  rw [cayleyEigenvalue_def, cayleyEigenvalue_def, Subspace.dual_finrank_eq]
  exact congrArg (· / _) (Fintype.sum_equiv (Equiv.inv G) _ _
    fun g ↦ by simp [Representation.char_dual, hinv g])

/-- Reality of `ω : G → ℝ` implies $\lambda_{\rho^*}(\omega) = \overline{\lambda_\rho(\omega)}$. -/
theorem cayleyEigenvalue_dual_eq_star_of_real (ω : G → ℝ) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ.dual =
      star (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ) := by
  rw [cayleyEigenvalue_def, cayleyEigenvalue_def, Subspace.dual_finrank_eq,
    star_div₀, star_sum, star_natCast]
  exact congrArg (· / _) (Finset.sum_congr rfl fun g _ ↦ by
    rw [star_mul', RCLike.star_def, Complex.conj_ofReal, Representation.char_dual,
      ← Representation.conj_char, mul_comm])

/-- For normal `ω : G → ℕ`, $\lambda_{\rho^*}(\omega) = \lambda_\rho(\omega) =
\overline{\lambda_\rho(\omega)}$. -/
theorem cayleyEigenvalue_dual_eq_self_of_isNormalWeight (ω : G → ℕ) [hω : IsNormalWeight ω]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ.dual =
        cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ ∧
      star (cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ) =
        cayleyEigenvalue (fun g ↦ (ω g : ℂ)) ρ := by
  have h1 := cayleyEigenvalue_dual_eq_of_isSymmetric (fun g ↦ (ω g : ℂ))
    (fun g ↦ congrArg Nat.cast (hω.inv_eq g)) ρ
  exact ⟨h1, by
    simpa [← h1] using (cayleyEigenvalue_dual_eq_star_of_real (fun g ↦ (ω g : ℝ)) ρ).symm⟩

/-- Complex conjugation preserves every real `μ`-eigenspace of `rightWalkMatrix` for real `ω`. -/
theorem star_mem_eigenspace_rightWalkMatrix_of_real [DecidableEq G] (ω : G → ℝ) (μ : ℝ)
    {v : G → ℂ} (hv : v ∈ Module.End.eigenspace
      (Matrix.toLin' (TauCeti.rightWalkMatrix (fun g ↦ (ω g : ℂ)))) (μ : ℂ)) :
    (fun g ↦ star (v g)) ∈ Module.End.eigenspace
      (Matrix.toLin' (TauCeti.rightWalkMatrix (fun g ↦ (ω g : ℂ)))) (μ : ℂ) := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢; funext s
  simpa [Matrix.toLin'_apply, TauCeti.rightWalkMatrix_mulVec, RCLike.star_def, star_sum,
    star_mul'] using congrArg star (congrFun hv s)

/-- Real part of any complex `μ`-eigenvector lies in the real `μ`-eigenspace of
`realRightWalkMatrix`. -/
theorem re_mem_eigenspace_realRightWalkMatrix [DecidableEq G] (ω : G → ℝ) (μ : ℝ) {v : G → ℂ}
    (hv : v ∈ Module.End.eigenspace
      (Matrix.toLin' (TauCeti.rightWalkMatrix (fun g ↦ (ω g : ℂ)))) (μ : ℂ)) :
    (fun g ↦ (v g).re) ∈
      Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix ω)) μ := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢; funext s
  simpa [Matrix.toLin'_apply, TauCeti.rightWalkMatrix_mulVec,
    realRightWalkMatrix_mulVec] using congrArg Complex.re (congrFun hv s)

/-- Imaginary part of any complex `μ`-eigenvector lies in the real `μ`-eigenspace of
`realRightWalkMatrix`. -/
theorem im_mem_eigenspace_realRightWalkMatrix [DecidableEq G] (ω : G → ℝ) (μ : ℝ) {v : G → ℂ}
    (hv : v ∈ Module.End.eigenspace
      (Matrix.toLin' (TauCeti.rightWalkMatrix (fun g ↦ (ω g : ℂ)))) (μ : ℂ)) :
    (fun g ↦ (v g).im) ∈
      Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix ω)) μ := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢; funext s
  simpa [Matrix.toLin'_apply, TauCeti.rightWalkMatrix_mulVec,
    realRightWalkMatrix_mulVec] using congrArg Complex.im (congrFun hv s)

/-- Existence of a pairwise orthogonal real eigenbasis of `G → ℝ` for every binomial Cayley graph
`binomialWeight ω k` attached to a normal weight `ω : G → ℕ`. -/
theorem exists_real_eigenbasis_binomialWeight [DecidableEq G]
    {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (ω : G → ℕ) [hω : IsNormalWeight ω] (k : ℕ) :
    ∃ b : Module.Basis
        (Σ i : ι, Fin (Module.finrank ℂ (V i)) × Fin (Module.finrank ℂ (V i))) ℝ (G → ℝ),
      (∀ i a c, Matrix.toLin' (realRightWalkMatrix (fun g ↦ (binomialWeight ω k g : ℝ)))
          (b ⟨i, a, c⟩) =
        (cayleyEigenvalue (fun g ↦ (binomialWeight ω k g : ℂ)) (ρ i)).re •
          b ⟨i, a, c⟩) ∧
      (∀ x y, x ≠ y → dotProduct (b x) (b y) = 0) ∧ (∀ x, dotProduct (b x) (b x) = 1) :=
  have hbin : IsNormalWeight (binomialWeight ω k) := hω.binomialWeight k
  exists_real_eigenbasis_realRightWalkMatrix ρ hind hcard
    (fun g ↦ congrArg Nat.cast (hbin.inv_eq g)) (fun s t ↦ congrArg Nat.cast (hbin.conj_eq s t))

end ConjugationInvarianceAndRealBasis

/-! ### 5. Genuine Non-Abelian Witness on $S_3$ (`Equiv.Perm (Fin 3)`) -/

section SymmetricThreeWitness

/-- Fixed-point count weight on $S_3 = \mathrm{Equiv.Perm (Fin 3)}$. -/
def permFinThreeFixedPointWeight (σ : Equiv.Perm (Fin 3)) : ℕ :=
  (Finset.univ.filter fun x : Fin 3 ↦ σ x = x).card

theorem permFinThreeFixedPointWeight_def (σ : Equiv.Perm (Fin 3)) :
    permFinThreeFixedPointWeight σ = (Finset.univ.filter fun x : Fin 3 ↦ σ x = x).card := (rfl)

@[simp, grind =]
theorem permFinThreeFixedPointWeight_one : permFinThreeFixedPointWeight 1 = 3 := by decide

@[simp, grind =]
theorem permFinThreeFixedPointWeight_swap_zero_one :
    permFinThreeFixedPointWeight (Equiv.swap 0 1) = 1 := by decide

@[simp, grind =]
theorem permFinThreeFixedPointWeight_finRotate_three :
    permFinThreeFixedPointWeight (finRotate 3) = 0 := by decide

/-- `permFinThreeFixedPointWeight` is a normal weight on $S_3$. -/
instance instIsNormalWeightPermFinThreeFixedPointWeight :
    IsNormalWeight permFinThreeFixedPointWeight where
  inv_eq σ := by
    simp only [permFinThreeFixedPointWeight_def]
    refine Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h) (fun y hy ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (Equiv.Perm.inv_eq_iff_eq.mp hx).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.inv_eq_iff_eq.mpr hy.symm⟩,
        rfl⟩
  conj_eq σ τ := by
    simp only [permFinThreeFixedPointWeight_def]
    refine Finset.card_bij (fun x _ ↦ τ⁻¹ x) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ τ.symm.injective h) (fun y hy ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simpa [Equiv.Perm.mul_apply] using congrArg τ.symm hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨τ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa [Equiv.Perm.mul_apply] using congrArg τ hy

private lemma permFinThreeFixedPointWeight_eigenvalues (k : ℕ) :
    (cayleyEigenvalue (fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℂ))
        (permFinThreeIrreps 0)).re =
      (Nat.choose 3 k : ℝ) + 3 * (Nat.choose 1 k : ℝ) + 2 * (Nat.choose 0 k : ℝ) ∧
    (cayleyEigenvalue (fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℂ))
        (permFinThreeIrreps 1)).re =
      (Nat.choose 3 k : ℝ) - 3 * (Nat.choose 1 k : ℝ) + 2 * (Nat.choose 0 k : ℝ) ∧
    (cayleyEigenvalue (fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℂ))
        (permFinThreeIrreps 2)).re = (Nat.choose 3 k : ℝ) - (Nat.choose 0 k : ℝ) := by
  have hbin := IsNormalWeight.binomialWeight instIsNormalWeightPermFinThreeFixedPointWeight k
  have heig := cayleyEigenvalue_permFinThreeIrreps
    (ω := fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℝ))
    (fun s t ↦ congrArg (Nat.cast (R := ℝ)) (hbin.conj_eq s t))
  simp only [Complex.ofReal_natCast, binomialWeight_apply, permFinThreeFixedPointWeight_one,
    permFinThreeFixedPointWeight_swap_zero_one,
    permFinThreeFixedPointWeight_finRotate_three] at heig
  exact heig

private lemma permFinThree_spec_and_mult (k : ℕ) (v0 v1 v2 : ℝ)
    (h0 : (cayleyEigenvalue (fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℂ))
      (permFinThreeIrreps 0)).re = v0)
    (h1 : (cayleyEigenvalue (fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℂ))
      (permFinThreeIrreps 1)).re = v1)
    (h2 : (cayleyEigenvalue (fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℂ))
      (permFinThreeIrreps 2)).re = v2) :
    spectrum ℝ (realRightWalkMatrix
      (fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℝ))) = {v0, v1, v2} ∧
    ∀ μ : ℝ, Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix
      (fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℝ)))) μ) =
      (if v0 = μ then 1 else 0) + (if v1 = μ then 1 else 0) + (if v2 = μ then 4 else 0) := by
  have hbin := IsNormalWeight.binomialWeight instIsNormalWeightPermFinThreeFixedPointWeight k
  have hs := spectrum_realRightWalkMatrix permFinThreeIrreps
    pairwise_isEmpty_equiv_permFinThreeIrreps card_conjClasses_perm_fin_three
    (ω := fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℝ))
    (fun g ↦ congrArg (Nat.cast (R := ℝ)) (hbin.inv_eq g))
    (fun s t ↦ congrArg (Nat.cast (R := ℝ)) (hbin.conj_eq s t))
  have hm := finrank_eigenspace_realRightWalkMatrix_of_isNormalWeight
    (binomialWeight permFinThreeFixedPointWeight k) permFinThreeIrreps
    pairwise_isEmpty_equiv_permFinThreeIrreps card_conjClasses_perm_fin_three
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [hs]; ext μ
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_natCast]
    constructor
    · rintro ⟨i, hi⟩; subst hi; fin_cases i
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
  · have hmμ := hm μ
    rw [Finset.sum_filter, Fin.sum_univ_three, Module.finrank_self,
      finrank_permFinThreeZeroSumSubmodule, h0, h1, h2] at hmμ
    simpa [add_assoc] using hmμ

private lemma permFinThree_deg (k : ℕ) :
    weightedDegree (binomialWeight permFinThreeFixedPointWeight k) =
      Nat.choose 3 k + 3 * Nat.choose 1 k + 2 * Nat.choose 0 k := by
  have h0 := (permFinThreeFixedPointWeight_eigenvalues k).1
  have htriv : (permFinThreeIrreps 0).character = fun _ ↦ 1 := by
    funext g
    have hid : (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ) g = LinearMap.id :=
      LinearMap.ext fun _ ↦ rfl
    change (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ).character g = 1
    simp [Representation.character, hid]
  rw [cayleyEigenvalue_def, htriv, Module.finrank_self, Nat.cast_one, div_one] at h0
  have hsum : ((weightedDegree (binomialWeight permFinThreeFixedPointWeight k) : ℕ) : ℝ) =
      (Nat.choose 3 k + 3 * Nat.choose 1 k + 2 * Nat.choose 0 k : ℕ) := by
    simp only [weightedDegree_def, Nat.cast_sum]
    have hre : (∑ g : Equiv.Perm (Fin 3),
        ((binomialWeight permFinThreeFixedPointWeight k g : ℕ) : ℂ) * 1).re =
        ∑ g : Equiv.Perm (Fin 3), (binomialWeight permFinThreeFixedPointWeight k g : ℝ) := by simp
    rw [hre] at h0; push_cast at h0 ⊢; linarith
  exact Nat.cast_injective hsum

/-- Complete non-abelian witness on $S_3 = \mathrm{Equiv.Perm (Fin 3)}$ with fixed-point weight
`permFinThreeFixedPointWeight`: non-commutativity, weighted degrees, exact spectra and
multiplicities for `k = 0, 1`, character coefficients `(1, 0, 1)`, and simultaneous
`rockmorePeterWeylBasis` diagonalization across all `k : ℕ`. -/
theorem witness_permFinThree_binomial_cayley :
    (Equiv.swap (0 : Fin 3) 1 * finRotate 3 ≠ finRotate 3 * Equiv.swap 0 1) ∧
    weightedDegree (binomialWeight permFinThreeFixedPointWeight 0) = 6 ∧
    weightedDegree (binomialWeight permFinThreeFixedPointWeight 1) = 6 ∧
    weightedDegree (binomialWeight permFinThreeFixedPointWeight 2) = 3 ∧
    weightedDegree (binomialWeight permFinThreeFixedPointWeight 3) = 1 ∧
    (spectrum ℝ (realRightWalkMatrix
        (fun g ↦ (binomialWeight permFinThreeFixedPointWeight 1 g : ℝ))) = {6, 0, 3} ∧
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix
        (fun g ↦ (binomialWeight permFinThreeFixedPointWeight 1 g : ℝ)))) 6) = 1 ∧
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix
        (fun g ↦ (binomialWeight permFinThreeFixedPointWeight 1 g : ℝ)))) 0) = 1 ∧
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix
        (fun g ↦ (binomialWeight permFinThreeFixedPointWeight 1 g : ℝ)))) 3) = 4) ∧
    (spectrum ℝ (realRightWalkMatrix
        (fun g ↦ (binomialWeight permFinThreeFixedPointWeight 0 g : ℝ))) = {6, 0} ∧
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix
        (fun g ↦ (binomialWeight permFinThreeFixedPointWeight 0 g : ℝ)))) 6) = 1 ∧
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (realRightWalkMatrix
        (fun g ↦ (binomialWeight permFinThreeFixedPointWeight 0 g : ℝ)))) 0) = 5) ∧
    (cayleyInner (fun g ↦ (permFinThreeFixedPointWeight g : ℂ))
        (permFinThreeIrreps 0).character = 1 ∧
      cayleyInner (fun g ↦ (permFinThreeFixedPointWeight g : ℂ))
        (permFinThreeIrreps 1).character = 0 ∧
      cayleyInner (fun g ↦ (permFinThreeFixedPointWeight g : ℂ))
        (permFinThreeIrreps 2).character = 1) ∧
    (∀ k : ℕ, ∀ i : Fin 3, ∀ a c : Fin (Module.finrank ℂ (permFinThreeIrrepSpace i)),
      Matrix.toLin' (TauCeti.rightWalkMatrix
          (fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℂ)))
        (rockmorePeterWeylBasis permFinThreeIrreps
          pairwise_isEmpty_equiv_permFinThreeIrreps
          card_conjClasses_perm_fin_three ⟨i, a, c⟩) =
        cayleyEigenvalue (fun g ↦ (binomialWeight permFinThreeFixedPointWeight k g : ℂ))
          (permFinThreeIrreps i) •
        rockmorePeterWeylBasis permFinThreeIrreps
          pairwise_isEmpty_equiv_permFinThreeIrreps
          card_conjClasses_perm_fin_three ⟨i, a, c⟩) := by
  have he1 := permFinThreeFixedPointWeight_eigenvalues 1
  have hsm1 := permFinThree_spec_and_mult 1 6 0 3
    (by rw [he1.1]; norm_num) (by rw [he1.2.1]; norm_num) (by rw [he1.2.2]; norm_num)
  have he0 := permFinThreeFixedPointWeight_eigenvalues 0
  have hsm0 := permFinThree_spec_and_mult 0 6 0 0
    (by rw [he0.1]; norm_num) (by rw [he0.2.1]; norm_num) (by rw [he0.2.2]; norm_num)
  have hset0 : ({6, 0, 0} : Set ℝ) = {6, 0} := by ext x; simp
  have hchar : cayleyInner (fun g ↦ (permFinThreeFixedPointWeight g : ℂ))
        (permFinThreeIrreps 0).character = 1 ∧
      cayleyInner (fun g ↦ (permFinThreeFixedPointWeight g : ℂ))
        (permFinThreeIrreps 1).character = 0 ∧
      cayleyInner (fun g ↦ (permFinThreeFixedPointWeight g : ℂ))
        (permFinThreeIrreps 2).character = 1 := by
    have hcard6 : (Fintype.card (Equiv.Perm (Fin 3)) : ℂ) = 6 := by
      rw [show Fintype.card (Equiv.Perm (Fin 3)) = 6 by decide]; norm_num
    have hcoe_val : ∀ i : Fin 3, cayleyEigenvalue
        (fun g ↦ (permFinThreeFixedPointWeight g : ℂ)) (permFinThreeIrreps i) =
        ((cayleyEigenvalue (fun g ↦ (binomialWeight permFinThreeFixedPointWeight 1 g : ℂ))
          (permFinThreeIrreps i)).re : ℂ) := fun i ↦ by
      have hof := ofReal_re_cayleyEigenvalue
        (ω := fun g ↦ (permFinThreeFixedPointWeight g : ℝ))
        (fun g ↦ by simp [IsNormalWeight.inv_eq g]) (permFinThreeIrreps i)
      simpa only [Complex.ofReal_natCast, binomialWeight_one] using hof.symm
    have h0 : cayleyEigenvalue (fun g ↦ (permFinThreeFixedPointWeight g : ℂ))
        (permFinThreeIrreps 0) = 6 := by rw [hcoe_val 0, he1.1]; norm_num
    have h1 : cayleyEigenvalue (fun g ↦ (permFinThreeFixedPointWeight g : ℂ))
        (permFinThreeIrreps 1) = 0 := by rw [hcoe_val 1, he1.2.1]; norm_num
    have h2 : cayleyEigenvalue (fun g ↦ (permFinThreeFixedPointWeight g : ℂ))
        (permFinThreeIrreps 2) = 3 := by rw [hcoe_val 2, he1.2.2]; norm_num
    have hc (i : Fin 3) := cayleyInner_eq_finrank_div_card_mul_cayleyEigenvalue_dual
      (fun g ↦ (permFinThreeFixedPointWeight g : ℂ)) (permFinThreeIrreps i)
    have hd (i : Fin 3) := (cayleyEigenvalue_dual_eq_self_of_isNormalWeight
      permFinThreeFixedPointWeight (permFinThreeIrreps i)).1
    have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
    rw [hd 0, h0, hcard6, Module.finrank_self] at hc0
    rw [hd 1, h1, hcard6, Module.finrank_self] at hc1
    rw [hd 2, h2, hcard6, finrank_permFinThreeZeroSumSubmodule] at hc2
    exact ⟨by rw [hc0]; norm_num, by rw [hc1]; norm_num, by rw [hc2]; norm_num⟩
  refine ⟨by decide, permFinThree_deg 0, permFinThree_deg 1, permFinThree_deg 2, permFinThree_deg 3,
    ⟨hsm1.1, by simp [hsm1.2 6], by simp [hsm1.2 0], by simp [hsm1.2 3]⟩,
    ⟨by rw [hsm0.1, hset0], by simp [hsm0.2 6], by simp [hsm0.2 0]⟩, hchar,
    fun k i a c ↦ (rockmorePeterWeylBasis_apply_binomialWeight permFinThreeIrreps
      pairwise_isEmpty_equiv_permFinThreeIrreps card_conjClasses_perm_fin_three
      permFinThreeFixedPointWeight k i a c).1⟩

end SymmetricThreeWitness

end Papers.arxiv_2305_11249
