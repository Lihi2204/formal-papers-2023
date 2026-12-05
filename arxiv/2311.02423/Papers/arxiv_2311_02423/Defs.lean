module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Payoff-based learning with matrix multiplicative weights in
   quantum games", arXiv:2311.02423 (v1), https://arxiv.org/abs/2311.02423. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Pinsker
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Quantum Games, Joint Spectraplex Geometry, and Equilibrium Concepts

This module formalizes the foundational definitions and geometric estimates for
`arXiv:2311.02423v1`:

1. **Pure states and `N`-fold tensor products** (`Body/Prelims.tex`, `Appendix/App-Aux.tex`):
   pure states on `EuclideanSpace ℂ (d i)`, rank-one pure density matrices `pureStateDensity`,
   and `N`-fold tensor product matrices `tensorProfile` with positivity, trace, and Frobenius
   norm multiplicativity.
2. **Joint Frobenius geometry and diameter** (`Appendix/App-Aux.tex`, Lemma A.1 `\label{lem:diam}`):
   the `L²`-Frobenius product space `JointMatrix`, `spectraplex`, `jointSpectraplex`,
   `tangentSpace`, orthogonal traceless Hermitian projections `projTraceless` and
   `jointProjTraceless`, player norm bound `‖X i‖ ≤ 1`, pairwise bound `‖X - X'‖ ≤ √(2 N) ≤ 2 √N`,
   exact diameter `√(2 N)` when `∀ i, Nontrivial (d i)`, and a counterexample refuting the
   compiled equality `diam = 2 √N` for `N ≥ 1`.
3. **Refereed quantum games, multilinear payoffs, gradients, and equilibria** (`Body/Prelims.tex`,
   `Body/GeneralGames.tex`, `Appendix/App-Aux.tex`): `POVM`-refereed `QuantumGame` structures,
   Born-rule outcome probabilities (`bornProb`, `bornProbPure`), payoff operators `payoffOp`,
   multilinear expected payoffs `expectedPayoff`, individual payoff gradients `payoffGrad`, Nash
   equilibria (`IsNashEquilibrium`, `IsEpsNashEquilibrium`), Debreu equilibrium existence
   (`exists_isNashEquilibrium`), variational stability (`IsVariationallyStable`), and zero-sum
   duality gaps (`IsZeroSum`, `loss`, `anchoredGap`, `saddleGap`).

## Main declarations

- `Papers.arxiv_2311_02423.pureStateDensity`, `Papers.arxiv_2311_02423.tensorProfile`,
  `Papers.arxiv_2311_02423.JointMatrix`, `Papers.arxiv_2311_02423.spectraplex`,
  `Papers.arxiv_2311_02423.jointSpectraplex`, `Papers.arxiv_2311_02423.tangentSpace`,
  `Papers.arxiv_2311_02423.projTraceless`, `Papers.arxiv_2311_02423.jointProjTraceless`.
- `Papers.arxiv_2311_02423.norm_player_le_one_of_mem_jointSpectraplex`,
  `Papers.arxiv_2311_02423.norm_sub_le_two_mul_sqrt_card_of_mem_jointSpectraplex`,
  `Papers.arxiv_2311_02423.diam_jointSpectraplex`,
  `Papers.arxiv_2311_02423.diam_jointSpectraplex_ne_two_mul_sqrt_card`.
- `Papers.arxiv_2311_02423.QuantumGame`, `Papers.arxiv_2311_02423.QuantumGame.expectedPayoff`,
  `Papers.arxiv_2311_02423.QuantumGame.payoffGrad`,
  `Papers.arxiv_2311_02423.QuantumGame.exists_isNashEquilibrium`,
  `Papers.arxiv_2311_02423.QuantumGame.IsVariationallyStable`,
  `Papers.arxiv_2311_02423.QuantumGame.anchoredGap`,
  `Papers.arxiv_2311_02423.QuantumGame.saddleGap`.

## Source correspondence

`arXiv:2311.02423v1`:
- `Body/Prelims.tex:16-276`, `Appendix/App-Aux.tex:9-55`: `pureStateDensity`, `tensorProfile`,
  `QuantumGame`, `bornProb`, `expectedPayoff`, `payoffGrad`, `IsNashEquilibrium`,
  `IsEpsNashEquilibrium`, `exists_isNashEquilibrium`, `IsZeroSum`, `anchoredGap`, `saddleGap`.
- `Appendix/App-Aux.tex:79-82`: `norm_player_le_one_of_mem_jointSpectraplex`,
  `norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex`,
  `norm_sub_le_two_mul_sqrt_card_of_mem_jointSpectraplex`, `diam_jointSpectraplex`,
  `diam_jointSpectraplex_ne_two_mul_sqrt_card`.
- `Body/GeneralGames.tex:14-21`: `QuantumGame.IsVariationallyStable`.

## Formalization notes

- `Appendix/App-Aux.tex:79-82`: the compiled proof bounds
  `‖X_i - X'_i‖_F^2 ≤ 2 ‖X_i‖_F^2 + 2 ‖X'_i‖_F^2 ≤ 4` and states `diam(𝒳) = 2 √N`. Since
  `re Tr(X_i X'_i) ≥ 0` for positive semidefinite matrices, `‖X_i - X'_i‖_F^2 ≤ 2`, so the exact
  diameter when `∀ i, d_i ≥ 2` is `√(2 N) < 2 √N` (`diam_jointSpectraplex` and
  `diam_jointSpectraplex_ne_two_mul_sqrt_card`), while the upper bound `≤ 2 √N` used in downstream
  regret bounds holds (`norm_sub_le_two_mul_sqrt_card_of_mem_jointSpectraplex`). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_02423

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

private lemma continuous_sum_finset {ι X α : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {ι X α : Type*} [TopologicalSpace X] [CommMonoid α]
    [TopologicalSpace α] [ContinuousMul α] (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: Pure States and `N`-Fold Tensor Products -/

section PureAndTensor

/-- The unit sphere of pure quantum states in `EuclideanSpace ℂ m`. -/
def PureStateSpace (m : Type*) [Fintype m] : Set (EuclideanSpace ℂ m) :=
  Metric.sphere 0 1

@[simp]
theorem mem_pureStateSpace_iff {m : Type*} [Fintype m] {ψ : EuclideanSpace ℂ m} :
    ψ ∈ PureStateSpace m ↔ ‖ψ‖ = 1 := by
  simp [PureStateSpace]

/-- The rank-one operator `|ψ⟩⟨ψ|` associated with a vector `ψ : EuclideanSpace ℂ m`. -/
def pureStateDensity {m : Type*} (ψ : EuclideanSpace ℂ m) : Matrix m m ℂ :=
  Matrix.of fun a b ↦ ψ.ofLp a * star (ψ.ofLp b)

@[simp]
theorem pureStateDensity_apply {m : Type*} (ψ : EuclideanSpace ℂ m) (a b : m) :
    pureStateDensity ψ a b = ψ.ofLp a * star (ψ.ofLp b) := by rfl

theorem isHermitian_pureStateDensity {m : Type*} (ψ : EuclideanSpace ℂ m) :
    (pureStateDensity ψ).IsHermitian := by
  ext a b
  simp [pureStateDensity_apply, mul_comm]

theorem posSemidef_pureStateDensity {m : Type*} [Finite m] (ψ : EuclideanSpace ℂ m) :
    (pureStateDensity ψ).PosSemidef := by
  let _ : Fintype m := Fintype.ofFinite m
  let v : Matrix Unit m ℂ := Matrix.of fun _ b ↦ star (ψ.ofLp b)
  have hv : vᴴ * v = pureStateDensity ψ := by
    ext a b
    simp [v, Matrix.mul_apply]
  rw [← hv]
  exact Matrix.posSemidef_conjTranspose_mul_self v

@[simp]
theorem trace_pureStateDensity {m : Type*} [Fintype m] (ψ : EuclideanSpace ℂ m) :
    (pureStateDensity ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag_apply, pureStateDensity_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem isDensityMatrix_pureStateDensity_iff {m : Type*} [Fintype m] {ψ : EuclideanSpace ℂ m} :
    (pureStateDensity ψ).IsDensityMatrix ↔ ‖ψ‖ = 1 := by
  rw [Matrix.isDensityMatrix_iff, trace_pureStateDensity]
  refine ⟨fun ⟨_, htr⟩ ↦ ?_, fun hnorm ↦ ⟨posSemidef_pureStateDensity ψ, by simp [hnorm]⟩⟩
  have hsq : ‖ψ‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using htr)
  nlinarith [norm_nonneg ψ]

theorem trace_mul_pureStateDensity {m : Type*} [Fintype m] (A : Matrix m m ℂ)
    (ψ : EuclideanSpace ℂ m) :
    (A * pureStateDensity ψ).trace = star ψ.ofLp ⬝ᵥ A.mulVec ψ.ofLp := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureStateDensity_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Pi.star_apply]
  ring

/-- The `N`-fold Kronecker / tensor product matrix `⨂ᵢ Xᵢ` on `Matrix (∀ i, d i) (∀ i, d i) ℂ`. -/
def tensorProfile {ι : Type*} [Fintype ι] {d : ι → Type*}
    (X : ∀ i, Matrix (d i) (d i) ℂ) : Matrix (∀ i, d i) (∀ i, d i) ℂ :=
  Matrix.of fun a b ↦ ∏ i, X i (a i) (b i)

@[simp]
theorem tensorProfile_apply {ι : Type*} [Fintype ι] {d : ι → Type*}
    (X : ∀ i, Matrix (d i) (d i) ℂ) (a b : ∀ i, d i) :
    tensorProfile X a b = ∏ i, X i (a i) (b i) := by rfl

@[simp]
theorem conjTranspose_tensorProfile {ι : Type*} [Fintype ι] {d : ι → Type*}
    (X : ∀ i, Matrix (d i) (d i) ℂ) :
    (tensorProfile X)ᴴ = tensorProfile (fun i ↦ (X i)ᴴ) := by
  ext a b
  simp [tensorProfile_apply, star_prod]

theorem mul_tensorProfile {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] (X Y : ∀ i, Matrix (d i) (d i) ℂ) :
    tensorProfile X * tensorProfile Y = tensorProfile (fun i ↦ X i * Y i) := by
  ext a c
  simp only [Matrix.mul_apply, tensorProfile_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i b ↦ X i (a i) b * Y i b (c i)).symm

@[simp]
theorem trace_tensorProfile {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] (X : ∀ i, Matrix (d i) (d i) ℂ) :
    (tensorProfile X).trace = ∏ i, (X i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [tensorProfile_apply]
  exact (Fintype.prod_sum fun i a ↦ X i a a).symm

theorem frobenius_norm_sq_tensorProfile {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] (X : ∀ i, Matrix (d i) (d i) ℂ) :
    ‖tensorProfile X‖ ^ 2 = ∏ i, ‖X i‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [tensorProfile_apply, map_prod]
  trans ∑ a : (∀ i, d i), ∏ i : ι, ∑ b : d i, Complex.normSq (X i (a i) b)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact (Fintype.prod_sum fun j b ↦ Complex.normSq (X j (a j) b)).symm
  · exact (Fintype.prod_sum fun i s ↦ ∑ b : d i, Complex.normSq (X i s b)).symm

theorem tensorProfile_update_add {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    (X : ∀ j, Matrix (d j) (d j) ℂ) (i : ι) (A B : Matrix (d i) (d i) ℂ) :
    tensorProfile (Function.update X i (A + B)) =
      tensorProfile (Function.update X i A) + tensorProfile (Function.update X i B) := by
  ext a b
  simp only [tensorProfile_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h1 : (∏ j ∈ Finset.univ.erase i, Function.update X i (A + B) j (a j) (b j)) =
      ∏ j ∈ Finset.univ.erase i, X j (a j) (b j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : (∏ j ∈ Finset.univ.erase i, Function.update X i A j (a j) (b j)) =
      ∏ j ∈ Finset.univ.erase i, X j (a j) (b j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h3 : (∏ j ∈ Finset.univ.erase i, Function.update X i B j (a j) (b j)) =
      ∏ j ∈ Finset.univ.erase i, X j (a j) (b j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1, h2, h3]
  simp only [Function.update_self, Matrix.add_apply, add_mul]

theorem tensorProfile_update_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    (X : ∀ j, Matrix (d j) (d j) ℂ) (i : ι) (c : ℝ) (A : Matrix (d i) (d i) ℂ) :
    tensorProfile (Function.update X i (c • A)) =
      c • tensorProfile (Function.update X i A) := by
  ext a b
  simp only [tensorProfile_apply, Matrix.smul_apply, Complex.real_smul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h1 : (∏ j ∈ Finset.univ.erase i, Function.update X i (c • A) j (a j) (b j)) =
      ∏ j ∈ Finset.univ.erase i, X j (a j) (b j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : (∏ j ∈ Finset.univ.erase i, Function.update X i A j (a j) (b j)) =
      ∏ j ∈ Finset.univ.erase i, X j (a j) (b j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1, h2]
  simp only [Function.update_self, Matrix.smul_apply, Complex.real_smul, mul_assoc]

theorem posSemidef_tensorProfile {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Finite (d i)]
    {X : ∀ i, Matrix (d i) (d i) ℂ} (hX : ∀ i, (X i).PosSemidef) :
    (tensorProfile X).PosSemidef := by
  classical
  let _ : ∀ i, Fintype (d i) := fun i ↦ Fintype.ofFinite (d i)
  let S : ∀ i, Matrix (d i) (d i) ℂ := fun i ↦ CFC.sqrt (X i)
  have hS : ∀ i, (S i)ᴴ * S i = X i := fun i ↦ by
    have hnn : 0 ≤ X i := Matrix.nonneg_iff_posSemidef.mpr (hX i)
    have hH : (S i).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X i))).1
    rw [hH.eq]
    exact CFC.sqrt_mul_sqrt_self (X i) hnn
  have hfac : (tensorProfile S)ᴴ * tensorProfile S = tensorProfile X := by
    rw [conjTranspose_tensorProfile, mul_tensorProfile]
    ext a b
    simp [hS]
  rw [← hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem isDensityMatrix_tensorProfile {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] {X : ∀ i, Matrix (d i) (d i) ℂ} (hX : ∀ i, (X i).IsDensityMatrix) :
    (tensorProfile X).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_tensorProfile fun i ↦ (hX i).posSemidef, ?_⟩
  rw [trace_tensorProfile]
  simp [fun i ↦ (hX i).trace]

end PureAndTensor

/-! ### Section 2: Joint Matrix Space, Spectraplex, Tangent Hull, and Diameter (Lemma A.1) -/

section JointGeometry

/-- Joint matrix space `∏ᵢ M_{d_i}(ℂ)` equipped with the `L²`-Frobenius product norm
`‖X‖ = √(∑ᵢ ‖Xᵢ‖_F²)`. -/
abbrev JointMatrix {ι : Type*} (d : ι → Type*) : Type _ :=
  PiLp 2 (fun i ↦ Matrix (d i) (d i) ℂ)

/-- The spectraplex `{ρ : Matrix m m ℂ | ρ.IsDensityMatrix}` of `m × m` density matrices. -/
def spectraplex (m : Type*) [Fintype m] : Set (Matrix m m ℂ) :=
  {ρ | ρ.IsDensityMatrix}

@[simp]
theorem mem_spectraplex_iff {m : Type*} [Fintype m] {ρ : Matrix m m ℂ} :
    ρ ∈ spectraplex m ↔ ρ.IsDensityMatrix := Iff.rfl

/-- The joint spectraplex `𝒳 = ∏ᵢ 𝒳ᵢ` inside `JointMatrix d`. -/
def jointSpectraplex {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)] : Set (JointMatrix d) :=
  {X | ∀ i, (X i).IsDensityMatrix}

@[simp]
theorem mem_jointSpectraplex_iff {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    {X : JointMatrix d} :
    X ∈ jointSpectraplex d ↔ ∀ i, (X i).IsDensityMatrix := Iff.rfl

theorem isDensityMatrix_of_mem_jointSpectraplex {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) (i : ι) : (X i).IsDensityMatrix := hX i

theorem mem_jointSpectraplex_of_forall {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    {X : JointMatrix d} (hX : ∀ i, (X i).IsDensityMatrix) : X ∈ jointSpectraplex d := hX

theorem convex_spectraplex (m : Type*) [Fintype m] : Convex ℝ (spectraplex m) :=
  Matrix.convex_setOf_isDensityMatrix

theorem convex_jointSpectraplex {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)] :
    Convex ℝ (jointSpectraplex d) := by
  intro X hX Y hY a b ha hb hab i
  exact Matrix.convex_setOf_isDensityMatrix (hX i) (hY i) ha hb hab

private lemma continuous_entry {m n : Type*} (a : m) (b : n) :
    Continuous (fun A : Matrix m n ℂ ↦ A a b) :=
  (continuous_apply b).comp (continuous_apply a)

theorem isClosed_spectraplex (m : Type*) [Fintype m] : IsClosed (spectraplex m) := by
  have hpsd : IsClosed {ρ : Matrix m m ℂ | ρ.PosSemidef} := by
    have heq : {ρ : Matrix m m ℂ | ρ.PosSemidef} =
        {ρ | ρ.IsHermitian} ∩ ⋂ x : m → ℂ,
          {ρ | 0 ≤ RCLike.re (star x ⬝ᵥ ρ.mulVec x) ∧
            0 = RCLike.im (star x ⬝ᵥ ρ.mulVec x)} := by
      ext ρ
      simp [Matrix.posSemidef_iff_dotProduct_mulVec, Complex.nonneg_iff]
    rw [heq]
    refine IsClosed.inter ?_ (isClosed_iInter fun x ↦ ?_)
    · have h1 : {ρ : Matrix m m ℂ | ρ.IsHermitian} =
          ⋂ (a : m) (b : m), {ρ | star (ρ b a) = ρ a b} := by
        ext ρ
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian, ← Matrix.ext_iff,
          Matrix.conjTranspose_apply]
      rw [h1]
      exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
        isClosed_eq (continuous_star.comp (continuous_entry b a)) (continuous_entry a b)
    · have hquad : Continuous (fun ρ : Matrix m m ℂ ↦ star x ⬝ᵥ ρ.mulVec x) := by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_sum_finset _ fun a _ ↦ Continuous.mul continuous_const <|
          continuous_sum_finset _ fun b _ ↦ (continuous_entry a b).mul continuous_const
      exact IsClosed.inter (isClosed_le continuous_const (Complex.continuous_re.comp hquad))
        (isClosed_eq continuous_const (Complex.continuous_im.comp hquad))
  have htr : IsClosed {ρ : Matrix m m ℂ | ρ.trace = 1} := by
    refine isClosed_eq ?_ continuous_const
    exact continuous_sum_finset _ fun a _ ↦ continuous_entry a a
  have hspec : spectraplex m = {ρ | ρ.PosSemidef} ∩ {ρ | ρ.trace = 1} := by
    ext ρ; exact Matrix.isDensityMatrix_iff
  rw [hspec]
  exact hpsd.inter htr

theorem isCompact_spectraplex (m : Type*) [Fintype m] : IsCompact (spectraplex m) := by
  have : ProperSpace (Matrix m m ℂ) := FiniteDimensional.proper ℝ (Matrix m m ℂ)
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_spectraplex m) ?_
  refine Metric.isBounded_iff.mpr ⟨2, fun ρ hρ σ hσ ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖ρ - σ‖ ≤ ‖ρ‖ + ‖σ‖ := norm_sub_le ρ σ
    _ ≤ 1 + 1 := add_le_add hρ.frobenius_norm_le_one hσ.frobenius_norm_le_one
    _ = 2 := by norm_num

theorem isClosed_jointSpectraplex {ι : Type*} [Finite ι] (d : ι → Type*) [∀ i, Fintype (d i)] :
    IsClosed (jointSpectraplex d) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have heq : jointSpectraplex d = ⋂ i : ι, (fun X : JointMatrix d ↦ X i) ⁻¹' spectraplex (d i) := by
    ext X; simp [jointSpectraplex]
  rw [heq]
  exact isClosed_iInter fun i ↦ (isClosed_spectraplex (d i)).preimage (PiLp.continuous_apply 2 _ i)

theorem isCompact_jointSpectraplex {ι : Type*} [Finite ι] (d : ι → Type*) [∀ i, Fintype (d i)] :
    IsCompact (jointSpectraplex d) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have : ProperSpace (JointMatrix d) := FiniteDimensional.proper ℝ (JointMatrix d)
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_jointSpectraplex d) ?_
  refine Metric.isBounded_iff.mpr ⟨2 * Real.sqrt (Fintype.card ι), fun X hX Y hY ↦ ?_⟩
  have hnorm : ∀ Z ∈ jointSpectraplex d, ‖Z‖ ≤ Real.sqrt (Fintype.card ι) := fun Z hZ ↦ by
    rw [← Real.sqrt_sq (norm_nonneg Z), PiLp.norm_sq_eq_of_L2]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : ι, ‖Z i‖ ^ 2 ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hZ i).frobenius_norm_sq_le_one
      _ = Fintype.card ι := by simp
  rw [dist_eq_norm]
  calc ‖X - Y‖ ≤ ‖X‖ + ‖Y‖ := norm_sub_le X Y
    _ ≤ Real.sqrt (Fintype.card ι) + Real.sqrt (Fintype.card ι) :=
        add_le_add (hnorm X hX) (hnorm Y hY)
    _ = 2 * Real.sqrt (Fintype.card ι) := by ring

theorem nonempty_jointSpectraplex {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)]
    [∀ i, Nonempty (d i)] : (jointSpectraplex d).Nonempty := by
  classical
  exact ⟨WithLp.toLp 2 fun i ↦ (Fintype.card (d i) : ℝ)⁻¹ • 1,
    fun i ↦ Matrix.isDensityMatrix_inv_card_smul_one⟩

/-- The tangent hull `𝒵 = {Z : Matrix m m ℂ | Z.IsHermitian ∧ Z.trace = 0}` of traceless Hermitian
matrices. -/
def tangentSpace (m : Type*) [Fintype m] : Set (Matrix m m ℂ) :=
  {Z | Z.IsHermitian ∧ Z.trace = 0}

@[simp]
theorem mem_tangentSpace_iff {m : Type*} [Fintype m] {Z : Matrix m m ℂ} :
    Z ∈ tangentSpace m ↔ Z.IsHermitian ∧ Z.trace = 0 := Iff.rfl

/-- Orthogonal projection onto the traceless Hermitian subspace `tangentSpace m`. -/
def projTraceless {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) : Matrix m m ℂ :=
  let H := (2⁻¹ : ℝ) • (A + Aᴴ)
  H - ((Fintype.card m : ℝ)⁻¹ * RCLike.re H.trace) • (1 : Matrix m m ℂ)

theorem projTraceless_def {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    projTraceless A =
      (2⁻¹ : ℝ) • (A + Aᴴ) -
        ((Fintype.card m : ℝ)⁻¹ * RCLike.re ((2⁻¹ : ℝ) • (A + Aᴴ)).trace) • 1 := by rfl

theorem projTraceless_of_isHermitian {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) :
    projTraceless A = A - ((Fintype.card m : ℝ)⁻¹ * RCLike.re A.trace) • (1 : Matrix m m ℂ) := by
  have hH : (2⁻¹ : ℝ) • (A + Aᴴ) = A := by
    rw [hA.eq, ← two_smul ℝ A, smul_smul]
    norm_num
  rw [projTraceless_def, hH]

theorem projTraceless_add {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ) :
    projTraceless (A + B) = projTraceless A + projTraceless B := by
  simp only [projTraceless_def, Matrix.conjTranspose_add]
  have h1 : (A + B) + (Aᴴ + Bᴴ) = (A + Aᴴ) + (B + Bᴴ) := by abel
  rw [h1, smul_add, Matrix.trace_add, map_add, mul_add, add_smul]
  abel

theorem projTraceless_smul {m : Type*} [Fintype m] [DecidableEq m] (c : ℝ) (A : Matrix m m ℂ) :
    projTraceless (c • A) = c • projTraceless A := by
  have hconj : (c • A)ᴴ = c • Aᴴ := by
    ext a b; simp [Complex.real_smul]
  simp only [projTraceless_def, hconj, ← smul_add]
  have hcomm : (2⁻¹ : ℝ) • (c • (A + Aᴴ)) = c • ((2⁻¹ : ℝ) • (A + Aᴴ)) := by
    rw [smul_smul, smul_smul, mul_comm]
  rw [hcomm, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, smul_sub]
  congr 1
  rw [smul_smul]
  ring_nf

theorem projTraceless_mem_tangentSpace {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) : projTraceless A ∈ tangentSpace m := by
  set H : Matrix m m ℂ := (2⁻¹ : ℝ) • (A + Aᴴ)
  have hH : H.IsHermitian := by
    ext a b
    simp [H, Complex.real_smul, add_comm]
  refine ⟨hH.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), ?_⟩
  by_cases hne : Nonempty m
  · have hcard : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hconj : star H.trace = H.trace := by
      rw [← Matrix.trace_conjTranspose, hH.eq]
    have htrH : H.trace = (RCLike.re H.trace : ℂ) :=
      (Complex.conj_eq_iff_re.mp hconj).symm
    change (H - ((Fintype.card m : ℝ)⁻¹ * RCLike.re H.trace) • (1 : Matrix m m ℂ)).trace = 0
    have htr1 : (((Fintype.card m : ℝ)⁻¹ * RCLike.re H.trace) • (1 : Matrix m m ℂ)).trace =
        (((Fintype.card m : ℝ)⁻¹ * RCLike.re H.trace : ℝ) : ℂ) * (Fintype.card m : ℂ) := by
      rw [Matrix.trace_smul, Complex.real_smul, Matrix.trace_one]
    have hcardC : (Fintype.card m : ℂ) ≠ 0 := by exact_mod_cast hcard
    rw [Matrix.trace_sub, htr1, htrH]
    push_cast
    rw [mul_right_comm, inv_mul_cancel₀ hcardC, one_mul]
    simp
  · rw [not_nonempty_iff] at hne
    simp [Matrix.trace]

@[simp]
theorem projTraceless_eq_self {m : Type*} [Fintype m] [DecidableEq m] {Z : Matrix m m ℂ}
    (hZ : Z ∈ tangentSpace m) : projTraceless Z = Z := by
  rw [projTraceless_of_isHermitian hZ.1, hZ.2]
  simp

theorem re_trace_projTraceless_mul_sub_of_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m]
    {A X P : Matrix m m ℂ} (hA : A.IsHermitian) (hX : X.IsDensityMatrix)
    (hP : P.IsDensityMatrix) :
    RCLike.re (projTraceless A * (X - P)).trace = RCLike.re (A * (X - P)).trace := by
  rw [projTraceless_of_isHermitian hA, sub_mul, Matrix.trace_sub, smul_mul_assoc, one_mul,
    Matrix.trace_smul, Matrix.trace_sub, hX.trace, hP.trace, sub_self, smul_zero, sub_zero]

theorem norm_projTraceless_le_of_isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) : ‖projTraceless A‖ ≤ ‖A‖ := by
  by_cases hne : Nonempty m
  · set c : ℝ := (Fintype.card m : ℝ)⁻¹ * RCLike.re A.trace
    have hZ := projTraceless_mem_tangentSpace A
    have hdecomp : A = projTraceless A + c • (1 : Matrix m m ℂ) := by
      rw [projTraceless_of_isHermitian hA]; abel
    have horth : ⟪projTraceless A, c • (1 : Matrix m m ℂ)⟫_ℂ = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hZ.1.eq, mul_smul_comm, mul_one,
        Matrix.trace_smul, hZ.2, smul_zero]
    have hpyth : ‖A‖ ^ 2 = ‖projTraceless A‖ ^ 2 + ‖c • (1 : Matrix m m ℂ)‖ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (projTraceless A)
        (c • (1 : Matrix m m ℂ)) horth
      rw [← hdecomp] at h
      simpa [sq] using h
    nlinarith [sq_nonneg ‖c • (1 : Matrix m m ℂ)‖, norm_nonneg (projTraceless A), norm_nonneg A]
  · rw [not_nonempty_iff] at hne
    have : Subsingleton (Matrix m m ℂ) := inferInstance
    rw [Subsingleton.elim (projTraceless A) 0, Subsingleton.elim A 0]

theorem norm_projTraceless_le {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ‖projTraceless A‖ ≤ ‖A‖ := by
  set H : Matrix m m ℂ := (2⁻¹ : ℝ) • (A + Aᴴ)
  have hH : H.IsHermitian := by
    ext a b; simp [H, Complex.real_smul, add_comm]
  have hproj : projTraceless A = projTraceless H := by
    rw [projTraceless_def, ← projTraceless_of_isHermitian hH]
  have hconj_norm : ‖Aᴴ‖ = ‖A‖ := by
    rw [← Real.sqrt_sq (norm_nonneg Aᴴ), ← Real.sqrt_sq (norm_nonneg A),
      Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Matrix.conjTranspose_apply]
  calc ‖projTraceless A‖ = ‖projTraceless H‖ := by rw [hproj]
    _ ≤ ‖H‖ := norm_projTraceless_le_of_isHermitian hH
    _ = |(2⁻¹ : ℝ)| * ‖A + Aᴴ‖ := norm_smul _ _
    _ ≤ (2⁻¹ : ℝ) * (‖A‖ + ‖Aᴴ‖) := by
        rw [abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (norm_add_le A Aᴴ) (by norm_num)
    _ = ‖A‖ := by rw [hconj_norm]; ring

/-- Componentwise traceless Hermitian projection on `JointMatrix d`. -/
def jointProjTraceless {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (V : JointMatrix d) : JointMatrix d :=
  WithLp.toLp 2 fun i ↦ projTraceless (V i)

@[simp]
theorem jointProjTraceless_apply {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (V : JointMatrix d) (i : ι) :
    jointProjTraceless V i = projTraceless (V i) := by rfl

theorem jointProjTraceless_add {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (U V : JointMatrix d) :
    jointProjTraceless (U + V) = jointProjTraceless U + jointProjTraceless V := by
  ext i a b
  simp [projTraceless_add]

theorem jointProjTraceless_smul {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (c : ℝ) (V : JointMatrix d) :
    jointProjTraceless (c • V) = c • jointProjTraceless V := by
  ext i a b
  simp [projTraceless_smul]

theorem norm_jointProjTraceless_le {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (V : JointMatrix d) :
    ‖jointProjTraceless V‖ ≤ ‖V‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (jointProjTraceless V)), ← Real.sqrt_sq (norm_nonneg V),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_projTraceless_le (V i)) 2

/-- **Lemma A.1, part 1**: every player's density matrix in the joint
spectraplex has Frobenius norm at most `1`. -/
theorem norm_player_le_one_of_mem_jointSpectraplex {ι : Type*} {d : ι → Type*}
    [∀ i, Fintype (d i)] {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) (i : ι) :
    ‖X i‖ ≤ 1 :=
  (hX i).frobenius_norm_le_one

/-- Sharp pairwise Frobenius distance bound `‖X - X'‖ ≤ √(2 * card ι)` on `jointSpectraplex d`. -/
theorem norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex {ι : Type*} [Fintype ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] {X X' : JointMatrix d}
    (hX : X ∈ jointSpectraplex d) (hX' : X' ∈ jointSpectraplex d) :
    ‖X - X'‖ ≤ Real.sqrt (2 * Fintype.card ι) := by
  rw [← Real.sqrt_sq (norm_nonneg (X - X')), PiLp.norm_sq_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : ι, ‖X i - X' i‖ ^ 2 ≤ ∑ _i : ι, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (hX i).frobenius_norm_sub_sq_le_two (hX' i)
    _ = 2 * Fintype.card ι := by simp [mul_comm]

/-- **Lemma A.1, upper bound**: for all `X, X' ∈ jointSpectraplex d`,
`‖X - X'‖ ≤ 2 * √(card ι)`. -/
theorem norm_sub_le_two_mul_sqrt_card_of_mem_jointSpectraplex {ι : Type*} [Fintype ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] {X X' : JointMatrix d}
    (hX : X ∈ jointSpectraplex d) (hX' : X' ∈ jointSpectraplex d) :
    ‖X - X'‖ ≤ 2 * Real.sqrt (Fintype.card ι) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc ‖X - X'‖ ≤ Real.sqrt (2 * Fintype.card ι) :=
        norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex hX hX'
    _ ≤ Real.sqrt (4 * Fintype.card ι) := by
        refine Real.sqrt_le_sqrt ?_
        have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
        linarith
    _ = 2 * Real.sqrt (Fintype.card ι) := by
        rw [Real.sqrt_mul (by norm_num), hsqrt4]

/-- **Lemma A.1, exact diameter (`\label{lem:diam}`, repaired)**: when every player's Hilbert space
has dimension at least `2` (`∀ i, Nontrivial (d i)`), the Frobenius diameter of
`jointSpectraplex d` equals `√(2 * card ι)`. -/
theorem diam_jointSpectraplex {ι : Type*} [Fintype ι] (d : ι → Type*) [∀ i, Fintype (d i)]
    [∀ i, Nontrivial (d i)] :
    Metric.diam (jointSpectraplex d) = Real.sqrt (2 * Fintype.card ι) := by
  classical
  have hbdd : Bornology.IsBounded (jointSpectraplex d) := (isCompact_jointSpectraplex d).isBounded
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun X hX X' hX' ↦ ?_
    rw [dist_eq_norm]
    exact norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex hX hX'
  · have hpair : ∀ i, ∃ ρ σ : Matrix (d i) (d i) ℂ,
        ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ‖ρ - σ‖ ^ 2 = 2 := fun i ↦ by
      obtain ⟨a, b, hab⟩ := exists_pair_ne (d i)
      let e1 : EuclideanSpace ℂ (d i) := WithLp.toLp 2 (Pi.single a (1 : ℂ))
      let e2 : EuclideanSpace ℂ (d i) := WithLp.toLp 2 (Pi.single b (1 : ℂ))
      have he1 : ‖e1‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg e1), EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
        · simp [e1]
        · intro x _ hxa; simp [e1, hxa]
        · simp
      have he2 : ‖e2‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg e2), EuclideanSpace.norm_sq_eq, Finset.sum_eq_single b]
        · simp [e2]
        · intro x _ hxb; simp [e2, hxb]
        · simp
      refine ⟨pureStateDensity e1, pureStateDensity e2,
        isDensityMatrix_pureStateDensity_iff.mpr he1,
        isDensityMatrix_pureStateDensity_iff.mpr he2, ?_⟩
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      have hval (x y : d i) :
          Complex.normSq ((pureStateDensity e1 - pureStateDensity e2) x y) =
            if x = a ∧ y = a then 1 else if x = b ∧ y = b then 1 else 0 := by
        by_cases hxa : x = a <;> by_cases hya : y = a <;>
          by_cases hxb : x = b <;> by_cases hyb : y = b <;>
          simp [e1, e2, pureStateDensity_apply, hxa, hya, hxb, hyb, hab, hab.symm]
      simp_rw [hval]
      rw [Finset.sum_eq_add (a := a) (b := b) hab]
      · simp [hab, hab.symm]
        norm_num
      · intro x _ ⟨hxa, hxb⟩
        exact Finset.sum_eq_zero fun y _ ↦ by simp [hxa, hxb]
      · simp
      · simp
    choose X X' hX hX' hsq using hpair
    let pX : JointMatrix d := WithLp.toLp 2 X
    let pX' : JointMatrix d := WithLp.toLp 2 X'
    have hdist : dist pX pX' = Real.sqrt (2 * Fintype.card ι) := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (pX - pX')), PiLp.norm_sq_eq_of_L2]
      simp [pX, pX', hsq, mul_comm]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem hbdd hX hX'

/-- **Counterexample for Lemma A.1**: for every nonempty finite
player set `ι` and any finite Hilbert dimensions `d`,
`Metric.diam (jointSpectraplex d) ≠ 2 * √(card ι)`. -/
theorem diam_jointSpectraplex_ne_two_mul_sqrt_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → Type*) [∀ i, Fintype (d i)] :
    Metric.diam (jointSpectraplex d) ≠ 2 * Real.sqrt (Fintype.card ι) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hle : Metric.diam (jointSpectraplex d) ≤ Real.sqrt (2 * Fintype.card ι) := by
    refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun X hX X' hX' ↦ ?_
    rw [dist_eq_norm]
    exact norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex hX hX'
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : Real.sqrt (2 * Fintype.card ι) < 2 * Real.sqrt (Fintype.card ι) := by
    have h4 : 2 * Real.sqrt (Fintype.card ι) = Real.sqrt (4 * Fintype.card ι) := by
      rw [Real.sqrt_mul (by norm_num), hsqrt4]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact (hle.trans_lt hlt).ne

end JointGeometry

/-! ### Section 3: Quantum Games, Multilinear Payoffs, Gradients, and Equilibria -/

section QuantumGames

/-- An `N`-player refereed quantum game (`Prelims.tex:16-55`, `App-Aux.tex:9-45`), consisting of a
`POVM` `(povm ω)` on the joint Hilbert space `⨂ᵢ ℂ^{d_i}` summing to the identity matrix and real
payoff observables `payoffObs i ω` for each player `i : ι` and outcome `ω : Outcomes`. -/
structure QuantumGame (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ι → Type*)
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] (Outcomes : Type*) [Fintype Outcomes] where
  /-- Measurement operators `P_ω` on the joint state space `Matrix (∀ i, d i) (∀ i, d i) ℂ`. -/
  povm : Outcomes → Matrix (∀ i, d i) (∀ i, d i) ℂ
  /-- Each `POVM` operator `P_ω` is positive semidefinite. -/
  povm_posSemidef : ∀ ω, (povm ω).PosSemidef
  /-- Completeness relation `∑ ω, P_ω = 1`. -/
  povm_sum_eq_one : ∑ ω, povm ω = 1
  /-- Real payoff observable `U_i(ω)` received by player `i` upon measurement outcome `ω`. -/
  payoffObs : ι → Outcomes → ℝ

namespace QuantumGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*} [∀ i, Fintype (d i)]
  [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes] (G : QuantumGame ι d Outcomes)

/-- Born-rule probability of outcome `ω` under a mixed profile `X` (`Prelims.tex:79-83`). -/
def bornProb (ω : Outcomes) (X : JointMatrix d) : ℝ :=
  RCLike.re (G.povm ω * tensorProfile (fun i ↦ X i)).trace

theorem bornProb_def (ω : Outcomes) (X : JointMatrix d) :
    G.bornProb ω X = RCLike.re (G.povm ω * tensorProfile (fun i ↦ X i)).trace := by rfl

/-- Born-rule probability of outcome `ω` on a pure state ensemble `ψ` (`Prelims.tex:32-35`). -/
def bornProbPure (ω : Outcomes) (ψ : ∀ i, EuclideanSpace ℂ (d i)) : ℝ :=
  G.bornProb ω (WithLp.toLp 2 fun i ↦ pureStateDensity (ψ i))

theorem bornProbPure_def (ω : Outcomes) (ψ : ∀ i, EuclideanSpace ℂ (d i)) :
    G.bornProbPure ω ψ = G.bornProb ω (WithLp.toLp 2 fun i ↦ pureStateDensity (ψ i)) := by rfl

/-- Expected payoff of player `i` on a pure state ensemble `ψ` (`Prelims.tex:42-44`). -/
def purePayoff (i : ι) (ψ : ∀ j, EuclideanSpace ℂ (d j)) : ℝ :=
  ∑ ω, G.bornProbPure ω ψ * G.payoffObs i ω

theorem purePayoff_def (i : ι) (ψ : ∀ j, EuclideanSpace ℂ (d j)) :
    G.purePayoff i ψ = ∑ ω, G.bornProbPure ω ψ * G.payoffObs i ω := by rfl

theorem bornProb_nonneg {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) (ω : Outcomes) :
    0 ≤ G.bornProb ω X := by
  have hT : (tensorProfile fun i ↦ X i).PosSemidef :=
    posSemidef_tensorProfile fun i ↦ (hX i).posSemidef
  have hP := G.povm_posSemidef ω
  have hSH : (CFC.sqrt (G.povm ω)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (G.povm ω))).1
  have hpsd : (CFC.sqrt (G.povm ω) * tensorProfile (fun i ↦ X i) *
      (CFC.sqrt (G.povm ω))ᴴ).PosSemidef :=
    hT.mul_mul_conjTranspose_same (CFC.sqrt (G.povm ω))
  rw [bornProb_def, Matrix.trace_mul_comm, ← hP.trace_sqrt_mul_mul_sqrt]
  rw [hSH.eq] at hpsd
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1

@[simp]
theorem sum_bornProb_eq_one {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) :
    ∑ ω, G.bornProb ω X = 1 := by
  simp only [bornProb_def, ← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul, G.povm_sum_eq_one,
    one_mul]
  exact (isDensityMatrix_tensorProfile hX).re_trace

/-- Player `i`'s joint payoff operator `W_i = ∑ ω, U_i(ω) • P_ω` (`App-Aux.tex:37`). -/
def payoffOp (i : ι) : Matrix (∀ j, d j) (∀ j, d j) ℂ :=
  ∑ ω, G.payoffObs i ω • G.povm ω

theorem payoffOp_def (i : ι) : G.payoffOp i = ∑ ω, G.payoffObs i ω • G.povm ω := by rfl

theorem payoffOp_isHermitian (i : ι) : (G.payoffOp i).IsHermitian := by
  ext a b
  simp only [payoffOp_def, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hH := (G.povm_posSemidef ω).isHermitian
  rw [← Complex.star_def, ← Matrix.conjTranspose_apply, hH.eq]

/-- Expected payoff `u_i(X) = ∑ ω, p_ω(X) U_i(ω)` of player `i` (`Prelims.tex:109`,
`App-Aux.tex:33-36`). -/
def expectedPayoff (i : ι) (X : JointMatrix d) : ℝ :=
  ∑ ω, G.bornProb ω X * G.payoffObs i ω

theorem expectedPayoff_def (i : ι) (X : JointMatrix d) :
    G.expectedPayoff i X = ∑ ω, G.bornProb ω X * G.payoffObs i ω := by rfl

theorem expectedPayoff_eq_re_trace_payoffOp (i : ι) (X : JointMatrix d) :
    G.expectedPayoff i X = RCLike.re (G.payoffOp i * tensorProfile (fun j ↦ X j)).trace := by
  simp only [expectedPayoff_def, bornProb_def, payoffOp_def, Finset.sum_mul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, map_sum, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ mul_comm _ _

/-- Player `i`'s individual payoff gradient `V_i(X)` (`Prelims.tex:156-175`, `App-Aux.tex:40-41`),
given by the partial trace of `payoffOp i` over all opponents `j ≠ i`. -/
def payoffGrad (i : ι) (X : JointMatrix d) : Matrix (d i) (d i) ℂ :=
  Matrix.of fun s r ↦
    ∑ a : (∀ j, d j), ∑ b : (∀ j, d j),
      if a i = s ∧ b i = r then
        G.payoffOp i a b * ∏ j ∈ Finset.univ.erase i, X j (b j) (a j)
      else 0

theorem payoffGrad_apply (i : ι) (X : JointMatrix d) (s r : d i) :
    G.payoffGrad i X s r =
      ∑ a : (∀ j, d j), ∑ b : (∀ j, d j),
        if a i = s ∧ b i = r then
          G.payoffOp i a b * ∏ j ∈ Finset.univ.erase i, X j (b j) (a j)
        else 0 := by rfl

/-- Joint payoff gradient `V(X) = (V_i(X))_{i ∈ ι}` in `JointMatrix d`. -/
def jointPayoffGrad (X : JointMatrix d) : JointMatrix d :=
  WithLp.toLp 2 fun i ↦ G.payoffGrad i X

@[simp]
theorem jointPayoffGrad_apply (X : JointMatrix d) (i : ι) :
    G.jointPayoffGrad X i = G.payoffGrad i X := by rfl

/-- Replacing `X i` with `M` leaves `payoffGrad i` unchanged since `payoffGrad i` depends only on
opponents `j ≠ i`. -/
@[simp]
theorem payoffGrad_update_self (i : ι) (X : JointMatrix d) (M : Matrix (d i) (d i) ℂ) :
    G.payoffGrad i (WithLp.toLp 2 (Function.update (WithLp.ofLp X) i M)) = G.payoffGrad i X := by
  ext s r
  simp only [payoffGrad_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs
  · congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Function.update_of_ne hji]
  · rfl

/-- Exact trace duality `(M * V_i(X)).trace = (W_i * tensorProfile (update X i M)).trace`. -/
theorem trace_mul_payoffGrad (i : ι) (X : JointMatrix d) (M : Matrix (d i) (d i) ℂ) :
    (M * G.payoffGrad i X).trace =
      (G.payoffOp i * tensorProfile (Function.update (WithLp.ofLp X) i M)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, payoffGrad_apply,
    tensorProfile_apply]
  have hswap :
      (∑ r : d i, ∑ s : d i, M r s *
        ∑ a : (∀ j, d j), ∑ b : (∀ j, d j),
          if a i = s ∧ b i = r then
            G.payoffOp i a b * ∏ j ∈ Finset.univ.erase i, X j (b j) (a j)
          else 0) =
      ∑ a : (∀ j, d j), ∑ b : (∀ j, d j),
        ∑ r : d i, ∑ s : d i,
          if a i = s ∧ b i = r then
            M r s * (G.payoffOp i a b * ∏ j ∈ Finset.univ.erase i, X j (b j) (a j))
          else 0 := by
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    trans ∑ r : d i, ∑ a : (∀ j, d j), ∑ b : (∀ j, d j), ∑ s : d i,
        if a i = s ∧ b i = r then
          M r s * (G.payoffOp i a b * ∏ j ∈ Finset.univ.erase i, X j (b j) (a j))
        else 0
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single (b i)]
  · rw [Finset.sum_eq_single (a i)]
    · simp only [and_self, ite_true]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ Function.update (WithLp.ofLp X) i M j (b j) (a j)) (Finset.mem_univ i)]
      simp only [Function.update_self]
      have hprod : (∏ j ∈ Finset.univ.erase i,
          Function.update (WithLp.ofLp X) i M j (b j) (a j)) =
          ∏ j ∈ Finset.univ.erase i, X j (b j) (a j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hprod]
      ring
    · intro s _ hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hs
    · simp
  · intro r _ hr
    exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hr
  · simp

/-- Unilateral linearity of `expectedPayoff` (`Prelims.tex:167-175`):
`u_i(M; X_{-i}) = re Tr(M * V_i(X))`. -/
theorem expectedPayoff_update_eq_re_trace_mul_payoffGrad (i : ι) (X : JointMatrix d)
    (M : Matrix (d i) (d i) ℂ) :
    G.expectedPayoff i (WithLp.toLp 2 (Function.update (WithLp.ofLp X) i M)) =
      RCLike.re (M * G.payoffGrad i X).trace := by
  rw [expectedPayoff_eq_re_trace_payoffOp, ← trace_mul_payoffGrad]

/-- Payoff-gradient representation `u_i(X) = re Tr(X_i * V_i(X))`. -/
theorem expectedPayoff_eq_re_trace_mul_payoffGrad (i : ι) (X : JointMatrix d) :
    G.expectedPayoff i X = RCLike.re (X i * G.payoffGrad i X).trace := by
  have hup : WithLp.toLp 2 (Function.update (WithLp.ofLp X) i (X i)) = X := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simpa [hup] using G.expectedPayoff_update_eq_re_trace_mul_payoffGrad i X (X i)

/-- Whenever all opponents' matrices `X j` are Hermitian, `payoffGrad i X` is Hermitian. -/
theorem payoffGrad_isHermitian (i : ι) {X : JointMatrix d}
    (hX : ∀ j, (X j).IsHermitian) : (G.payoffGrad i X).IsHermitian := by
  ext s r
  simp only [Matrix.conjTranspose_apply, payoffGrad_apply, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hab : a i = r ∧ b i = s
  · have hba : b i = s ∧ a i = r := ⟨hab.2, hab.1⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h,
      ite_eq_left_iff.mpr fun h ↦ absurd hba h, star_mul', star_prod]
    congr 1
    · have hW := G.payoffOp_isHermitian i
      rw [← Matrix.conjTranspose_apply, hW.eq]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Matrix.conjTranspose_apply, (hX j).eq]
  · have hba : ¬(b i = s ∧ a i = r) := fun h ↦ hab ⟨h.2, h.1⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
      ite_eq_right_iff.mpr fun h ↦ absurd h hba, star_zero]

theorem continuous_expectedPayoff (i : ι) : Continuous (G.expectedPayoff i) := by
  have heq : G.expectedPayoff i = fun X ↦
      ∑ ω : Outcomes,
        RCLike.re (∑ a : (∀ j, d j), ∑ b : (∀ j, d j),
          G.povm ω a b * ∏ j : ι, X j (b j) (a j)) * G.payoffObs i ω := by
    ext X
    simp only [expectedPayoff_def, bornProb_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      tensorProfile_apply]
  rw [heq]
  refine continuous_sum_finset _ fun ω _ ↦ Continuous.mul ?_ continuous_const
  refine Complex.continuous_re.comp ?_
  refine continuous_sum_finset _ fun a _ ↦ continuous_sum_finset _ fun b _ ↦
    Continuous.mul continuous_const <| continuous_prod_finset _ fun j _ ↦
      (continuous_entry (b j) (a j)).comp (PiLp.continuous_apply 2 _ j)

theorem continuous_payoffGrad (i : ι) : Continuous (G.payoffGrad i) := by
  refine continuous_matrix fun s r ↦ ?_
  simp only [payoffGrad_apply]
  refine continuous_sum_finset _ fun a _ ↦ continuous_sum_finset _ fun b _ ↦ ?_
  split_ifs
  · exact Continuous.mul continuous_const <| continuous_prod_finset _ fun j _ ↦
      (continuous_entry (b j) (a j)).comp (PiLp.continuous_apply 2 _ j)
  · exact continuous_const

/-- Nash equilibrium predicate on `jointSpectraplex d`, instantiated directly via canonical
`GameTheory.IsNashEquilibriumOn` (`Prelims.tex:225-226`). -/
def IsNashEquilibrium (Xstar : JointMatrix d) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun i ↦ spectraplex (d i))
    (fun i p ↦ G.expectedPayoff i (WithLp.toLp 2 p)) (WithLp.ofLp Xstar)

theorem isNashEquilibrium_def (Xstar : JointMatrix d) :
    G.IsNashEquilibrium Xstar =
      GameTheory.IsNashEquilibriumOn (fun i ↦ spectraplex (d i))
        (fun i p ↦ G.expectedPayoff i (WithLp.toLp 2 p)) (WithLp.ofLp Xstar) := by rfl

theorem isNashEquilibrium_iff {Xstar : JointMatrix d} :
    G.IsNashEquilibrium Xstar ↔
      Xstar ∈ jointSpectraplex d ∧
        ∀ i, ∀ Z ∈ spectraplex (d i),
          G.expectedPayoff i (WithLp.toLp 2 (Function.update (WithLp.ofLp Xstar) i Z)) ≤
            G.expectedPayoff i Xstar := by
  rw [IsNashEquilibrium, GameTheory.isNashEquilibriumOn_iff]
  rfl

/-- `ε`-Nash equilibrium predicate on `jointSpectraplex d`, instantiated via canonical
`GameTheory.IsEpsNashEquilibriumOn` (`Prelims.tex:275`). -/
def IsEpsNashEquilibrium (ε : ℝ) (X : JointMatrix d) : Prop :=
  GameTheory.IsEpsNashEquilibriumOn (fun i ↦ spectraplex (d i))
    (fun i p ↦ G.expectedPayoff i (WithLp.toLp 2 p)) ε (WithLp.ofLp X)

theorem isEpsNashEquilibrium_def (ε : ℝ) (X : JointMatrix d) :
    G.IsEpsNashEquilibrium ε X =
      GameTheory.IsEpsNashEquilibriumOn (fun i ↦ spectraplex (d i))
        (fun i p ↦ G.expectedPayoff i (WithLp.toLp 2 p)) ε (WithLp.ofLp X) := by rfl

theorem isEpsNashEquilibrium_iff {ε : ℝ} {X : JointMatrix d} :
    G.IsEpsNashEquilibrium ε X ↔
      X ∈ jointSpectraplex d ∧
        ∀ i, ∀ Z ∈ spectraplex (d i),
          G.expectedPayoff i (WithLp.toLp 2 (Function.update (WithLp.ofLp X) i Z)) ≤
            G.expectedPayoff i X + ε := by
  rw [IsEpsNashEquilibrium, GameTheory.isEpsNashEquilibriumOn_iff]
  rfl

/-- **Debreu's Equilibrium Existence Theorem for Quantum Games (`Prelims.tex:239`)**: every
`QuantumGame` with nonempty player Hilbert spaces admits a Nash equilibrium in
`jointSpectraplex d`. -/
theorem exists_isNashEquilibrium [∀ i, Nonempty (d i)] :
    ∃ Xstar : JointMatrix d, G.IsNashEquilibrium Xstar := by
  have hne : ∀ i, (spectraplex (d i)).Nonempty := fun i ↦
    ⟨(Fintype.card (d i) : ℝ)⁻¹ • 1, Matrix.isDensityMatrix_inv_card_smul_one⟩
  have hcomp : ∀ i, IsCompact (spectraplex (d i)) := fun i ↦ isCompact_spectraplex (d i)
  have hcont : ∀ i, ContinuousOn (fun p : ∀ j, Matrix (d j) (d j) ℂ ↦
      G.expectedPayoff i (WithLp.toLp 2 p)) (Set.pi Set.univ fun j ↦ spectraplex (d j)) := by
    intro i
    refine (G.continuous_expectedPayoff i).comp_continuousOn ?_
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun j ↦ Matrix (d j) (d j) ℂ)).symm.continuous.continuousOn
  have hqc : ∀ i, ∀ p ∈ Set.pi Set.univ (fun j ↦ spectraplex (d j)),
      QuasiconcaveOn ℝ (spectraplex (d i))
        (fun y ↦ G.expectedPayoff i (WithLp.toLp 2 (Function.update p i y))) := by
    intro i p _
    refine ConcaveOn.quasiconcaveOn ⟨convex_spectraplex (d i), fun y _ z _ a b _ _ _ ↦ ?_⟩
    simp only [G.expectedPayoff_update_eq_re_trace_mul_payoffGrad i (WithLp.toLp 2 p)]
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re, smul_eq_mul, smul_eq_mul]
  obtain ⟨p, hp⟩ := GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn hne hcomp hcont hqc
  exact ⟨WithLp.toLp 2 p, hp⟩

/-- Variational stability (`\label{eq:VS}`, `Body/GeneralGames.tex:14-21`) of a profile
`Xstar ∈ jointSpectraplex d`. -/
def IsVariationallyStable (Xstar : JointMatrix d) : Prop :=
  Xstar ∈ jointSpectraplex d ∧
    ∃ U ∈ nhds Xstar, ∀ X ∈ U ∩ jointSpectraplex d, X ≠ Xstar →
      ∑ i, RCLike.re (G.payoffGrad i X * (X i - Xstar i)).trace < 0

theorem isVariationallyStable_iff {Xstar : JointMatrix d} :
    G.IsVariationallyStable Xstar ↔
      Xstar ∈ jointSpectraplex d ∧
        ∃ U ∈ nhds Xstar, ∀ X ∈ U ∩ jointSpectraplex d, X ≠ Xstar →
          ∑ i, RCLike.re (G.payoffGrad i X * (X i - Xstar i)).trace < 0 := by rfl

end QuantumGame

/-! ### Section 4: Two-Player Zero-Sum Quantum Games and Duality Gaps -/

section ZeroSum

namespace QuantumGame

variable {d : Fin 2 → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  {Outcomes : Type*} [Fintype Outcomes] (G : QuantumGame (Fin 2) d Outcomes)

/-- A 2-player `QuantumGame` is *zero-sum* if `u₀(X) = -u₁(X)` (`Prelims.tex:258`). -/
def IsZeroSum : Prop :=
  ∀ X : JointMatrix d, G.expectedPayoff 0 X = -G.expectedPayoff 1 X

theorem isZeroSum_iff :
    G.IsZeroSum ↔ ∀ X : JointMatrix d, G.expectedPayoff 0 X = -G.expectedPayoff 1 X := by rfl

theorem IsZeroSum.apply (hZS : G.IsZeroSum) (X : JointMatrix d) :
    G.expectedPayoff 0 X = -G.expectedPayoff 1 X := hZS X

/-- The minimax payoff / loss function `ℒ(X₁, X₂) := u₀(X)` (`Prelims.tex:258-262`,
`App-BMMW.tex:224-228`). -/
def loss (X : JointMatrix d) : ℝ :=
  G.expectedPayoff 0 X

@[simp]
theorem loss_def (X : JointMatrix d) : G.loss X = G.expectedPayoff 0 X := by rfl

/-- Equilibrium-anchored duality gap `Gap_ℒ(X; X*) := ℒ(X*₀, X₁) - ℒ(X₀, X*₁)`
(`Prelims.tex:270-272`). -/
def anchoredGap (Xstar X : JointMatrix d) : ℝ :=
  G.loss (WithLp.toLp 2 (Function.update (WithLp.ofLp X) 0 (Xstar 0))) -
    G.loss (WithLp.toLp 2 (Function.update (WithLp.ofLp X) 1 (Xstar 1)))

theorem anchoredGap_def (Xstar X : JointMatrix d) :
    G.anchoredGap Xstar X =
      G.loss (WithLp.toLp 2 (Function.update (WithLp.ofLp X) 0 (Xstar 0))) -
        G.loss (WithLp.toLp 2 (Function.update (WithLp.ofLp X) 1 (Xstar 1))) := by rfl

/-- Full saddle-point / Nikaido–Isoda duality gap `sup_{P₀} ℒ(P₀, X₁) - inf_{P₁} ℒ(X₀, P₁)` via
canonical `GameTheory.nikaidoIsodaRegretOn`. -/
def saddleGap (X : JointMatrix d) : ℝ :=
  GameTheory.nikaidoIsodaRegretOn (fun i ↦ spectraplex (d i))
    (fun i p ↦ G.expectedPayoff i (WithLp.toLp 2 p)) (WithLp.ofLp X)

theorem saddleGap_def (X : JointMatrix d) :
    G.saddleGap X = GameTheory.nikaidoIsodaRegretOn (fun i ↦ spectraplex (d i))
      (fun i p ↦ G.expectedPayoff i (WithLp.toLp 2 p)) (WithLp.ofLp X) := by rfl

end QuantumGame

end ZeroSum

end QuantumGames

end Papers.arxiv_2311_02423
