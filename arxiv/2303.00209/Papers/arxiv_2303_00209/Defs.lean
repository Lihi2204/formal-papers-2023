module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipeng Liu, Ran Raz, Wei Zhan,
   "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory",
   arXiv:2303.00209, https://arxiv.org/abs/2303.00209. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonal
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Matrix.Normed

/-!
# Core Definitions for Classical–Quantum Hybrid Memory Learning

This module formalizes the foundational objects and basic structural claims from Section 3 of
Qipeng Liu, Ran Raz, and Wei Zhan, *Memory-Sample Lower Bounds for Learning with
Classical-Quantum Hybrid Memory* (`arXiv:2303.00209`):

* Partial density operators (`IsPartialDensityMatrix`) and classical–quantum systems
  (`IsCQVW`, `IsCQSystem`) over classical concept register `X`, quantum memory register `V`,
  and classical memory register `W`.
* Conditional operators (`condVW`, `condXV`, `condV`, `condXOfVec`, `condXOfW`, `margVOfW`),
  induced probability distributions (`inducedDist`), and $\ell_2$/$\ell_\infty$ norms.
* `(k, ℓ)`-$L_2$ extractors (`IsL2Extractor`).
* CPTP quantum channels (`QuantumChannel`), hybrid classical-preserving channels
  (`HybridChannel`, representing $\mathscr{T}_{\mathcal{V} \otimes \mathcal{W}}$), and
  hybrid-memory branching programs (`HybridBranchingProgram`, `evolveStep`, `successProb`).
* `claim_lotp` (Claim 3.2, `main.tex:314-317`) and `claim_chan` (Claim 3.3, `main.tex:336-339`).
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker NNReal

/-! ### Vector Norms, Distributions, and Extractors -/

section NormsAndExtractors

variable {X A : Type*} [Fintype X] [Fintype A]

/-- The real $\ell_2$-norm of a real-valued vector on a finite index set. -/
noncomputable def vecL2Norm (p : X → ℝ) : ℝ :=
  Real.sqrt (∑ x : X, p x ^ 2)

/-- The real $\ell_\infty$-norm of a real-valued vector on a finite index set. -/
noncomputable def lInfNorm (p : X → ℝ) : ℝ :=
  ((Finset.univ.sup fun x : X => ‖p x‖₊ : ℝ≥0) : ℝ)

/-- The real $\ell_1$-norm of a real-valued vector on a finite index set. -/
def l1Norm (p : X → ℝ) : ℝ :=
  ∑ x : X, |p x|

/-- The real Euclidean inner product of two real-valued vectors on a finite index set. -/
def realInner (p q : X → ℝ) : ℝ :=
  ∑ x : X, p x * q x

/-- Predicate for a real vector `p : X → ℝ` to be a probability distribution over `X`. -/
structure IsDistribution (p : X → ℝ) : Prop where
  /-- Every entry is nonnegative. -/
  nonneg : ∀ x, 0 ≤ p x
  /-- Entries sum to one. -/
  sum_eq_one : ∑ x, p x = 1

theorem vecL2Norm_nonneg (p : X → ℝ) : 0 ≤ vecL2Norm p :=
  Real.sqrt_nonneg _

theorem vecL2Norm_eq_sqrt (p : X → ℝ) : vecL2Norm p = Real.sqrt (∑ x : X, p x ^ 2) := by rfl

theorem vecL2Norm_sq (p : X → ℝ) : vecL2Norm p ^ 2 = ∑ x : X, p x ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem realInner_eq_sum (p q : X → ℝ) : realInner p q = ∑ x : X, p x * q x := by rfl

theorem lInfNorm_nonneg (p : X → ℝ) : 0 ≤ lInfNorm p :=
  NNReal.coe_nonneg _

theorem abs_le_lInfNorm (p : X → ℝ) (x : X) : |p x| ≤ lInfNorm p := by
  have h : ‖p x‖₊ ≤ Finset.univ.sup fun y : X => ‖p y‖₊ :=
    Finset.le_sup (f := fun y : X => ‖p y‖₊) (Finset.mem_univ x)
  exact_mod_cast h

theorem lInfNorm_le_iff {p : X → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    lInfNorm p ≤ c ↔ ∀ x : X, |p x| ≤ c := by
  constructor
  · intro h x
    exact (abs_le_lInfNorm p x).trans h
  · intro h
    unfold lInfNorm
    let c' : ℝ≥0 := ⟨c, hc⟩
    have hnn : (Finset.univ.sup fun x : X => ‖p x‖₊) ≤ c' := by
      rw [Finset.sup_le_iff]
      intro x _
      exact_mod_cast h x
    exact_mod_cast hnn

theorem l1Norm_nonneg (p : X → ℝ) : 0 ≤ l1Norm p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1Norm_of_nonneg {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) : l1Norm p = ∑ x, p x :=
  Finset.sum_congr rfl fun x _ => abs_of_nonneg (hp x)

theorem realInner_comm (p q : X → ℝ) : realInner p q = realInner q p :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem abs_realInner_le_l2_mul (p q : X → ℝ) :
    |realInner p q| ≤ vecL2Norm p * vecL2Norm q := by
  have hsq : realInner p q ^ 2 ≤ (∑ x, p x ^ 2) * (∑ x, q x ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
  rw [← vecL2Norm_sq p, ← vecL2Norm_sq q, ← mul_pow] at hsq
  have hnn : 0 ≤ vecL2Norm p * vecL2Norm q := mul_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)
  nlinarith [sq_abs (realInner p q), abs_nonneg (realInner p q)]

theorem abs_realInner_le_l1_mul_lInf (p q : X → ℝ) :
    |realInner p q| ≤ l1Norm p * lInfNorm q := by
  calc |realInner p q|
      ≤ ∑ x : X, |p x * q x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : X, |p x| * |q x| := Finset.sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ ∑ x : X, |p x| * lInfNorm q :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (abs_le_lInfNorm q x) (abs_nonneg _)
    _ = l1Norm p * lInfNorm q := (Finset.sum_mul _ _ _).symm

theorem vecL2Norm_add_le (p q : X → ℝ) :
    vecL2Norm (fun x => p x + q x) ≤ vecL2Norm p + vecL2Norm q := by
  have hcs := abs_realInner_le_l2_mul p q
  have hsq : vecL2Norm (fun x => p x + q x) ^ 2 ≤ (vecL2Norm p + vecL2Norm q) ^ 2 := by
    rw [vecL2Norm_sq]
    have hexp : ∑ x : X, (p x + q x) ^ 2 =
        ∑ x : X, p x ^ 2 + 2 * realInner p q + ∑ x : X, q x ^ 2 := by
      simp only [add_sq, Finset.sum_add_distrib, realInner, Finset.mul_sum]
      ring_nf
    rw [hexp, ← vecL2Norm_sq p, ← vecL2Norm_sq q]
    nlinarith [le_abs_self (realInner p q)]
  nlinarith [vecL2Norm_nonneg (fun x => p x + q x), vecL2Norm_nonneg p, vecL2Norm_nonneg q]

theorem vecL2Norm_smul (c : ℝ) (p : X → ℝ) :
    vecL2Norm (fun x => c * p x) = |c| * vecL2Norm p := by
  unfold vecL2Norm
  have h : ∑ x : X, (c * p x) ^ 2 = c ^ 2 * ∑ x : X, p x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_pow c (p x) 2
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem vecL2Norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) :
    vecL2Norm (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, vecL2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecL2Norm]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (vecL2Norm_add_le (f a) (fun x => ∑ i ∈ s, f i x)).trans (add_le_add_right ih _)

theorem vecL2Norm_convex_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → X → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) {B : ℝ} (hB : ∀ i ∈ s, vecL2Norm (f i) ≤ B) :
    vecL2Norm (fun x => ∑ i ∈ s, w i * f i x) ≤ B := by
  calc vecL2Norm (fun x => ∑ i ∈ s, w i * f i x)
      ≤ ∑ i ∈ s, vecL2Norm (fun x => w i * f i x) := vecL2Norm_finset_sum_le s _
    _ = ∑ i ∈ s, w i * vecL2Norm (f i) := Finset.sum_congr rfl fun i hi => by
        rw [vecL2Norm_smul, abs_of_nonneg (hw i hi)]
    _ ≤ ∑ i ∈ s, w i * B :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hB i hi) (hw i hi)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

omit [Fintype X] [Fintype A] in
/-- A sign matrix `M : A → X → ℝ` representing a learning problem (`M a x ∈ {-1, 1}`). -/
def IsSignMatrix (M : A → X → ℝ) : Prop :=
  ∀ a x, M a x = 1 ∨ M a x = -1

omit [Fintype X] [Fintype A] in
theorem isSignMatrix_iff {M : A → X → ℝ} :
    IsSignMatrix M ↔ ∀ a x, M a x = 1 ∨ M a x = -1 := by rfl

omit [Fintype X] [Fintype A] in
theorem IsSignMatrix.abs_eq_one {M : A → X → ℝ} (hM : IsSignMatrix M) (a : A) (x : X) :
    |M a x| = 1 := by
  rcases hM a x with h | h <;> simp [h]

/-- A matrix `M : A × X → {-1, 1}` is a `(k, ℓ)`-$L_2$ extractor with error `2^(-r)`
(`main.tex:239-240`): for every distribution `P` on `X` with `‖P‖₂ ≤ 2^ℓ · |X|^(-1/2)`, at most
`2^(-k) · |A|` rows `a ∈ A` satisfy `|⟨M a, P⟩| ≥ 2^(-r)`. -/
structure IsL2Extractor (M : A → X → ℝ) (k ℓ r : ℝ) : Prop where
  /-- `M` takes values in `{-1, 1}`. -/
  signMatrix : IsSignMatrix M
  /-- Few rows correlate significantly with any low-$L_2$-norm distribution. -/
  bad_card_le :
    ∀ p : X → ℝ, IsDistribution p →
      vecL2Norm p ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) →
      ((Finset.univ.filter (fun a : A => (2 : ℝ) ^ (-r) ≤ |realInner (M a) p|)).card : ℝ) ≤
        (2 : ℝ) ^ (-k) * (Fintype.card A : ℝ)

/-- Spectral (operator $\ell_2 \to \ell_2$) norm of a complex matrix `M : Matrix ι ι ℂ`,
defined as `‖M.toEuclideanLin.toContinuousLinearMap‖`. -/
noncomputable def spectralNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap M.toEuclideanLin‖

theorem spectralNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    spectralNorm (0 : Matrix ι ι ℂ) = 0 := by
  unfold spectralNorm
  simp

theorem spectralNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    0 ≤ spectralNorm M :=
  norm_nonneg _

theorem abs_quadForm_le_spectralNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖inner ℂ v (M.toEuclideanLin v)‖ ≤ spectralNorm M * ‖v‖ ^ 2 := by
  calc ‖inner ℂ v (M.toEuclideanLin v)‖
      ≤ ‖v‖ * ‖M.toEuclideanLin v‖ := norm_inner_le_norm v _
    _ ≤ ‖v‖ * (spectralNorm M * ‖v‖) := by
        gcongr
        exact (LinearMap.toContinuousLinearMap M.toEuclideanLin).le_opNorm v
    _ = spectralNorm M * ‖v‖ ^ 2 := by ring

theorem abs_quadForm_le_spectralNorm_of_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    ‖inner ℂ v (M.toEuclideanLin v)‖ ≤ spectralNorm M := by
  simpa [hv] using abs_quadForm_le_spectralNorm M v

theorem IsHermitian.abs_eigenvalue_le_spectralNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (i : ι) :
    |hM.eigenvalues i| ≤ spectralNorm M := by
  let v := hM.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
  have hmv : M.toEuclideanLin v = (hM.eigenvalues i : ℂ) • v := by
    ext j
    change (M *ᵥ v.ofLp) j = (hM.eigenvalues i : ℂ) * v.ofLp j
    simpa [Pi.smul_apply, Complex.real_smul] using congrFun (hM.mulVec_eigenvectorBasis i) j
  have h1 := abs_quadForm_le_spectralNorm_of_unit M hv
  rw [hmv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at h1
  simpa [Complex.norm_real] using h1

theorem IsHermitian.spectralNorm_eq_sup_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    spectralNorm M =
      Finset.univ.sup' Finset.univ_nonempty (fun i => |hM.eigenvalues i|) := by
  set B := Finset.univ.sup' Finset.univ_nonempty (fun i => |hM.eigenvalues i|)
  have hB : 0 ≤ B := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i => |hM.eigenvalues i|) (Finset.mem_univ (Classical.arbitrary ι)))
  refine le_antisymm ?_ ?_
  · unfold spectralNorm
    refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
    let b := hM.eigenvectorBasis
    have hx : ‖x‖ ^ 2 = ∑ i, ‖inner ℂ (b i) x‖ ^ 2 := by
      have := b.sum_sq_norm_inner_right x
      linarith
    have hMx : M.toEuclideanLin x = ∑ i, ((hM.eigenvalues i : ℂ) * inner ℂ (b i) x) • b i := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have hmv : M.toEuclideanLin (b i) = (hM.eigenvalues i : ℂ) • b i := by
        ext j
        change (M *ᵥ (b i).ofLp) j = (hM.eigenvalues i : ℂ) * (b i).ofLp j
        simpa [Pi.smul_apply, Complex.real_smul] using congrFun (hM.mulVec_eigenvectorBasis i) j
      rw [hmv, smul_smul, mul_comm]
    have hnorm :
        ‖M.toEuclideanLin x‖ ^ 2 = ∑ i, (hM.eigenvalues i) ^ 2 * ‖inner ℂ (b i) x‖ ^ 2 := by
      have hrepr : b.repr (M.toEuclideanLin x) =
          WithLp.toLp 2 (fun i => (hM.eigenvalues i : ℂ) * inner ℂ (b i) x) := by
        rw [hMx, map_sum]
        ext j
        simp only [WithLp.ofLp_sum, Finset.sum_apply, LinearIsometryEquiv.map_smul,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, OrthonormalBasis.repr_self,
          PiLp.single_apply]
        simp
      have hnm := b.repr.norm_map (M.toEuclideanLin x)
      rw [← hnm, hrepr, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hle : ‖M.toEuclideanLin x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
      rw [hnorm, mul_pow, hx, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |hM.eigenvalues i| ≤ B :=
        Finset.le_sup' (fun j => |hM.eigenvalues j|) (Finset.mem_univ i)
      have hisq : (hM.eigenvalues i) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      exact mul_le_mul_of_nonneg_right hisq (sq_nonneg _)
    change ‖M.toEuclideanLin x‖ ≤ B * ‖x‖
    nlinarith [norm_nonneg (M.toEuclideanLin x), mul_nonneg hB (norm_nonneg x)]
  · exact Finset.sup'_le _ _ fun i _ => IsHermitian.abs_eigenvalue_le_spectralNorm hM i

end NormsAndExtractors

/-! ### Partial Density Matrices and Classical–Quantum Systems -/

section CQSystems

variable {X V W ι : Type*}

/-- A partial density operator (`main.tex:227`): positive semidefinite with trace at most `1`. -/
structure IsPartialDensityMatrix [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop where
  /-- Positive semidefiniteness. -/
  posSemidef : ρ.PosSemidef
  /-- Trace is at most one (in particular real and in `[0, 1]`). -/
  trace_le_one : ρ.trace.re ≤ 1

theorem IsPartialDensityMatrix.trace_nonneg [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsPartialDensityMatrix ρ) : 0 ≤ ρ.trace.re :=
  (Complex.nonneg_iff.mp hρ.posSemidef.trace_nonneg).1

theorem IsPartialDensityMatrix.trace_im_eq_zero [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsPartialDensityMatrix ρ) : ρ.trace.im = 0 :=
  (Complex.nonneg_iff.mp hρ.posSemidef.trace_nonneg).2.symm

theorem IsPartialDensityMatrix.of_isDensityMatrix [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsPartialDensityMatrix ρ :=
  ⟨hρ.posSemidef, by rw [hρ.trace_eq_one]; simp⟩

/-- A matrix on `V × W` is classical on `W` if off-diagonal `W`-blocks vanish (`main.tex:300`). -/
def IsClassicalOnSnd (ρ : Matrix (V × W) (V × W) ℂ) : Prop :=
  ∀ v v' w w', w ≠ w' → ρ (v, w) (v', w') = 0

theorem IsClassicalOnSnd.apply_eq_zero {ρ : Matrix (V × W) (V × W) ℂ}
    (h : IsClassicalOnSnd ρ) {v v' : V} {w w' : W} (hne : w ≠ w') :
    ρ (v, w) (v', w') = 0 :=
  h v v' w w' hne

theorem IsClassicalOnSnd.of_forall {ρ : Matrix (V × W) (V × W) ℂ}
    (h : ∀ v v' w w', w ≠ w' → ρ (v, w) (v', w') = 0) : IsClassicalOnSnd ρ :=
  h

/-- A partial classical–quantum system on `V × W` with quantum `V` and classical `W`. -/
structure IsCQVW [Fintype V] [Fintype W] (ρ : Matrix (V × W) (V × W) ℂ) : Prop where
  /-- Partial density operator property. -/
  partialDensity : IsPartialDensityMatrix ρ
  /-- Classicality on `W`. -/
  classicalW : IsClassicalOnSnd ρ

/-- A matrix on `X × (V × W)` is classical on `X` and `W` if off-diagonal `(X, W)`-blocks
vanish (`main.tex:300`). -/
def IsClassicalOnXW (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) : Prop :=
  ∀ x x' v v' w w', (x ≠ x' ∨ w ≠ w') → ρ (x, v, w) (x', v', w') = 0

theorem IsClassicalOnXW.apply_eq_zero {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ}
    (h : IsClassicalOnXW ρ) {x x' : X} {v v' : V} {w w' : W} (hne : x ≠ x' ∨ w ≠ w') :
    ρ (x, v, w) (x', v', w') = 0 :=
  h x x' v v' w w' hne

theorem IsClassicalOnXW.of_forall {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ}
    (h : ∀ x x' v v' w w', (x ≠ x' ∨ w ≠ w') → ρ (x, v, w) (x', v', w') = 0) :
    IsClassicalOnXW ρ :=
  h

/-- A partial classical–quantum system on `X × (V × W)` with classical `X, W` and quantum `V`. -/
structure IsCQSystem [Fintype X] [Fintype V] [Fintype W]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) : Prop where
  /-- Partial density operator property. -/
  partialDensity : IsPartialDensityMatrix ρ
  /-- Classicality on `X` and `W`. -/
  classicalXW : IsClassicalOnXW ρ

/-- Conditional system `ρ_{VW|x}` on `V × W` given classical value `x : X`. -/
def condVW (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (x : X) : Matrix (V × W) (V × W) ℂ :=
  fun p q => ρ (x, p) (x, q)

/-- Conditional system `ρ_{XV|w}` on `X × V` given classical memory state `w : W`. -/
def condXV (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) : Matrix (X × V) (X × V) ℂ :=
  fun p q => ρ (p.1, p.2, w) (q.1, q.2, w)

/-- Conditional system `ρ_{V|x,w}` on `V` given `(x, w)`. -/
def condV (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (x : X) (w : W) : Matrix V V ℂ :=
  fun i j => ρ (x, i, w) (x, j, w)

/-- Conditional system `ρ_{V|w}` on `V` from a bipartite system `ρ_{VW}`. -/
def condVOfVW (ρ : Matrix (V × W) (V × W) ℂ) (w : W) : Matrix V V ℂ :=
  fun i j => ρ (i, w) (j, w)

/-- Conditional operator `ρ_{X|v,w} = (I_X ⊗ ⟨v, w|) ρ_{XVW} (I_X ⊗ |v, w⟩)` on `X`
(`main.tex:284-287`). -/
def condXOfVec [Fintype V] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (v : EuclideanSpace ℂ V) (w : W) : Matrix X X ℂ :=
  fun x x' => ∑ i : V, ∑ j : V, star (v.ofLp i) * ρ (x, i, w) (x', j, w) * v.ofLp j

/-- Conditional operator `ρ_{X|w} = Tr_V[ρ_{XV|w}]` on `X` (`main.tex:282-287`). -/
def condXOfW [Fintype V] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) : Matrix X X ℂ :=
  partialTraceRight (condXV ρ w)

/-- Reduced quantum operator `ρ_{V|w} = Tr_X[ρ_{XV|w}]` on `V`. -/
def margVOfW [Fintype X] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) : Matrix V V ℂ :=
  partialTraceLeft (condXV ρ w)

/-- Conditional operator `τ_{X|v} = (I_X ⊗ ⟨v|) τ_{XV} (I_X ⊗ |v⟩)` on a bipartite `X × V`
system. -/
def condXOfVecBip [Fintype V] (τ : Matrix (X × V) (X × V) ℂ)
    (v : EuclideanSpace ℂ V) : Matrix X X ℂ :=
  fun x x' => ∑ i : V, ∑ j : V, star (v.ofLp i) * τ (x, i) (x', j) * v.ofLp j

/-- Real diagonal vector `diag(A).re : X → ℝ` of a matrix `A : Matrix X X ℂ`. -/
def realDiag (A : Matrix X X ℂ) : X → ℝ :=
  fun x => (A x x).re

/-- Induced probability distribution `P^ρ_{X|v,w} = diag(ρ_{X|v,w}) / Tr[ρ_{X|v,w}]`
(`main.tex:308`). -/
noncomputable def inducedDist [Fintype X] [Fintype V]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (v : EuclideanSpace ℂ V) (w : W) : X → ℝ :=
  fun x => (condXOfVec ρ v w x x).re / (condXOfVec ρ v w).trace.re

/-- Induced probability distribution `P^ρ_{X|w} = diag(ρ_{X|w}) / Tr[ρ_{X|w}]` (`main.tex:308`). -/
noncomputable def inducedDistW [Fintype X] [Fintype V]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) : X → ℝ :=
  fun x => (condXOfW ρ w x x).re / (condXOfW ρ w).trace.re

/-- Induced probability distribution `P^τ_{X|v} = diag(τ_{X|v}) / Tr[τ_{X|v}]` on a bipartite
`X × V` system. -/
noncomputable def inducedDistBip [Fintype X] [Fintype V]
    (τ : Matrix (X × V) (X × V) ℂ) (v : EuclideanSpace ℂ V) : X → ℝ :=
  fun x => (condXOfVecBip τ v x x).re / (condXOfVecBip τ v).trace.re

/-- Construct a classical-on-`X` and classical-on-`W` matrix from its `(x, w)` quantum blocks. -/
def cqOfBlocks [DecidableEq X] [DecidableEq W] (B : X → W → Matrix V V ℂ) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  fun p q => if p.1 = q.1 ∧ p.2.2 = q.2.2 then B p.1 p.2.2 p.2.1 q.2.1 else 0

/-- Construct a classical-on-`X` matrix on `X × (V × W)` from `V × W` blocks `B : X → Matrix`. -/
def cqOfVWBlocks [DecidableEq X] (B : X → Matrix (V × W) (V × W) ℂ) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0

/-- Construct a classical-on-`W` matrix on `X × (V × W)` from `X × V` blocks `B : W → Matrix`. -/
def cqOfXVBlocks [DecidableEq W] (B : W → Matrix (X × V) (X × V) ℂ) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  fun p q => if p.2.2 = q.2.2 then B p.2.2 (p.1, p.2.1) (q.1, q.2.1) else 0

theorem condVW_apply (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (x : X) (p q : V × W) :
    condVW ρ x p q = ρ (x, p) (x, q) := by rfl

theorem condXV_apply (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) (p q : X × V) :
    condXV ρ w p q = ρ (p.1, p.2, w) (q.1, q.2, w) := by rfl

theorem condV_apply (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (x : X) (w : W) (i j : V) :
    condV ρ x w i j = ρ (x, i, w) (x, j, w) := by rfl

theorem condVOfVW_apply (ρ : Matrix (V × W) (V × W) ℂ) (w : W) (i j : V) :
    condVOfVW ρ w i j = ρ (i, w) (j, w) := by rfl

theorem condXOfVec_apply [Fintype V] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (v : EuclideanSpace ℂ V) (w : W) (x x' : X) :
    condXOfVec ρ v w x x' =
      ∑ i : V, ∑ j : V, star (v.ofLp i) * ρ (x, i, w) (x', j, w) * v.ofLp j := by rfl

theorem condXOfVecBip_apply [Fintype V] (τ : Matrix (X × V) (X × V) ℂ)
    (v : EuclideanSpace ℂ V) (x x' : X) :
    condXOfVecBip τ v x x' =
      ∑ i : V, ∑ j : V, star (v.ofLp i) * τ (x, i) (x', j) * v.ofLp j := by rfl

theorem condXOfW_apply [Fintype V] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (w : W) (x x' : X) :
    condXOfW ρ w x x' = ∑ i : V, ρ (x, i, w) (x', i, w) := by
  simp [condXOfW, partialTraceRight_apply, condXV]

theorem margVOfW_apply [Fintype X] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (w : W) (i j : V) :
    margVOfW ρ w i j = ∑ x : X, ρ (x, i, w) (x, j, w) := by
  simp [margVOfW, partialTraceLeft_apply, condXV]

theorem realDiag_apply (A : Matrix X X ℂ) (x : X) : realDiag A x = (A x x).re := by rfl

theorem inducedDist_apply [Fintype X] [Fintype V]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (v : EuclideanSpace ℂ V) (w : W) (x : X) :
    inducedDist ρ v w x = (condXOfVec ρ v w x x).re / (condXOfVec ρ v w).trace.re := by rfl

theorem inducedDistW_apply [Fintype X] [Fintype V]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) (x : X) :
    inducedDistW ρ w x = (condXOfW ρ w x x).re / (condXOfW ρ w).trace.re := by rfl

theorem inducedDistBip_apply [Fintype X] [Fintype V]
    (τ : Matrix (X × V) (X × V) ℂ) (v : EuclideanSpace ℂ V) (x : X) :
    inducedDistBip τ v x = (condXOfVecBip τ v x x).re / (condXOfVecBip τ v).trace.re := by rfl

theorem cqOfBlocks_apply [DecidableEq X] [DecidableEq W] (B : X → W → Matrix V V ℂ)
    (p q : X × (V × W)) :
    cqOfBlocks B p q = if p.1 = q.1 ∧ p.2.2 = q.2.2 then B p.1 p.2.2 p.2.1 q.2.1 else 0 := by rfl

theorem cqOfVWBlocks_apply [DecidableEq X] (B : X → Matrix (V × W) (V × W) ℂ)
    (p q : X × (V × W)) :
    cqOfVWBlocks B p q = if p.1 = q.1 then B p.1 p.2 q.2 else 0 := by rfl

theorem cqOfXVBlocks_apply [DecidableEq W] (B : W → Matrix (X × V) (X × V) ℂ)
    (p q : X × (V × W)) :
    cqOfXVBlocks B p q = if p.2.2 = q.2.2 then B p.2.2 (p.1, p.2.1) (q.1, q.2.1) else 0 := by rfl

theorem condXV_sub (ρ σ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) :
    condXV (ρ - σ) w = condXV ρ w - condXV σ w := by
  ext p q; rfl

theorem condXOfVec_zero [Fintype V] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) :
    condXOfVec ρ 0 w = 0 := by
  ext x x'
  simp [condXOfVec]

theorem condXOfVec_smul [Fintype V] (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (c : ℂ) (v : EuclideanSpace ℂ V) (w : W) :
    condXOfVec ρ (c • v) w = (star c * c) • condXOfVec ρ v w := by
  ext x x'
  simp only [condXOfVec, Matrix.smul_apply, smul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply,
    star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem posSemidef_condVW {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : ρ.PosSemidef) (x : X) :
    (condVW ρ x).PosSemidef := by
  exact hρ.submatrix (fun p : V × W => (x, p))

theorem posSemidef_condXV {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : ρ.PosSemidef) (w : W) :
    (condXV ρ w).PosSemidef := by
  exact hρ.submatrix (fun p : X × V => (p.1, p.2, w))

theorem posSemidef_condV {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : ρ.PosSemidef)
    (x : X) (w : W) : (condV ρ x w).PosSemidef := by
  exact hρ.submatrix (fun i : V => (x, i, w))

theorem posSemidef_condVOfVW {ρ : Matrix (V × W) (V × W) ℂ} (hρ : ρ.PosSemidef) (w : W) :
    (condVOfVW ρ w).PosSemidef := by
  exact hρ.submatrix (fun i : V => (i, w))

theorem condXOfVec_eq_condXOfVecBip [Fintype V]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (v : EuclideanSpace ℂ V) (w : W) :
    condXOfVec ρ v w = condXOfVecBip (condXV ρ w) v := by
  ext x x'
  rfl

theorem inducedDist_eq_inducedDistBip [Fintype X] [Fintype V]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (v : EuclideanSpace ℂ V) (w : W) :
    inducedDist ρ v w = inducedDistBip (condXV ρ w) v := by
  funext x
  simp only [inducedDist, inducedDistBip, condXOfVec_eq_condXOfVecBip]

theorem condXOfVecBip_diag_eq_quadForm [Fintype V]
    (τ : Matrix (X × V) (X × V) ℂ) (v : EuclideanSpace ℂ V) (x : X) :
    condXOfVecBip τ v x x =
      star v.ofLp ⬝ᵥ (τ.submatrix (fun i => (x, i)) (fun i => (x, i)) *ᵥ v.ofLp) := by
  simp only [condXOfVecBip, dotProduct, mulVec, Pi.star_apply, submatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem condXOfVec_diag_eq_quadForm [Fintype V]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (v : EuclideanSpace ℂ V) (w : W) (x : X) :
    condXOfVec ρ v w x x = star v.ofLp ⬝ᵥ (condV ρ x w *ᵥ v.ofLp) :=
  condXOfVecBip_diag_eq_quadForm (condXV ρ w) v x

theorem trace_condXOfVecBip_eq_quadForm [Fintype X] [Fintype V]
    (τ : Matrix (X × V) (X × V) ℂ) (v : EuclideanSpace ℂ V) :
    (condXOfVecBip τ v).trace = star v.ofLp ⬝ᵥ (partialTraceLeft τ *ᵥ v.ofLp) := by
  simp only [Matrix.trace, diag_apply, condXOfVecBip, partialTraceLeft_apply, dotProduct, mulVec,
    Pi.star_apply]
  calc ∑ x : X, ∑ i : V, ∑ j : V, star (v.ofLp i) * τ (x, i) (x, j) * v.ofLp j
      = ∑ i : V, ∑ x : X, ∑ j : V, star (v.ofLp i) * τ (x, i) (x, j) * v.ofLp j := Finset.sum_comm
    _ = ∑ i : V, star (v.ofLp i) * ∑ j : V, (∑ x : X, τ (x, i) (x, j)) * v.ofLp j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring

theorem trace_condXOfVec_eq_quadForm [Fintype X] [Fintype V]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (v : EuclideanSpace ℂ V) (w : W) :
    (condXOfVec ρ v w).trace = star v.ofLp ⬝ᵥ (margVOfW ρ w *ᵥ v.ofLp) :=
  trace_condXOfVecBip_eq_quadForm (condXV ρ w) v

theorem trace_condXOfW_eq_trace_condXV [Fintype X] [Fintype V]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) :
    (condXOfW ρ w).trace = (condXV ρ w).trace :=
  trace_partialTraceRight (condXV ρ w)

theorem trace_margVOfW_eq_trace_condXV [Fintype X] [Fintype V]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W) :
    (margVOfW ρ w).trace = (condXV ρ w).trace :=
  trace_partialTraceLeft (condXV ρ w)

theorem trace_eq_sum_condXV [Fintype X] [Fintype V] [Fintype W]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) :
    ρ.trace = ∑ w : W, (condXV ρ w).trace := by
  simp only [Matrix.trace, diag_apply, condXV, Fintype.sum_prod_type]
  calc ∑ x : X, ∑ v : V, ∑ w : W, ρ (x, v, w) (x, v, w)
      = ∑ x : X, ∑ w : W, ∑ v : V, ρ (x, v, w) (x, v, w) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ w : W, ∑ x : X, ∑ v : V, ρ (x, v, w) (x, v, w) := Finset.sum_comm

theorem trace_eq_sum_condVW [Fintype X] [Fintype V] [Fintype W]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) :
    ρ.trace = ∑ x : X, (condVW ρ x).trace := by
  simp only [Matrix.trace, diag_apply, condVW, Fintype.sum_prod_type]

theorem condXOfVecBip_diag_nonneg [Fintype V] {τ : Matrix (X × V) (X × V) ℂ}
    (hτ : τ.PosSemidef) (v : EuclideanSpace ℂ V) (x : X) :
    0 ≤ (condXOfVecBip τ v x x).re := by
  rw [condXOfVecBip_diag_eq_quadForm]
  exact (Complex.nonneg_iff.mp ((hτ.submatrix (fun i => (x, i))).dotProduct_mulVec_nonneg
    v.ofLp)).1

theorem condXOfVec_diag_nonneg [Fintype V]
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : ρ.PosSemidef)
    (v : EuclideanSpace ℂ V) (w : W) (x : X) :
    0 ≤ (condXOfVec ρ v w x x).re :=
  condXOfVecBip_diag_nonneg (posSemidef_condXV hρ w) v x

theorem trace_condXOfVecBip_nonneg [Fintype X] [Fintype V] {τ : Matrix (X × V) (X × V) ℂ}
    (hτ : τ.PosSemidef) (v : EuclideanSpace ℂ V) :
    0 ≤ (condXOfVecBip τ v).trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun x _ => condXOfVecBip_diag_nonneg hτ v x

theorem trace_condXOfVec_nonneg [Fintype X] [Fintype V]
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : ρ.PosSemidef)
    (v : EuclideanSpace ℂ V) (w : W) :
    0 ≤ (condXOfVec ρ v w).trace.re :=
  trace_condXOfVecBip_nonneg (posSemidef_condXV hρ w) v

theorem isDistribution_inducedDistBip [Fintype X] [Fintype V] {τ : Matrix (X × V) (X × V) ℂ}
    (hτ : τ.PosSemidef) {v : EuclideanSpace ℂ V} (hpos : 0 < (condXOfVecBip τ v).trace.re) :
    IsDistribution (inducedDistBip τ v) where
  nonneg x := div_nonneg (condXOfVecBip_diag_nonneg hτ v x) hpos.le
  sum_eq_one := by
    simp only [inducedDistBip, ← Finset.sum_div, ← Complex.re_sum]
    exact div_self hpos.ne'

theorem isDistribution_inducedDist [Fintype X] [Fintype V]
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : ρ.PosSemidef)
    {v : EuclideanSpace ℂ V} {w : W} (hpos : 0 < (condXOfVec ρ v w).trace.re) :
    IsDistribution (inducedDist ρ v w) := by
  rw [inducedDist_eq_inducedDistBip]
  exact isDistribution_inducedDistBip (posSemidef_condXV hρ w) hpos

theorem condXOfW_diag_nonneg [Fintype V]
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : ρ.PosSemidef) (w : W) (x : X) :
    0 ≤ (condXOfW ρ w x x).re := by
  have hpsd := posSemidef_partialTraceRight (posSemidef_condXV hρ w)
  exact (Complex.nonneg_iff.mp (hpsd.diag_nonneg)).1

theorem isDistribution_inducedDistW [Fintype X] [Fintype V]
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : ρ.PosSemidef) {w : W}
    (hpos : 0 < (condXOfW ρ w).trace.re) :
    IsDistribution (inducedDistW ρ w) where
  nonneg x := div_nonneg (condXOfW_diag_nonneg hρ w x) hpos.le
  sum_eq_one := by
    simp only [inducedDistW, ← Finset.sum_div, ← Complex.re_sum]
    exact div_self hpos.ne'

/-- Scaling a nonzero vector `v` does not change its induced distribution. -/
theorem inducedDistBip_smul [Fintype X] [Fintype V] (τ : Matrix (X × V) (X × V) ℂ)
    (v : EuclideanSpace ℂ V) {c : ℂ} (hc : c ≠ 0) :
    inducedDistBip τ (c • v) = inducedDistBip τ v := by
  funext x
  have hscale : ∀ y : X, (condXOfVecBip τ (c • v) y y).re =
      Complex.normSq c * (condXOfVecBip τ v y y).re := by
    intro y
    have h1 : condXOfVecBip τ (c • v) y y = (Complex.normSq c : ℂ) * condXOfVecBip τ v y y := by
      simp only [condXOfVecBip, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul',
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hcc : star c * c = (Complex.normSq c : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      calc star c * star (v.ofLp i) * τ (y, i) (y, j) * (c * v.ofLp j)
          = (star c * c) * (star (v.ofLp i) * τ (y, i) (y, j) * v.ofLp j) := by ring
        _ = (Complex.normSq c : ℂ) * (star (v.ofLp i) * τ (y, i) (y, j) * v.ofLp j) := by rw [hcc]
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htr : (condXOfVecBip τ (c • v)).trace.re =
      Complex.normSq c * (condXOfVecBip τ v).trace.re := by
    simp only [Matrix.trace, diag_apply, Complex.re_sum, hscale, ← Finset.mul_sum]
  have hcpos : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  simp only [inducedDistBip, hscale, htr, mul_div_mul_left _ _ hcpos]

/-- For an orthonormal basis `b` of `V`, `ρ_{X|w} = ∑ i, ρ_{X|b i, w}` (`main.tex:296, 321`). -/
theorem condXOfW_eq_sum_orthonormalBasis [Fintype V]
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (w : W)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) :
    condXOfW ρ w = ∑ k : ι, condXOfVec ρ (b k) w := by
  classical
  ext x x'
  simp only [condXOfW, partialTraceRight_apply, condXV, Matrix.sum_apply, condXOfVec]
  have horth : ∀ i j : V, ∑ k : ι, star ((b k).ofLp i) * (b k).ofLp j = if i = j then 1 else 0 := by
    intro i j
    let ei : EuclideanSpace ℂ V := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℂ V := EuclideanSpace.single j 1
    have hinner := b.sum_inner_mul_inner ej ei
    have h1 : inner ℂ ej ei = if i = j then (1 : ℂ) else 0 := by
      simp only [ei, ej, EuclideanSpace.inner_single_left, PiLp.single_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have h2 : ∀ k : ι, inner ℂ ej (b k) * inner ℂ (b k) ei =
        star ((b k).ofLp i) * (b k).ofLp j := by
      intro k
      simp only [ei, ej, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
        one_mul, map_one, Complex.star_def]
      ring
    simpa only [h2, h1] using hinner
  calc ∑ i : V, ρ (x, i, w) (x', i, w)
      = ∑ i : V, ∑ j : V, (if i = j then (1 : ℂ) else 0) * ρ (x, i, w) (x', j, w) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
    _ = ∑ i : V, ∑ j : V, (∑ k : ι, star ((b k).ofLp i) * (b k).ofLp j) *
          ρ (x, i, w) (x', j, w) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [horth i j]
    _ = ∑ i : V, ∑ j : V, ∑ k : ι,
          star ((b k).ofLp i) * ρ (x, i, w) (x', j, w) * (b k).ofLp j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i : V, ∑ k : ι, ∑ j : V,
          star ((b k).ofLp i) * ρ (x, i, w) (x', j, w) * (b k).ofLp j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : ι, ∑ i : V, ∑ j : V,
          star ((b k).ofLp i) * ρ (x, i, w) (x', j, w) * (b k).ofLp j := Finset.sum_comm

/-- **Claim 3.2** (`claim:lotp`, `main.tex:314-317`): for any classical–quantum system `ρ_{XVW}`
and any `w ∈ W` with `Tr[ρ_{X|w}] > 0`, `P^ρ_{X|w}` is a convex combination of `P^ρ_{X|v,w}` over
unit vectors `|v⟩ ∈ V` (in fact, over any orthonormal basis, such as the computational basis). -/
theorem claim_lotp [Fintype X] [Fintype V] [Fintype W]
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : IsCQSystem ρ) (w : W)
    (hpos : 0 < (condXOfW ρ w).trace.re) :
    ∃ (s : Finset V) (α : V → ℝ) (v : V → EuclideanSpace ℂ V),
      (∀ i ∈ s, 0 ≤ α i) ∧
      (∑ i ∈ s, α i = 1) ∧
      (∀ i ∈ s, ‖v i‖ = 1 ∧ 0 < (condXOfVec ρ (v i) w).trace.re) ∧
      inducedDistW ρ w = fun x => ∑ i ∈ s, α i * inducedDist ρ (v i) w x := by
  classical
  let b := EuclideanSpace.basisFun V ℂ
  let v : V → EuclideanSpace ℂ V := fun i => b i
  let s : Finset V := Finset.univ.filter fun i => 0 < (condXOfVec ρ (v i) w).trace.re
  let α : V → ℝ := fun i => (condXOfVec ρ (v i) w).trace.re / (condXOfW ρ w).trace.re
  have hsum_mat : condXOfW ρ w = ∑ i : V, condXOfVec ρ (v i) w :=
    condXOfW_eq_sum_orthonormalBasis ρ w b
  have hnn : ∀ i : V, 0 ≤ (condXOfVec ρ (v i) w).trace.re := fun i =>
    trace_condXOfVec_nonneg hρ.partialDensity.posSemidef (v i) w
  have hzero_diag : ∀ i : V, (condXOfVec ρ (v i) w).trace.re = 0 →
      ∀ x : X, (condXOfVec ρ (v i) w x x).re = 0 := by
    intro i hi x
    have hsum0 : ∑ y : X, (condXOfVec ρ (v i) w y y).re = 0 := by
      simpa [Matrix.trace, Complex.re_sum] using hi
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      condXOfVec_diag_nonneg hρ.partialDensity.posSemidef (v i) w y).mp hsum0 x (Finset.mem_univ _)
  refine ⟨s, α, v, ?_, ?_, ?_, ?_⟩
  · intro i _
    exact div_nonneg (hnn i) hpos.le
  · simp only [α, ← Finset.sum_div]
    have htr : ∑ i ∈ s, (condXOfVec ρ (v i) w).trace.re = (condXOfW ρ w).trace.re := by
      rw [hsum_mat, trace_sum, Complex.re_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hnn i)
    rw [htr, div_self hpos.ne']
  · intro i hi
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨b.orthonormal.1 i, hi⟩
  · funext x
    simp only [inducedDistW, inducedDist, α]
    have hterm : ∀ i ∈ s,
        (condXOfVec ρ (v i) w).trace.re / (condXOfW ρ w).trace.re *
          ((condXOfVec ρ (v i) w x x).re / (condXOfVec ρ (v i) w).trace.re) =
        (condXOfVec ρ (v i) w x x).re / (condXOfW ρ w).trace.re := by
      intro i hi
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      field_simp [hi.ne', hpos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    congr 1
    have hdiag : (condXOfW ρ w x x).re = ∑ i : V, (condXOfVec ρ (v i) w x x).re := by
      rw [hsum_mat, Matrix.sum_apply, Complex.re_sum]
    rw [hdiag]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact hzero_diag i (le_antisymm hi (hnn i)) x

end CQSystems

/-! ### Trace Norm on Block-Diagonal Systems -/

section BlockTraceNorm

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The trace norm of a block-diagonal complex matrix is the sum of the trace norms of its blocks.
-/
theorem traceNorm_blockDiagonal (A : α → Matrix ι ι ℂ) :
    (blockDiagonal A).traceNorm = ∑ a : α, (A a).traceNorm := by
  unfold Matrix.traceNorm
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  have hpsd_blk : (blockDiagonal fun a => (A a)ᴴ * A a).PosSemidef :=
    posSemidef_blockDiagonal fun a => posSemidef_conjTranspose_mul_self (A a)
  rw [CFC.sqrt_eq_real_sqrt _ hpsd_blk.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
    cfc_blockDiagonal Real.sqrt _ (fun a => (posSemidef_conjTranspose_mul_self (A a)).isHermitian),
    trace_blockDiagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self (A a)).nonneg,
    cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]

/-- Reindexing a square matrix by a bijection preserves its trace norm. -/
theorem traceNorm_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (Matrix.reindex e e A).traceNorm = A.traceNorm := by
  let F := Matrix.reindexStarAlgEquiv ℂ ℂ e
  let H := CFC.sqrt (Aᴴ * A)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hFH : (F H).PosSemidef := hH.submatrix e.symm
  have hroot : CFC.sqrt ((F A)ᴴ * F A) = F H := by
    apply CFC.sqrt_unique _ hFH.nonneg
    rw [← map_mul, ← star_eq_conjTranspose (F A), ← map_star, ← map_mul]
    change F (H * H) = F (Aᴴ * A)
    rw [CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg]
  change (CFC.sqrt ((F A)ᴴ * F A)).trace.re = H.trace.re
  rw [hroot]
  have htr : (F H).trace = H.trace := by
    change (Matrix.reindex e e H).trace = H.trace
    simpa only [Matrix.trace, diag_apply, reindex_apply, submatrix_apply] using
      e.symm.sum_comp fun i : ι => H i i
  rw [htr]

/-- Trace norm of a matrix on `X × (V × W)` that is diagonal in `X` equals the sum over `x`
of the trace norms of its `V × W` blocks. -/
theorem traceNorm_eq_sum_condVW {X V W : Type*}
    [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {Δ : Matrix (X × (V × W)) (X × (V × W)) ℂ}
    (hdiag : ∀ x x' p q, x ≠ x' → Δ (x, p) (x', q) = 0) :
    Δ.traceNorm = ∑ x : X, (condVW Δ x).traceNorm := by
  let e : (V × W) × X ≃ X × (V × W) := Equiv.prodComm (V × W) X
  have hblk : Matrix.reindex e.symm e.symm Δ = blockDiagonal (condVW Δ) := by
    ext ⟨p, x⟩ ⟨q, x'⟩
    simp only [reindex_apply, submatrix_apply, blockDiagonal_apply, condVW, e, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk]
    by_cases h : x = x'
    · subst h; simp
    · simp [h, hdiag x x' p q h]
  rw [← traceNorm_reindex e.symm Δ, hblk, traceNorm_blockDiagonal]

/-- Trace norm of a matrix on `X × (V × W)` that is diagonal in `W` equals the sum over `w`
of the trace norms of its `X × V` blocks. -/
theorem traceNorm_eq_sum_condXV {X V W : Type*}
    [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {Δ : Matrix (X × (V × W)) (X × (V × W)) ℂ}
    (hdiag : ∀ x x' v v' w w', w ≠ w' → Δ (x, v, w) (x', v', w') = 0) :
    Δ.traceNorm = ∑ w : W, (condXV Δ w).traceNorm := by
  let e : (X × V) × W ≃ X × (V × W) := Equiv.prodAssoc X V W
  have hblk : Matrix.reindex e.symm e.symm Δ = blockDiagonal (condXV Δ) := by
    ext ⟨⟨x, v⟩, w⟩ ⟨⟨x', v'⟩, w'⟩
    simp only [reindex_apply, submatrix_apply, blockDiagonal_apply, condXV, e, Equiv.prodAssoc]
    by_cases h : w = w'
    · subst h; simp
    · simp [h, hdiag x x' v v' w w' h]
  rw [← traceNorm_reindex e.symm Δ, hblk, traceNorm_blockDiagonal]

/-- Trace norm of a Hermitian positive semidefinite matrix equals its real trace. -/
theorem traceNorm_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  rw [hA.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
  have htr := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
  rw [Complex.re_sum] at htr
  rw [htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  change |hA.isHermitian.eigenvalues i| = ((hA.isHermitian.eigenvalues i : ℝ) : ℂ).re
  rw [Complex.ofReal_re, abs_of_nonneg (hA.eigenvalues_nonneg i)]

end BlockTraceNorm

/-! ### Quantum Channels, Hybrid Channels, and Claim 3.3 -/

section Channels

variable {X V W ι : Type*}

/-- A completely positive trace-preserving (CPTP) quantum channel on `Matrix ι ι ℂ`,
represented by its linear action and its Kraus decomposition `Φ(A) = ∑ k, E_k A E_k†`
with `∑ k, E_k† E_k = 1`. -/
@[ext]
structure QuantumChannel (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The underlying linear superoperator. -/
  toLinearMap : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ
  /-- Existence of a finite trace-preserving Kraus representation (equivalent to CPTP). -/
  exists_kraus :
    ∃ (k : ℕ) (E : Fin k → Matrix ι ι ℂ),
      (∑ j : Fin k, (E j)ᴴ * E j = 1) ∧
      ∀ A : Matrix ι ι ℂ, toLinearMap A = ∑ j : Fin k, E j * A * (E j)ᴴ

instance [Fintype ι] [DecidableEq ι] :
    FunLike (QuantumChannel ι) (Matrix ι ι ℂ) (Matrix ι ι ℂ) where
  coe Φ := Φ.toLinearMap
  coe_injective Φ Ψ h := by
    cases Φ; cases Ψ; congr
    exact LinearMap.ext fun A => congrFun h A

/-- The identity quantum channel. -/
def QuantumChannel.id (ι : Type*) [Fintype ι] [DecidableEq ι] : QuantumChannel ι where
  toLinearMap := LinearMap.id
  exists_kraus := ⟨1, fun _ => 1, by simp, fun A => by simp⟩

/-- A quantum channel preserves positive semidefiniteness. -/
theorem QuantumChannel.posSemidef [Fintype ι] [DecidableEq ι] (Φ : QuantumChannel ι)
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (Φ A).PosSemidef := by
  obtain ⟨k, E, _, hE⟩ := Φ.exists_kraus
  change (Φ.toLinearMap A).PosSemidef
  rw [hE]
  exact posSemidef_sum _ fun j _ => hA.mul_mul_conjTranspose_same (E j)

/-- A quantum channel preserves the Loewner order. -/
theorem QuantumChannel.mono [Fintype ι] [DecidableEq ι] (Φ : QuantumChannel ι)
    {A B : Matrix ι ι ℂ} (hAB : A ≤ B) : Φ A ≤ Φ B := by
  rw [Matrix.le_iff] at hAB ⊢
  have hsub : Φ B - Φ A = Φ (B - A) := (map_sub Φ.toLinearMap B A).symm
  rw [hsub]
  exact Φ.posSemidef hAB

/-- A quantum channel preserves the trace. -/
theorem QuantumChannel.trace_eq [Fintype ι] [DecidableEq ι] (Φ : QuantumChannel ι)
    (A : Matrix ι ι ℂ) : (Φ A).trace = A.trace := by
  obtain ⟨k, E, hsum, hE⟩ := Φ.exists_kraus
  change (Φ.toLinearMap A).trace = A.trace
  rw [hE, trace_sum]
  calc ∑ j : Fin k, (E j * A * (E j)ᴴ).trace
      = ∑ j : Fin k, ((E j)ᴴ * E j * A).trace := Finset.sum_congr rfl fun j _ => by
        rw [trace_mul_comm (E j * A) (E j)ᴴ, Matrix.mul_assoc]
    _ = ((∑ j : Fin k, (E j)ᴴ * E j) * A).trace := by rw [← trace_sum, ← Finset.sum_mul]
    _ = A.trace := by rw [hsum, Matrix.one_mul]

/-- A quantum channel contracts the trace norm. -/
theorem QuantumChannel.traceNorm_le [Fintype ι] [DecidableEq ι] (Φ : QuantumChannel ι)
    (Δ : Matrix ι ι ℂ) : (Φ Δ).traceNorm ≤ Δ.traceNorm := by
  obtain ⟨k, E, hsum, hE⟩ := Φ.exists_kraus
  change (Φ.toLinearMap Δ).traceNorm ≤ Δ.traceNorm
  rw [hE]
  exact traceNorm_kraus_le Finset.univ E hsum Δ

/-- A hybrid-memory quantum channel `Φ ∈ 𝒯_{V ⊗ W}` (`main.tex:328-329`): a quantum channel
on `V × W` preserving classicality of the classical memory register `W` on all classical–quantum
systems. -/
@[ext]
structure HybridChannel (V W : Type*) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    extends QuantumChannel (V × W) where
  /-- Classicality preservation on `W`. -/
  preserves_classical : ∀ ρ : Matrix (V × W) (V × W) ℂ, IsCQVW ρ → IsClassicalOnSnd (toLinearMap ρ)

/-- The identity hybrid channel. -/
def HybridChannel.id (V W : Type*) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] :
    HybridChannel V W where
  toQuantumChannel := QuantumChannel.id (V × W)
  preserves_classical _ hρ := hρ.classicalW

/-- Apply a quantum channel `Φ` on `V × W` tensored with the identity on classical register `X`:
`(id_X ⊗ Φ)(ρ)`. -/
def applyOnVW [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (Φ : QuantumChannel (V × W)) (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  fun p q => Φ (fun a b => ρ (p.1, a) (q.1, b)) p.2 q.2

theorem condVW_applyOnVW [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (Φ : QuantumChannel (V × W)) (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (x : X) :
    condVW (applyOnVW Φ ρ) x = Φ (condVW ρ x) := by
  ext p q
  rfl

theorem applyOnVW_eq_cqOfVWBlocks [DecidableEq X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (Φ : QuantumChannel (V × W))
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ}
    (hdiagX : ∀ x x' p q, x ≠ x' → ρ (x, p) (x', q) = 0) :
    applyOnVW Φ ρ = cqOfVWBlocks fun x => Φ (condVW ρ x) := by
  ext ⟨x, p⟩ ⟨x', q⟩
  simp only [applyOnVW, cqOfVWBlocks_apply]
  by_cases hx : x = x'
  · subst hx; simp only [ite_true]; rfl
  · simp only [hx, ite_false]
    have h0 : (fun a b => ρ (x, a) (x', b)) = 0 := by
      ext a b; exact hdiagX x x' a b hx
    rw [h0]
    change (Φ.toLinearMap 0) p q = 0
    rw [map_zero]
    rfl

theorem applyOnVW_preserves_isCQSystem [Fintype X]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (Φ : HybridChannel V W) {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : IsCQSystem ρ) :
    IsCQSystem (applyOnVW Φ.toQuantumChannel ρ) := by
  classical
  have hdiagX : ∀ x x' p q, x ≠ x' → applyOnVW Φ.toQuantumChannel ρ (x, p) (x', q) = 0 := by
    intro x x' p q hne
    let M : Matrix (V × W) (V × W) ℂ := fun a b => ρ (x, a) (x', b)
    have hzero : M = 0 := by
      ext a b
      exact hρ.classicalXW x x' a.1 b.1 a.2 b.2 (Or.inl hne)
    change (Φ.toLinearMap M) p q = 0
    rw [hzero, map_zero]
    rfl
  have hcqVW : ∀ x : X, IsCQVW (condVW ρ x) := by
    intro x
    refine ⟨⟨posSemidef_condVW hρ.partialDensity.posSemidef x, ?_⟩, ?_⟩
    · have hle : (condVW ρ x).trace.re ≤ ρ.trace.re := by
        rw [trace_eq_sum_condVW, Complex.re_sum]
        exact Finset.single_le_sum (f := fun y => (condVW ρ y).trace.re)
          (fun y _ => (Complex.nonneg_iff.mp
            (posSemidef_condVW hρ.partialDensity.posSemidef y).trace_nonneg).1)
          (Finset.mem_univ x)
      exact hle.trans hρ.partialDensity.trace_le_one
    · intro v v' w w' hne
      exact hρ.classicalXW x x v v' w w' (Or.inr hne)
  constructor
  · constructor
    · let e : (V × W) × X ≃ X × (V × W) := Equiv.prodComm (V × W) X
      have hblk : Matrix.reindex e.symm e.symm (applyOnVW Φ.toQuantumChannel ρ) =
          blockDiagonal (fun x => Φ.toQuantumChannel (condVW ρ x)) := by
        ext ⟨p, x⟩ ⟨q, x'⟩
        simp only [reindex_apply, submatrix_apply, blockDiagonal_apply, e, Equiv.prodComm_symm,
          Equiv.prodComm_apply, Prod.swap_prod_mk]
        by_cases h : x = x'
        · subst h; simp; rfl
        · simp [h, hdiagX x x' p q h]
      have hpsd : (Matrix.reindex e.symm e.symm (applyOnVW Φ.toQuantumChannel ρ)).PosSemidef := by
        rw [hblk]
        exact posSemidef_blockDiagonal fun x =>
          Φ.toQuantumChannel.posSemidef (hcqVW x).partialDensity.posSemidef
      simpa [Matrix.reindex_apply] using hpsd.submatrix e.symm
    · rw [trace_eq_sum_condVW]
      have htr : ∑ x : X, (condVW (applyOnVW Φ.toQuantumChannel ρ) x).trace = ρ.trace := by
        rw [trace_eq_sum_condVW ρ]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [condVW_applyOnVW, Φ.toQuantumChannel.trace_eq]
      rw [htr]
      exact hρ.partialDensity.trace_le_one
  · intro x x' v v' w w' hne
    rcases hne with hx | hw
    · exact hdiagX x x' (v, w) (v', w') hx
    · by_cases hx : x = x'
      · subst hx
        exact Φ.preserves_classical (condVW ρ x) (hcqVW x) v v' w w' hw
      · exact hdiagX x x' (v, w) (v', w') hx

/-- **Claim 3.3** (`claim:chan`, `main.tex:336-339`): applying a hybrid channel `Φ ∈ 𝒯_{V ⊗ W}`
to `VW` (and identity to `X`) produces conditional distributions `P^{Φ(ρ)}_{X|v,w}` that are
convex combinations of `P^ρ_{X|v',w'}` over unit vectors `|v'⟩ ∈ V` and classical states `w' ∈ W`.
-/
theorem claim_chan [Fintype X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : IsCQSystem ρ)
    (Φ : HybridChannel V W) (v : EuclideanSpace ℂ V) (w : W)
    (hpos : 0 < (condXOfVec (applyOnVW Φ.toQuantumChannel ρ) v w).trace.re) :
    ∃ (k : ℕ) (s : Finset (W × Fin k)) (α : W × Fin k → ℝ)
      (v' : W × Fin k → EuclideanSpace ℂ V),
      (∀ p ∈ s, 0 ≤ α p) ∧
      (∑ p ∈ s, α p = 1) ∧
      (∀ p ∈ s, ‖v' p‖ = 1 ∧ 0 < (condXOfVec ρ (v' p) p.1).trace.re) ∧
      inducedDist (applyOnVW Φ.toQuantumChannel ρ) v w =
        fun x => ∑ p ∈ s, α p * inducedDist ρ (v' p) p.1 x := by
  classical
  obtain ⟨k, E, _, hE⟩ := Φ.exists_kraus
  let u : W × Fin k → EuclideanSpace ℂ V := fun ⟨w', j⟩ =>
    WithLp.toLp 2 fun a : V => ∑ b : V, star (E j (b, w) (a, w')) * v.ofLp b
  have hentry : ∀ x : X,
      condXOfVec (applyOnVW Φ.toQuantumChannel ρ) v w x x =
        ∑ p : W × Fin k, condXOfVec ρ (u p) p.1 x x := by
    intro x
    simp only [condXOfVec, applyOnVW]
    have hΦx : Φ.toQuantumChannel (fun a b => ρ (x, a) (x, b)) =
        ∑ j : Fin k, E j * condVW ρ x * (E j)ᴴ := hE (condVW ρ x)
    change ∑ i : V, ∑ i' : V, star (v.ofLp i) *
        (Φ.toQuantumChannel (fun a b => ρ (x, a) (x, b))) (i, w) (i', w) * v.ofLp i' = _
    rw [hΦx]
    simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    have hswap1 : ∑ i : V, ∑ i' : V, ∑ j : Fin k,
          star (v.ofLp i) * (E j * condVW ρ x * (E j)ᴴ) (i, w) (i', w) * v.ofLp i' =
        ∑ j : Fin k, ∑ i : V, ∑ i' : V,
          star (v.ofLp i) * (E j * condVW ρ x * (E j)ᴴ) (i, w) (i', w) * v.ofLp i' := by
      calc ∑ i : V, ∑ i' : V, ∑ j : Fin k,
            star (v.ofLp i) * (E j * condVW ρ x * (E j)ᴴ) (i, w) (i', w) * v.ofLp i'
          = ∑ i : V, ∑ j : Fin k, ∑ i' : V,
              star (v.ofLp i) * (E j * condVW ρ x * (E j)ᴴ) (i, w) (i', w) * v.ofLp i' :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j : Fin k, ∑ i : V, ∑ i' : V,
              star (v.ofLp i) * (E j * condVW ρ x * (E j)ᴴ) (i, w) (i', w) * v.ofLp i' :=
            Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : ∀ i i' : V,
        (E j * condVW ρ x * (E j)ᴴ) (i, w) (i', w) =
          ∑ w' : W, ∑ a : V, ∑ a' : V,
            E j (i, w) (a, w') * ρ (x, a, w') (x, a', w') * star (E j (i', w) (a', w')) := by
      intro i i'
      simp only [Matrix.mul_apply, conjTranspose_apply, condVW, Fintype.sum_prod_type,
        Finset.sum_mul]
      calc ∑ a' : V, ∑ w₂ : W, ∑ a : V, ∑ w₁ : W,
            E j (i, w) (a, w₁) * ρ (x, a, w₁) (x, a', w₂) * star (E j (i', w) (a', w₂))
          = ∑ a' : V, ∑ w₂ : W, ∑ a : V,
              E j (i, w) (a, w₂) * ρ (x, a, w₂) (x, a', w₂) * star (E j (i', w) (a', w₂)) := by
            refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun w₂ _ =>
              Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single w₂]
            · intro w₁ _ hne
              rw [hρ.classicalXW x x a a' w₁ w₂ (Or.inr hne), mul_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ w' : W, ∑ a' : V, ∑ a : V,
              E j (i, w) (a, w') * ρ (x, a, w') (x, a', w') * star (E j (i', w) (a', w')) :=
            Finset.sum_comm
        _ = ∑ w' : W, ∑ a : V, ∑ a' : V,
              E j (i, w) (a, w') * ρ (x, a, w') (x, a', w') * star (E j (i', w) (a', w')) :=
            Finset.sum_congr rfl fun w' _ => Finset.sum_comm
    simp_rw [hmul, Finset.mul_sum, Finset.sum_mul]
    have hu : ∀ w' : W, ∀ a a' : V,
        star ((u (w', j)).ofLp a) * ρ (x, a, w') (x, a', w') * (u (w', j)).ofLp a' =
          ∑ i : V, ∑ i' : V,
            star (v.ofLp i) * (E j (i, w) (a, w') * ρ (x, a, w') (x, a', w') *
              star (E j (i', w) (a', w'))) * v.ofLp i' := by
      intro w' a a'
      simp only [u, star_sum, star_mul', star_star]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => by ring
    simp_rw [hu]
    -- Both sides sum `F(i, i', w', a, a')` over `V × V × W × V × V`; use `Fintype.sum_prod_type`.
    let F : V × V × W × V × V → ℂ := fun ⟨i, i', w', a, a'⟩ =>
      star (v.ofLp i) * (E j (i, w) (a, w') * ρ (x, a, w') (x, a', w') *
        star (E j (i', w) (a', w'))) * v.ofLp i'
    have hL : (∑ i : V, ∑ i' : V, ∑ w' : W, ∑ a : V, ∑ a' : V, F (i, i', w', a, a')) =
        ∑ t : V × V × W × V × V, F t := by
      simp only [Fintype.sum_prod_type]
    have hR : (∑ w' : W, ∑ a : V, ∑ a' : V, ∑ i : V, ∑ i' : V, F (i, i', w', a, a')) =
        ∑ t : V × V × W × V × V, F t := by
      let e : (W × V × V × V × V) ≃ (V × V × W × V × V) :=
        { toFun := fun ⟨w', a, a', i, i'⟩ => ⟨i, i', w', a, a'⟩
          invFun := fun ⟨i, i', w', a, a'⟩ => ⟨w', a, a', i, i'⟩
          left_inv := fun ⟨_, _, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
      rw [← Fintype.sum_equiv e (fun s => F (e s)) F (fun _ => rfl)]
      simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]
    exact hL.trans hR.symm
  let s : Finset (W × Fin k) :=
    Finset.univ.filter fun p => 0 < (condXOfVec ρ (u p) p.1).trace.re
  let v' : W × Fin k → EuclideanSpace ℂ V := fun p => ((‖u p‖⁻¹ : ℝ) : ℂ) • u p
  let α : W × Fin k → ℝ := fun p =>
    (condXOfVec ρ (u p) p.1).trace.re / (condXOfVec (applyOnVW Φ.toQuantumChannel ρ) v w).trace.re
  have hnn : ∀ p : W × Fin k, 0 ≤ (condXOfVec ρ (u p) p.1).trace.re := fun p =>
    trace_condXOfVec_nonneg hρ.partialDensity.posSemidef (u p) p.1
  have hu_ne : ∀ p ∈ s, u p ≠ 0 := by
    intro p hp hzero
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have htr0 : (condXOfVec ρ (u p) p.1).trace.re = 0 := by
      simp [hzero, condXOfVec, Matrix.trace]
    linarith
  have htr_sum : (condXOfVec (applyOnVW Φ.toQuantumChannel ρ) v w).trace.re =
      ∑ p : W × Fin k, (condXOfVec ρ (u p) p.1).trace.re := by
    simp only [Matrix.trace, diag_apply, hentry, Complex.re_sum]
    exact Finset.sum_comm
  have hzero_diag : ∀ p : W × Fin k, (condXOfVec ρ (u p) p.1).trace.re = 0 →
      ∀ x : X, (condXOfVec ρ (u p) p.1 x x).re = 0 := by
    intro p hp x
    have hsum0 : ∑ y : X, (condXOfVec ρ (u p) p.1 y y).re = 0 := by
      simpa [Matrix.trace, Complex.re_sum] using hp
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      condXOfVec_diag_nonneg hρ.partialDensity.posSemidef (u p) p.1 y).mp hsum0 x
      (Finset.mem_univ _)
  refine ⟨k, s, α, v', ?_, ?_, ?_, ?_⟩
  · intro p _
    exact div_nonneg (hnn p) hpos.le
  · simp only [α, ← Finset.sum_div]
    have htr_s : ∑ p ∈ s, (condXOfVec ρ (u p) p.1).trace.re =
        (condXOfVec (applyOnVW Φ.toQuantumChannel ρ) v w).trace.re := by
      rw [htr_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
      exact le_antisymm hp (hnn p)
    rw [htr_s, div_self hpos.ne']
  · intro p hp
    have hne := hu_ne p hp
    have hnpos : 0 < ‖u p‖ := norm_pos_iff.mpr hne
    have hnorm : ‖v' p‖ = 1 := by
      simp only [v', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos)]
      exact inv_mul_cancel₀ hnpos.ne'
    have htr_pos : 0 < (condXOfVec ρ (v' p) p.1).trace.re := by
      have hscale : (condXOfVec ρ (v' p) p.1).trace.re =
          (‖u p‖⁻¹) ^ 2 * (condXOfVec ρ (u p) p.1).trace.re := by
        have h1 : ∀ y : X, (condXOfVec ρ (v' p) p.1 y y).re =
            (‖u p‖⁻¹) ^ 2 * (condXOfVec ρ (u p) p.1 y y).re := by
          intro y
          have h2 : condXOfVec ρ (v' p) p.1 y y =
              (((‖u p‖⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) * condXOfVec ρ (u p) p.1 y y := by
            simp only [condXOfVec, v', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul',
              Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            push_cast
            ring
          rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simp only [Matrix.trace, diag_apply, Complex.re_sum, h1, ← Finset.mul_sum]
      rw [hscale]
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact mul_pos (sq_pos_of_pos (inv_pos.mpr hnpos)) hp
    exact ⟨hnorm, htr_pos⟩
  · funext x
    have hdist_eq : ∀ p ∈ s, inducedDist ρ (v' p) p.1 x = inducedDist ρ (u p) p.1 x := by
      intro p hp
      have hne := hu_ne p hp
      have hc : (((‖u p‖⁻¹ : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast (inv_ne_zero (norm_ne_zero_iff.mpr hne))
      exact congrFun (inducedDistBip_smul (condXV ρ p.1) (u p) hc) x
    have hterm : ∀ p ∈ s,
        α p * inducedDist ρ (v' p) p.1 x =
          (condXOfVec ρ (u p) p.1 x x).re /
            (condXOfVec (applyOnVW Φ.toQuantumChannel ρ) v w).trace.re := by
      intro p hp
      rw [hdist_eq p hp]
      simp only [α, inducedDist]
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      field_simp [hp.ne', hpos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    simp only [inducedDist]
    congr 1
    rw [hentry x, Complex.re_sum]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
    exact hzero_diag p (le_antisymm hp (hnn p)) x

end Channels

/-! ### Branching Programs with Hybrid Memory -/

section BranchingProgram

/-- Computational basis of a `q`-qubit quantum register (`{0, 1}^q`). -/
abbrev QubitBasis (q : ℕ) : Type := Fin q → Bool

/-- Cardinality of a `q`-qubit computational basis: `|QubitBasis q| = 2^q`. -/
theorem card_qubitBasis (q : ℕ) : Fintype.card (QubitBasis q) = 2 ^ q := by
  simp [QubitBasis]

/-- Computational basis of an `m`-bit classical memory register (`{0, 1}^m`). -/
abbrev BitSpace (m : ℕ) : Type := Fin m → Bool

/-- Cardinality of an `m`-bit classical memory register: `|BitSpace m| = 2^m`. -/
theorem card_bitSpace (m : ℕ) : Fintype.card (BitSpace m) = 2 ^ m := by
  simp [BitSpace]

/-- A learning branching program with `q`-qubit quantum memory, `m`-bit classical memory,
and length `T` (`main.tex:367-381`). -/
structure HybridBranchingProgram (X A : Type*) [Fintype X] [Fintype A] (q m T : ℕ) where
  /-- Hybrid channels `Φ_{t, a, b} ∈ 𝒯_{V ⊗ W}` applied at stage `t` on sample `(a, b)`
  (`b = true` represents `+1`, `b = false` represents `-1`). -/
  step : Fin T → A → Bool → HybridChannel (QubitBasis q) (BitSpace m)
  /-- Final decoding function `x̃ : {0, 1}^q × {0, 1}^m → X`. -/
  decode : QubitBasis q → BitSpace m → X

/-- Convert a sign value `±1` to a Boolean (`true` for `1`, `false` for `-1`). -/
noncomputable def signToBool (b : ℝ) : Bool :=
  decide (b = 1)

theorem signToBool_one : signToBool 1 = true := by
  simp [signToBool]

theorem signToBool_neg_one : signToBool (-1) = false := by
  simp [signToBool]
  norm_num

/-- Initial classical–quantum state `ρ^(0)_{XVW} = (1/|X|) I_X ⊗ (1/2^q) I_V ⊗ (1/2^m) I_W`
(`main.tex:375`). -/
noncomputable def initialState (X : Type*) [Fintype X] [DecidableEq X] (q m : ℕ) :
    Matrix (X × (QubitBasis q × BitSpace m)) (X × (QubitBasis q × BitSpace m)) ℂ :=
  ((Fintype.card X : ℂ)⁻¹ * ((2 : ℂ) ^ q)⁻¹ * ((2 : ℂ) ^ m)⁻¹) • 1

theorem initialState_apply (X : Type*) [Fintype X] [DecidableEq X] (q m : ℕ)
    (p r : X × (QubitBasis q × BitSpace m)) :
    initialState X q m p r =
      ((Fintype.card X : ℂ)⁻¹ * ((2 : ℂ) ^ q)⁻¹ * ((2 : ℂ) ^ m)⁻¹) *
        (if p = r then 1 else 0) := by
  simp [initialState, Matrix.one_apply]

/-- Single evolution step of a classical–quantum state on `X × (V × W)` under sample matrix `M`
and stage channels `Φ : A → Bool → HybridChannel V W` (`main.tex:377-378`). -/
noncomputable def evolveStep {X A V W : Type*} [DecidableEq X]
    [Fintype A] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : A → X → ℝ) (Φ : A → Bool → HybridChannel V W)
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ) :
    Matrix (X × (V × W)) (X × (V × W)) ℂ :=
  ((Fintype.card A : ℂ)⁻¹) •
    ∑ a : A, cqOfVWBlocks fun x => (Φ a (signToBool (M a x))).toQuantumChannel (condVW ρ x)

theorem evolveStep_apply {X A V W : Type*} [DecidableEq X]
    [Fintype A] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : A → X → ℝ) (Φ : A → Bool → HybridChannel V W)
    (ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ)
    (p q : X × (V × W)) :
    evolveStep M Φ ρ p q =
      ((Fintype.card A : ℂ)⁻¹) *
        ∑ a : A, cqOfVWBlocks
          (fun x => (Φ a (signToBool (M a x))).toQuantumChannel (condVW ρ x)) p q := by
  simp [evolveStep, Matrix.smul_apply, Matrix.sum_apply]

/-- State `ρ^(t)_{XVW}` of a hybrid-memory branching program at stage `t ≤ T`. -/
noncomputable def HybridBranchingProgram.state {X A : Type*} [Fintype X] [DecidableEq X]
    [Fintype A] {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) :
    (t : ℕ) → t ≤ T →
      Matrix (X × (QubitBasis q × BitSpace m)) (X × (QubitBasis q × BitSpace m)) ℂ
  | 0, _ => initialState X q m
  | t + 1, ht =>
      evolveStep M (bp.step ⟨t, ht⟩) (bp.state M t (Nat.le_of_succ_le ht))

theorem HybridBranchingProgram.state_zero {X A : Type*} [Fintype X] [DecidableEq X]
    [Fintype A] {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) :
    bp.state M 0 (Nat.zero_le T) = initialState X q m := by rfl

theorem HybridBranchingProgram.state_succ {X A : Type*} [Fintype X] [DecidableEq X]
    [Fintype A] {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ)
    (t : ℕ) (ht : t + 1 ≤ T) :
    bp.state M (t + 1) ht =
      evolveStep M (bp.step ⟨t, ht⟩) (bp.state M t (Nat.le_of_succ_le ht)) := by rfl

/-- Success probability of a hybrid-memory branching program (`main.tex:380`):
`∑_{v, w} ⟨x̃(v, w), v, w | ρ^(T)_{XVW} | x̃(v, w), v, w⟩`. -/
noncomputable def HybridBranchingProgram.successProb {X A : Type*} [Fintype X] [DecidableEq X]
    [Fintype A] {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) : ℝ :=
  ∑ v : QubitBasis q, ∑ w : BitSpace m,
    (bp.state M T le_rfl (bp.decode v w, v, w) (bp.decode v w, v, w)).re

theorem HybridBranchingProgram.successProb_eq {X A : Type*} [Fintype X] [DecidableEq X]
    [Fintype A] {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) :
    bp.successProb M = ∑ v : QubitBasis q, ∑ w : BitSpace m,
      (bp.state M T le_rfl (bp.decode v w, v, w) (bp.decode v w, v, w)).re := by rfl

theorem initialState_isCQSystem (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] (q m : ℕ) :
    IsCQSystem (initialState X q m) := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hc_real : initialState X q m =
      (((Fintype.card X : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹ * ((2 : ℝ) ^ m)⁻¹ : ℝ) •
        (1 : Matrix (X × (QubitBasis q × BitSpace m)) (X × (QubitBasis q × BitSpace m)) ℂ)) := by
    ext p q'
    simp [initialState, Complex.real_smul]
  have hc_nn : 0 ≤ (Fintype.card X : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by positivity
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hc_real]
    exact PosSemidef.one.smul hc_nn
  · rw [hc_real, trace_smul, trace_one]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.natCast_re]
    have h2q : ((2 : ℝ) ^ q) ≠ 0 := by positivity
    have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    push_cast
    have hval : (Fintype.card X : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
        ((Fintype.card X : ℝ) * ((2 : ℝ) ^ q * (2 : ℝ) ^ m)) = 1 := by
      field_simp [hcard.ne', h2q, h2m]
    linarith
  · intro x x' v v' w w' hne
    have hp : (x, v, w) ≠ (x', v', w') := by
      intro h
      cases h
      rcases hne with h1 | h2
      · exact h1 rfl
      · exact h2 rfl
    simp [initialState, Matrix.one_apply_ne hp]

theorem evolveStep_preserves_isCQSystem {X A V W : Type*} [Fintype X] [DecidableEq X]
    [Fintype A] [Nonempty A] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : A → X → ℝ) (Φ : A → Bool → HybridChannel V W)
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : IsCQSystem ρ) :
    IsCQSystem (evolveStep M Φ ρ) := by
  have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hcqVW : ∀ x : X, IsCQVW (condVW ρ x) := by
    intro x
    refine ⟨⟨posSemidef_condVW hρ.partialDensity.posSemidef x, ?_⟩, ?_⟩
    · have hle : (condVW ρ x).trace.re ≤ ρ.trace.re := by
        rw [trace_eq_sum_condVW, Complex.re_sum]
        exact Finset.single_le_sum (f := fun y => (condVW ρ y).trace.re)
          (fun y _ => (Complex.nonneg_iff.mp
            (posSemidef_condVW hρ.partialDensity.posSemidef y).trace_nonneg).1)
          (Finset.mem_univ x)
      exact hle.trans hρ.partialDensity.trace_le_one
    · intro v v' w w' hne
      exact hρ.classicalXW x x v v' w w' (Or.inr hne)
  have hterm_psd : ∀ a : A,
      (cqOfVWBlocks fun x =>
        (Φ a (signToBool (M a x))).toQuantumChannel (condVW ρ x)).PosSemidef := by
    intro a
    let e : (V × W) × X ≃ X × (V × W) := Equiv.prodComm (V × W) X
    have hblk : Matrix.reindex e.symm e.symm
        (cqOfVWBlocks fun x => (Φ a (signToBool (M a x))).toQuantumChannel (condVW ρ x)) =
        blockDiagonal fun x => (Φ a (signToBool (M a x))).toQuantumChannel (condVW ρ x) := by
      ext ⟨p, x⟩ ⟨q, x'⟩
      simp only [reindex_apply, submatrix_apply, cqOfVWBlocks, blockDiagonal_apply, e,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
      by_cases h : x = x'
      · subst h; simp
      · simp [h]
    have hpsd : (Matrix.reindex e.symm e.symm
        (cqOfVWBlocks fun x =>
          (Φ a (signToBool (M a x))).toQuantumChannel (condVW ρ x))).PosSemidef := by
      rw [hblk]
      exact posSemidef_blockDiagonal fun x =>
        (Φ a (signToBool (M a x))).toQuantumChannel.posSemidef (hcqVW x).partialDensity.posSemidef
    simpa [Matrix.reindex_apply] using hpsd.submatrix e.symm
  have hreal : evolveStep M Φ ρ =
      ((Fintype.card A : ℝ)⁻¹ : ℝ) •
        ∑ a : A, cqOfVWBlocks fun x =>
          (Φ a (signToBool (M a x))).toQuantumChannel (condVW ρ x) := by
    ext p q
    simp [evolveStep, Complex.real_smul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hreal]
    exact (posSemidef_sum _ fun a _ => hterm_psd a).smul (inv_nonneg.mpr hcardA.le)
  · rw [hreal, trace_smul, trace_sum]
    have htr_a : ∀ a : A,
        (cqOfVWBlocks fun x => (Φ a (signToBool (M a x))).toQuantumChannel (condVW ρ x)).trace =
          ρ.trace := by
      intro a
      rw [trace_eq_sum_condVW, trace_eq_sum_condVW ρ]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hcond : condVW
          (cqOfVWBlocks fun y => (Φ a (signToBool (M a y))).toQuantumChannel (condVW ρ y)) x =
          (Φ a (signToBool (M a x))).toQuantumChannel (condVW ρ x) := by
        ext p q; simp [condVW, cqOfVWBlocks]
      rw [hcond, (Φ a (signToBool (M a x))).toQuantumChannel.trace_eq]
    simp_rw [htr_a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    rw [← mul_assoc, inv_mul_cancel₀ hcardA.ne', one_mul]
    exact hρ.partialDensity.trace_le_one
  · intro x x' v v' w w' hne
    simp only [evolveStep, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
    simp only [cqOfVWBlocks]
    rcases hne with hx | hw
    · simp [hx]
    · by_cases hx : x = x'
      · subst hx
        simp only [ite_true]
        exact (Φ a (signToBool (M a x))).preserves_classical (condVW ρ x) (hcqVW x) v v' w w' hw
      · simp [hx]

theorem HybridBranchingProgram.state_isCQSystem {X A : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype A] [Nonempty A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (t : ℕ) (ht : t ≤ T) :
    IsCQSystem (bp.state M t ht) := by
  induction t with
  | zero => exact initialState_isCQSystem X q m
  | succ t ih => exact evolveStep_preserves_isCQSystem M _ (ih (Nat.le_of_succ_le ht))

end BranchingProgram

end Papers.arxiv_2303_00209
