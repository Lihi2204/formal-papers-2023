module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar, Ayyaneh Dallaki, Javad
   Baradaran, "On abstract results of operator representation of frames in Hilbert spaces",
   arXiv:2301.06183 (v1), https://arxiv.org/abs/2301.06183. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import PaperLib.Analysis.InnerProductSpace.FrameSequence
public import PaperLib.Analysis.Gabor.DualWindow
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Operator Representation of Frames in Hilbert Spaces: Core Definitions

Core definitions and foundational APIs for Cheshmavar, Dallaki, and Baradaran (*On abstract results
of operator representation of frames in Hilbert spaces*, `arXiv:2301.06183v1`), built on the
canonical `PaperLib` carriers `InnerProductSpace.IsBesselFamily`,
`InnerProductSpace.IsHilbertFrame`, `InnerProductSpace.IsFrameSequence`, and
`InnerProductSpace.IsDualFrame`.

## Main declarations

- `Papers.arxiv_2301_06183.IsFrameSequence`: transparent recall of
  `InnerProductSpace.IsFrameSequence ℂ`.
- `Papers.arxiv_2301_06183.generatingVectors`: the set $\mathcal{V}(T)$ of vectors $\varphi$
  whose orbit $\{T^k \varphi\}_{k=0}^\infty$ forms a Hilbert frame.
- `Papers.arxiv_2301_06183.dynamicalFrameOperators`: the class $E(\mathcal{H})$ of bounded
  operators $T$ admitting a cyclic frame orbit.
- `Papers.arxiv_2301_06183.operatorResponse`: the rank-one operator response
  $\Lambda_g^e(f) = \langle f, g \rangle e = \⟪g, f\⟫_{\mathbb{C}} \bullet e$.
- `Papers.arxiv_2301_06183.IsDualFrame`: transparent recall of
  `InnerProductSpace.IsDualFrame ℂ`.
- `Papers.arxiv_2301_06183.CheshmavarDallakiBaradaranConjecture`: the direct-sum cyclic frame
  orbit decomposition conjecture posed at the end of `arXiv:2301.06183v1`.

## Source correspondence

From `main.tex` (`arXiv:2301.06183v1`):

- Definition 1.1 (`main.tex:133–143`, Section 1): `IsFrameSequence`.
- Section 2 (`\mathcal{V}(T)` and `E(\mathcal{H})`, `main.tex:228–237`): `generatingVectors`,
  `dynamicalFrameOperators`.
- Section 2 (`\Lambda_g^e`, `main.tex:515–523`): `operatorResponse`.
- Section 2 (Corollary 2.7 on dual frames, `main.tex:692–705`): `IsDualFrame`.
- Section 2 (Conjecture, `main.tex:798–807`): `IsDirectlyDecomposableIntoFrameOrbits`,
  `CheshmavarDallakiBaradaranConjecture`.

## Formalization notes

- **Conjecture (`main.tex:798–807`)**: `IsDirectlyDecomposableIntoFrameOrbits` explicitly requires
  `∀ n : ℕ, M n ≠ ⊥` to exclude degenerate decompositions such as `H ⊕ {0} ⊕ {0} ⊕ ⋯`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2301_06183

section CoreDefs

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Paper recall of the canonical frame sequence predicate `InnerProductSpace.IsFrameSequence ℂ`. -/
abbrev IsFrameSequence (f : ι → H) : Prop :=
  InnerProductSpace.IsFrameSequence ℂ f

/-- Characterization of `IsFrameSequence`: `f` is a frame sequence iff there exist frame bounds
`A, B : ℝ` witnessing `InnerProductSpace.IsFrameSequenceWithBounds ℂ f A B`. -/
theorem isFrameSequence_iff {f : ι → H} :
    IsFrameSequence f ↔ ∃ A B : ℝ, InnerProductSpace.IsFrameSequenceWithBounds ℂ f A B :=
  InnerProductSpace.isFrameSequence_iff

/-- Paper recall of the canonical dual frame predicate `InnerProductSpace.IsDualFrame ℂ`. -/
abbrev IsDualFrame (v u : ι → H) : Prop :=
  InnerProductSpace.IsDualFrame ℂ v u

/-- The set $\mathcal{V}(T)$ of vectors $\varphi \in H$ whose forward orbit
$\{T^k \varphi\}_{k=0}^\infty$ is a Hilbert frame for `H`. -/
def generatingVectors (T : H →L[ℂ] H) : Set H :=
  {φ : H | ∃ A B : ℝ, IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) φ) A B}

/-- Definitional equation for `generatingVectors`. -/
theorem generatingVectors_def (T : H →L[ℂ] H) :
    generatingVectors T = {φ : H | ∃ A B : ℝ, IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) φ) A B} := by
  rfl

/-- Membership characterization for `generatingVectors`. -/
@[simp, grind =] theorem mem_generatingVectors_iff {T : H →L[ℂ] H} {φ : H} :
    φ ∈ generatingVectors T ↔ ∃ A B : ℝ, IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) φ) A B := by
  rfl

variable (H) in
/-- The class $E(\mathcal{H})$ of bounded linear operators $T \in B(\mathcal{H})$ for which there
exists $\varphi \in \mathcal{H}$ such that $\{T^k \varphi\}_{k=0}^\infty$ is a frame for `H`. -/
def dynamicalFrameOperators : Set (H →L[ℂ] H) :=
  {T : H →L[ℂ] H | (generatingVectors T).Nonempty}

/-- Definitional equation for `dynamicalFrameOperators`. -/
theorem dynamicalFrameOperators_def :
    dynamicalFrameOperators H = {T : H →L[ℂ] H | (generatingVectors T).Nonempty} := by rfl

/-- Membership characterization for `dynamicalFrameOperators`. -/
@[simp, grind =] theorem mem_dynamicalFrameOperators_iff {T : H →L[ℂ] H} :
    T ∈ dynamicalFrameOperators H ↔ ∃ φ : H, ∃ A B : ℝ,
      IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) φ) A B := by
  rfl

/-- The *operator response* $\Lambda_g^e : H \toL[\mathbb{C}] H$ of `g` with respect to `e`,
defined by $\Lambda_g^e(f) = \langle f, g \rangle e = \⟪g, f\⟫_{\mathbb{C}} \bullet e$. -/
def operatorResponse (e g : H) : H →L[ℂ] H :=
  (innerSL ℂ g).smulRight e

/-- Definitional equation for `operatorResponse`. -/
theorem operatorResponse_def (e g : H) :
    operatorResponse e g = (innerSL ℂ g).smulRight e := by rfl

/-- Pointwise evaluation `operatorResponse e g f = ⟪g, f⟫_ℂ • e`. -/
@[simp, grind =] theorem operatorResponse_apply (e g f : H) :
    operatorResponse e g f = ⟪g, f⟫_ℂ • e := by
  simp [operatorResponse_def]

/-- `operatorResponse 0 g = 0`. -/
@[simp] theorem operatorResponse_zero_left (g : H) : operatorResponse (0 : H) g = 0 := by
  ext f; simp

/-- `operatorResponse e 0 = 0`. -/
@[simp] theorem operatorResponse_zero_right (e : H) : operatorResponse e (0 : H) = 0 := by
  ext f; simp

/-- Operator norm bound `‖operatorResponse e g‖ ≤ ‖g‖ * ‖e‖`. -/
theorem norm_operatorResponse_le (e g : H) : ‖operatorResponse e g‖ ≤ ‖g‖ * ‖e‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [operatorResponse_apply, norm_smul]
  calc ‖⟪g, f⟫_ℂ‖ * ‖e‖ ≤ (‖g‖ * ‖f‖) * ‖e‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm g f) (norm_nonneg e)
    _ = ‖g‖ * ‖e‖ * ‖f‖ := by ring

/-- Scaling identity `‖g‖ • operatorResponse ((‖g‖ : ℂ)⁻¹ • g) g = operatorResponse g g`
valid for every nonzero `g : H`. -/
theorem norm_smul_operatorResponse_self {g : H} (hg : g ≠ 0) :
    ‖g‖ • operatorResponse ((‖g‖ : ℂ)⁻¹ • g) g = operatorResponse g g := by
  ext f
  simp only [smul_apply, operatorResponse_apply]
  have hnorm : (‖g‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg)
  change (‖g‖ : ℂ) • (⟪g, f⟫_ℂ • ((‖g‖ : ℂ)⁻¹ • g)) = ⟪g, f⟫_ℂ • g
  rw [smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hnorm, one_mul]

/-- An operator `T ∈ E(H)` is *directly decomposable into cyclic frame orbits* if `H` decomposes
as an orthogonal Hilbert direct sum `⨁_{n ∈ ℕ} H_n` of nonzero closed `T`-invariant subspaces,
on each of which `T` restricts to an operator in `E(H_n)`. Requiring `M n ≠ ⊥` excludes the
degenerate decomposition `H ⊕ {0} ⊕ {0} ⊕ ⋯`. -/
def IsDirectlyDecomposableIntoFrameOrbits (T : H →L[ℂ] H) : Prop :=
  ∃ (M : ℕ → Submodule ℂ H),
    (∀ n : ℕ, M n ≠ ⊥) ∧
    (∀ n : ℕ, IsClosed (M n : Set H)) ∧
    OrthogonalFamily ℂ (fun n ↦ M n) (fun n ↦ (M n).subtypeₗᵢ) ∧
    (⨆ n : ℕ, M n).topologicalClosure = ⊤ ∧
    ∀ n : ℕ, ∃ (hinv : ∀ x ∈ M n, T x ∈ M n) (φ : M n) (A B : ℝ),
      IsHilbertFrame ℂ (fun k : ℕ ↦ ((T.restrict hinv) ^ k) φ) A B

/-- Definitional equation for `IsDirectlyDecomposableIntoFrameOrbits`. -/
theorem isDirectlyDecomposableIntoFrameOrbits_def (T : H →L[ℂ] H) :
    IsDirectlyDecomposableIntoFrameOrbits T =
      (∃ (M : ℕ → Submodule ℂ H),
        (∀ n : ℕ, M n ≠ ⊥) ∧
        (∀ n : ℕ, IsClosed (M n : Set H)) ∧
        OrthogonalFamily ℂ (fun n ↦ M n) (fun n ↦ (M n).subtypeₗᵢ) ∧
        (⨆ n : ℕ, M n).topologicalClosure = ⊤ ∧
        ∀ n : ℕ, ∃ (hinv : ∀ x ∈ M n, T x ∈ M n) (φ : M n) (A B : ℝ),
          IsHilbertFrame ℂ (fun k : ℕ ↦ ((T.restrict hinv) ^ k) φ) A B) := by rfl

/-- Characterization of `IsDirectlyDecomposableIntoFrameOrbits`. -/
@[simp, grind =] theorem isDirectlyDecomposableIntoFrameOrbits_iff {T : H →L[ℂ] H} :
    IsDirectlyDecomposableIntoFrameOrbits T ↔
      ∃ (M : ℕ → Submodule ℂ H),
        (∀ n : ℕ, M n ≠ ⊥) ∧
        (∀ n : ℕ, IsClosed (M n : Set H)) ∧
        OrthogonalFamily ℂ (fun n ↦ M n) (fun n ↦ (M n).subtypeₗᵢ) ∧
        (⨆ n : ℕ, M n).topologicalClosure = ⊤ ∧
        ∀ n : ℕ, ∃ (hinv : ∀ x ∈ M n, T x ∈ M n) (φ : M n) (A B : ℝ),
          IsHilbertFrame ℂ (fun k : ℕ ↦ ((T.restrict hinv) ^ k) φ) A B := by rfl

variable (H) in
/-- **Conjecture of Cheshmavar, Dallaki, and Baradaran (`arXiv:2301.06183v1`, Section 2)**:
for every `T ∈ E(H)`, the Hilbert space `H` decomposes as a Hilbert direct sum `⨁_{n ∈ ℕ} H_n`
of nonzero closed `T`-invariant subspaces such that each `H_n` admits a cyclic frame orbit
`{T^k φ_n}`. -/
def CheshmavarDallakiBaradaranConjecture : Prop :=
  ∀ T ∈ dynamicalFrameOperators H, IsDirectlyDecomposableIntoFrameOrbits T

variable (H) in
/-- Definitional equation for `CheshmavarDallakiBaradaranConjecture`. -/
theorem cheshmavarDallakiBaradaranConjecture_def :
    CheshmavarDallakiBaradaranConjecture H =
      (∀ T ∈ dynamicalFrameOperators H, IsDirectlyDecomposableIntoFrameOrbits T) := by rfl

variable (H) in
/-- Characterization of `CheshmavarDallakiBaradaranConjecture`. -/
@[simp, grind =] theorem cheshmavarDallakiBaradaranConjecture_iff :
    CheshmavarDallakiBaradaranConjecture H ↔
      ∀ T ∈ dynamicalFrameOperators H, IsDirectlyDecomposableIntoFrameOrbits T := by rfl

end CoreDefs

/-! ### Non-vacuity witness: the unilateral right shift on `ℓ²(ℕ, ℂ)` -/

section ShiftWitness

private def shiftRightFun (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

private lemma memℓp_shiftRightFun {x : lp (fun _ : ℕ ↦ ℂ) 2} :
    Memℓp (shiftRightFun x) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  rw [h2]; simp_rw [Real.rpow_two]
  have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  rw [← summable_nat_add_iff 1]
  simpa [shiftRightFun] using hx

private def unilateralRightShiftLM :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨shiftRightFun x, memℓp_shiftRightFun⟩
  map_add' x y := by
    ext n
    change shiftRightFun ↑(x + y) n = shiftRightFun ↑x n + shiftRightFun ↑y n
    cases n <;> simp [shiftRightFun]
  map_smul' c x := by
    ext n; cases n <;> simp [shiftRightFun, lp.coeFn_smul]

/-- The unilateral right shift operator on `ℓ²(ℕ, ℂ)`, mapping `(x_0, x_1, ...)` to
`(0, x_0, x_1, ...)`. -/
def unilateralRightShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  unilateralRightShiftLM.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    rw [h2]; simp_rw [Real.rpow_two]
    have hxsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
    have hshiftsum : Summable (fun n : ℕ ↦ ‖shiftRightFun x n‖ ^ 2) := by
      rw [← summable_nat_add_iff 1]; simpa [shiftRightFun] using hxsum
    have htsum_eq : (∑' n : ℕ, ‖(unilateralRightShiftLM x : ℕ → ℂ) n‖ ^ 2) =
        ∑' n : ℕ, ‖x n‖ ^ 2 := by
      change (∑' n : ℕ, ‖shiftRightFun x n‖ ^ 2) = ∑' n : ℕ, ‖x n‖ ^ 2
      rw [hshiftsum.tsum_eq_zero_add]
      simp [shiftRightFun]
    have hxnorm : (∑' n : ℕ, ‖x n‖ ^ 2) = ‖x‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
      rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
    exact (htsum_eq.trans hxnorm).le

/-- Applying `unilateralRightShift` at `0` gives `0`. -/
@[simp] theorem unilateralRightShift_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    unilateralRightShift x 0 = 0 := by
  rfl

/-- Applying `unilateralRightShift` at `n + 1` gives `x n`. -/
@[simp] theorem unilateralRightShift_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    unilateralRightShift x (n + 1) = x n := by
  rfl

/-- The `k`-th iterate of `unilateralRightShift` on the `0`-th basis vector `lp.single 2 0 1`
equals `lp.single 2 k 1`. -/
@[simp] theorem unilateralRightShift_pow_single_zero (k : ℕ) :
    (unilateralRightShift ^ k) (lp.single 2 0 (1 : ℂ)) = lp.single 2 k (1 : ℂ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext m
    cases m with
    | zero => simp [lp.single_apply]
    | succ j => simp [lp.single_apply, Pi.single_apply]

/-- The orbit `{S^k e_0}_{k=0}^∞` of the unilateral right shift on `ℓ²(ℕ, ℂ)` is a `(1, 1)`-Hilbert
frame (in fact, a Parseval frame). -/
theorem isHilbertFrame_unilateralRightShift_orbit :
    IsHilbertFrame ℂ (fun k : ℕ ↦ (unilateralRightShift ^ k) (lp.single 2 0 (1 : ℂ))) 1 1 := by
  simp_rw [unilateralRightShift_pow_single_zero]
  refine isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
  have hinner : ∀ k : ℕ, ⟪lp.single 2 k (1 : ℂ), x⟫_ℂ = x k := fun k ↦ by
    simp [lp.inner_single_left]
  simp_rw [hinner]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun k : ℕ ↦ ‖x k‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have htsum : (∑' k : ℕ, ‖x k‖ ^ 2) = ‖x‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [h2] at hn
    simpa [Real.rpow_two] using hn.symm
  exact ⟨hsum, by simp [htsum], by simp [htsum]⟩

/-- Non-vacuity witness: `lp.single 2 0 1 ∈ generatingVectors unilateralRightShift` and
`unilateralRightShift ∈ dynamicalFrameOperators (lp (fun _ : ℕ ↦ ℂ) 2)`. -/
theorem unilateralRightShift_mem_dynamicalFrameOperators :
    lp.single 2 0 (1 : ℂ) ∈ generatingVectors unilateralRightShift ∧
      unilateralRightShift ∈ dynamicalFrameOperators (lp (fun _ : ℕ ↦ ℂ) 2) :=
  ⟨⟨1, 1, isHilbertFrame_unilateralRightShift_orbit⟩,
    ⟨lp.single 2 0 (1 : ℂ), 1, 1, isHilbertFrame_unilateralRightShift_orbit⟩⟩

end ShiftWitness

end Papers.arxiv_2301_06183
