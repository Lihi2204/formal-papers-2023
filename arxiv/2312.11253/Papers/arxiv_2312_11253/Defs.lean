module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.CuttingPlane
public import PaperLib.Optimization.Conic.DualityGap
public import PaperLib.Optimization.Conic.SymmetricKronecker

/-!
# Standard-Form SDO Foundations, Symmetric Vectorization, and Asymptotic Cost

Formalizes Sections 1 and 2 (`\label{intro}` and `\label{sec: prelim}`, lines 174–418) of
Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`), *Quantum
Computing Inspired Iterative Refinement for Semidefinite Optimization*.

## Main declarations

- **SDO primal/dual, IPC, strong duality, and LO specialization**: `sdoDualSlack`,
  `sdoDualSlack_eq_neg_sdpSlack`, `isSymm_sdoDualSlack`, `IsSdoDualFeasible`,
  `IsSdoPrimalInterior`, `IsSdoDualInterior`, `HasSdoIPC`, `IsSdoPrimalOptimal`,
  `IsSdoDualOptimal`, `sdo_duality_gap_eq`, `sdo_weak_duality`,
  `sdo_complementary_slackness_iff`, `sdo_zero_gap_iff`, `sdo_optimal_of_zero_gap`,
  `HasSdoIPC.exists_optimal_zero_gap`, `sdpPrimalObj_diagonal`, `sdpDualObj_eq_dotProduct`,
  `isSdpPrimalFeasible_diagonal_iff`, `sdoDualSlack_diagonal`, `isSdoDualFeasible_diagonal_iff`.
- **Vectorization, elimination matrix, and Definitions 1 & 2 errata**:
  `svecInv_svec_eq_iff_isSymm`, `exists_svecInv_svec_ne_fin_two`, `sdoElimMatrix`,
  `sdoElimMatrix_mul_transpose`, `half_sdoElimMatrix_kronecker_eq_symmKronecker`,
  `sdoLiteralElimMatrix`, `sdoLiteralElimMatrix_symmKronecker_one_ne_fin_two`,
  `exists_sdoLiteralElimMatrix_symmKronecker_ne_fin_two`.
- **Asymptotic cost predicates**: `IsBigOCost`, `IsBigOmegaCost`, `IsSoftOCost`,
  `isBigOCost_iff_isBigOmegaCost`, `IsBigOCost.isSoftOCost`, `exists_hasSdoIPC_pos_neg_fin_two`,
  `exists_isBigOCost_pos_neg`.

## Source correspondence

`sn-article.tex`, Sections 1–2:
- `\label{e:SDO}`, `\label{e:SDD}` (lines 177–203 & 396–418): SDO primal/dual, IPC, weak and
  strong duality under IPC, complementary slackness, diagonal LO specialization, and
  `exists_hasSdoIPC_pos_neg_fin_two`.
- Definitions 1 & 2 (`\label{sec: prelim}`, lines 369–388): `svec`/`svecInv` symmetry equivalence,
  `sdoElimMatrix`, `sdoLiteralElimMatrix`, and `Fin 2` counterexamples.
- Computational cost (lines 389–393): `IsBigOCost`, `IsBigOmegaCost`, `IsSoftOCost`, and
  `exists_isBigOCost_pos_neg`.

## Formalization Notes

1. **Definition 1 (`sn-article.tex`, lines 370–375)**: states $\mathbf{smat}[\mathbf{svec}(U)] = U$
   for arbitrary $U \in \mathbb{R}^{n \times n}$; in fact `svecInv (svec U) = U ↔ U.IsSymm`
   (`svecInv_svec_eq_iff_isSymm`), refuted for non-symmetric `Fin 2` matrices
   (`exists_svecInv_svec_ne_fin_two`).
2. **Definition 2 (`sn-article.tex`, lines 378–387)**: sets $U_{(i,j),(k,l)} = 1 / \sqrt{2}$ when
   $i = j \ne k = l$ or $i = l \ne j = k$, violating
   $\frac{1}{2} U (G \otimes K + K \otimes G) U^\top = G \otimes_s K$ at $n = 2, G = K = I$
   (`sdoLiteralElimMatrix_symmKronecker_one_ne_fin_two`). Repairing the $1 / \sqrt{2}$ clause to
   $i < j$ with $(k, l) \in \{(i, j), (j, i)\}$ (`sdoElimMatrix`) satisfies $U U^\top = I$
   (`sdoElimMatrix_mul_transpose`) and
   $\frac{1}{2} U (G \otimes K + K \otimes G) U^\top = G \otimes_s K$
   (`half_sdoElimMatrix_kronecker_eq_symmKronecker`).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 1. Standard-Form SDO Primal & Dual, Strong Duality, and Diagonal LO Specialization -/

section StandardFormSdo

section DualSlack
variable {n m : Type*} [Fintype m]

/-- Dual slack matrix $S = C - \sum_{i \in m} y_i A_i$ of the standard-form SDO dual `(D)`. -/
def sdoDualSlack (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ) : Matrix n n ℝ :=
  C - ∑ i : m, y i • A i

lemma sdoDualSlack_def (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ) :
    sdoDualSlack A C y = C - ∑ i : m, y i • A i := by rfl

@[simp, grind =] lemma sdoDualSlack_apply (A : m → Matrix n n ℝ) (C : Matrix n n ℝ)
    (y : m → ℝ) (j k : n) :
    sdoDualSlack A C y j k = C j k - ∑ i : m, y i * A i j k := by
  simp [sdoDualSlack_def, Matrix.sum_apply]

@[simp] lemma sdoDualSlack_zero (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) :
    sdoDualSlack A C 0 = C := by
  simp [sdoDualSlack_def]

/-- Additive shift formula for `sdoDualSlack`. -/
theorem sdoDualSlack_add (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y₁ y₂ : m → ℝ) :
    sdoDualSlack A C (y₁ + y₂) = sdoDualSlack A C y₁ - ∑ i : m, y₂ i • A i := by
  ext j k
  simp only [sdoDualSlack_apply, Pi.add_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  ring

/-- `sdoDualSlack` is the exact negation of `Matrix.sdpSlack`. -/
theorem sdoDualSlack_eq_neg_sdpSlack (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ) :
    sdoDualSlack A C y = -sdpSlack A C y := by
  ext j k; simp only [sdoDualSlack_apply, Matrix.neg_apply, sdpSlack_apply]; ring

/-- If every `A i` and `C` are symmetric, then `sdoDualSlack A C y` is symmetric. -/
theorem isSymm_sdoDualSlack {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (y : m → ℝ) :
    (sdoDualSlack A C y).IsSymm := by
  rw [sdoDualSlack_eq_neg_sdpSlack]; exact (isSymm_sdpSlack hA hC y).neg

/-- Dual feasibility $(y, S) \in \mathcal{D}$ for standard-form SDO `(D)`. -/
def IsSdoDualFeasible (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) : Prop :=
  S = sdoDualSlack A C y ∧ S.PosSemidef

lemma isSdoDualFeasible_def (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) :
    IsSdoDualFeasible A C y S = (S = sdoDualSlack A C y ∧ S.PosSemidef) := by rfl

@[simp, grind =] lemma isSdoDualFeasible_iff {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {y : m → ℝ} {S : Matrix n n ℝ} :
    IsSdoDualFeasible A C y S ↔ S = sdoDualSlack A C y ∧ S.PosSemidef := by rfl

/-- Convexity of the dual feasible set $\mathcal{D}$ in `(y, S)`. -/
theorem convex_isSdoDualFeasible (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) :
    Convex ℝ {p : (m → ℝ) × Matrix n n ℝ | IsSdoDualFeasible A C p.1 p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isSdoDualFeasible_iff] at hp₁ hp₂ ⊢
  refine ⟨?_, (hp₁.2.smul ha).add (hp₂.2.smul hb)⟩
  change a • p₁.2 + b • p₂.2 = sdoDualSlack A C (a • p₁.1 + b • p₂.1)
  rw [hp₁.1, hp₂.1, sdoDualSlack_eq_neg_sdpSlack, sdoDualSlack_eq_neg_sdpSlack,
    sdoDualSlack_eq_neg_sdpSlack, sdpSlack_affine_combo hab, neg_add, smul_neg, smul_neg]

/-- Strictly feasible dual pair $(y, S) \in \mathcal{D}^\circ$: $S = C - \sum_{i \in m} y_i A_i$
and $S \succ 0$. -/
def IsSdoDualInterior (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) : Prop :=
  S = sdoDualSlack A C y ∧ S.PosDef

lemma isSdoDualInterior_def (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) :
    IsSdoDualInterior A C y S = (S = sdoDualSlack A C y ∧ S.PosDef) := by rfl

@[simp, grind =] lemma isSdoDualInterior_iff {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {y : m → ℝ} {S : Matrix n n ℝ} :
    IsSdoDualInterior A C y S ↔ S = sdoDualSlack A C y ∧ S.PosDef := by rfl

/-- Every strictly feasible dual pair $(y, S) \in \mathcal{D}^\circ$ is dual feasible. -/
theorem IsSdoDualInterior.isSdoDualFeasible {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {y : m → ℝ} {S : Matrix n n ℝ} (h : IsSdoDualInterior A C y S) :
    IsSdoDualFeasible A C y S := by
  rw [isSdoDualInterior_iff] at h
  exact isSdoDualFeasible_iff.mpr ⟨h.1, h.2.posSemidef⟩

/-- Dual maximization optimality $(y, S) \in \mathcal{D}^*$ for standard-form SDO `(D)`. -/
def IsSdoDualOptimal (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ)
    (y : m → ℝ) (S : Matrix n n ℝ) : Prop :=
  IsSdoDualFeasible A C y S ∧
    ∀ (y' : m → ℝ) (S' : Matrix n n ℝ),
      IsSdoDualFeasible A C y' S' → sdpDualObj b y' ≤ sdpDualObj b y

lemma isSdoDualOptimal_def (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ)
    (y : m → ℝ) (S : Matrix n n ℝ) :
    IsSdoDualOptimal A b C y S =
      (IsSdoDualFeasible A C y S ∧
        ∀ (y' : m → ℝ) (S' : Matrix n n ℝ),
          IsSdoDualFeasible A C y' S' → sdpDualObj b y' ≤ sdpDualObj b y) := by rfl

@[simp, grind =] lemma isSdoDualOptimal_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ} :
    IsSdoDualOptimal A b C y S ↔
      IsSdoDualFeasible A C y S ∧
        ∀ (y' : m → ℝ) (S' : Matrix n n ℝ),
          IsSdoDualFeasible A C y' S' → sdpDualObj b y' ≤ sdpDualObj b y := by rfl

end DualSlack

section PrimalAndDuality
variable {n m : Type*} [Fintype n]

/-- Strictly feasible primal matrix $X \in \mathcal{P}^\circ$: $X \succ 0$ and
$\mathrm{tr}(A_i X) = b_i$ for all $i \in m$. -/
def IsSdoPrimalInterior (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) : Prop :=
  X.PosDef ∧ ∀ i : m, (A i * X).trace = b i

lemma isSdoPrimalInterior_def (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) :
    IsSdoPrimalInterior A b X = (X.PosDef ∧ ∀ i : m, (A i * X).trace = b i) := by rfl

@[simp, grind =] lemma isSdoPrimalInterior_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {X : Matrix n n ℝ} :
    IsSdoPrimalInterior A b X ↔ X.PosDef ∧ ∀ i : m, (A i * X).trace = b i := by rfl

/-- Every strictly feasible primal matrix $X \in \mathcal{P}^\circ$ is primal feasible. -/
theorem IsSdoPrimalInterior.isSdpPrimalFeasible {A : m → Matrix n n ℝ} {b : m → ℝ}
    {X : Matrix n n ℝ} (h : IsSdoPrimalInterior A b X) :
    IsSdpPrimalFeasible A b X := by
  rw [isSdoPrimalInterior_iff] at h
  exact isSdpPrimalFeasible_iff.mpr ⟨h.1.posSemidef, h.2⟩

/-- Primal minimization optimality $X \in \mathcal{P}^*$ for standard-form SDO `(P)`. -/
def IsSdoPrimalOptimal (A : m → Matrix n n ℝ) (b : m → ℝ) (C X : Matrix n n ℝ) : Prop :=
  IsSdpPrimalFeasible A b X ∧
    ∀ X' : Matrix n n ℝ, IsSdpPrimalFeasible A b X' → sdpPrimalObj C X ≤ sdpPrimalObj C X'

lemma isSdoPrimalOptimal_def (A : m → Matrix n n ℝ) (b : m → ℝ) (C X : Matrix n n ℝ) :
    IsSdoPrimalOptimal A b C X =
      (IsSdpPrimalFeasible A b X ∧
        ∀ X' : Matrix n n ℝ, IsSdpPrimalFeasible A b X' →
          sdpPrimalObj C X ≤ sdpPrimalObj C X') := by rfl

@[simp, grind =] lemma isSdoPrimalOptimal_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X : Matrix n n ℝ} :
    IsSdoPrimalOptimal A b C X ↔
      IsSdpPrimalFeasible A b X ∧
        ∀ X' : Matrix n n ℝ, IsSdpPrimalFeasible A b X' →
          sdpPrimalObj C X ≤ sdpPrimalObj C X' := by rfl

end PrimalAndDuality

section IPCAndGap
variable {n m : Type*} [Fintype n] [Fintype m]

/-- The **Interior Point Condition (IPC)** for standard-form SDO `(A, b, C)`: both
$\mathcal{P}^\circ$ and $\mathcal{D}^\circ$ are nonempty. -/
def HasSdoIPC (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) : Prop :=
  (∃ X : Matrix n n ℝ, IsSdoPrimalInterior A b X) ∧
    (∃ (y : m → ℝ) (S : Matrix n n ℝ), IsSdoDualInterior A C y S)

lemma hasSdoIPC_def (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ) :
    HasSdoIPC A b C =
      ((∃ X : Matrix n n ℝ, IsSdoPrimalInterior A b X) ∧
        (∃ (y : m → ℝ) (S : Matrix n n ℝ), IsSdoDualInterior A C y S)) := by rfl

@[simp, grind =] lemma hasSdoIPC_iff {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} :
    HasSdoIPC A b C ↔
      (∃ X : Matrix n n ℝ, IsSdoPrimalInterior A b X) ∧
        (∃ (y : m → ℝ) (S : Matrix n n ℝ), IsSdoDualInterior A C y S) := by rfl

/-- **SDO duality gap identity**: for any primal-feasible $X$ and dual slack
$S = C - \sum_{i \in m} y_i A_i$, $\mathrm{tr}(C X) - b^\top y = \mathrm{tr}(X S)$. -/
theorem sdo_duality_gap_eq {A : m → Matrix n n ℝ} {b : m → ℝ} {C X S : Matrix n n ℝ}
    {y : m → ℝ} (hX : IsSdpPrimalFeasible A b X) (hS : S = sdoDualSlack A C y) :
    sdpPrimalObj C X - sdpDualObj b y = (X * S).trace := by
  have hgap := sdp_duality_gap_eq hX C y
  rw [hS, sdoDualSlack_eq_neg_sdpSlack, Matrix.mul_neg, Matrix.trace_neg,
    Matrix.trace_mul_comm X (sdpSlack A C y)]
  linarith

/-- **Weak SDO duality**: for any primal-feasible $X \in \mathcal{P}$ and dual-feasible
$(y, S) \in \mathcal{D}$, $b^\top y \le \mathrm{tr}(C X)$. -/
theorem sdo_weak_duality {A : m → Matrix n n ℝ} {b : m → ℝ} {C X S : Matrix n n ℝ}
    {y : m → ℝ} (hX : IsSdpPrimalFeasible A b X) (hyS : IsSdoDualFeasible A C y S) :
    sdpDualObj b y ≤ sdpPrimalObj C X := by
  rw [isSdoDualFeasible_iff] at hyS
  have hnn : 0 ≤ (X * S).trace := (isSdpPrimalFeasible_iff.mp hX).1.trace_mul_nonneg hyS.2
  linarith [sdo_duality_gap_eq hX hyS.1]

/-- **Full complementary slackness equivalence**: for positive semidefinite matrices
$X, S \succeq 0$, $\mathrm{tr}(X S) = 0$ holds if and only if $X S = 0$ and $S X = 0$. -/
theorem sdo_complementary_slackness_iff {X S : Matrix n n ℝ}
    (hX : X.PosSemidef) (hS : S.PosSemidef) :
    (X * S).trace = 0 ↔ X * S = 0 ∧ S * X = 0 := by
  rw [hX.trace_mul_eq_zero_iff hS]
  exact ⟨fun h ↦ ⟨h, (hX.mul_eq_zero_comm hS).mp h⟩, fun h ↦ h.1⟩

/-- **Zero-duality-gap characterization**: for primal-feasible $X$ and dual-feasible $(y, S)$,
$\mathrm{tr}(C X) = b^\top y$ holds if and only if $X S = 0$ and $S X = 0$. -/
theorem sdo_zero_gap_iff {A : m → Matrix n n ℝ} {b : m → ℝ} {C X S : Matrix n n ℝ}
    {y : m → ℝ} (hX : IsSdpPrimalFeasible A b X) (hyS : IsSdoDualFeasible A C y S) :
    sdpPrimalObj C X = sdpDualObj b y ↔ X * S = 0 ∧ S * X = 0 := by
  have hyS' := isSdoDualFeasible_iff.mp hyS
  rw [← sub_eq_zero, sdo_duality_gap_eq hX hyS'.1,
    sdo_complementary_slackness_iff (isSdpPrimalFeasible_iff.mp hX).1 hyS'.2]

/-- **Zero-gap optimality certification**: any primal-feasible $X$ and dual-feasible $(y, S)$ with
$\mathrm{tr}(C X) = b^\top y$ are simultaneously primal and dual optimal. -/
theorem sdo_optimal_of_zero_gap {A : m → Matrix n n ℝ} {b : m → ℝ} {C X S : Matrix n n ℝ}
    {y : m → ℝ} (hX : IsSdpPrimalFeasible A b X) (hyS : IsSdoDualFeasible A C y S)
    (hgap : sdpPrimalObj C X = sdpDualObj b y) :
    IsSdoPrimalOptimal A b C X ∧ IsSdoDualOptimal A b C y S :=
  ⟨isSdoPrimalOptimal_iff.mpr ⟨hX, fun _ hX' ↦ hgap.trans_le (sdo_weak_duality hX' hyS)⟩,
    isSdoDualOptimal_iff.mpr ⟨hyS, fun _ _ hyS' ↦ (sdo_weak_duality hX hyS').trans_eq hgap⟩⟩

private noncomputable def sdoConstraintCLM (A : m → Matrix n n ℝ) :
    SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 fun i ↦ (A i * X.toMatrix).trace
      map_add' := fun X Y ↦ by
        ext i; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X ↦ by
        ext i; simp [Matrix.mul_smul, Matrix.trace_smul] }

private lemma sdoConstraintCLM_apply (A : m → Matrix n n ℝ)
    (X : SymmFrobenius n) (i : m) :
    (sdoConstraintCLM A X).ofLp i = (A i * X.toMatrix).trace := rfl

private lemma adjoint_sdoConstraintCLM_toMatrix {A : m → Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm)
    (y : EuclideanSpace ℝ m) :
    ((sdoConstraintCLM A).adjoint y).toMatrix = ∑ i : m, y.ofLp i • A i := by
  have hadj : (sdoConstraintCLM A).adjoint y =
      ∑ i : m, y.ofLp i • SymmFrobenius.ofIsSymm (A i) (hA i) := by
    apply ext_inner_right ℝ
    intro X
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, SymmFrobenius.inner_eq_trace_mul, SymmFrobenius.toMatrix_ofIsSymm,
      sdoConstraintCLM_apply, mul_comm]
  rw [hadj, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- **Strong SDO duality under the Interior Point Condition**: when every `A i` and `C` are
symmetric and `HasSdoIPC A b C` holds, there exist a primal-optimal $X^* \in \mathcal{P}^*$ and a
dual-optimal $(y^*, S^*) \in \mathcal{D}^*$ attaining zero duality gap
$\mathrm{tr}(C X^*) = b^\top y^*$ and $X^* S^* = S^* X^* = 0$. -/
theorem HasSdoIPC.exists_optimal_zero_gap {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm) (hipc : HasSdoIPC A b C) :
    ∃ (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ),
      IsSdoPrimalOptimal A b C X ∧ IsSdoDualOptimal A b C y S ∧
      sdpPrimalObj C X = sdpDualObj b y ∧ X * S = 0 ∧ S * X = 0 := by
  rcases hasSdoIPC_iff.mp hipc with ⟨⟨X₀, hX₀⟩, ⟨y₀, S₀, hyS₀⟩⟩
  rcases isSdoPrimalInterior_iff.mp hX₀ with ⟨hX₀_pd, hX₀_eq⟩
  rcases isSdoDualInterior_iff.mp hyS₀ with ⟨hS₀_eq, hS₀_pd⟩
  let L := sdoConstraintCLM A
  let bLp : EuclideanSpace ℝ m := WithLp.toLp 2 b
  let CSym : SymmFrobenius n := SymmFrobenius.ofIsSymm C hC
  have hP : (ProperCone.psdCone n).HasPrimalSlater L bLp := by
    rw [ProperCone.hasPrimalSlater_psdCone_iff]
    refine ⟨SymmFrobenius.ofIsSymm X₀ (isHermitian_iff_isSymm.mp hX₀_pd.isHermitian), hX₀_pd, ?_⟩
    ext i; exact hX₀_eq i
  have hD : (ProperCone.psdCone n).HasDualSlater L CSym := by
    rw [ProperCone.hasDualSlater_psdCone_iff]
    refine ⟨WithLp.toLp 2 y₀, ?_⟩
    have hmat : (CSym - L.adjoint (WithLp.toLp 2 y₀)).toMatrix = S₀ := by
      rw [map_sub, SymmFrobenius.toMatrix_ofIsSymm, adjoint_sdoConstraintCLM_toMatrix hA, hS₀_eq,
        sdoDualSlack_def]
    rwa [hmat]
  obtain ⟨_, hval_eq, _, Xstar, ystar, hXopt, hyopt, _⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD
  obtain ⟨hXpsd, hLX, hSpsd, hmul0⟩ :=
    (ProperCone.psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff.mp
      ⟨hXopt, hyopt, hval_eq.symm⟩)
  let X := Xstar.toMatrix
  let y : m → ℝ := ystar.ofLp
  let S := sdoDualSlack A C y
  have hS_mat : (CSym - L.adjoint ystar).toMatrix = S := by
    rw [map_sub, SymmFrobenius.toMatrix_ofIsSymm, adjoint_sdoConstraintCLM_toMatrix hA]; rfl
  rw [hS_mat] at hSpsd hmul0
  have hX_feas : IsSdpPrimalFeasible A b X := by
    refine isSdpPrimalFeasible_iff.mpr ⟨hXpsd, fun i ↦ ?_⟩
    exact congrFun (congrArg WithLp.ofLp hLX) i
  have hyS_feas : IsSdoDualFeasible A C y S := isSdoDualFeasible_iff.mpr ⟨rfl, hSpsd⟩
  have hcomm0 : X * S = 0 ∧ S * X = 0 := ⟨hmul0, (hXpsd.mul_eq_zero_comm hSpsd).mp hmul0⟩
  have hgap0 : sdpPrimalObj C X = sdpDualObj b y :=
    (sdo_zero_gap_iff hX_feas hyS_feas).mpr hcomm0
  obtain ⟨hP_opt, hD_opt⟩ := sdo_optimal_of_zero_gap hX_feas hyS_feas hgap0
  exact ⟨X, y, S, hP_opt, hD_opt, hgap0, hcomm0.1, hcomm0.2⟩

end IPCAndGap

section DiagonalLOSpecialization

/-- On diagonal matrices `C = diagonal c` and `X = diagonal x`, `sdpPrimalObj` reduces to
`c ⬝ᵥ x`. -/
theorem sdpPrimalObj_diagonal {n : Type*} [Fintype n] [DecidableEq n] (c x : n → ℝ) :
    sdpPrimalObj (diagonal c) (diagonal x) = c ⬝ᵥ x := by
  rw [sdpPrimalObj_def, diagonal_mul_diagonal, trace_diagonal]; rfl

/-- `Matrix.sdpDualObj b y` equals the Euclidean dot product `b ⬝ᵥ y`. -/
theorem sdpDualObj_eq_dotProduct {m : Type*} [Fintype m] (b y : m → ℝ) :
    sdpDualObj b y = b ⬝ᵥ y := by rw [sdpDualObj_def]; rfl

/-- Diagonal specialization of primal SDO feasibility to standard-form LO feasibility
`0 ≤ x` and `A *ᵥ x = b`. -/
theorem isSdpPrimalFeasible_diagonal_iff {n m : Type*} [Fintype n] [DecidableEq n]
    {a : m → n → ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsSdpPrimalFeasible (fun i ↦ diagonal (a i)) b (diagonal x) ↔
      0 ≤ x ∧ Matrix.of a *ᵥ x = b := by
  rw [isSdpPrimalFeasible_iff, posSemidef_diagonal_iff, Pi.le_def, funext_iff]
  refine and_congr (forall_congr' fun _ ↦ Iff.rfl) (forall_congr' fun i ↦ ?_)
  rw [diagonal_mul_diagonal, trace_diagonal]; rfl

/-- On diagonal data `A i = diagonal (a i)` and `C = diagonal c`, the dual slack matrix equals
`diagonal (c - Aᵀ *ᵥ y)`. -/
theorem sdoDualSlack_diagonal {n m : Type*} [Fintype m] [DecidableEq n]
    (a : m → n → ℝ) (c : n → ℝ) (y : m → ℝ) :
    sdoDualSlack (fun i ↦ diagonal (a i)) (diagonal c) y =
      diagonal (c - (Matrix.of a)ᵀ *ᵥ y) := by
  ext j k
  by_cases hjk : j = k
  · subst hjk; simp [sdoDualSlack_apply, mulVec, dotProduct, mul_comm]
  · simp [sdoDualSlack_apply, diagonal_apply_ne _ hjk]

/-- Diagonal specialization of dual SDO feasibility to LO dual feasibility
`Aᵀ *ᵥ y + s = c` and `0 ≤ s`. -/
theorem isSdoDualFeasible_diagonal_iff {n m : Type*} [Fintype m] [DecidableEq n]
    {a : m → n → ℝ} {c s : n → ℝ} {y : m → ℝ} :
    IsSdoDualFeasible (fun i ↦ diagonal (a i)) (diagonal c) y (diagonal s) ↔
      (Matrix.of a)ᵀ *ᵥ y + s = c ∧ 0 ≤ s := by
  rw [isSdoDualFeasible_iff, sdoDualSlack_diagonal, diagonal_eq_diagonal_iff,
    posSemidef_diagonal_iff, Pi.le_def, ← funext_iff]
  exact and_congr ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [← h]; abel⟩ Iff.rfl

end DiagonalLOSpecialization

end StandardFormSdo

/-! ### 2. Symmetric Vectorization, Elimination Matrix, and Definitions 1 & 2 Errata -/

section VectorizationAndElimination

/-- **Exact symmetry characterization**: `svecInv (svec M) = M` holds if and only if `M` is
symmetric. -/
theorem svecInv_svec_eq_iff_isSymm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    svecInv (svec M) = M ↔ M.IsSymm :=
  ⟨fun h ↦ h ▸ isSymm_svecInv (svec M), svecInv_svec⟩

/-- **Counterexample to non-symmetric inversion**: there exists a `2 × 2` real matrix `M` with
`¬ M.IsSymm` and `svecInv (svec M) ≠ M`. -/
theorem exists_svecInv_svec_ne_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, ¬ M.IsSymm ∧ svecInv (svec M) ≠ M := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hns : ¬ M.IsSymm := fun hs ↦ by
    have h01 : M 1 0 = M 0 1 := congrFun (congrFun hs 0) 1; simp [M] at h01
  exact ⟨M, hns, mt (svecInv_svec_eq_iff_isSymm M).mp hns⟩

/-- Repaired $\frac{n(n+1)}{2} \times n^2$ elimination matrix $U$, placing $1$ at
$((i, i), (i, i))$ and $1 / \sqrt{2}$ at $((i, j), (i, j))$ and $((i, j), (j, i))$ for $i < j$. -/
noncomputable def sdoElimMatrix (n : ℕ) : Matrix (UpperTriIdx n) (Fin n × Fin n) ℝ :=
  Matrix.of fun p q ↦
    if p.1.1 = p.1.2 ∧ q = (p.1.1, p.1.1) then 1
    else if p.1.1 < p.1.2 ∧ (q = (p.1.1, p.1.2) ∨ q = (p.1.2, p.1.1)) then 1 / Real.sqrt 2
    else 0

lemma sdoElimMatrix_def (n : ℕ) :
    sdoElimMatrix n = Matrix.of fun p q ↦
      if p.1.1 = p.1.2 ∧ q = (p.1.1, p.1.1) then 1
      else if p.1.1 < p.1.2 ∧ (q = (p.1.1, p.1.2) ∨ q = (p.1.2, p.1.1)) then 1 / Real.sqrt 2
      else 0 := by rfl

@[simp, grind =] lemma sdoElimMatrix_apply (n : ℕ) (p : UpperTriIdx n) (q : Fin n × Fin n) :
    sdoElimMatrix n p q =
      if p.1.1 = p.1.2 ∧ q = (p.1.1, p.1.1) then 1
      else if p.1.1 < p.1.2 ∧ (q = (p.1.1, p.1.2) ∨ q = (p.1.2, p.1.1)) then 1 / Real.sqrt 2
      else 0 := by
  rfl

private lemma sdoElimMatrix_swap {n : ℕ} (p : UpperTriIdx n) (k l : Fin n) :
    sdoElimMatrix n p (l, k) = sdoElimMatrix n p (k, l) := by
  simp only [sdoElimMatrix_apply, Prod.mk.injEq]
  by_cases hdiag : p.1.1 = p.1.2 <;> simp [hdiag, and_comm, or_comm]

private lemma transpose_sdoElimMatrix_mulVec {n : ℕ} (v : UpperTriIdx n → ℝ)
    (q : Fin n × Fin n) :
    ((sdoElimMatrix n)ᵀ *ᵥ v) q = svecInv v q.1 q.2 := by
  have hlt_case : ∀ {a b : Fin n} (hab : a < b),
      (∑ p : UpperTriIdx n, sdoElimMatrix n p (a, b) * v p) = v ⟨(a, b), hab.le⟩ / Real.sqrt 2 := by
    intro a b hab
    rw [Finset.sum_eq_single (⟨(a, b), hab.le⟩ : UpperTriIdx n)]
    · simp [sdoElimMatrix_apply, hab.ne, hab, div_eq_inv_mul]
    · intro p _ hp; simp only [sdoElimMatrix_apply]
      split_ifs with h1 h2
      · exfalso; exact hab.ne ((Prod.mk.inj h1.2).1.trans (Prod.mk.inj h1.2).2.symm)
      · exfalso
        rcases h2.2 with hq | hq
        · exact hp (Subtype.ext (Prod.ext (Prod.mk.inj hq).1.symm (Prod.mk.inj hq).2.symm))
        · exact lt_asymm hab ((Prod.mk.inj hq).1 ▸ (Prod.mk.inj hq).2 ▸ h2.1)
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rcases q with ⟨k, l⟩
  rw [mulVec, dotProduct]; simp only [transpose_apply]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [svecInv_apply_of_lt v hkl, hlt_case hkl]
  · rw [svecInv_apply_diag, Finset.sum_eq_single (⟨(k, k), le_rfl⟩ : UpperTriIdx n)]
    · simp [sdoElimMatrix_apply]
    · intro p _ hp; simp only [sdoElimMatrix_apply]
      split_ifs with h1 h2
      · exfalso
        have hk1 : k = p.1.1 := (Prod.mk.inj h1.2).1
        exact hp (Subtype.ext (Prod.ext hk1.symm (h1.1.symm.trans hk1.symm)))
      · exfalso
        rcases h2.2 with hq | hq
        · exact h2.1.ne ((Prod.mk.inj hq).1.symm.trans (Prod.mk.inj hq).2)
        · exact h2.1.ne' ((Prod.mk.inj hq).1.symm.trans (Prod.mk.inj hq).2)
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [svecInv_apply_of_gt v hlk]
    calc ∑ p : UpperTriIdx n, sdoElimMatrix n p (k, l) * v p
      _ = ∑ p : UpperTriIdx n, sdoElimMatrix n p (l, k) * v p :=
          Finset.sum_congr rfl fun p _ ↦ by rw [sdoElimMatrix_swap]
      _ = v ⟨(l, k), hlk.le⟩ / Real.sqrt 2 := hlt_case hlk

private lemma sdoElimMatrix_mulVec_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    sdoElimMatrix n *ᵥ (fun q : Fin n × Fin n ↦ M q.1 q.2) = M.svec := by
  ext ⟨⟨i, j⟩, hij⟩; rw [mulVec, dotProduct]
  rcases eq_or_lt_of_le (show i ≤ j from hij) with rfl | hlt
  · rw [svec_apply_diag, Finset.sum_eq_single (i, i)]
    · simp [sdoElimMatrix_apply]
    · intro q _ hq; simp [sdoElimMatrix_apply, hq]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [svec_apply_of_lt M hlt]
    have hne_pair : ((i, j) : Fin n × Fin n) ≠ (j, i) := fun h ↦ hlt.ne (Prod.mk.inj h).1
    have hsum : (∑ q : Fin n × Fin n, sdoElimMatrix n ⟨(i, j), hij⟩ q * M q.1 q.2) =
        ∑ q ∈ ({(i, j), (j, i)} : Finset (Fin n × Fin n)),
          sdoElimMatrix n ⟨(i, j), hij⟩ q * M q.1 q.2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      simp [sdoElimMatrix_apply, hlt.ne, hlt, hq.1, hq.2]
    rw [hsum, Finset.sum_pair hne_pair]
    simp only [sdoElimMatrix_apply, hlt.ne, false_and, ↓reduceIte, hlt, true_or, or_true, and_self]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc 1 / Real.sqrt 2 * M i j + 1 / Real.sqrt 2 * M j i
      _ = (Real.sqrt 2 * Real.sqrt 2 / Real.sqrt 2) * M j i := by rw [hM.apply i j, hsq2]; ring
      _ = Real.sqrt 2 * M i j := by rw [mul_div_cancel_right₀ _ hrt, hM.apply j i]

private lemma kroneckerMap_mulVec_flat {n : ℕ} (G K M : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n × Fin n) :
    (kroneckerMap (· * ·) G K *ᵥ fun r : Fin n × Fin n ↦ M r.1 r.2) q =
      (G * M * Kᵀ) q.1 q.2 := by
  rcases q with ⟨i, j⟩
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Row-orthonormality of the repaired elimination matrix: $U U^\top = I$. -/
theorem sdoElimMatrix_mul_transpose (n : ℕ) :
    sdoElimMatrix n * (sdoElimMatrix n)ᵀ = 1 := by
  apply ext_of_mulVec_single; intro v
  rw [← mulVec_mulVec, one_mulVec]
  have h1 : (sdoElimMatrix n)ᵀ *ᵥ Pi.single v 1 =
      fun q : Fin n × Fin n ↦ svecInv (Pi.single v 1) q.1 q.2 :=
    funext (transpose_sdoElimMatrix_mulVec (Pi.single v 1))
  rw [h1, sdoElimMatrix_mulVec_of_isSymm (isSymm_svecInv _), svec_svecInv]

/-- **Repaired symmetric Kronecker factorization**: for all `G K : Matrix (Fin n) (Fin n) ℝ`,
$\frac{1}{2} U (G \otimes K + K \otimes G) U^\top = G \otimes_s K$. -/
theorem half_sdoElimMatrix_kronecker_eq_symmKronecker {n : ℕ}
    (G K : Matrix (Fin n) (Fin n) ℝ) :
    (1 / 2 : ℝ) • (sdoElimMatrix n *
      (kroneckerMap (· * ·) G K + kroneckerMap (· * ·) K G) * (sdoElimMatrix n)ᵀ) =
      symmKronecker G K := by
  apply ext_of_mulVec_single; intro v
  set V := svecInv (Pi.single v (1 : ℝ))
  have hV : V.IsSymm := isSymm_svecInv _
  have h1 : (sdoElimMatrix n)ᵀ *ᵥ Pi.single v 1 = fun q : Fin n × Fin n ↦ V q.1 q.2 :=
    funext (transpose_sdoElimMatrix_mulVec (Pi.single v 1))
  have h2 : (kroneckerMap (· * ·) G K + kroneckerMap (· * ·) K G) *ᵥ
      (fun q : Fin n × Fin n ↦ V q.1 q.2) =
      fun q : Fin n × Fin n ↦ (G * V * Kᵀ + K * V * Gᵀ) q.1 q.2 := by
    ext q
    rw [add_mulVec, Pi.add_apply, kroneckerMap_mulVec_flat, kroneckerMap_mulVec_flat,
      Matrix.add_apply]
  have hsymm : ((1 / 2 : ℝ) • (G * V * Kᵀ + K * V * Gᵀ)).IsSymm := by
    rw [IsSymm, transpose_smul, transpose_add, transpose_mul, transpose_mul, transpose_mul,
      transpose_mul, transpose_transpose, transpose_transpose, hV.eq, Matrix.mul_assoc,
      Matrix.mul_assoc, add_comm]
  rw [smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, h2, ← mulVec_smul]
  have h3 : (1 / 2 : ℝ) • (fun q : Fin n × Fin n ↦ (G * V * Kᵀ + K * V * Gᵀ) q.1 q.2) =
      fun q : Fin n × Fin n ↦ ((1 / 2 : ℝ) • (G * V * Kᵀ + K * V * Gᵀ)) q.1 q.2 := rfl
  rw [h3, sdoElimMatrix_mulVec_of_isSymm hsymm, symmKronecker_mulVec]

/-- Literal elimination matrix placing $1$ when $i = j = k = l$ and $1 / \sqrt{2}$ when
$(i = j \ne k = l)$ or $(i = l \ne j = k)$. -/
noncomputable def sdoLiteralElimMatrix (n : ℕ) : Matrix (UpperTriIdx n) (Fin n × Fin n) ℝ :=
  Matrix.of fun p q ↦
    if p.1.1 = p.1.2 ∧ p.1.2 = q.1 ∧ q.1 = q.2 then 1
    else if (p.1.1 = p.1.2 ∧ p.1.2 ≠ q.1 ∧ q.1 = q.2) ∨
        (p.1.1 = q.2 ∧ q.2 ≠ p.1.2 ∧ p.1.2 = q.1) then 1 / Real.sqrt 2
    else 0

lemma sdoLiteralElimMatrix_def (n : ℕ) :
    sdoLiteralElimMatrix n = Matrix.of fun p q ↦
      if p.1.1 = p.1.2 ∧ p.1.2 = q.1 ∧ q.1 = q.2 then 1
      else if (p.1.1 = p.1.2 ∧ p.1.2 ≠ q.1 ∧ q.1 = q.2) ∨
          (p.1.1 = q.2 ∧ q.2 ≠ p.1.2 ∧ p.1.2 = q.1) then 1 / Real.sqrt 2
      else 0 := by rfl

@[simp, grind =] lemma sdoLiteralElimMatrix_apply (n : ℕ) (p : UpperTriIdx n)
    (q : Fin n × Fin n) :
    sdoLiteralElimMatrix n p q =
      if p.1.1 = p.1.2 ∧ p.1.2 = q.1 ∧ q.1 = q.2 then 1
      else if (p.1.1 = p.1.2 ∧ p.1.2 ≠ q.1 ∧ q.1 = q.2) ∨
          (p.1.1 = q.2 ∧ q.2 ≠ p.1.2 ∧ p.1.2 = q.1) then 1 / Real.sqrt 2
      else 0 := by
  rfl

/-- **Counterexample to the literal elimination matrix formula**: at `n = 2` and `G = K = 1`, the
`(0, 0)`-diagonal entry of
$\frac{1}{2} U_{\mathrm{lit}} (I \otimes I + I \otimes I) U_{\mathrm{lit}}^\top$ equals
$\frac{3}{2} \ne 1$. -/
theorem sdoLiteralElimMatrix_symmKronecker_one_ne_fin_two :
    (1 / 2 : ℝ) • (sdoLiteralElimMatrix 2 *
      (kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 +
        kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) *
      (sdoLiteralElimMatrix 2)ᵀ) ≠
      symmKronecker (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  intro h
  have hk1 : kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hlhs : (1 / 2 : ℝ) • (sdoLiteralElimMatrix 2 *
      (kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 +
        kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) *
      (sdoLiteralElimMatrix 2)ᵀ) =
      sdoLiteralElimMatrix 2 * (sdoLiteralElimMatrix 2)ᵀ := by
    rw [hk1, ← two_smul ℝ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ), Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, smul_smul]
    norm_num
  rw [hlhs, symmKronecker_one_one] at h
  let p₀ : UpperTriIdx 2 := ⟨(0, 0), le_rfl⟩
  have hp₀ := congrFun (congrFun h p₀) p₀
  simp only [Matrix.mul_apply, transpose_apply, sdoLiteralElimMatrix_apply, Matrix.one_apply,
    ↓reduceIte, Fintype.sum_prod_type, Fin.sum_univ_two, p₀] at hp₀
  have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
  norm_num [Fin.ext_iff, hsq] at hp₀

/-- Existential `Fin 2` witness packaging `G = 1` and `K = 1` for the literal elimination matrix
counterexample. -/
theorem exists_sdoLiteralElimMatrix_symmKronecker_ne_fin_two :
    ∃ G K : Matrix (Fin 2) (Fin 2) ℝ,
      G = 1 ∧ K = 1 ∧
      (1 / 2 : ℝ) • (sdoLiteralElimMatrix 2 *
        (kroneckerMap (· * ·) G K + kroneckerMap (· * ·) K G) *
        (sdoLiteralElimMatrix 2)ᵀ) ≠ symmKronecker G K :=
  ⟨1, 1, rfl, rfl, sdoLiteralElimMatrix_symmKronecker_one_ne_fin_two⟩

end VectorizationAndElimination

/-! ### 3. Asymptotic Cost Predicates (`\mathcal{O}`, `\Omega`, `\widetilde{\mathcal{O}}`) -/

section AsymptoticCost
variable {α : Type*}

/-- Uniform big-$\mathcal{O}$ cost bound on `D : Set α`: `∃ c > 0, ∀ x ∈ D, |f x| ≤ c * |g x|`. -/
def IsBigOCost (D : Set α) (f g : α → ℝ) : Prop := ∃ c > 0, ∀ x ∈ D, |f x| ≤ c * |g x|

lemma isBigOCost_def (D : Set α) (f g : α → ℝ) :
    IsBigOCost D f g = ∃ c > 0, ∀ x ∈ D, |f x| ≤ c * |g x| := by rfl

@[simp, grind =] lemma isBigOCost_iff {D : Set α} {f g : α → ℝ} :
    IsBigOCost D f g ↔ ∃ c > 0, ∀ x ∈ D, |f x| ≤ c * |g x| := by rfl

/-- Reflexivity of `IsBigOCost`. -/
theorem IsBigOCost.refl (D : Set α) (f : α → ℝ) : IsBigOCost D f f := by
  exact isBigOCost_iff.mpr ⟨1, zero_lt_one, fun x _ ↦ by simp⟩

/-- Transitivity of `IsBigOCost`. -/
theorem IsBigOCost.trans {D : Set α} {f g h : α → ℝ}
    (hfg : IsBigOCost D f g) (hgh : IsBigOCost D g h) : IsBigOCost D f h := by
  obtain ⟨c₁, hc₁, hb₁⟩ := isBigOCost_iff.mp hfg
  obtain ⟨c₂, hc₂, hb₂⟩ := isBigOCost_iff.mp hgh
  exact isBigOCost_iff.mpr ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun x hx ↦ (hb₁ x hx).trans
    ((mul_le_mul_of_nonneg_left (hb₂ x hx) hc₁.le).trans_eq (mul_assoc _ _ _).symm)⟩

/-- Uniform big-$\Omega$ cost bound on `D : Set α`: `∃ c > 0, ∀ x ∈ D, c * |g x| ≤ |f x|`. -/
def IsBigOmegaCost (D : Set α) (f g : α → ℝ) : Prop := ∃ c > 0, ∀ x ∈ D, c * |g x| ≤ |f x|

lemma isBigOmegaCost_def (D : Set α) (f g : α → ℝ) :
    IsBigOmegaCost D f g = ∃ c > 0, ∀ x ∈ D, c * |g x| ≤ |f x| := by rfl

@[simp, grind =] lemma isBigOmegaCost_iff {D : Set α} {f g : α → ℝ} :
    IsBigOmegaCost D f g ↔ ∃ c > 0, ∀ x ∈ D, c * |g x| ≤ |f x| := by rfl

/-- Duality between `IsBigOCost` and `IsBigOmegaCost`: `f = O(g)` on `D` iff `g = Ω(f)` on `D`. -/
theorem isBigOCost_iff_isBigOmegaCost {D : Set α} {f g : α → ℝ} :
    IsBigOCost D f g ↔ IsBigOmegaCost D g f := by
  rw [isBigOCost_iff, isBigOmegaCost_iff]
  exact ⟨fun ⟨c, hc, hb⟩ ↦ ⟨c⁻¹, inv_pos.mpr hc, fun x hx ↦ (inv_mul_le_iff₀ hc).mpr (hb x hx)⟩,
    fun ⟨c, hc, hb⟩ ↦ ⟨c⁻¹, inv_pos.mpr hc, fun x hx ↦ (le_inv_mul_iff₀ hc).mpr (hb x hx)⟩⟩

/-- Symmetric orientation `f = Ω(g) ↔ g = O(f)`. -/
theorem isBigOmegaCost_iff_isBigOCost {D : Set α} {f g : α → ℝ} :
    IsBigOmegaCost D f g ↔ IsBigOCost D g f := isBigOCost_iff_isBigOmegaCost.symm

/-- Polylogarithmically suppressed $\widetilde{\mathcal{O}}_L(g)$ cost bound on `D : Set α`. -/
def IsSoftOCost (D : Set α) (f g L : α → ℝ) : Prop :=
  ∃ (c : ℝ) (k : ℕ), 0 < c ∧
    ∀ x ∈ D, |f x| ≤ c * |g x| * (max 1 (Real.log (max 2 (L x)))) ^ k

lemma isSoftOCost_def (D : Set α) (f g L : α → ℝ) :
    IsSoftOCost D f g L =
      ∃ (c : ℝ) (k : ℕ), 0 < c ∧
        ∀ x ∈ D, |f x| ≤ c * |g x| * (max 1 (Real.log (max 2 (L x)))) ^ k := by rfl

@[simp, grind =] lemma isSoftOCost_iff {D : Set α} {f g L : α → ℝ} :
    IsSoftOCost D f g L ↔
      ∃ (c : ℝ) (k : ℕ), 0 < c ∧
        ∀ x ∈ D, |f x| ≤ c * |g x| * (max 1 (Real.log (max 2 (L x)))) ^ k := by rfl

/-- Every `IsBigOCost D f g` bound implies `IsSoftOCost D f g L` at exponent `k = 0`. -/
theorem IsBigOCost.isSoftOCost {D : Set α} {f g : α → ℝ}
    (h : IsBigOCost D f g) (L : α → ℝ) : IsSoftOCost D f g L := by
  obtain ⟨c, hc, hb⟩ := isBigOCost_iff.mp h
  exact isSoftOCost_iff.mpr ⟨c, 0, hc, fun x hx ↦ by simpa only [pow_zero, mul_one] using hb x hx⟩

end AsymptoticCost

/-! ### 4. Nontrivial Separation Witnesses (`Fin 2` and `ℝ`) -/

section DefsWitnesses

private def fin2TracelessA : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ diagonal fun i ↦ if i = 0 then 1 else -1

private lemma posDef_smul_one_fin2 {μ : ℝ} (hμ : 0 < μ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have heq : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal fun _ ↦ μ := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [heq, posDef_diagonal_iff]; exact fun _ ↦ hμ

/-- Concrete `Fin 2` positive and negative witnesses for `HasSdoIPC`. -/
theorem exists_hasSdoIPC_pos_neg_fin_two :
    (∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ),
      LinearIndependent ℝ A ∧ HasSdoIPC A b C) ∧
    (∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ HasSdoIPC A b C) := by
  refine ⟨⟨fin2TracelessA, 0, 1, ?_, ?_⟩, ⟨fun _ ↦ 1, fun _ ↦ -1, 1, ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    simpa [fin2TracelessA] using congrFun (congrFun hg 0) 0
  · refine hasSdoIPC_iff.mpr
      ⟨⟨1, isSdoPrimalInterior_iff.mpr
          ⟨by simpa using posDef_smul_one_fin2 zero_lt_one, fun i ↦ ?_⟩⟩,
        ⟨0, 1, isSdoDualInterior_iff.mpr
          ⟨by simp, by simpa using posDef_smul_one_fin2 zero_lt_one⟩⟩⟩
    fin_cases i; simp [fin2TracelessA, trace]
  · intro hbad
    rcases hasSdoIPC_iff.mp hbad with ⟨⟨X, hX⟩, -⟩
    rcases isSdoPrimalInterior_iff.mp hX with ⟨hX_pd, hAx⟩
    have h0 := hAx 0; simp only [Matrix.one_mul] at h0
    linarith [hX_pd.posSemidef.trace_nonneg]

/-- Concrete positive and negative witnesses for `IsBigOCost` on `[1, ∞)`: `x = O(x ^ 2)` holds
while `x ^ 2 = O(x)` fails. -/
theorem exists_isBigOCost_pos_neg :
    IsBigOCost (Set.Ici (1 : ℝ)) (fun x ↦ x) (fun x ↦ x ^ 2) ∧
      ¬ IsBigOCost (Set.Ici (1 : ℝ)) (fun x ↦ x ^ 2) (fun x ↦ x) := by
  refine ⟨isBigOCost_iff.mpr ⟨1, zero_lt_one, fun x hx ↦ ?_⟩, ?_⟩
  · have hx1 : 1 ≤ x := hx
    rw [one_mul, abs_of_nonneg (zero_le_one.trans hx1), abs_of_nonneg (sq_nonneg x)]; nlinarith
  · intro hbad
    rcases isBigOCost_iff.mp hbad with ⟨c, hc, hb⟩
    let x : ℝ := max 1 (c + 1)
    have hx1 : 1 ≤ x := le_max_left _ _
    have hxc : c + 1 ≤ x := le_max_right _ _
    have hx_bound := hb x hx1
    rw [abs_of_nonneg (sq_nonneg x), abs_of_nonneg (zero_le_one.trans hx1)] at hx_bound; nlinarith

end DefsWitnesses

end Papers.arxiv_2312_11253
