module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Rui Yan, Ziyan Luo, Hong Yan,
   Gaohang Yu, "Variable T-Product and Zero-Padding Tensor Completion with Applications",
   arXiv:2305.07837, https://arxiv.org/abs/2305.07837. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LocalKLConvergence
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_07837.ADMMAndIndicators

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Global Kurdyka–Łojasiewicz Convergence of the PAM Algorithm

Formalization of Appendix D of Qi, Yan, Luo, Yan, and Yu
(`arXiv:2305.07837`) in Lean with standard axioms:

1. **Vectorization and block decomposition**: bijections `tensor3FlattenEquiv` (`𝕀_{[I₁,I₂,I₃]}`)
   and `tensor3Vec` / `vecTensor3` (`𝕍_{[I₁,I₂,I₃]}`) preserving the Frobenius inner product and
   norm squared, and Euclidean block decomposition `pamBlockX`, `pamBlockY`, `pamBlockC`,
   `pamAssemble` on `EuclideanSpace ℝ (Fin (pamStateDim m q n p))`.
2. **Vectorized objective `(obj)`**: `tildeG` (using `varTProd v` per `(2)` and `(33)`, noting
   the missing-`_v` typo on `*` in `ex_article.tex:776`), `tildeH`, `tildeFeasibleSet`,
   `tildeFeasibleSetBox`, `hatFeasibleSet`, `hatFeasibleSetBox`, `tildeObjWith`, `tildeObj`,
   `tildeObjBox`, and exact equivalence `tildeObj_eq_vtctfTVObj` with `vtctfTVObj` for any `v`.
3. **Semialgebraicity and local KL property (Lemma `\ref{lem2}`)**:
   `isSemialgebraicEReal_tildeObjWith`, `hasLocalSubdiffKLAt_tildeObjWith`,
   `hasLocalSubdiffKLAt_tildeObj`, and `hasLocalSubdiffKLAt_tildeObjBox`.
4. **Global PAM convergence (Theorem `\ref{sec:Convergence analysis}`)**:
   sufficient decrease `sufficient_decrease_of_isPAMStepWith` (`(eq5)`), relative subgradient
   error `relative_error_of_isPAMStepWith` (`(obj5)`–`(eq9)`), full-sequence convergence to a
   critical point with finite trajectory length (`tendsto_critical_of_pam_bounded_with`,
   `tendsto_critical_of_pam_bounded`, `tendsto_critical_of_pam_bounded_box`), and a concrete
   non-degenerate domain witness `exists_nontrivial_pam_convergent_witness` at `v = 3`.

## Formalization Notes

None (minor typographical note: `ex_article.tex:776` drops the subscript `_v` on `*` in
`G(x, y, c)`, though `ex_article.tex:769, 784` explicitly equate `(obj)`/`(obj2)` to
`(2)`/`(33)`; similarly `ex_article.tex:809-810` omits uniform-over-`k` phrasing on `a, b` in
Lemma `\ref{lem1}`).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2305_07837

/-! ### Vectorization Bijections and Euclidean Block Structure -/

section Vectorization

/-- Linear index bijection `𝕀_{[I₁, I₂, I₃]}` from Appendix D. -/
def tensor3FlattenEquiv (I₁ I₂ I₃ : ℕ) : (Fin I₁ × Fin I₂ × Fin I₃) ≃ Fin (I₁ * (I₂ * I₃)) :=
  ((Equiv.refl (Fin I₁)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Vectorization operator `𝕍_{[I₁, I₂, I₃]}` from Appendix D. -/
def tensor3Vec {I₁ I₂ I₃ : ℕ} (A : RealTensor3 I₁ I₂ I₃) : Fin (I₁ * (I₂ * I₃)) → ℝ :=
  fun idx ↦ let t := (tensor3FlattenEquiv I₁ I₂ I₃).symm idx; A t.1 t.2.1 t.2.2

/-- Inverse tensorization operator `𝕍_{[I₁, I₂, I₃]}⁻¹` from Appendix D. -/
def vecTensor3 {I₁ I₂ I₃ : ℕ} (v : Fin (I₁ * (I₂ * I₃)) → ℝ) : RealTensor3 I₁ I₂ I₃ :=
  fun i j k ↦ v (tensor3FlattenEquiv I₁ I₂ I₃ (i, j, k))

/-- Definitional formula for `tensor3Vec`. -/
theorem tensor3Vec_def {I₁ I₂ I₃ : ℕ} (A : RealTensor3 I₁ I₂ I₃) :
    tensor3Vec A = fun idx ↦
      let t := (tensor3FlattenEquiv I₁ I₂ I₃).symm idx
      A t.1 t.2.1 t.2.2 := rfl

/-- Definitional formula for `vecTensor3`. -/
theorem vecTensor3_def {I₁ I₂ I₃ : ℕ} (v : Fin (I₁ * (I₂ * I₃)) → ℝ) :
    vecTensor3 v = fun i j k ↦ v (tensor3FlattenEquiv I₁ I₂ I₃ (i, j, k)) := rfl

/-- Pointwise evaluation of `vecTensor3`. -/
@[simp, grind =] theorem vecTensor3_apply {I₁ I₂ I₃ : ℕ} (v : Fin (I₁ * (I₂ * I₃)) → ℝ)
    (i : Fin I₁) (j : Fin I₂) (k : Fin I₃) :
    vecTensor3 v i j k = v (tensor3FlattenEquiv I₁ I₂ I₃ (i, j, k)) := rfl

/-- Left inverse `vecTensor3 (tensor3Vec A) = A`. -/
@[simp] theorem vecTensor3_tensor3Vec {I₁ I₂ I₃ : ℕ} (A : RealTensor3 I₁ I₂ I₃) :
    vecTensor3 (tensor3Vec A) = A := by ext i j k; simp [tensor3Vec_def]

/-- Right inverse `tensor3Vec (vecTensor3 v) = v`. -/
@[simp] theorem tensor3Vec_vecTensor3 {I₁ I₂ I₃ : ℕ} (v : Fin (I₁ * (I₂ * I₃)) → ℝ) :
    tensor3Vec (vecTensor3 v) = v := by ext idx; simp [tensor3Vec_def]

/-- Linearity of `vecTensor3` under subtraction. -/
@[simp] theorem vecTensor3_sub {I₁ I₂ I₃ : ℕ} (u v : Fin (I₁ * (I₂ * I₃)) → ℝ) :
    vecTensor3 (u - v) = vecTensor3 u - vecTensor3 v := rfl

/-- `tensor3Inner` in vectorized coordinates equals the Euclidean dot product. -/
theorem tensor3Inner_vecTensor3 {I₁ I₂ I₃ : ℕ} (u v : Fin (I₁ * (I₂ * I₃)) → ℝ) :
    tensor3Inner (vecTensor3 u) (vecTensor3 v) = ∑ idx, u idx * v idx := by
  rw [tensor3Inner_def]
  have hprod : ∑ i : Fin I₁, ∑ j : Fin I₂, ∑ k : Fin I₃,
      vecTensor3 u i j k * vecTensor3 v i j k =
      ∑ t : Fin I₁ × Fin I₂ × Fin I₃,
        u (tensor3FlattenEquiv I₁ I₂ I₃ t) * v (tensor3FlattenEquiv I₁ I₂ I₃ t) := by
    simp_rw [← Fintype.sum_prod_type']; rfl
  rw [hprod]
  exact Equiv.sum_comp (tensor3FlattenEquiv I₁ I₂ I₃) (fun idx ↦ u idx * v idx)

/-- `tensor3FrobSq` in vectorized coordinates equals the Euclidean norm squared. -/
theorem tensor3FrobSq_vecTensor3 {I₁ I₂ I₃ : ℕ} (u : Fin (I₁ * (I₂ * I₃)) → ℝ) :
    tensor3FrobSq (vecTensor3 u) = ∑ idx, (u idx) ^ 2 := by
  rw [tensor3FrobSq_eq_tensorInner_self, tensor3Inner_vecTensor3]
  simp_rw [sq]

/-- Total Euclidean state dimension `d = d₁ + d₂ + d₃ = m q p + q n p + m n p`. -/
def pamStateDim (m q n p : ℕ) : ℕ :=
  m * (q * p) + q * (n * p) + m * (n * p)

/-- Extract the `x ∈ ℝ^{d₁}` block from `u ∈ EuclideanSpace ℝ (Fin (pamStateDim m q n p))`. -/
def pamBlockX {m q n p : ℕ} (u : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
    Fin (m * (q * p)) → ℝ :=
  fun i ↦ u (Fin.castAdd (m * (n * p)) (Fin.castAdd (q * (n * p)) i))

/-- Extract the `y ∈ ℝ^{d₂}` block from `u ∈ EuclideanSpace ℝ (Fin (pamStateDim m q n p))`. -/
def pamBlockY {m q n p : ℕ} (u : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
    Fin (q * (n * p)) → ℝ :=
  fun j ↦ u (Fin.castAdd (m * (n * p)) (Fin.natAdd (m * (q * p)) j))

/-- Extract the `c ∈ ℝ^{d₃}` block from `u ∈ EuclideanSpace ℝ (Fin (pamStateDim m q n p))`. -/
def pamBlockC {m q n p : ℕ} (u : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
    Fin (m * (n * p)) → ℝ :=
  fun k ↦ u (Fin.natAdd (m * (q * p) + q * (n * p)) k)

/-- Assemble `(x, y, c)` into `EuclideanSpace ℝ (Fin (pamStateDim m q n p))`. -/
def pamAssemble {m q n p : ℕ} (x : Fin (m * (q * p)) → ℝ)
    (y : Fin (q * (n * p)) → ℝ) (c : Fin (m * (n * p)) → ℝ) :
    EuclideanSpace ℝ (Fin (pamStateDim m q n p)) :=
  WithLp.toLp 2 (Fin.append (Fin.append x y) c)

private lemma append3_ext {a b c : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) (z : Fin c → ℝ)
    (u : Fin (a + b + c) → ℝ)
    (hx : ∀ i, x i = u (Fin.castAdd c (Fin.castAdd b i)))
    (hy : ∀ j, y j = u (Fin.castAdd c (Fin.natAdd a j)))
    (hz : ∀ k, z k = u (Fin.natAdd (a + b) k)) :
    Fin.append (Fin.append x y) z = u := by
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) idx
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · simp [Fin.append_left, hx]
    · simp [Fin.append_left, Fin.append_right, hy]
  · simp [Fin.append_right, hz]

@[simp] theorem pamBlockX_pamAssemble {m q n p : ℕ} (x : Fin (m * (q * p)) → ℝ)
    (y : Fin (q * (n * p)) → ℝ) (c : Fin (m * (n * p)) → ℝ) :
    pamBlockX (pamAssemble x y c) = x := by
  ext i; simp [pamBlockX, pamAssemble, Fin.append_left]

@[simp] theorem pamBlockY_pamAssemble {m q n p : ℕ} (x : Fin (m * (q * p)) → ℝ)
    (y : Fin (q * (n * p)) → ℝ) (c : Fin (m * (n * p)) → ℝ) :
    pamBlockY (pamAssemble x y c) = y := by
  ext j; simp [pamBlockY, pamAssemble, Fin.append_left, Fin.append_right]

@[simp] theorem pamBlockC_pamAssemble {m q n p : ℕ} (x : Fin (m * (q * p)) → ℝ)
    (y : Fin (q * (n * p)) → ℝ) (c : Fin (m * (n * p)) → ℝ) :
    pamBlockC (pamAssemble x y c) = c := by
  ext k; simp [pamBlockC, pamAssemble, Fin.append_right]

@[simp] theorem pamAssemble_pamBlock {m q n p : ℕ}
    (u : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
    pamAssemble (pamBlockX u) (pamBlockY u) (pamBlockC u) = u := by
  ext idx
  exact congrFun (append3_ext _ _ _ u.ofLp (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)) idx

/-- Decomposition of Euclidean norm squared `‖u - w‖ ^ 2` into the three Frobenius norm squares
of the tensor blocks. -/
theorem norm_sq_pamState_eq {m q n p : ℕ}
    (u w : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
    ‖u - w‖ ^ 2 =
      tensor3FrobSq (vecTensor3 (pamBlockX u) - vecTensor3 (pamBlockX w)) +
        tensor3FrobSq (vecTensor3 (pamBlockY u) - vecTensor3 (pamBlockY w)) +
        tensor3FrobSq (vecTensor3 (pamBlockC u) - vecTensor3 (pamBlockC w)) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  change ∑ idx : Fin (m * (q * p) + q * (n * p) + m * (n * p)), (u idx - w idx) ^ 2 = _
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [← vecTensor3_sub, tensor3FrobSq_vecTensor3, Pi.sub_apply, pamBlockX, pamBlockY,
    pamBlockC]

/-- Continuous linear equivalence between `(Fin (pamStateDim m q n p) → ℝ)` and
`EuclideanSpace ℝ (Fin (pamStateDim m q n p))`. -/
def pamStateLinearEquiv (m q n p : ℕ) :
    (Fin (pamStateDim m q n p) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (pamStateDim m q n p)) where
  toFun z := WithLp.toLp 2 z
  invFun u := u.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (WithLp.linearEquiv 2 ℝ (Fin (pamStateDim m q n p) → ℝ)).symm.continuous_of_finiteDimensional
  continuous_invFun :=
    (WithLp.linearEquiv 2 ℝ (Fin (pamStateDim m q n p) → ℝ)).continuous_of_finiteDimensional

end Vectorization

/-! ### Vectorized Objective `(obj)` and Feasible Sets `\tilde{S}`, `\hat{S}` -/

section VectorizedObjective

/-- Smooth data-fidelity term `G(x, y, c) = (1/2) ‖𝕍₁⁻¹(x) *_v 𝕍₂⁻¹(y) - 𝕍₃⁻¹(c)‖_F²` in
`(obj)` (resolving the `ex_article.tex:776` missing-`_v` typo per `(2)`/`(33)`). -/
noncomputable def tildeG (v m q n p : ℕ) (x : Fin (m * (q * p)) → ℝ)
    (y : Fin (q * (n * p)) → ℝ) (c : Fin (m * (n * p)) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * tensor3FrobSq (varTProd v (vecTensor3 x) (vecTensor3 y) - vecTensor3 c)

/-- Definitional formula for `tildeG`. -/
theorem tildeG_def (v m q n p : ℕ) (x : Fin (m * (q * p)) → ℝ)
    (y : Fin (q * (n * p)) → ℝ) (c : Fin (m * (n * p)) → ℝ) :
    tildeG v m q n p x y c =
      (1 / 2 : ℝ) * tensor3FrobSq (varTProd v (vecTensor3 x) (vecTensor3 y) - vecTensor3 c) :=
  rfl

/-- Nonsmooth TV term `H(c) = α₁ ‖D₁ *_v 𝕍₃⁻¹(c)‖_{l₁} + α₂ ‖𝕍₃⁻¹(c) *_v D₂‖_{l₁}` in `(obj)`. -/
noncomputable def tildeH (v : ℕ) (α₁ α₂ : ℝ) {m n p : ℕ} (c : Fin (m * (n * p)) → ℝ) : ℝ :=
  α₁ * tensor3L1Norm (varTProd v (diffTensorLeft m p) (vecTensor3 c)) +
    α₂ * tensor3L1Norm (varTProd v (vecTensor3 c) (diffTensorRight n p))

/-- Definitional formula for `tildeH`. -/
theorem tildeH_def (v : ℕ) (α₁ α₂ : ℝ) {m n p : ℕ} (c : Fin (m * (n * p)) → ℝ) :
    tildeH v α₁ α₂ c =
      α₁ * tensor3L1Norm (varTProd v (diffTensorLeft m p) (vecTensor3 c)) +
        α₂ * tensor3L1Norm (varTProd v (vecTensor3 c) (diffTensorRight n p)) := rfl

/-- Observation-consistent feasible set `{c | (𝕍₃⁻¹ c)_Ω = G_Ω}` matching `(eq:2)`. -/
def tildeFeasibleSet {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) : Set (Fin (m * (n * p)) → ℝ) :=
  {c | IsTCTFFeasible Ω G (vecTensor3 c)}

/-- Box-constrained observation feasible set `\tilde{S}` from Appendix D (`w(i) = G(i)` on `Ω`,
`w(i) ∈ [0, 1]` outside `Ω`). -/
def tildeFeasibleSetBox {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) : Set (Fin (m * (n * p)) → ℝ) :=
  {c | IsTCTFFeasible Ω G (vecTensor3 c) ∧
    ∀ i j k, (i, j, k) ∉ Ω → 0 ≤ vecTensor3 c i j k ∧ vecTensor3 c i j k ≤ 1}

/-- Full-state feasible set `\hat{S} = ℝ^{d₁} × ℝ^{d₂} × tildeFeasibleSet Ω G`. -/
def hatFeasibleSet {m q n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) : Set (EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :=
  {u | pamBlockC u ∈ tildeFeasibleSet Ω G}

/-- Full-state box-constrained feasible set `\hat{S}` from Appendix D. -/
def hatFeasibleSetBox {m q n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) : Set (EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :=
  {u | pamBlockC u ∈ tildeFeasibleSetBox Ω G}

/-- Vectorized objective `\tilde{F}(u) = G(x, y, c) + H(c) + charIndicator S_c c` parameterized
by a feasible `c`-set `S_c`. -/
noncomputable def tildeObjWith {m q n p : ℕ} (S_c : Set (Fin (m * (n * p)) → ℝ))
    (v : ℕ) (α₁ α₂ : ℝ) (u : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) : EReal :=
  ((tildeG v m q n p (pamBlockX u) (pamBlockY u) (pamBlockC u) +
      tildeH v α₁ α₂ (pamBlockC u) : ℝ) : EReal) +
    VariationalAnalysis.charIndicator S_c (pamBlockC u)

/-- Vectorized objective `\tilde{F}` with observation constraint `(eq:2)`. -/
noncomputable def tildeObj {m q n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) (v : ℕ) (α₁ α₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) : EReal :=
  tildeObjWith (tildeFeasibleSet Ω G) v α₁ α₂ u

/-- Vectorized objective `\tilde{F}` with observation and `[0, 1]` box constraint (Appendix D). -/
noncomputable def tildeObjBox {m q n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) (v : ℕ) (α₁ α₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) : EReal :=
  tildeObjWith (tildeFeasibleSetBox Ω G) v α₁ α₂ u

/-- Exact equivalence between `tildeObj` and `vtctfTVObj` for any `v : ℕ`. -/
theorem tildeObj_eq_vtctfTVObj {m q n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) (v : ℕ) (α₁ α₂ : ℝ)
    (X : RealTensor3 m q p) (Y : RealTensor3 q n p) (C : RealTensor3 m n p) :
    tildeObj Ω G v α₁ α₂ (pamAssemble (tensor3Vec X) (tensor3Vec Y) (tensor3Vec C)) =
      vtctfTVObj v α₁ α₂ Ω G X Y C := by
  classical
  simp only [tildeObj, tildeObjWith, pamBlockX_pamAssemble, pamBlockY_pamAssemble,
    pamBlockC_pamAssemble, tildeG_def, tildeH_def, vecTensor3_tensor3Vec,
    vtctfTVObj_def, vtctfTVSmooth_def, EReal.coe_add, add_assoc]
  congr 2
  by_cases hfeas : IsTCTFFeasible Ω G C
  · have hmem : tensor3Vec C ∈ tildeFeasibleSet Ω G := by
      simp only [tildeFeasibleSet, Set.mem_ofPred_eq, vecTensor3_tensor3Vec]; exact hfeas
    rw [VariationalAnalysis.charIndicator_of_mem hmem, obsIndicator_eq_zero_of_isTCTFFeasible hfeas]
  · have hnot : tensor3Vec C ∉ tildeFeasibleSet Ω G := by
      simp only [tildeFeasibleSet, Set.mem_ofPred_eq, vecTensor3_tensor3Vec]; exact hfeas
    rw [VariationalAnalysis.charIndicator_of_notMem hnot,
      obsIndicator_eq_top_of_not_isTCTFFeasible hfeas]

/-- Closedness of `tildeFeasibleSet Ω G`. -/
theorem isClosed_tildeFeasibleSet {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) : IsClosed (tildeFeasibleSet Ω G) := by
  classical
  have heq : tildeFeasibleSet Ω G =
      ⋂ idx : Fin m × Fin n × Fin p,
        if idx ∈ Ω then {c | vecTensor3 c idx.1 idx.2.1 idx.2.2 = G idx.1 idx.2.1 idx.2.2}
        else Set.univ := by
    ext c; simp only [tildeFeasibleSet, isTCTFFeasible_iff, Set.mem_iInter, Prod.forall]
    refine ⟨fun h i j k ↦ ?_, fun h i j k hmem ↦ ?_⟩
    · split_ifs with hm; exacts [h i j k hm, trivial]
    · have hk := h i j k; simp only [hmem, ↓reduceIte] at hk; exact hk
  rw [heq]
  refine isClosed_iInter fun idx ↦ ?_
  split_ifs
  · exact isClosed_eq (continuous_apply _) continuous_const
  · exact isClosed_univ

/-- Closedness of the box-constrained feasible set `tildeFeasibleSetBox Ω G` (`\tilde{S}`). -/
theorem isClosed_tildeFeasibleSetBox {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) : IsClosed (tildeFeasibleSetBox Ω G) := by
  classical
  have heq : tildeFeasibleSetBox Ω G = tildeFeasibleSet Ω G ∩
      ⋂ idx : Fin m × Fin n × Fin p,
        if idx ∉ Ω then {c | 0 ≤ vecTensor3 c idx.1 idx.2.1 idx.2.2 ∧
          vecTensor3 c idx.1 idx.2.1 idx.2.2 ≤ 1} else Set.univ := by
    ext c; simp only [tildeFeasibleSetBox, tildeFeasibleSet, Set.mem_inter_iff, Set.mem_iInter,
      Prod.forall]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j k ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j k hnot ↦ ?_⟩⟩
    · split_ifs with hn; exacts [trivial, h2 i j k hn]
    · have hk := h2 i j k; simp only [hnot, not_false_eq_true, ↓reduceIte] at hk; exact hk
  rw [heq]
  refine (isClosed_tildeFeasibleSet Ω G).inter (isClosed_iInter fun idx ↦ ?_)
  by_cases h : idx ∉ Ω
  · simp only [h, not_false_eq_true, ↓reduceIte]
    exact (isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_le (continuous_apply _) continuous_const)
  · simp only [h, ↓reduceIte]; exact isClosed_univ

/-- Semialgebraicity of `tildeFeasibleSet Ω G`. -/
theorem isSemialgebraic_tildeFeasibleSet {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) : TauCeti.IsSemialgebraic (tildeFeasibleSet Ω G) := by
  classical
  have heq : tildeFeasibleSet Ω G =
      ⋂ idx : Fin m × Fin n × Fin p,
        if idx ∈ Ω then {c | MvPolynomial.eval c
          (MvPolynomial.X (tensor3FlattenEquiv m n p idx) -
            MvPolynomial.C (G idx.1 idx.2.1 idx.2.2)) = 0}
        else Set.univ := by
    ext c
    simp only [tildeFeasibleSet, isTCTFFeasible_iff, Set.mem_iInter, Prod.forall,
      Set.mem_ofPred_eq, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero,
      vecTensor3_apply]
    refine ⟨fun h i j k ↦ ?_, fun h i j k hmem ↦ ?_⟩
    · split_ifs with hm; exacts [h i j k hm, trivial]
    · have hk := h i j k; simp only [hmem, ↓reduceIte] at hk; exact hk
  rw [heq]
  refine TauCeti.IsSemialgebraic.iInter fun idx ↦ ?_
  by_cases h : idx ∈ Ω
  · simp only [h, ↓reduceIte]; exact TauCeti.isSemialgebraic_eval_eq_zero _
  · simp only [h, ↓reduceIte]; exact TauCeti.isSemialgebraic_univ

/-- Semialgebraicity of `\tilde{S} = tildeFeasibleSetBox Ω G` (Appendix D). -/
theorem isSemialgebraic_tildeFeasibleSetBox {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) : TauCeti.IsSemialgebraic (tildeFeasibleSetBox Ω G) := by
  classical
  have heq : tildeFeasibleSetBox Ω G = tildeFeasibleSet Ω G ∩
      ⋂ idx : Fin m × Fin n × Fin p,
        if idx ∉ Ω then
          {c | 0 ≤ MvPolynomial.eval c (MvPolynomial.X (tensor3FlattenEquiv m n p idx))} ∩
            {c | MvPolynomial.eval c (MvPolynomial.X (tensor3FlattenEquiv m n p idx) - 1) ≤ 0}
        else Set.univ := by
    ext c
    simp only [tildeFeasibleSetBox, tildeFeasibleSet, Set.mem_inter_iff, Set.mem_iInter,
      Prod.forall, Set.mem_ofPred_eq, MvPolynomial.eval_X, map_sub, map_one, sub_nonpos,
      vecTensor3_apply]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j k ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j k hnot ↦ ?_⟩⟩
    · split_ifs with hn; exacts [trivial, h2 i j k hn]
    · have hk := h2 i j k; simp only [hnot, not_false_eq_true, ↓reduceIte] at hk; exact hk
  rw [heq]
  refine (isSemialgebraic_tildeFeasibleSet Ω G).inter (TauCeti.IsSemialgebraic.iInter fun idx ↦ ?_)
  by_cases h : idx ∉ Ω
  · simp only [h, not_false_eq_true, ↓reduceIte]
    exact (TauCeti.isSemialgebraic_eval_nonneg _).inter (TauCeti.isSemialgebraic_eval_nonpos _)
  · simp only [h, ↓reduceIte]; exact TauCeti.isSemialgebraic_univ

end VectorizedObjective

/-! ### Lemma 2: Semialgebraicity and Kurdyka–Łojasiewicz Property of `\tilde{F}` -/

section Lemma2SemialgebraicKL

private def pamIdxX {m q n p : ℕ} (i : Fin (m * (q * p))) : Fin (pamStateDim m q n p) :=
  Fin.cast rfl (Fin.castAdd (m * (n * p)) (Fin.castAdd (q * (n * p)) i))

private def pamIdxY {m q n p : ℕ} (j : Fin (q * (n * p))) : Fin (pamStateDim m q n p) :=
  Fin.cast rfl (Fin.castAdd (m * (n * p)) (Fin.natAdd (m * (q * p)) j))

private def pamIdxC {m q n p : ℕ} (k : Fin (m * (n * p))) : Fin (pamStateDim m q n p) :=
  Fin.cast rfl (Fin.natAdd (m * (q * p) + q * (n * p)) k)

private noncomputable def tildeGPoly (v m q n p : ℕ) :
    MvPolynomial (Fin (pamStateDim m q n p)) ℝ :=
  MvPolynomial.C (1 / 2 : ℝ) *
    ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p,
      ((∑ r : Fin q, ∑ a : Fin p, ∑ b : Fin p,
          if 0 < v ∧ (a.1 + b.1) % v = k.1 % v then
            MvPolynomial.X (pamIdxX (tensor3FlattenEquiv m q p (i, r, a))) *
            MvPolynomial.X (pamIdxY (tensor3FlattenEquiv q n p (r, j, b)))
          else 0) -
        MvPolynomial.X (pamIdxC (tensor3FlattenEquiv m n p (i, j, k)))) ^ 2

private lemma eval_sub_sum_ite {d q p : ℕ} (z : Fin d → ℝ)
    (f1 f2 : Fin q → Fin p → Fin p → Fin d) (g : Fin d)
    (P : Fin q → Fin p → Fin p → Prop) [∀ r a b, Decidable (P r a b)] :
    MvPolynomial.eval z
      ((∑ r : Fin q, ∑ a : Fin p, ∑ b : Fin p,
          if P r a b then MvPolynomial.X (f1 r a b) * MvPolynomial.X (f2 r a b) else 0) -
        MvPolynomial.X g) =
      (∑ r : Fin q, ∑ a : Fin p, ∑ b : Fin p,
        if P r a b then z (f1 r a b) * z (f2 r a b) else 0) - z g := by
  rw [map_sub, MvPolynomial.eval_X]
  congr 1
  simp only [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> simp [MvPolynomial.eval_X]

private lemma eval_tildeGPoly (v m q n p : ℕ) (z : Fin (pamStateDim m q n p) → ℝ) :
    MvPolynomial.eval z (tildeGPoly v m q n p) =
      tildeG v m q n p (pamBlockX (pamStateLinearEquiv m q n p z))
        (pamBlockY (pamStateLinearEquiv m q n p z))
        (pamBlockC (pamStateLinearEquiv m q n p z)) := by
  simp only [tildeGPoly, tildeG_def, varTProd_apply, varVecProd_apply,
    tensor3FrobSq_def, vecTensor3_apply, Pi.sub_apply, map_mul, MvPolynomial.eval_C, map_sum,
    map_pow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_sub_sum_ite]
  simp [pamBlockX, pamBlockY, pamBlockC, pamIdxX, pamIdxY, pamIdxC]
  rfl

private lemma isSemialgebraicEReal_abs_fin1 (α : ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal (fun t : Fin 1 → ℝ ↦ ((α * |t 0| : ℝ) : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  convert ((TauCeti.isSemialgebraic_eval_nonneg (MvPolynomial.X (0 : Fin 2))).inter
      (TauCeti.isSemialgebraic_eval_eq_zero
        (MvPolynomial.C α * MvPolynomial.X 0 - MvPolynomial.X 1))).union
    ((TauCeti.isSemialgebraic_eval_neg (MvPolynomial.X (0 : Fin 2))).inter
      (TauCeti.isSemialgebraic_eval_eq_zero
        (MvPolynomial.C (-α) * MvPolynomial.X 0 - MvPolynomial.X 1))) using 1
  ext z
  simp only [Set.mem_ofPred_eq, EReal.coe_eq_coe_iff, Set.mem_union, Set.mem_inter_iff,
    MvPolynomial.eval_X, map_sub, map_mul, MvPolynomial.eval_C, sub_eq_zero]
  change α * |z 0| = z 1 ↔ _
  rcases le_or_gt 0 (z 0) with h0 | h0
  · simp [h0, abs_of_nonneg h0, not_lt.2 h0]
  · simp [h0, abs_of_neg h0, not_le.2 h0]

private lemma isSemialgebraicEReal_abs_linear {d : ℕ} (α : ℝ)
    (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal (fun z : Fin d → ℝ ↦ ((α * |ℓ z| : ℝ) : EReal)) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun z ↦ ![ℓ z]
      map_add' := fun a b ↦ by ext i; fin_cases i; simp
      map_smul' := fun r a ↦ by ext i; fin_cases i; simp }
  exact VariationalAnalysis.isSemialgebraicEReal_comp_linearMap
    (isSemialgebraicEReal_abs_fin1 α) L

private lemma isSemialgebraicEReal_sum_abs_linear {d : ℕ} {ι : Type*} (s : Finset ι)
    (α : ℝ) (ℓ : ι → (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun z : Fin d → ℝ ↦ ((α * ∑ idx ∈ s, |ℓ idx z| : ℝ) : EReal)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using VariationalAnalysis.isSemialgebraicEReal_const 0
  | insert a s ha ih =>
    have hfun : (fun z : Fin d → ℝ ↦ ((α * ∑ idx ∈ insert a s, |ℓ idx z| : ℝ) : EReal)) =
        fun z ↦ ((α * |ℓ a z| : ℝ) : EReal) +
          ((α * ∑ idx ∈ s, |ℓ idx z| : ℝ) : EReal) := by
      ext z; rw [Finset.sum_insert ha, mul_add, EReal.coe_add]
    rw [hfun]
    exact VariationalAnalysis.isSemialgebraicEReal_add (isSemialgebraicEReal_abs_linear α (ℓ a)) ih

private def diffLeftCoordLinear (v m n p : ℕ) (idx : Fin m × Fin n × Fin p) :
    (Fin (m * (n * p)) → ℝ) →ₗ[ℝ] ℝ where
  toFun c := varTProd v (diffTensorLeft m p) (vecTensor3 c) idx.1 idx.2.1 idx.2.2
  map_add' a b := by
    change varTProd v (diffTensorLeft m p) (vecTensor3 a + vecTensor3 b) idx.1 idx.2.1 idx.2.2 = _
    rw [varTProd_add_right]; rfl
  map_smul' r a := by
    change varTProd v (diffTensorLeft m p) (r • vecTensor3 a) idx.1 idx.2.1 idx.2.2 = _
    rw [varTProd_smul_right]; rfl

private def diffRightCoordLinear (v m n p : ℕ) (idx : Fin m × Fin n × Fin p) :
    (Fin (m * (n * p)) → ℝ) →ₗ[ℝ] ℝ where
  toFun c := varTProd v (vecTensor3 c) (diffTensorRight n p) idx.1 idx.2.1 idx.2.2
  map_add' a b := by
    change varTProd v (vecTensor3 a + vecTensor3 b) (diffTensorRight n p) idx.1 idx.2.1 idx.2.2 = _
    rw [varTProd_add_left]; rfl
  map_smul' r a := by
    change varTProd v (r • vecTensor3 a) (diffTensorRight n p) idx.1 idx.2.1 idx.2.2 = _
    rw [varTProd_smul_left]; rfl

private def blockCLinear (m q n p : ℕ) :
    (Fin (pamStateDim m q n p) → ℝ) →ₗ[ℝ] (Fin (m * (n * p)) → ℝ) where
  toFun z k := z (Fin.natAdd (m * (q * p) + q * (n * p)) k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Lemma 2 (semialgebraicity)**: for any semialgebraic feasible set `S_c`, the pullback of
`tildeObjWith S_c v α₁ α₂` to `Fin (pamStateDim m q n p) → ℝ` is `IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_tildeObjWith {m q n p : ℕ}
    {S_c : Set (Fin (m * (n * p)) → ℝ)} (hS : TauCeti.IsSemialgebraic S_c)
    (v : ℕ) (α₁ α₂ : ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (tildeObjWith S_c v α₁ α₂ ∘ pamStateLinearEquiv m q n p) := by
  have hG : VariationalAnalysis.IsSemialgebraicEReal
      (fun z : Fin (pamStateDim m q n p) → ℝ ↦
        (tildeG v m q n p (pamBlockX (pamStateLinearEquiv m q n p z))
          (pamBlockY (pamStateLinearEquiv m q n p z))
          (pamBlockC (pamStateLinearEquiv m q n p z)) : EReal)) := by
    convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial (tildeGPoly v m q n p) using 1
    ext z; rw [eval_tildeGPoly]
  have hH1 : VariationalAnalysis.IsSemialgebraicEReal
      (fun z : Fin (pamStateDim m q n p) → ℝ ↦
        ((α₁ * tensor3L1Norm (varTProd v (diffTensorLeft m p)
          (vecTensor3 (pamBlockC (pamStateLinearEquiv m q n p z)))) : ℝ) : EReal)) := by
    convert isSemialgebraicEReal_sum_abs_linear Finset.univ α₁
      (fun idx ↦ (diffLeftCoordLinear v m n p idx).comp (blockCLinear m q n p)) using 1
    ext z; simp only [tensor3L1Norm_def, LinearMap.comp_apply, diffLeftCoordLinear,
      blockCLinear, pamStateLinearEquiv]
    simp_rw [← Fintype.sum_prod_type']; rfl
  have hH2 : VariationalAnalysis.IsSemialgebraicEReal
      (fun z : Fin (pamStateDim m q n p) → ℝ ↦
        ((α₂ * tensor3L1Norm (varTProd v
          (vecTensor3 (pamBlockC (pamStateLinearEquiv m q n p z)))
          (diffTensorRight n p)) : ℝ) : EReal)) := by
    convert isSemialgebraicEReal_sum_abs_linear Finset.univ α₂
      (fun idx ↦ (diffRightCoordLinear v m n p idx).comp (blockCLinear m q n p)) using 1
    ext z; simp only [tensor3L1Norm_def, LinearMap.comp_apply, diffRightCoordLinear,
      blockCLinear, pamStateLinearEquiv]
    simp_rw [← Fintype.sum_prod_type']; rfl
  have hPhi : VariationalAnalysis.IsSemialgebraicEReal
      (fun z : Fin (pamStateDim m q n p) → ℝ ↦
        VariationalAnalysis.charIndicator S_c (pamBlockC (pamStateLinearEquiv m q n p z))) :=
    VariationalAnalysis.isSemialgebraicEReal_comp_linearMap
      (VariationalAnalysis.isSemialgebraicEReal_charIndicator hS) (blockCLinear m q n p)
  have hsum := VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_add hG
      (VariationalAnalysis.isSemialgebraicEReal_add hH1 hH2)) hPhi
  convert hsum using 1
  ext z; simp [Function.comp_apply, tildeObjWith, tildeH_def, EReal.coe_add, add_assoc]

/-- **Lemma 2 (local KL property)**: at every feasible point `pamBlockC u ∈ S_c` of a
semialgebraic feasible set `S_c`, `tildeObjWith S_c v α₁ α₂` satisfies `HasLocalSubdiffKLAt`. -/
theorem hasLocalSubdiffKLAt_tildeObjWith {m q n p : ℕ}
    {S_c : Set (Fin (m * (n * p)) → ℝ)} (hS : TauCeti.IsSemialgebraic S_c)
    (v : ℕ) (α₁ α₂ : ℝ) {u : EuclideanSpace ℝ (Fin (pamStateDim m q n p))}
    (hu : pamBlockC u ∈ S_c) :
    VariationalAnalysis.HasLocalSubdiffKLAt (tildeObjWith S_c v α₁ α₂) u := by
  let e := pamStateLinearEquiv m q n p
  have htop : tildeObjWith S_c v α₁ α₂ (e (e.symm u)) ≠ ⊤ := by
    simp only [e, ContinuousLinearEquiv.apply_symm_apply, tildeObjWith,
      VariationalAnalysis.charIndicator_of_mem hu, add_zero]
    exact EReal.coe_ne_top _
  have hkl_coord := VariationalAnalysis.hasLocalSubdiffKLAt_of_isSemialgebraicEReal
    (isSemialgebraicEReal_tildeObjWith hS v α₁ α₂) htop
  have hkl := (VariationalAnalysis.hasLocalSubdiffKLAt_comp_continuousLinearEquiv e).1 hkl_coord
  simpa [e] using hkl

/-- **Lemma 2** for `(eq:2)` (`tildeObj` on `hatFeasibleSet Ω G`). -/
theorem hasLocalSubdiffKLAt_tildeObj {m q n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) (v : ℕ) (α₁ α₂ : ℝ)
    {u : EuclideanSpace ℝ (Fin (pamStateDim m q n p))} (hu : u ∈ hatFeasibleSet Ω G) :
    VariationalAnalysis.HasLocalSubdiffKLAt (tildeObj Ω G v α₁ α₂) u :=
  hasLocalSubdiffKLAt_tildeObjWith (isSemialgebraic_tildeFeasibleSet Ω G) v α₁ α₂ hu

/-- **Lemma 2** verbatim for Appendix D (`tildeObjBox` on `\hat{S} = hatFeasibleSetBox Ω G`). -/
theorem hasLocalSubdiffKLAt_tildeObjBox {m q n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) (v : ℕ) (α₁ α₂ : ℝ)
    {u : EuclideanSpace ℝ (Fin (pamStateDim m q n p))} (hu : u ∈ hatFeasibleSetBox Ω G) :
    VariationalAnalysis.HasLocalSubdiffKLAt (tildeObjBox Ω G v α₁ α₂) u :=
  hasLocalSubdiffKLAt_tildeObjWith (isSemialgebraic_tildeFeasibleSetBox Ω G) v α₁ α₂ hu

end Lemma2SemialgebraicKL

/-! ### Theorem 3 (Appendix D): Global Convergence of the PAM Sequence -/

section PAMConvergence

/-- One proximal alternating minimization step `(obj2)` for `tildeObjWith S_c v α₁ α₂` with
proximal weights `ρ₁, ρ₂, ρ₃`. -/
def IsPAMStepWith {m q n p : ℕ} (S_c : Set (Fin (m * (n * p)) → ℝ))
    (v : ℕ) (α₁ α₂ ρ₁ ρ₂ ρ₃ : ℝ)
    (uk uk1 : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) : Prop :=
  (∀ x : Fin (m * (q * p)) → ℝ,
    tildeObjWith S_c v α₁ α₂ (pamAssemble (pamBlockX uk1) (pamBlockY uk) (pamBlockC uk)) +
      (((ρ₁ / 2 : ℝ) * ∑ i, (pamBlockX uk1 i - pamBlockX uk i) ^ 2 : ℝ) : EReal) ≤
    tildeObjWith S_c v α₁ α₂ (pamAssemble x (pamBlockY uk) (pamBlockC uk)) +
      (((ρ₁ / 2 : ℝ) * ∑ i, (x i - pamBlockX uk i) ^ 2 : ℝ) : EReal)) ∧
  (∀ y : Fin (q * (n * p)) → ℝ,
    tildeObjWith S_c v α₁ α₂ (pamAssemble (pamBlockX uk1) (pamBlockY uk1) (pamBlockC uk)) +
      (((ρ₂ / 2 : ℝ) * ∑ j, (pamBlockY uk1 j - pamBlockY uk j) ^ 2 : ℝ) : EReal) ≤
    tildeObjWith S_c v α₁ α₂ (pamAssemble (pamBlockX uk1) y (pamBlockC uk)) +
      (((ρ₂ / 2 : ℝ) * ∑ j, (y j - pamBlockY uk j) ^ 2 : ℝ) : EReal)) ∧
  (∀ c : Fin (m * (n * p)) → ℝ,
    tildeObjWith S_c v α₁ α₂ (pamAssemble (pamBlockX uk1) (pamBlockY uk1) (pamBlockC uk1)) +
      (((ρ₃ / 2 : ℝ) * ∑ l, (pamBlockC uk1 l - pamBlockC uk l) ^ 2 : ℝ) : EReal) ≤
    tildeObjWith S_c v α₁ α₂ (pamAssemble (pamBlockX uk1) (pamBlockY uk1) c) +
      (((ρ₃ / 2 : ℝ) * ∑ l, (c l - pamBlockC uk l) ^ 2 : ℝ) : EReal))

/-- PAM step `(obj2)` for `tildeObj` (`(eq:2)`). -/
abbrev IsPAMStep {m q n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) (v : ℕ) (α₁ α₂ ρ₁ ρ₂ ρ₃ : ℝ)
    (uk uk1 : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) : Prop :=
  IsPAMStepWith (tildeFeasibleSet Ω G) v α₁ α₂ ρ₁ ρ₂ ρ₃ uk uk1

/-- PAM step `(obj2)` for `tildeObjBox` (Appendix D). -/
abbrev IsPAMStepBox {m q n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) (v : ℕ) (α₁ α₂ ρ₁ ρ₂ ρ₃ : ℝ)
    (uk uk1 : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) : Prop :=
  IsPAMStepWith (tildeFeasibleSetBox Ω G) v α₁ α₂ ρ₁ ρ₂ ρ₃ uk uk1

/-- Every `IsPAMStepWith` starting from a finite-value state (`pamBlockC uk ∈ S_c`) preserves
feasibility `pamBlockC uk1 ∈ S_c` and satisfies the sufficient-decrease inequality `(eq5)`
with `a = min ρ₁ (min ρ₂ ρ₃) / 2`. -/
theorem sufficient_decrease_of_isPAMStepWith {m q n p : ℕ}
    {S_c : Set (Fin (m * (n * p)) → ℝ)} {v : ℕ} {α₁ α₂ ρ₁ ρ₂ ρ₃ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρ₃ : 0 < ρ₃)
    {uk uk1 : EuclideanSpace ℝ (Fin (pamStateDim m q n p))}
    (hc : pamBlockC uk ∈ S_c)
    (hstep : IsPAMStepWith S_c v α₁ α₂ ρ₁ ρ₂ ρ₃ uk uk1) :
    pamBlockC uk1 ∈ S_c ∧
      tildeObjWith S_c v α₁ α₂ uk1 +
        (((min ρ₁ (min ρ₂ ρ₃) / 2 : ℝ) * ‖uk1 - uk‖ ^ 2 : ℝ) : EReal) ≤
      tildeObjWith S_c v α₁ α₂ uk := by
  rcases hstep with ⟨hx, hy, hc_min⟩
  have h1 := hx (pamBlockX uk)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, EReal.coe_zero, add_zero, pamAssemble_pamBlock] at h1
  have h2 := hy (pamBlockY uk)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, EReal.coe_zero, add_zero] at h2
  have h3 := hc_min (pamBlockC uk)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, EReal.coe_zero, add_zero, pamAssemble_pamBlock] at h3
  have hk_top : tildeObjWith S_c v α₁ α₂ uk ≠ ⊤ := by
    simp only [tildeObjWith, VariationalAnalysis.charIndicator_of_mem hc, add_zero]
    exact EReal.coe_ne_top _
  have hc1_mem : pamBlockC uk1 ∈ S_c := by
    by_contra hnot
    have htop1 : tildeObjWith S_c v α₁ α₂ uk1 = ⊤ := by
      simp [tildeObjWith, VariationalAnalysis.charIndicator_of_notMem hnot]
    let d1 : EReal := (((ρ₁ / 2) * ∑ i, (pamBlockX uk1 i - pamBlockX uk i) ^ 2 : ℝ) : EReal)
    let d2 : EReal := (((ρ₂ / 2) * ∑ j, (pamBlockY uk1 j - pamBlockY uk j) ^ 2 : ℝ) : EReal)
    let d3 : EReal := (((ρ₃ / 2) * ∑ l, (pamBlockC uk1 l - pamBlockC uk l) ^ 2 : ℝ) : EReal)
    have hs1 : 0 ≤ ∑ i, (pamBlockX uk1 i - pamBlockX uk i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs2 : 0 ≤ ∑ j, (pamBlockY uk1 j - pamBlockY uk j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs3 : 0 ≤ ∑ l, (pamBlockC uk1 l - pamBlockC uk l) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle_top : tildeObjWith S_c v α₁ α₂ uk1 ≤ tildeObjWith S_c v α₁ α₂ uk := by
      have hnonneg : (0 : EReal) ≤ d1 + d2 + d3 := by
        change ((0 : ℝ) : EReal) ≤
          (((ρ₁ / 2) * ∑ i, (pamBlockX uk1 i - pamBlockX uk i) ^ 2 +
            (ρ₂ / 2) * ∑ j, (pamBlockY uk1 j - pamBlockY uk j) ^ 2 +
            (ρ₃ / 2) * ∑ l, (pamBlockC uk1 l - pamBlockC uk l) ^ 2 : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff]
        positivity
      calc tildeObjWith S_c v α₁ α₂ uk1
          = 0 + tildeObjWith S_c v α₁ α₂ uk1 := (zero_add _).symm
        _ ≤ (d1 + d2 + d3) + tildeObjWith S_c v α₁ α₂ uk1 := add_le_add hnonneg le_rfl
        _ = (tildeObjWith S_c v α₁ α₂ uk1 + d3) + d2 + d1 := by ac_rfl
        _ ≤ tildeObjWith S_c v α₁ α₂
              (pamAssemble (pamBlockX uk1) (pamBlockY uk1) (pamBlockC uk)) + d2 + d1 :=
            add_le_add (add_le_add h3 le_rfl) le_rfl
        _ ≤ tildeObjWith S_c v α₁ α₂
              (pamAssemble (pamBlockX uk1) (pamBlockY uk) (pamBlockC uk)) + d1 :=
            add_le_add h2 le_rfl
        _ ≤ tildeObjWith S_c v α₁ α₂ uk := h1
    rw [htop1, top_le_iff] at hle_top
    exact hk_top hle_top
  refine ⟨hc1_mem, ?_⟩
  let u100 := pamAssemble (pamBlockX uk1) (pamBlockY uk) (pamBlockC uk)
  let u110 := pamAssemble (pamBlockX uk1) (pamBlockY uk1) (pamBlockC uk)
  have htop_100 : tildeObjWith S_c v α₁ α₂ u100 ≠ ⊤ := by
    simp [u100, tildeObjWith, VariationalAnalysis.charIndicator_of_mem hc]
  have htop_110 : tildeObjWith S_c v α₁ α₂ u110 ≠ ⊤ := by
    simp [u110, tildeObjWith, VariationalAnalysis.charIndicator_of_mem hc]
  have htop_111 : tildeObjWith S_c v α₁ α₂ uk1 ≠ ⊤ := by
    simp [tildeObjWith, VariationalAnalysis.charIndicator_of_mem hc1_mem]
  have hbot_all : ∀ w : EuclideanSpace ℝ (Fin (pamStateDim m q n p)),
      tildeObjWith S_c v α₁ α₂ w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot S_c _⟩
  rw [← EReal.coe_toReal htop_100 (hbot_all u100), ← EReal.coe_toReal hk_top (hbot_all uk),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  rw [← EReal.coe_toReal htop_110 (hbot_all u110), ← EReal.coe_toReal htop_100 (hbot_all u100),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  rw [← EReal.coe_toReal htop_111 (hbot_all uk1), ← EReal.coe_toReal htop_110 (hbot_all u110),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
  rw [← EReal.coe_toReal htop_111 (hbot_all uk1), ← EReal.coe_toReal hk_top (hbot_all uk),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hnorm := norm_sq_pamState_eq uk1 uk
  simp only [← vecTensor3_sub, tensor3FrobSq_vecTensor3, Pi.sub_apply] at hnorm
  have hsx : 0 ≤ ∑ i, (pamBlockX uk1 i - pamBlockX uk i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsy : 0 ≤ ∑ j, (pamBlockY uk1 j - pamBlockY uk j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hsc : 0 ≤ ∑ l, (pamBlockC uk1 l - pamBlockC uk l) ^ 2 :=
    Finset.sum_nonneg fun l _ ↦ sq_nonneg _
  rw [hnorm]
  have hsx_le : min ρ₁ (min ρ₂ ρ₃) / 2 * ∑ i, (pamBlockX uk1 i - pamBlockX uk i) ^ 2 ≤
      ρ₁ / 2 * ∑ i, (pamBlockX uk1 i - pamBlockX uk i) ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) hsx
  have hsy_le : min ρ₁ (min ρ₂ ρ₃) / 2 * ∑ j, (pamBlockY uk1 j - pamBlockY uk j) ^ 2 ≤
      ρ₂ / 2 * ∑ j, (pamBlockY uk1 j - pamBlockY uk j) ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)) hsy
  have hsc_le : min ρ₁ (min ρ₂ ρ₃) / 2 * ∑ l, (pamBlockC uk1 l - pamBlockC uk l) ^ 2 ≤
      ρ₃ / 2 * ∑ l, (pamBlockC uk1 l - pamBlockC uk l) ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)) hsc
  linarith

private noncomputable def tildeGVec (v m q n p : ℕ)
    (u : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) : ℝ :=
  tildeG v m q n p (pamBlockX u) (pamBlockY u) (pamBlockC u)

private lemma contDiff_tildeGVec (v m q n p : ℕ) :
    ContDiff ℝ 2 (tildeGVec v m q n p) := by
  let coord (idx : Fin (pamStateDim m q n p)) :
      EuclideanSpace ℝ (Fin (pamStateDim m q n p)) → ℝ := fun u ↦ u idx
  have hcoord (idx : Fin (pamStateDim m q n p)) : ContDiff ℝ 2 (coord idx) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idx).comp
      (pamStateLinearEquiv m q n p).symm.toContinuousLinearMap).contDiff
  have hpoly : (tildeGVec v m q n p) = fun u ↦ (1 / 2 : ℝ) *
      ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p,
        ((∑ r : Fin q, ∑ a : Fin p, ∑ b : Fin p,
            if 0 < v ∧ (a.1 + b.1) % v = k.1 % v then
              coord (pamIdxX (tensor3FlattenEquiv m q p (i, r, a))) u *
              coord (pamIdxY (tensor3FlattenEquiv q n p (r, j, b))) u
            else 0) -
          coord (pamIdxC (tensor3FlattenEquiv m n p (i, j, k))) u) ^ 2 := by
    ext u
    have hev := eval_tildeGPoly v m q n p u.ofLp
    have hlin : pamStateLinearEquiv m q n p u.ofLp = u := by ext idx; rfl
    rw [hlin] at hev
    rw [tildeGVec, ← hev]
    simp only [tildeGPoly, coord, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_sum, MvPolynomial.eval_pow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_sub_sum_ite]
  rw [hpoly]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ContDiff.sum fun k _ ↦ ?_)
  refine ((ContDiff.sum fun r _ ↦ ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_).sub
    (hcoord _)).pow 2
  split_ifs
  · exact (hcoord _).mul (hcoord _)
  · exact contDiff_const

private lemma exists_lipschitz_fderiv_tildeGVec (v m q n p : ℕ) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ (tildeGVec v m q n p)) (Metric.closedBall 0 R) := by
  have hf2 := contDiff_tildeGVec v m q n p
  have hf1 : ContDiff ℝ 1 (fderiv ℝ (tildeGVec v m q n p)) :=
    hf2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hcont_df : Continuous (fderiv ℝ (fderiv ℝ (tildeGVec v m q n p))) :=
    hf1.continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (pamStateDim m q n p)))
      R).exists_bound_of_continuousOn hcont_df.continuousOn
  let L : ℝ≥0 := Real.toNNReal (max C 0)
  refine ⟨L, (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ hf1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) x)
    fun x hx ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
  exact (hC x hx).trans (le_max_left C 0)

private lemma pamAssemble_add {m q n p : ℕ} (x₁ x₂ : Fin (m * (q * p)) → ℝ)
    (y₁ y₂ : Fin (q * (n * p)) → ℝ) (c₁ c₂ : Fin (m * (n * p)) → ℝ) :
    pamAssemble (x₁ + x₂) (y₁ + y₂) (c₁ + c₂) =
      pamAssemble x₁ y₁ c₁ + pamAssemble x₂ y₂ c₂ := by
  ext idx
  exact congrFun (append3_ext (x₁ + x₂) (y₁ + y₂) (c₁ + c₂) _
    (fun i ↦ by change x₁ i + x₂ i = Fin.append _ _ _ + Fin.append _ _ _; simp [Fin.append_left])
    (fun j ↦ by
      change y₁ j + y₂ j = Fin.append _ _ _ + Fin.append _ _ _
      simp [Fin.append_left, Fin.append_right])
    (fun k ↦ by change c₁ k + c₂ k = Fin.append _ _ _ + Fin.append _ _ _; simp [Fin.append_right]))
    idx

private lemma pamAssemble_smul {m q n p : ℕ} (r : ℝ) (x : Fin (m * (q * p)) → ℝ)
    (y : Fin (q * (n * p)) → ℝ) (c : Fin (m * (n * p)) → ℝ) :
    pamAssemble (r • x) (r • y) (r • c) = r • pamAssemble x y c := by
  ext idx
  exact congrFun (append3_ext (r • x) (r • y) (r • c) _
    (fun i ↦ by change r * x i = r * Fin.append _ _ _; simp [Fin.append_left])
    (fun j ↦ by change r * y j = r * Fin.append _ _ _; simp [Fin.append_left, Fin.append_right])
    (fun k ↦ by change r * c k = r * Fin.append _ _ _; simp [Fin.append_right])) idx

private noncomputable def pamEmbedX (m q n p : ℕ) :
    (Fin (m * (q * p)) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (pamStateDim m q n p)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ pamAssemble x 0 0
      map_add' := fun a b ↦ by simpa using pamAssemble_add a b 0 0 0 0
      map_smul' := fun r a ↦ by simpa using pamAssemble_smul r a 0 0 }

private noncomputable def pamEmbedY (m q n p : ℕ) :
    (Fin (q * (n * p)) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (pamStateDim m q n p)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ pamAssemble 0 y 0
      map_add' := fun a b ↦ by simpa using pamAssemble_add 0 0 a b 0 0
      map_smul' := fun r a ↦ by simpa using pamAssemble_smul r 0 a 0 }

private noncomputable def pamEmbedC (m q n p : ℕ) :
    (Fin (m * (n * p)) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (pamStateDim m q n p)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ pamAssemble 0 0 c
      map_add' := fun a b ↦ by simpa using pamAssemble_add 0 0 0 0 a b
      map_smul' := fun r a ↦ by simpa using pamAssemble_smul r 0 0 a }

private def pamProjX (m q n p : ℕ) :
    EuclideanSpace ℝ (Fin (pamStateDim m q n p)) →L[ℝ] (Fin (m * (q * p)) → ℝ) :=
  { toLinearMap := { toFun := pamBlockX, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    cont := continuous_pi fun _ ↦ (EuclideanSpace.proj _).continuous }

private def pamProjY (m q n p : ℕ) :
    EuclideanSpace ℝ (Fin (pamStateDim m q n p)) →L[ℝ] (Fin (q * (n * p)) → ℝ) :=
  { toLinearMap := { toFun := pamBlockY, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    cont := continuous_pi fun _ ↦ (EuclideanSpace.proj _).continuous }

private def pamProjC (m q n p : ℕ) :
    EuclideanSpace ℝ (Fin (pamStateDim m q n p)) →L[ℝ] (Fin (m * (n * p)) → ℝ) :=
  { toLinearMap := { toFun := pamBlockC, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    cont := continuous_pi fun _ ↦ (EuclideanSpace.proj _).continuous }

private lemma pamAssemble_eq_sum_embeds {m q n p : ℕ} (x : Fin (m * (q * p)) → ℝ)
    (y : Fin (q * (n * p)) → ℝ) (c : Fin (m * (n * p)) → ℝ) :
    pamAssemble x y c = pamEmbedX m q n p x + pamEmbedY m q n p y + pamEmbedC m q n p c := by
  have hx : pamEmbedX m q n p x = pamAssemble x 0 0 := rfl
  have hy : pamEmbedY m q n p y = pamAssemble 0 y 0 := rfl
  have hc : pamEmbedC m q n p c = pamAssemble 0 0 c := rfl
  rw [hx, hy, hc, ← pamAssemble_add, ← pamAssemble_add]
  simp

private lemma norm_sq_pamState_blocks {m q n p : ℕ}
    (h : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
    ‖h‖ ^ 2 =
      (∑ i, (pamBlockX h i) ^ 2) + (∑ j, (pamBlockY h j) ^ 2) + (∑ l, (pamBlockC h l) ^ 2) := by
  rw [← sub_zero h, norm_sq_pamState_eq]
  simp only [← vecTensor3_sub, tensor3FrobSq_vecTensor3, Pi.sub_apply, pamBlockX, pamBlockY,
    pamBlockC]
  rfl

private lemma norm_pamEmbedX_le {m q n p : ℕ} (x : Fin (m * (q * p)) → ℝ) :
    ‖pamEmbedX m q n p x‖ ≤ Real.sqrt (∑ i, (x i) ^ 2) := by
  have heq : pamEmbedX m q n p x = pamAssemble x 0 0 := rfl
  rw [heq, ← Real.sqrt_sq (norm_nonneg _), norm_sq_pamState_blocks]; simp

private lemma norm_pamEmbedY_le {m q n p : ℕ} (y : Fin (q * (n * p)) → ℝ) :
    ‖pamEmbedY m q n p y‖ ≤ Real.sqrt (∑ j, (y j) ^ 2) := by
  have heq : pamEmbedY m q n p y = pamAssemble 0 y 0 := rfl
  rw [heq, ← Real.sqrt_sq (norm_nonneg _), norm_sq_pamState_blocks]; simp

private lemma norm_pamEmbedC_le {m q n p : ℕ} (c : Fin (m * (n * p)) → ℝ) :
    ‖pamEmbedC m q n p c‖ ≤ Real.sqrt (∑ l, (c l) ^ 2) := by
  have heq : pamEmbedC m q n p c = pamAssemble 0 0 c := rfl
  rw [heq, ← Real.sqrt_sq (norm_nonneg _), norm_sq_pamState_blocks]; simp

private lemma norm_pamProjX_le {m q n p : ℕ} (h : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
    Real.sqrt (∑ i, (pamBlockX h i) ^ 2) ≤ ‖h‖ := by
  rw [Real.sqrt_le_left (norm_nonneg h), norm_sq_pamState_blocks]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg (pamBlockY h j),
    Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ sq_nonneg (pamBlockC h l)]

private lemma norm_pamProjY_le {m q n p : ℕ} (h : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
    Real.sqrt (∑ j, (pamBlockY h j) ^ 2) ≤ ‖h‖ := by
  rw [Real.sqrt_le_left (norm_nonneg h), norm_sq_pamState_blocks]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (pamBlockX h i),
    Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ sq_nonneg (pamBlockC h l)]

private lemma norm_pamProjC_le {m q n p : ℕ} (h : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
    Real.sqrt (∑ l, (pamBlockC h l) ^ 2) ≤ ‖h‖ := by
  rw [Real.sqrt_le_left (norm_nonneg h), norm_sq_pamState_blocks]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (pamBlockX h i),
    Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg (pamBlockY h j)]

private lemma hasFDerivAt_quad_sum {d : ℕ} (ρ : ℝ) (x₀ x₁ : Fin d → ℝ) :
    HasFDerivAt (fun x : Fin d → ℝ ↦ (ρ / 2 : ℝ) * ∑ i : Fin d, (x i - x₀ i) ^ 2)
      (∑ i : Fin d, (ρ * (x₁ i - x₀ i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i)
      x₁ := by
  have h1 : HasFDerivAt (fun x : Fin d → ℝ ↦ ∑ i : Fin d, (x i - x₀ i) ^ 2)
      (∑ i : Fin d, (2 * (x₁ i - x₀ i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i)
      x₁ := by
    have hsum := HasFDerivAt.sum (u := Finset.univ)
      (A := fun (i : Fin d) (x : Fin d → ℝ) ↦ (x i - x₀ i) ^ 2)
      (A' := fun i : Fin d ↦
        (2 * (x₁ i - x₀ i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i)
      fun i _ ↦ by
        have hi : HasFDerivAt (fun x : Fin d → ℝ ↦ x i - x₀ i)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) x₁ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.sub_const (x₀ i)
        convert hi.pow 2 using 1
        ext v; simp [mul_comm]
    have hfun : (∑ i : Fin d, fun x : Fin d → ℝ ↦ (x i - x₀ i) ^ 2) =
        fun x : Fin d → ℝ ↦ ∑ i : Fin d, (x i - x₀ i) ^ 2 :=
      funext fun x ↦ Finset.sum_apply x Finset.univ _
    rwa [hfun] at hsum
  convert h1.const_mul (ρ / 2) using 1
  ext v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma abs_sum_rho_mul_le {d : ℕ} {ρ ρmax : ℝ} (hρ : 0 < ρ) (hρle : ρ ≤ ρmax)
    (a b : Fin d → ℝ) :
    |∑ i : Fin d, (ρ * a i) * b i| ≤
      ρmax * Real.sqrt (∑ i, (a i) ^ 2) * Real.sqrt (∑ i, (b i) ^ 2) := by
  have heq : ∑ i : Fin d, (ρ * a i) * b i = ρ * ∑ i : Fin d, a i * b i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcs : |∑ i : Fin d, a i * b i| ≤
      Real.sqrt (∑ i, (a i) ^ 2) * Real.sqrt (∑ i, (b i) ^ 2) := by
    calc |∑ i : Fin d, a i * b i|
        ≤ ∑ i : Fin d, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |a i| * |b i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ Real.sqrt (∑ i, |a i| ^ 2) * Real.sqrt (∑ i, |b i| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |a i|) (fun i ↦ |b i|)
      _ = Real.sqrt (∑ i, (a i) ^ 2) * Real.sqrt (∑ i, (b i) ^ 2) := by simp_rw [sq_abs]
  rw [heq, abs_mul, abs_of_pos hρ]
  calc ρ * |∑ i, a i * b i|
      ≤ ρmax * (Real.sqrt (∑ i, (a i) ^ 2) * Real.sqrt (∑ i, (b i) ^ 2)) :=
        mul_le_mul hρle hcs (abs_nonneg _) (hρ.le.trans hρle)
    _ = ρmax * Real.sqrt (∑ i, (a i) ^ 2) * Real.sqrt (∑ i, (b i) ^ 2) := by ring

/-- **Relative subgradient error condition (H2)** from Appendix D (`(obj5)`–`(eq9)`): if `u` is a
bounded sequence generated by `IsPAMStepWith S_c v α₁ α₂ ρ₁ ρ₂ ρ₃` with `pamBlockC (u 0) ∈ S_c`,
there exists `b > 0` such that for every `k`, some `w ∈ limitingSubdiff tildeObjWith (u (k + 1))`
satisfies `‖w‖ ≤ b * ‖u (k + 1) - u k‖`. -/
theorem relative_error_of_isPAMStepWith {m q n p : ℕ}
    {S_c : Set (Fin (m * (n * p)) → ℝ)} {v : ℕ} {α₁ α₂ ρ₁ ρ₂ ρ₃ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρ₃ : 0 < ρ₃)
    {u : ℕ → EuclideanSpace ℝ (Fin (pamStateDim m q n p))}
    (hc0 : pamBlockC (u 0) ∈ S_c)
    (hstep : ∀ k, IsPAMStepWith S_c v α₁ α₂ ρ₁ ρ₂ ρ₃ (u k) (u (k + 1)))
    (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (tildeObjWith S_c v α₁ α₂) (u (k + 1)),
        ‖w‖ ≤ b * ‖u (k + 1) - u k‖ := by
  have hfeas : ∀ k, pamBlockC (u k) ∈ S_c := by
    intro k; induction k with
    | zero => exact hc0
    | succ k ih => exact (sufficient_decrease_of_isPAMStepWith hρ₁ hρ₂ hρ₃ ih (hstep k)).1
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.isBounded_iff_subset_closedBall
      (0 : EuclideanSpace ℝ (Fin (pamStateDim m q n p)))).1 hbdd
  let R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_bound : ∀ k, ‖u k‖ ≤ R := fun k ↦ by
    have hm := hR₀ (Set.mem_range_self k)
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact hm.trans (le_max_left R₀ 1)
  obtain ⟨L, hLip⟩ := exists_lipschitz_fderiv_tildeGVec v m q n p (3 * R)
  let ρmax := max ρ₁ (max ρ₂ ρ₃)
  refine ⟨2 * (L : ℝ) + ρmax + 1, by positivity [L.coe_nonneg, hρ₁], fun k ↦ ?_⟩
  let xk := pamBlockX (u k); let yk := pamBlockY (u k); let ck := pamBlockC (u k)
  let x1 := pamBlockX (u (k + 1)); let y1 := pamBlockY (u (k + 1)); let c1 := pamBlockC (u (k + 1))
  let u100 := pamAssemble x1 yk ck
  let u110 := pamAssemble x1 y1 ck
  have hf2 := contDiff_tildeGVec v m q n p
  have hf1 : ContDiff ℝ 1 (tildeGVec v m q n p) := hf2.of_le one_le_two
  rcases hstep k with ⟨hx_min, hy_min, hc_min⟩
  have hgx : (fderiv ℝ (tildeGVec v m q n p) u100).comp (pamEmbedX m q n p) +
      (∑ i : Fin (m * (q * p)),
        (ρ₁ * (x1 i - xk i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) = 0 := by
    let φx : (Fin (m * (q * p)) → ℝ) → ℝ := fun x ↦
      tildeG v m q n p x yk ck + (ρ₁ / 2 : ℝ) * ∑ i, (x i - xk i) ^ 2
    have hloc : IsLocalMin φx x1 := Filter.Eventually.of_forall fun x ↦ by
      have hx := hx_min x
      simp only [tildeObjWith, pamBlockX_pamAssemble, pamBlockY_pamAssemble, pamBlockC_pamAssemble,
        VariationalAnalysis.charIndicator_of_mem (hfeas k), add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hx
      dsimp [φx, x1, xk, yk, ck]; linarith
    have hins : HasFDerivAt (fun x ↦ pamAssemble x yk ck) (pamEmbedX m q n p) x1 := by
      have heq : (fun x ↦ pamAssemble x yk ck) =
          fun x ↦ pamEmbedX m q n p x + (pamEmbedY m q n p yk + pamEmbedC m q n p ck) := by
        ext x; rw [pamAssemble_eq_sum_embeds]; abel_nf
      rw [heq]; exact (pamEmbedX m q n p).hasFDerivAt.add_const _
    have hgd : HasFDerivAt (fun x ↦ tildeG v m q n p x yk ck)
        ((fderiv ℝ (tildeGVec v m q n p) u100).comp (pamEmbedX m q n p)) x1 := by
      have hc :=
        (hf1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) u100).hasFDerivAt.comp x1 hins
      simpa [Function.comp_def, tildeGVec, u100] using hc
    have htot := hgd.add (hasFDerivAt_quad_sum ρ₁ xk x1)
    rw [← htot.fderiv]
    exact hloc.fderiv_eq_zero
  have hgy : (fderiv ℝ (tildeGVec v m q n p) u110).comp (pamEmbedY m q n p) +
      (∑ j : Fin (q * (n * p)),
        (ρ₂ * (y1 j - yk j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) = 0 := by
    let φy : (Fin (q * (n * p)) → ℝ) → ℝ := fun y ↦
      tildeG v m q n p x1 y ck + (ρ₂ / 2 : ℝ) * ∑ j, (y j - yk j) ^ 2
    have hloc : IsLocalMin φy y1 := Filter.Eventually.of_forall fun y ↦ by
      have hy := hy_min y
      simp only [tildeObjWith, pamBlockX_pamAssemble, pamBlockY_pamAssemble, pamBlockC_pamAssemble,
        VariationalAnalysis.charIndicator_of_mem (hfeas k), add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hy
      dsimp [φy, x1, y1, yk, ck]; linarith
    have hins : HasFDerivAt (fun y ↦ pamAssemble x1 y ck) (pamEmbedY m q n p) y1 := by
      have heq : (fun y ↦ pamAssemble x1 y ck) =
          fun y ↦ pamEmbedY m q n p y + (pamEmbedX m q n p x1 + pamEmbedC m q n p ck) := by
        ext y; rw [pamAssemble_eq_sum_embeds]; abel_nf
      rw [heq]; exact (pamEmbedY m q n p).hasFDerivAt.add_const _
    have hgd : HasFDerivAt (fun y ↦ tildeG v m q n p x1 y ck)
        ((fderiv ℝ (tildeGVec v m q n p) u110).comp (pamEmbedY m q n p)) y1 := by
      have hc :=
        (hf1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) u110).hasFDerivAt.comp y1 hins
      simpa [Function.comp_def, tildeGVec, u110] using hc
    have htot := hgd.add (hasFDerivAt_quad_sum ρ₂ yk y1)
    rw [← htot.fderiv]
    exact hloc.fderiv_eq_zero
  let nonsmoothC : (Fin (m * (n * p)) → ℝ) → EReal := fun c ↦
    ((tildeH v α₁ α₂ c : ℝ) : EReal) + VariationalAnalysis.charIndicator S_c c
  let smoothC : (Fin (m * (n * p)) → ℝ) → ℝ := fun c ↦
    tildeG v m q n p x1 y1 c + (ρ₃ / 2 : ℝ) * ∑ l, (c l - ck l) ^ 2
  have hsmoothC_deriv : HasFDerivAt smoothC
      ((fderiv ℝ (tildeGVec v m q n p) (u (k + 1))).comp (pamEmbedC m q n p) +
        (∑ l : Fin (m * (n * p)),
          (ρ₃ * (c1 l - ck l)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) l)) c1 := by
    have hins : HasFDerivAt (fun c ↦ pamAssemble x1 y1 c) (pamEmbedC m q n p) c1 := by
      have heq : (fun c ↦ pamAssemble x1 y1 c) =
          fun c ↦ pamEmbedC m q n p c + (pamEmbedX m q n p x1 + pamEmbedY m q n p y1) := by
        ext c; rw [pamAssemble_eq_sum_embeds]; abel_nf
      rw [heq]; exact (pamEmbedC m q n p).hasFDerivAt.add_const _
    have hgd : HasFDerivAt (fun c ↦ tildeG v m q n p x1 y1 c)
        ((fderiv ℝ (tildeGVec v m q n p) (u (k + 1))).comp (pamEmbedC m q n p)) c1 := by
      have hu_eq : pamAssemble x1 y1 c1 = u (k + 1) := pamAssemble_pamBlock (u (k + 1))
      have hf1_at :=
        (hf1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) (u (k + 1))).hasFDerivAt
      rw [← hu_eq] at hf1_at
      simpa [Function.comp_def, tildeGVec, hu_eq] using hf1_at.comp c1 hins
    exact hgd.add (hasFDerivAt_quad_sum ρ₃ ck c1)
  have hsmoothC_c1 : ContDiffAt ℝ 1 smoothC c1 := by
    have hins : ContDiff ℝ 1 (fun c ↦ pamAssemble x1 y1 c) := by
      have heq : (fun c ↦ pamAssemble x1 y1 c) =
          fun c ↦ pamEmbedC m q n p c + (pamEmbedX m q n p x1 + pamEmbedY m q n p y1) := by
        ext c; rw [pamAssemble_eq_sum_embeds]; abel_nf
      rw [heq]; exact (pamEmbedC m q n p).contDiff.add contDiff_const
    have hgc : ContDiff ℝ 1 (fun c ↦ tildeG v m q n p x1 y1 c) := by
      have hcomp : (fun c ↦ tildeG v m q n p x1 y1 c) =
          tildeGVec v m q n p ∘ (fun c ↦ pamAssemble x1 y1 c) := by
        ext c; simp [tildeGVec]
      rw [hcomp]; exact hf1.comp hins
    have hqc : ContDiff ℝ 1 (fun c : Fin (m * (n * p)) → ℝ ↦
        (ρ₃ / 2 : ℝ) * ∑ l, (c l - ck l) ^ 2) :=
      contDiff_const.mul (ContDiff.sum fun l _ ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) l).contDiff.sub contDiff_const).pow 2)
    exact (hgc.add hqc).contDiffAt
  have hloc_c : IsLocalMin (fun c ↦ nonsmoothC c + (smoothC c : EReal)) c1 :=
    Filter.Eventually.of_forall fun c ↦ by
      have hc := hc_min c
      simp only [tildeObjWith, pamBlockX_pamAssemble, pamBlockY_pamAssemble, pamBlockC_pamAssemble,
        nonsmoothC, smoothC, EReal.coe_add] at hc ⊢
      convert hc using 1 <;> ac_rfl
  have h0_c : (0 : (Fin (m * (n * p)) → ℝ) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun c ↦ nonsmoothC c + (smoothC c : EReal)) c1 :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
        VariationalAnalysis.charIndicator_ne_bot S_c _⟩, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top
        (by simp [nonsmoothC, c1, VariationalAnalysis.charIndicator_of_mem (hfeas (k + 1))])
        (EReal.coe_ne_top _))
      hloc_c
  have hsub_c :=
    (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hsmoothC_c1).1 h0_c
  rw [hsmoothC_deriv.fderiv] at hsub_c
  let ζc := (0 : (Fin (m * (n * p)) → ℝ) →L[ℝ] ℝ) -
    ((fderiv ℝ (tildeGVec v m q n p) (u (k + 1))).comp (pamEmbedC m q n p) +
      (∑ l : Fin (m * (n * p)),
        (ρ₃ * (c1 l - ck l)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) l))
  let wTilde : EuclideanSpace ℝ (Fin (pamStateDim m q n p)) →L[ℝ] ℝ := ζc.comp (pamProjC m q n p)
  have hwTilde_mem : wTilde ∈ VariationalAnalysis.limitingSubdiff
      (fun z ↦ nonsmoothC (pamBlockC z)) (u (k + 1)) := by
    let ψ : ((Fin (m * (q * p)) → ℝ) × (Fin (q * (n * p)) → ℝ) ×
        (Fin (m * (n * p)) → ℝ)) → EReal :=
      fun p ↦ (0 : EReal) + ((0 : EReal) + nonsmoothC p.2.2)
    have h0_x : (0 : (Fin (m * (q * p)) → ℝ) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (fun _ : Fin (m * (q * p)) → ℝ ↦ (0 : EReal)) x1 :=
      VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
        (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    have h0_y : (0 : (Fin (q * (n * p)) → ℝ) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (fun _ : Fin (q * (n * p)) → ℝ ↦ (0 : EReal)) y1 :=
      VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
        (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0) (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    have hprod := VariationalAnalysis.mem_limitingSubdiff_add_prod h0_x
      (VariationalAnalysis.mem_limitingSubdiff_add_prod h0_y hsub_c)
    let eProd : EuclideanSpace ℝ (Fin (pamStateDim m q n p)) ≃L[ℝ]
        ((Fin (m * (q * p)) → ℝ) × (Fin (q * (n * p)) → ℝ) × (Fin (m * (n * p)) → ℝ)) :=
      { toLinearEquiv :=
          { toFun := fun z ↦ (pamBlockX z, pamBlockY z, pamBlockC z)
            invFun := fun p ↦ pamAssemble p.1 p.2.1 p.2.2
            left_inv := pamAssemble_pamBlock
            right_inv := fun p ↦ by simp
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        continuous_toFun := (pamProjX m q n p).continuous.prodMk
          ((pamProjY m q n p).continuous.prodMk (pamProjC m q n p).continuous)
        continuous_invFun := (((pamEmbedX m q n p).continuous.comp continuous_fst).add
          ((pamEmbedY m q n p).continuous.comp (continuous_fst.comp continuous_snd))).add
          ((pamEmbedC m q n p).continuous.comp
            (continuous_snd.comp continuous_snd)) |>.congr fun p ↦
          (pamAssemble_eq_sum_embeds p.1 p.2.1 p.2.2).symm }
    have hp := (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv eProd).2 hprod
    have heProd (z : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
        eProd z = (pamBlockX z, pamBlockY z, pamBlockC z) := rfl
    have hcomp_eq : ψ ∘ eProd = fun z ↦ nonsmoothC (pamBlockC z) := by
      ext z; simp [ψ, heProd]
    have hpC (z : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
        (pamProjC m q n p) z = pamBlockC z := rfl
    have hlin_eq : ((0 : (Fin (m * (q * p)) → ℝ) →L[ℝ] ℝ).comp (.fst _ _ _) +
        ((0 : (Fin (q * (n * p)) → ℝ) →L[ℝ] ℝ).comp (.fst _ _ _) +
          ζc.comp (.snd _ _ _)).comp (.snd _ _ _)).comp
        (eProd : EuclideanSpace ℝ (Fin (pamStateDim m q n p)) →L[ℝ] _) = wTilde := by
      ext z; simp [heProd, wTilde, hpC]
    rwa [hcomp_eq, hlin_eq] at hp
  let w := wTilde + fderiv ℝ (tildeGVec v m q n p) (u (k + 1))
  have hw_mem : w ∈ VariationalAnalysis.limitingSubdiff (tildeObjWith S_c v α₁ α₂) (u (k + 1)) := by
    have hfun : tildeObjWith S_c v α₁ α₂ =
        fun z ↦ (fun y ↦ nonsmoothC (pamBlockC y)) z + (tildeGVec v m q n p z : EReal) := by
      ext z; simp [tildeObjWith, nonsmoothC, tildeGVec, EReal.coe_add]; ac_rfl
    rw [hfun]
    have hiff := VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (φ := fun y ↦ nonsmoothC (pamBlockC y)) (hf1.contDiffAt (x := u (k + 1))) (ξ := w)
    exact hiff.2 (by simpa [w] using hwTilde_mem)
  refine ⟨w, hw_mem,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity [L.coe_nonneg, hρ₁]) fun h ↦ ?_⟩
  have hgx_h := congrArg (fun f : (Fin (m * (q * p)) → ℝ) →L[ℝ] ℝ ↦ f (pamBlockX h)) hgx
  have hgy_h := congrArg (fun f : (Fin (q * (n * p)) → ℝ) →L[ℝ] ℝ ↦ f (pamBlockY h)) hgy
  simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply] at hgx_h hgy_h
  have hh_decomp : h = pamEmbedX m q n p (pamBlockX h) + pamEmbedY m q n p (pamBlockY h) +
      pamEmbedC m q n p (pamBlockC h) := by
    conv_lhs => rw [← pamAssemble_pamBlock h, pamAssemble_eq_sum_embeds]
  have hw_eval : w h =
      (fderiv ℝ (tildeGVec v m q n p) (u (k + 1)) - fderiv ℝ (tildeGVec v m q n p) u100)
        (pamEmbedX m q n p (pamBlockX h)) +
      (fderiv ℝ (tildeGVec v m q n p) (u (k + 1)) - fderiv ℝ (tildeGVec v m q n p) u110)
        (pamEmbedY m q n p (pamBlockY h)) -
      (∑ i : Fin (m * (q * p)), (ρ₁ * (x1 i - xk i)) * pamBlockX h i) -
      (∑ j : Fin (q * (n * p)), (ρ₂ * (y1 j - yk j)) * pamBlockY h j) -
      (∑ l : Fin (m * (n * p)), (ρ₃ * (c1 l - ck l)) * pamBlockC h l) := by
    have hpC (z : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) :
        (pamProjC m q n p) z = pamBlockC z := rfl
    have hG_split : fderiv ℝ (tildeGVec v m q n p) (u (k + 1)) h =
        fderiv ℝ (tildeGVec v m q n p) (u (k + 1)) (pamEmbedX m q n p (pamBlockX h)) +
        fderiv ℝ (tildeGVec v m q n p) (u (k + 1)) (pamEmbedY m q n p (pamBlockY h)) +
        fderiv ℝ (tildeGVec v m q n p) (u (k + 1)) (pamEmbedC m q n p (pamBlockC h)) := by
      conv_lhs => rw [hh_decomp]
      rw [map_add, map_add]
    simp only [w, wTilde, ζc, hpC, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      zero_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hG_split]
    linarith
  have hu1_ball : u (k + 1) ∈ Metric.closedBall 0 (3 * R) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [hR_bound (k + 1), hR_pos]
  have hnorm_sum {d : ℕ} (z : Fin d → ℝ) :
      Real.sqrt (∑ i, (z i) ^ 2) ^ 2 = ∑ i, (z i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hball_of {a b c : EuclideanSpace ℝ (Fin (pamStateDim m q n p))}
      (haR : ‖a‖ ≤ R) (hbR : ‖b‖ ≤ R) (hcR : ‖c‖ ≤ R) :
      pamAssemble (pamBlockX a) (pamBlockY b) (pamBlockC c) ∈ Metric.closedBall 0 (3 * R) := by
    rw [Metric.mem_closedBall, dist_zero_right, pamAssemble_eq_sum_embeds]
    have ha : ‖pamEmbedX m q n p (pamBlockX a)‖ ≤ ‖a‖ :=
      (norm_pamEmbedX_le _).trans (norm_pamProjX_le a)
    have hb : ‖pamEmbedY m q n p (pamBlockY b)‖ ≤ ‖b‖ :=
      (norm_pamEmbedY_le _).trans (norm_pamProjY_le b)
    have hc : ‖pamEmbedC m q n p (pamBlockC c)‖ ≤ ‖c‖ :=
      (norm_pamEmbedC_le _).trans (norm_pamProjC_le c)
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb))
      hc)).trans (by linarith)
  have hu100_ball : u100 ∈ Metric.closedBall 0 (3 * R) :=
    hball_of (hR_bound (k + 1)) (hR_bound k) (hR_bound k)
  have hu110_ball : u110 ∈ Metric.closedBall 0 (3 * R) :=
    hball_of (hR_bound (k + 1)) (hR_bound (k + 1)) (hR_bound k)
  have hsub0 : ∀ {a b c : ℕ} (z : Fin (a * (b * c)) → ℝ),
      tensor3FrobSq (vecTensor3 z - vecTensor3 z) = 0 := fun z ↦ by simp [tensor3FrobSq_def]
  have hd100 : ‖u (k + 1) - u100‖ ≤ ‖u (k + 1) - u k‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_pamState_eq, norm_sq_pamState_eq]
    simp only [u100, x1, yk, ck, pamBlockX_pamAssemble, pamBlockY_pamAssemble,
      pamBlockC_pamAssemble, hsub0, zero_add]
    linarith [tensor3FrobSq_nonneg
      (vecTensor3 (pamBlockX (u (k + 1))) - vecTensor3 (pamBlockX (u k)))]
  have hd110 : ‖u (k + 1) - u110‖ ≤ ‖u (k + 1) - u k‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_pamState_eq, norm_sq_pamState_eq]
    simp only [u110, x1, y1, ck, pamBlockX_pamAssemble, pamBlockY_pamAssemble,
      pamBlockC_pamAssemble, hsub0, zero_add]
    linarith [tensor3FrobSq_nonneg
        (vecTensor3 (pamBlockX (u (k + 1))) - vecTensor3 (pamBlockX (u k))),
      tensor3FrobSq_nonneg
        (vecTensor3 (pamBlockY (u (k + 1))) - vecTensor3 (pamBlockY (u k)))]
  have hterm1 : ‖(fderiv ℝ (tildeGVec v m q n p) (u (k + 1)) - fderiv ℝ (tildeGVec v m q n p) u100)
      (pamEmbedX m q n p (pamBlockX h))‖ ≤ (L : ℝ) * ‖u (k + 1) - u k‖ * ‖h‖ := by
    have hdist : ‖fderiv ℝ (tildeGVec v m q n p) (u (k + 1)) -
        fderiv ℝ (tildeGVec v m q n p) u100‖ ≤ (L : ℝ) * ‖u (k + 1) - u100‖ := by
      simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hLip _ hu1_ball _ hu100_ball
    exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul hdist
      ((norm_pamEmbedX_le _).trans (norm_pamProjX_le h)) (norm_nonneg _) (by positivity)).trans
      (by gcongr))
  have hterm2 : ‖(fderiv ℝ (tildeGVec v m q n p) (u (k + 1)) - fderiv ℝ (tildeGVec v m q n p) u110)
      (pamEmbedY m q n p (pamBlockY h))‖ ≤ (L : ℝ) * ‖u (k + 1) - u k‖ * ‖h‖ := by
    have hdist : ‖fderiv ℝ (tildeGVec v m q n p) (u (k + 1)) -
        fderiv ℝ (tildeGVec v m q n p) u110‖ ≤ (L : ℝ) * ‖u (k + 1) - u110‖ := by
      simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hLip _ hu1_ball _ hu110_ball
    exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul hdist
      ((norm_pamEmbedY_le _).trans (norm_pamProjY_le h)) (norm_nonneg _) (by positivity)).trans
      (by gcongr))
  have hprox_sum : |∑ i, (ρ₁ * (x1 i - xk i)) * pamBlockX h i| +
      |∑ j, (ρ₂ * (y1 j - yk j)) * pamBlockY h j| +
      |∑ l, (ρ₃ * (c1 l - ck l)) * pamBlockC h l| ≤ ρmax * ‖u (k + 1) - u k‖ * ‖h‖ := by
    have hpx := abs_sum_rho_mul_le hρ₁ (le_max_left ρ₁ (max ρ₂ ρ₃)) (fun i ↦ x1 i - xk i)
      (pamBlockX h)
    have hpy := abs_sum_rho_mul_le hρ₂ ((le_max_left ρ₂ ρ₃).trans (le_max_right ρ₁ (max ρ₂ ρ₃)))
      (fun j ↦ y1 j - yk j) (pamBlockY h)
    have hpc := abs_sum_rho_mul_le hρ₃ ((le_max_right ρ₂ ρ₃).trans (le_max_right ρ₁ (max ρ₂ ρ₃)))
      (fun l ↦ c1 l - ck l) (pamBlockC h)
    let ax := Real.sqrt (∑ i, (x1 i - xk i) ^ 2)
    let ay := Real.sqrt (∑ j, (y1 j - yk j) ^ 2)
    let ac := Real.sqrt (∑ l, (c1 l - ck l) ^ 2)
    let bx := Real.sqrt (∑ i, (pamBlockX h i) ^ 2)
    let by_ := Real.sqrt (∑ j, (pamBlockY h j) ^ 2)
    let bc := Real.sqrt (∑ l, (pamBlockC h l) ^ 2)
    have hcs3 : ax * bx + ay * by_ + ac * bc ≤
        Real.sqrt (ax ^ 2 + ay ^ 2 + ac ^ 2) * Real.sqrt (bx ^ 2 + by_ ^ 2 + bc ^ 2) := by
      have h3 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3))
        (![ax, ay, ac]) (![bx, by_, bc])
      simpa [Fin.sum_univ_three, add_assoc] using h3
    have ha_norm : Real.sqrt (ax ^ 2 + ay ^ 2 + ac ^ 2) = ‖u (k + 1) - u k‖ := by
      have hsq : ax ^ 2 + ay ^ 2 + ac ^ 2 = ‖u (k + 1) - u k‖ ^ 2 := by
        rw [hnorm_sum, hnorm_sum, hnorm_sum, norm_sq_pamState_blocks]; rfl
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    have hb_norm : Real.sqrt (bx ^ 2 + by_ ^ 2 + bc ^ 2) = ‖h‖ := by
      have hsq : bx ^ 2 + by_ ^ 2 + bc ^ 2 = ‖h‖ ^ 2 := by
        rw [hnorm_sum, hnorm_sum, hnorm_sum, norm_sq_pamState_blocks]
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    have hmul3 := mul_le_mul_of_nonneg_left hcs3 (by positivity [hρ₁] : 0 ≤ ρmax)
    rw [ha_norm, hb_norm] at hmul3; linarith
  rw [Real.norm_eq_abs, hw_eval]
  have habs (a b c d e : ℝ) : |a + b - c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
    simp only [← Real.norm_eq_abs]
    linarith [norm_sub_le (a + b - c - d) e, norm_sub_le (a + b - c) d,
      norm_sub_le (a + b) c, norm_add_le a b]
  rw [Real.norm_eq_abs] at hterm1 hterm2
  have hnn : 0 ≤ ‖u (k + 1) - u k‖ * ‖h‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (habs _ _ _ _ _).trans (by linarith)

/-- **Theorem 3 (Appendix D, general closed semialgebraic constraint `S_c`)**: if `0 < ρ₁`,
`0 < ρ₂`, `0 < ρ₃`, `S_c` is closed and semialgebraic, `pamBlockC (u 0) ∈ S_c`, and the PAM
sequence `u : ℕ → EuclideanSpace ℝ (Fin (pamStateDim m q n p))` satisfies
`IsPAMStepWith S_c v α₁ α₂ ρ₁ ρ₂ ρ₃` and is bounded, then `u` converges globally to a feasible
critical point `u_star` of `tildeObjWith` and has finite trajectory length
`Summable (fun k ↦ ‖u (k + 1) - u k‖)`. -/
theorem tendsto_critical_of_pam_bounded_with {m q n p : ℕ}
    {S_c : Set (Fin (m * (n * p)) → ℝ)} (hS_closed : IsClosed S_c)
    (hS_sa : TauCeti.IsSemialgebraic S_c) {v : ℕ} {α₁ α₂ ρ₁ ρ₂ ρ₃ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρ₃ : 0 < ρ₃)
    {u : ℕ → EuclideanSpace ℝ (Fin (pamStateDim m q n p))}
    (hc0 : pamBlockC (u 0) ∈ S_c)
    (hstep : ∀ k, IsPAMStepWith S_c v α₁ α₂ ρ₁ ρ₂ ρ₃ (u k) (u (k + 1)))
    (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ u_star : EuclideanSpace ℝ (Fin (pamStateDim m q n p)),
      pamBlockC u_star ∈ S_c ∧
      Tendsto u atTop (𝓝 u_star) ∧
      (0 : EuclideanSpace ℝ (Fin (pamStateDim m q n p)) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (tildeObjWith S_c v α₁ α₂) u_star ∧
      Summable (fun k ↦ ‖u (k + 1) - u k‖) := by
  have hfeas : ∀ k, pamBlockC (u k) ∈ S_c := by
    intro k; induction k with
    | zero => exact hc0
    | succ k ih => exact (sufficient_decrease_of_isPAMStepWith hρ₁ hρ₂ hρ₃ ih (hstep k)).1
  have hbot : ∀ w : EuclideanSpace ℝ (Fin (pamStateDim m q n p)),
      tildeObjWith S_c v α₁ α₂ w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot S_c _⟩
  have hH1 : ∃ a > (0 : ℝ), ∀ k,
      tildeObjWith S_c v α₁ α₂ (u (k + 1)) +
        (((a * ‖u (k + 1) - u k‖ ^ 2 : ℝ) : EReal)) ≤
      tildeObjWith S_c v α₁ α₂ (u k) :=
    ⟨min ρ₁ (min ρ₂ ρ₃) / 2, by positivity, fun k ↦
      (sufficient_decrease_of_isPAMStepWith hρ₁ hρ₂ hρ₃ (hfeas k) (hstep k)).2⟩
  have hH2 := relative_error_of_isPAMStepWith hρ₁ hρ₂ hρ₃ hc0 hstep hbdd
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.isBounded_iff_subset_closedBall
      (0 : EuclideanSpace ℝ (Fin (pamStateDim m q n p)))).1 hbdd
  obtain ⟨u_star, _, σ, hσ_mono, hσ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) R₀).tendsto_subseq
      (fun k ↦ hR₀ (Set.mem_range_self k))
  have hu_star_mem : pamBlockC u_star ∈ S_c :=
    hS_closed.mem_of_tendsto ((pamProjC m q n p).continuous.tendsto u_star |>.comp hσ_lim)
      (Filter.Eventually.of_forall fun j ↦ hfeas (σ j))
  have hu_star_top : tildeObjWith S_c v α₁ α₂ u_star ≠ ⊤ := by
    simp [tildeObjWith, VariationalAnalysis.charIndicator_of_mem hu_star_mem]
  have hcont_smooth : Continuous (fun w : EuclideanSpace ℝ (Fin (pamStateDim m q n p)) ↦
      tildeG v m q n p (pamBlockX w) (pamBlockY w) (pamBlockC w) +
        tildeH v α₁ α₂ (pamBlockC w)) := by
    have hlin (f : (Fin (m * (n * p)) → ℝ) →ₗ[ℝ] ℝ) :
        Continuous (fun w : EuclideanSpace ℝ (Fin (pamStateDim m q n p)) ↦ |f (pamBlockC w)|) :=
      continuous_abs.comp ((f.comp (blockCLinear m q n p)).continuous_of_finiteDimensional.comp
        (pamStateLinearEquiv m q n p).symm.continuous)
    have hL (i j k) : Continuous (fun w ↦
        |varTProd v (diffTensorLeft m p) (vecTensor3 (pamBlockC w)) i j k|) :=
      hlin (diffLeftCoordLinear v m n p (i, j, k))
    have hR (i j k) : Continuous (fun w ↦
        |varTProd v (vecTensor3 (pamBlockC w)) (diffTensorRight n p) i j k|) :=
      hlin (diffRightCoordLinear v m n p (i, j, k))
    refine (contDiff_tildeGVec v m q n p).continuous.add ?_
    simp only [tildeH_def, tensor3L1Norm_def]
    fun_prop
  have h_val (w : EuclideanSpace ℝ (Fin (pamStateDim m q n p))) (hw : pamBlockC w ∈ S_c) :
      (tildeObjWith S_c v α₁ α₂ w).toReal =
        tildeG v m q n p (pamBlockX w) (pamBlockY w) (pamBlockC w) +
          tildeH v α₁ α₂ (pamBlockC w) := by
    simp only [tildeObjWith, VariationalAnalysis.charIndicator_of_mem hw, add_zero,
      EReal.toReal_coe]
  have hH3_val : Tendsto (fun j ↦ (tildeObjWith S_c v α₁ α₂ (u (σ j))).toReal)
      atTop (𝓝 (tildeObjWith S_c v α₁ α₂ u_star).toReal) := by
    rw [h_val u_star hu_star_mem]
    exact ((hcont_smooth.tendsto u_star).comp hσ_lim).congr fun j ↦ by
      dsimp only [Function.comp_apply]; rw [h_val (u (σ j)) (hfeas (σ j))]
  have hkl := hasLocalSubdiffKLAt_tildeObjWith hS_sa v α₁ α₂ hu_star_mem
  obtain ⟨hconv, hcrit, hsumm⟩ :=
    VariationalAnalysis.summable_norm_sub_and_tendsto_of_hasLocalSubdiffKLAt
      hbot hH1 hH2 ⟨σ, hσ_mono, hσ_lim, hu_star_top, hH3_val⟩ hkl
  exact ⟨u_star, hu_star_mem, hconv, hcrit, hsumm⟩

/-- **Theorem 3 (Appendix D)** for `tildeObj` (`(eq:2)`, observation constraint `C_Ω = G_Ω`). -/
theorem tendsto_critical_of_pam_bounded {m q n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) {v : ℕ} {α₁ α₂ ρ₁ ρ₂ ρ₃ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρ₃ : 0 < ρ₃)
    {u : ℕ → EuclideanSpace ℝ (Fin (pamStateDim m q n p))}
    (hc0 : u 0 ∈ hatFeasibleSet Ω G)
    (hstep : ∀ k, IsPAMStep Ω G v α₁ α₂ ρ₁ ρ₂ ρ₃ (u k) (u (k + 1)))
    (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ u_star : EuclideanSpace ℝ (Fin (pamStateDim m q n p)),
      u_star ∈ hatFeasibleSet Ω G ∧
      Tendsto u atTop (𝓝 u_star) ∧
      (0 : EuclideanSpace ℝ (Fin (pamStateDim m q n p)) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (tildeObj Ω G v α₁ α₂) u_star ∧
      Summable (fun k ↦ ‖u (k + 1) - u k‖) :=
  tendsto_critical_of_pam_bounded_with (isClosed_tildeFeasibleSet Ω G)
    (isSemialgebraic_tildeFeasibleSet Ω G) hρ₁ hρ₂ hρ₃ hc0 hstep hbdd

/-- **Theorem 3 (Appendix D)** verbatim for `tildeObjBox` (`\hat{S} = hatFeasibleSetBox Ω G`). -/
theorem tendsto_critical_of_pam_bounded_box {m q n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) {v : ℕ} {α₁ α₂ ρ₁ ρ₂ ρ₃ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρ₃ : 0 < ρ₃)
    {u : ℕ → EuclideanSpace ℝ (Fin (pamStateDim m q n p))}
    (hc0 : u 0 ∈ hatFeasibleSetBox Ω G)
    (hstep : ∀ k, IsPAMStepBox Ω G v α₁ α₂ ρ₁ ρ₂ ρ₃ (u k) (u (k + 1)))
    (hbdd : Bornology.IsBounded (Set.range u)) :
    ∃ u_star : EuclideanSpace ℝ (Fin (pamStateDim m q n p)),
      u_star ∈ hatFeasibleSetBox Ω G ∧
      Tendsto u atTop (𝓝 u_star) ∧
      (0 : EuclideanSpace ℝ (Fin (pamStateDim m q n p)) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (tildeObjBox Ω G v α₁ α₂) u_star ∧
      Summable (fun k ↦ ‖u (k + 1) - u k‖) :=
  tendsto_critical_of_pam_bounded_with (isClosed_tildeFeasibleSetBox Ω G)
    (isSemialgebraic_tildeFeasibleSetBox Ω G) hρ₁ hρ₂ hρ₃ hc0 hstep hbdd

end PAMConvergence

/-! ### Non-Vacuity Domain Witness -/

section Witness

/-- Non-degenerate domain witness on `2 × 2 × 2` tensors with `v = 3 = 2p - 1`,
`Ω = {idx | idx.2.2 = 0}`, and `G(i, j, 0) = 1 / 2`, `G(i, j, 1) = 1`: jointly inhabits all
hypotheses of `tendsto_critical_of_pam_bounded_box`, converges to a nonzero feasible critical point
`u_star`, and separates `varTProd 3 X* Y*` from `tProd X* Y*`. -/
theorem exists_nontrivial_pam_convergent_witness :
    let Ω : Set (Fin 2 × Fin 2 × Fin 2) := {idx | idx.2.2 = 0}
    let G : RealTensor3 2 2 2 := fun _ _ k ↦ if k.1 = 0 then 1 / 2 else 1
    ∃ (ρ₁ ρ₂ ρ₃ : ℝ) (u : ℕ → EuclideanSpace ℝ (Fin (pamStateDim 2 1 2 2)))
      (u_star : EuclideanSpace ℝ (Fin (pamStateDim 2 1 2 2))),
      0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < ρ₃ ∧
      u 0 ∈ hatFeasibleSetBox Ω G ∧
      (∀ k, IsPAMStepBox Ω G 3 1 1 ρ₁ ρ₂ ρ₃ (u k) (u (k + 1))) ∧
      Bornology.IsBounded (Set.range u) ∧
      varTProd 3 (vecTensor3 (pamBlockX u_star)) (vecTensor3 (pamBlockY u_star)) ≠
        tProd (vecTensor3 (pamBlockX u_star)) (vecTensor3 (pamBlockY u_star)) ∧
      u_star ≠ 0 ∧ u_star ∈ hatFeasibleSetBox Ω G ∧
      Tendsto u atTop (𝓝 u_star) ∧
      (0 : EuclideanSpace ℝ (Fin (pamStateDim 2 1 2 2)) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (tildeObjBox Ω G 3 1 1) u_star ∧
      Summable (fun k ↦ ‖u (k + 1) - u k‖) := by
  dsimp only
  let Ω : Set (Fin 2 × Fin 2 × Fin 2) := {idx | idx.2.2 = 0}
  let G : RealTensor3 2 2 2 := fun _ _ k ↦ if k.1 = 0 then 1 / 2 else 1
  let X₀ : RealTensor3 2 1 2 := fun _ _ _ ↦ 1
  let Y₀ : RealTensor3 1 2 2 := fun _ _ _ ↦ 1 / 2
  let u₀ := pamAssemble (tensor3Vec X₀) (tensor3Vec Y₀) (tensor3Vec G)
  let u : ℕ → EuclideanSpace ℝ (Fin (pamStateDim 2 1 2 2)) := fun _ ↦ u₀
  have hcb : vecTensor3 (pamBlockC u₀) = G := by
    rw [show pamBlockC u₀ = tensor3Vec G from pamBlockC_pamAssemble _ _ _, vecTensor3_tensor3Vec]
  have hc0 : u 0 ∈ hatFeasibleSetBox Ω G := by
    refine ⟨fun i j k _ ↦ by rw [hcb], fun i j k _ ↦ ?_⟩
    rw [hcb]; dsimp only [G]; split_ifs <;> norm_num
  have hprod : varTProd 3 X₀ Y₀ = G := by
    ext i j k; fin_cases k
    · simp [varTProd_apply, varVecProd_apply, Fin.sum_univ_two, X₀, Y₀, G]
    · simp [varTProd_apply, varVecProd_apply, Fin.sum_univ_two, X₀, Y₀, G]; norm_num
  have hL : varTProd 3 (diffTensorLeft 2 2) G = 0 := by
    ext i j k; change frontalSlice (varTProd 3 (diffTensorLeft 2 2) G) k i j = 0
    rw [frontalSlice_varTProd_diffTensorLeft (by decide)]
    fin_cases i <;> simp [Matrix.mul_apply, tvDiffMatrix_apply, G, Fin.sum_univ_two]
  have hR : varTProd 3 G (diffTensorRight 2 2) = 0 := by
    ext i j k; change frontalSlice (varTProd 3 G (diffTensorRight 2 2)) k i j = 0
    rw [frontalSlice_varTProd_diffTensorRight (by decide)]
    fin_cases j <;> simp [Matrix.mul_apply, tvDiffMatrix_apply, G, Fin.sum_univ_two]
  have hu0_obj : tildeObjWith (tildeFeasibleSetBox Ω G) 3 1 1 u₀ = 0 := by
    rw [tildeObjWith, VariationalAnalysis.charIndicator_of_mem (hc0 : pamBlockC u₀ ∈ _), add_zero,
      show pamBlockX u₀ = tensor3Vec X₀ from pamBlockX_pamAssemble _ _ _,
      show pamBlockY u₀ = tensor3Vec Y₀ from pamBlockY_pamAssemble _ _ _,
      show pamBlockC u₀ = tensor3Vec G from pamBlockC_pamAssemble _ _ _]
    simp [tildeG_def, tildeH_def, hprod, hL, hR, tensor3FrobSq_def, tensor3L1Norm_def]
  have hobj_nn (w : EuclideanSpace ℝ (Fin (pamStateDim 2 1 2 2))) :
      (0 : EReal) ≤ tildeObjWith (tildeFeasibleSetBox Ω G) 3 1 1 w :=
    add_nonneg (EReal.coe_nonneg.2 (add_nonneg
      (mul_nonneg (by norm_num) (tensor3FrobSq_nonneg _)) (add_nonneg
        (mul_nonneg zero_le_one (tensor3L1Norm_nonneg _))
        (mul_nonneg zero_le_one (tensor3L1Norm_nonneg _)))))
      (VariationalAnalysis.charIndicator_nonneg _ _)
  have hz {ι : Type} [Fintype ι] (f : ι → ℝ) :
      tildeObjWith (tildeFeasibleSetBox Ω G) 3 1 1 u₀ +
        (((1 / 2 : ℝ) * ∑ i : ι, (f i - f i) ^ 2 : ℝ) : EReal) = 0 := by
    rw [hu0_obj]; simp
  have hstep : ∀ k, IsPAMStepBox Ω G 3 1 1 1 1 1 (u k) (u (k + 1)) := fun _ ↦ by
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      · dsimp only [u]; rw [pamAssemble_pamBlock, hz]
        exact add_nonneg (hobj_nn _) (EReal.coe_nonneg.2 (by positivity))
  have hbdd : Bornology.IsBounded (Set.range u) :=
    Set.range_const (ι := ℕ) (c := u₀) ▸ Bornology.isBounded_singleton
  obtain ⟨u_star, hu_star_mem, hconv, hcrit, hsumm⟩ :=
    tendsto_critical_of_pam_bounded_box Ω G zero_lt_one zero_lt_one zero_lt_one hc0 hstep hbdd
  have hu_eq : u_star = u₀ := tendsto_nhds_unique hconv tendsto_const_nhds
  have hX_star : vecTensor3 (pamBlockX u_star) = X₀ := by
    rw [hu_eq, pamBlockX_pamAssemble, vecTensor3_tensor3Vec]
  have hY_star : vecTensor3 (pamBlockY u_star) = Y₀ := by
    rw [hu_eq, pamBlockY_pamAssemble, vecTensor3_tensor3Vec]
  have hu_ne : u_star ≠ 0 := by
    intro h0
    have h0' := congrArg (fun z ↦ vecTensor3 (pamBlockX z) 0 0 0) h0
    rw [hX_star] at h0'
    have hzero : vecTensor3 (pamBlockX (0 : EuclideanSpace ℝ (Fin (pamStateDim 2 1 2 2))))
        0 0 0 = 0 := by
      simp only [vecTensor3_apply, pamBlockX]; exact PiLp.zero_apply _ _
    rw [hzero] at h0'
    exact one_ne_zero h0'
  have hvar_ne_t :
      varTProd 3 (vecTensor3 (pamBlockX u_star)) (vecTensor3 (pamBlockY u_star)) ≠
        tProd (vecTensor3 (pamBlockX u_star)) (vecTensor3 (pamBlockY u_star)) := by
    rw [hX_star, hY_star]
    intro heq
    have h0 := congrFun (congrFun (congrFun heq 0) 0) 0
    rw [hprod] at h0
    simp only [tProd_def, varTProd_apply, varVecProd_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      X₀, Y₀, G] at h0
    norm_num at h0
  exact ⟨1, 1, 1, u, u_star, zero_lt_one, zero_lt_one, zero_lt_one, hc0, hstep, hbdd,
    hvar_ne_t, hu_ne, hu_star_mem, hconv, hcrit, hsumm⟩

end Witness

end Papers.arxiv_2305_07837
