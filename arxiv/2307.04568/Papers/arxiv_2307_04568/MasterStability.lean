module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Timoteo
   Carletti, "Global synchronization on time-varying higher-order structures", arXiv:2307.04568
   (v1), https://arxiv.org/abs/2307.04568. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2307_04568.HigherOrderLaplacian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Natural Coupling, Regular Topologies, and Generalized Master Stability Equation

Formalizes Subsections II.A–II.B (Eqs. (10)–(18)) and Appendix A (Eqs. (A8)–(A9)) of
Anwar, Ghosh, and Carletti, *Global synchronization on time-varying higher-order structures*
(`arXiv:2307.04568v1`).

## Main Results
- `naturalCoupling_diagonalJacobianSum_eq` & `naturalCoupling_linearized_eq`: under natural
  coupling `h^{(d)}(x, ..., x) = h₁(x)` (Eq. (10)), every diagonal Jacobian sum equals `Dh₁(s)`
  and the linearized dynamics collapse to the effective symmetric negative-semidefinite Laplacian
  `M_{ij} = ∑ d, q_d L^{(d)}_{ij}` (Eqs. (11)–(12)).
- `regularTopology_linearized_eq`: under regular topologies `L^{(d)} = α_d L^{(1)}`, the
  linearized dynamics collapse to `L^{(1)}` paired with the weighted coupling Jacobian
  `J_{\hat{h}} = ∑ d, q_d α_d J_{h^{(d)}}` (Eqs. (15)–(16)).
- `connectionMatrix_skewSymmetric`, `connectionMatrix_zero_row`, `connectionMatrix_zero_col`:
  skew-symmetry `c_{αβ}(t) + c_{βα}(t) = 0` and vanishing first row/column
  `c_{0β}(t) = c_{α0}(t) = 0` for the time-varying eigenbasis projection matrix (Eqs. (13), (17)).
- `generalized_master_stability_iff`, `synchronous_mode_decoupled`, `transverse_modes_closed`:
  exact equivalence between the node-space linearized variational system and the Generalized
  Master Stability Equation (Eqs. (14), (18), (A9)), together with decoupling of the synchronous
  mode and closure of the transverse modes.
-/

namespace Papers.arxiv_2307_04568

public section

section NaturalAndRegular

/-- Natural coupling condition (Subsection II.A, Eq. (10)):
`h^{(d)}(x, ..., x) = h₁(x)` for every interaction order `d`. -/
def IsNaturalCoupling {E : Type*} {D : ℕ} (h : ∀ d : Fin D, (Fin (d.1 + 1) → E) → E)
    (h₁ : E → E) : Prop :=
  ∀ (d : Fin D) (x : E), h d (fun _ ↦ x) = h₁ x

@[simp]
theorem isNaturalCoupling_iff {E : Type*} {D : ℕ} (h : ∀ d : Fin D, (Fin (d.1 + 1) → E) → E)
    (h₁ : E → E) :
    IsNaturalCoupling h h₁ ↔ ∀ (d : Fin D) (x : E), h d (fun _ ↦ x) = h₁ x :=
  Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiating `h^{(d)}(x, ..., x) = h₁(x)` along the diagonal yields
`J_{h^{(d)}} = Dh₁(s)` for every interaction order `d`. -/
theorem naturalCoupling_diagonalJacobianSum_eq {D : ℕ}
    {h : ∀ d : Fin D, (Fin (d.1 + 1) → E) → E} {h₁ : E → E}
    (hnat : IsNaturalCoupling h h₁) {s : E}
    {dh : ∀ d : Fin D, (Fin (d.1 + 1) → E) →L[ℝ] E}
    (hdh : ∀ d : Fin D, HasFDerivAt (h d) (dh d) (fun _ ↦ s))
    {dh₁ : E →L[ℝ] E} (hdh₁ : HasFDerivAt h₁ dh₁ s) (d : Fin D) :
    diagonalJacobianSum (dh d) = dh₁ := by
  let diagCLM : E →L[ℝ] (Fin (d.1 + 1) → E) :=
    ContinuousLinearMap.pi fun _ : Fin (d.1 + 1) ↦ ContinuousLinearMap.id ℝ E
  have hcomp : HasFDerivAt (fun x : E ↦ h d (diagCLM x)) ((dh d).comp diagCLM) s :=
    (hdh d).comp s diagCLM.hasFDerivAt
  have heq : (fun x : E ↦ h d (diagCLM x)) = h₁ := by
    funext x
    exact hnat d x
  rw [heq] at hcomp
  have hunique : (dh d).comp diagCLM = dh₁ := hcomp.unique hdh₁
  ext v
  have hv := congr_arg (fun L : E →L[ℝ] E ↦ L v) hunique
  have hdecomp : diagCLM v = ∑ ℓ : Fin (d.1 + 1), Pi.single ℓ v := by
    funext m
    simp [diagCLM, Finset.sum_apply, Pi.single_apply]
  change (dh d) (diagCLM v) = dh₁ v at hv
  rw [hdecomp, map_sum] at hv
  simpa [diagonalJacobianSum_apply] using hv

/-- Effective higher-order Laplacian `M_{ij} = ∑ d : Fin D, q_d • L^{(d+1)}_{ij}`
for natural couplings (Eq. (12)). -/
noncomputable def effectiveNaturalLaplacian {n D : ℕ} (q : Fin D → ℝ)
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ d : Fin D, q d • laplacian (A d)

@[simp]
theorem effectiveNaturalLaplacian_apply {n D : ℕ} (q : Fin D → ℝ)
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1)) (i j : Fin n) :
    effectiveNaturalLaplacian q A i j = ∑ d : Fin D, q d * laplacian (A d) i j := by
  simp [effectiveNaturalLaplacian, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem effectiveNaturalLaplacian_symmetric {n D : ℕ} (q : Fin D → ℝ)
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1)) :
    Matrix.IsSymm (effectiveNaturalLaplacian q A) := by
  ext i j
  simp [Matrix.transpose_apply, (laplacian_symmetric (A _)).apply]

theorem effectiveNaturalLaplacian_row_sum_zero {n D : ℕ} (q : Fin D → ℝ)
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1)) (i : Fin n) :
    ∑ j : Fin n, effectiveNaturalLaplacian q A i j = 0 := by
  simp only [effectiveNaturalLaplacian_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [← Finset.mul_sum, laplacian_row_sum_zero, mul_zero]

theorem effectiveNaturalLaplacian_neg_semidefinite {n D : ℕ} {q : Fin D → ℝ}
    (hq : ∀ d : Fin D, 0 ≤ q d)
    {A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1)}
    (hA : ∀ d : Fin D, (A d).IsNonneg) (v : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, v i * effectiveNaturalLaplacian q A i j * v j ≤ 0 := by
  simp only [effectiveNaturalLaplacian_apply]
  have hrew :
      (∑ i : Fin n, ∑ j : Fin n, v i * (∑ d : Fin D, q d * laplacian (A d) i j) * v j) =
      ∑ d : Fin D, q d * ∑ i : Fin n, ∑ j : Fin n, v i * laplacian (A d) i j * v j := by
    have hinner : ∀ i j : Fin n,
        v i * (∑ d : Fin D, q d * laplacian (A d) i j) * v j =
          ∑ d : Fin D, q d * (v i * laplacian (A d) i j * v j) := fun i j ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    simp_rw [hinner]
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ d : Fin D, q d * (v i * laplacian (A d) i j * v j))
        = ∑ i : Fin n, ∑ d : Fin D, ∑ j : Fin n, q d * (v i * laplacian (A d) i j * v j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ d : Fin D, ∑ i : Fin n, ∑ j : Fin n, q d * (v i * laplacian (A d) i j * v j) :=
          Finset.sum_comm
      _ = ∑ d : Fin D, q d * ∑ i : Fin n, ∑ j : Fin n, v i * laplacian (A d) i j * v j := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hrew]
  refine Finset.sum_nonpos fun d _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos (hq d) (laplacian_neg_semidefinite (A d) (hA d) v)

/-- Linearized coupled dynamics under diffusive-like natural coupling collapse to the
single effective Laplacian `M` and `Dh₁(s)` (Subsection II.A, Eq. (11)). -/
theorem naturalCoupling_linearized_eq {n D : ℕ} {f h₁ : E → E} {q : Fin D → ℝ}
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1))
    {h : ∀ d : Fin D, (Fin (d.1 + 1) → E) → E}
    (hnat : IsNaturalCoupling h h₁)
    {s : E} {df : E →L[ℝ] E} (hdf : HasFDerivAt f df s)
    {dh : ∀ d : Fin D, (Fin (d.1 + 1) → E) →L[ℝ] E}
    (hdh : ∀ d : Fin D, HasFDerivAt (h d) (dh d) (fun _ ↦ s))
    {dh₁ : E →L[ℝ] E} (hdh₁ : HasFDerivAt h₁ dh₁ s) :
    HasFDerivAt (coupledVectorField f q A (fun d ↦ diffusiveCoupling (h d)))
      (ContinuousLinearMap.pi fun i : Fin n ↦
        df.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i) +
          ∑ j : Fin n, (effectiveNaturalLaplacian q A i j) •
            dh₁.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j))
      (fun _ ↦ s) := by
  have hmain := diffusive_hasFDerivAt (q := q) A hdf hdh
  convert hmain using 1
  ext δx i
  simp only [ContinuousLinearMap.pi_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, sum_apply, smul_apply, effectiveNaturalLaplacian_apply,
    naturalCoupling_diagonalJacobianSum_eq hnat hdh hdh₁]
  rw [add_right_inj]
  symm
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm (f := fun (d : Fin D) (j : Fin n) ↦
    q d • laplacian (A d) i j • dh₁ (δx j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mul_smul]

/-- Regular higher-order topology condition (Subsection II.B):
every higher-order Laplacian is proportional to the pairwise Laplacian `L^{(1)}`,
`L^{(d+1)} = α_d • L^{(1)}`. -/
def IsRegularTopology {n D : ℕ}
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1))
    (L₁ : Matrix (Fin n) (Fin n) ℝ) (α : Fin D → ℝ) : Prop :=
  ∀ d : Fin D, laplacian (A d) = α d • L₁

@[simp]
theorem isRegularTopology_iff {n D : ℕ}
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1))
    (L₁ : Matrix (Fin n) (Fin n) ℝ) (α : Fin D → ℝ) :
    IsRegularTopology A L₁ α ↔ ∀ d : Fin D, laplacian (A d) = α d • L₁ :=
  Iff.rfl

/-- Weighted coupling Jacobian `J_{\hat{h}} = ∑ d : Fin D, (q_d * α_d) • J_{h^{(d)}}`
for regular topologies (Subsection II.B, Eq. (16)). -/
@[expose] noncomputable def weightedCouplingJacobian {D : ℕ} (q α : Fin D → ℝ)
    (dh : ∀ d : Fin D, (Fin (d.1 + 1) → E) →L[ℝ] E) : E →L[ℝ] E :=
  ∑ d : Fin D, (q d * α d) • diagonalJacobianSum (dh d)

@[simp]
theorem weightedCouplingJacobian_apply {D : ℕ} (q α : Fin D → ℝ)
    (dh : ∀ d : Fin D, (Fin (d.1 + 1) → E) →L[ℝ] E) (v : E) :
    weightedCouplingJacobian q α dh v =
      ∑ d : Fin D, (q d * α d) • diagonalJacobianSum (dh d) v := by
  simp [weightedCouplingJacobian]

/-- Linearized coupled dynamics under diffusive-like coupling on a regular topology
collapse to `L^{(1)}` paired with `J_{\hat{h}}` (Subsection II.B, Eq. (15)). -/
theorem regularTopology_linearized_eq {n D : ℕ} {f : E → E} {q α : Fin D → ℝ}
    (A : ∀ d : Fin D, SymmetricHigherOrderTensor n (d.1 + 1))
    (L₁ : Matrix (Fin n) (Fin n) ℝ)
    (hreg : IsRegularTopology A L₁ α)
    {h : ∀ d : Fin D, (Fin (d.1 + 1) → E) → E}
    {s : E} {df : E →L[ℝ] E} (hdf : HasFDerivAt f df s)
    {dh : ∀ d : Fin D, (Fin (d.1 + 1) → E) →L[ℝ] E}
    (hdh : ∀ d : Fin D, HasFDerivAt (h d) (dh d) (fun _ ↦ s)) :
    HasFDerivAt (coupledVectorField f q A (fun d ↦ diffusiveCoupling (h d)))
      (ContinuousLinearMap.pi fun i : Fin n ↦
        df.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i) +
          ∑ j : Fin n, (L₁ i j) •
            (weightedCouplingJacobian q α dh).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j))
      (fun _ ↦ s) := by
  have hmain := diffusive_hasFDerivAt (q := q) A hdf hdh
  convert hmain using 1
  ext δx i
  simp only [ContinuousLinearMap.pi_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, sum_apply, smul_apply, weightedCouplingJacobian_apply]
  rw [add_right_inj]
  have hrew :
      (∑ j : Fin n, L₁ i j • ∑ d : Fin D, (q d * α d) • diagonalJacobianSum (dh d) (δx j)) =
      ∑ d : Fin D, q d • ∑ j : Fin n, laplacian (A d) i j • diagonalJacobianSum (dh d) (δx j) := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hreg d, Matrix.smul_apply, smul_eq_mul, smul_smul, smul_smul]
    congr 1
    ring
  exact hrew

end NaturalAndRegular

section MasterStabilityEquation

/-- Time-varying orthonormal eigenbasis `{φ^{(α)}(t)}_{α ∈ Fin (n + 1)}` of a time-varying
`(n + 1) × (n + 1)` symmetric Laplacian `L(t)` on `n + 1` nodes (Subsections II.A–II.B and
Appendix A). Mode `α = 0` is the normalized constant synchronous eigenvector
`φ^{(0)}(t) = (1 / √(n + 1)) (1, ..., 1)ᵀ` with eigenvalue `μ^{(0)}(t) = 0`. -/
structure TimeVaryingEigenbasis (n : ℕ) where
  /-- Time-varying Laplacian matrix `L(t)`. -/
  L : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  /-- Basis components `φ t α i = (φ^{(α)}(t))_i`. -/
  φ : ℝ → Fin (n + 1) → Fin (n + 1) → ℝ
  /-- Time derivatives `φ' t α i = d(φ^{(α)}_i)/dt(t)`. -/
  φ' : ℝ → Fin (n + 1) → Fin (n + 1) → ℝ
  /-- Differentiability of each eigenvector entry in `t`. -/
  hasDeriv : ∀ (t : ℝ) (α i : Fin (n + 1)), HasDerivAt (fun τ ↦ φ τ α i) (φ' t α i) t
  /-- Orthonormality `⟨φ^{(α)}(t), φ^{(β)}(t)⟩ = δ_{αβ}`. -/
  orthonormal : ∀ (t : ℝ) (α β : Fin (n + 1)),
    ∑ i : Fin (n + 1), φ t α i * φ t β i = if α = β then 1 else 0
  /-- Completeness `∑ α, φ^{(α)}_i(t) φ^{(α)}_j(t) = δ_{ij}`. -/
  complete : ∀ (t : ℝ) (i j : Fin (n + 1)),
    ∑ α : Fin (n + 1), φ t α i * φ t α j = if i = j then 1 else 0
  /-- Normalized constant synchronous eigenvector `φ^{(0)}(t) = (n + 1)^{-1/2} (1, ..., 1)ᵀ`. -/
  sync_mode_const : ∀ (t : ℝ) (i : Fin (n + 1)),
    φ t 0 i = 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)
  /-- Time-varying eigenvalues `μ^{(α)}(t)`. -/
  eigenvalues : ℝ → Fin (n + 1) → ℝ
  /-- Zero eigenvalue for the synchronous mode `μ^{(0)}(t) = 0`. -/
  eigenvalue_zero : ∀ t : ℝ, eigenvalues t 0 = 0
  /-- Eigenvalue equation `L(t) φ^{(α)}(t) = μ^{(α)}(t) φ^{(α)}(t)`. -/
  isEigenbasis : ∀ (t : ℝ) (α i : Fin (n + 1)),
    ∑ j : Fin (n + 1), L t i j * φ t α j = eigenvalues t α * φ t α i

/-- Time-dependent eigenvector projection (connection) matrix (Eqs. (13), (17), (A8)):
`c_{αβ}(t) = ⟨dφ^{(α)}/dt(t), φ^{(β)}(t)⟩`. -/
noncomputable def connectionMatrix {n : ℕ} (B : TimeVaryingEigenbasis n) (t : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun α β ↦ ∑ i : Fin (n + 1), B.φ' t α i * B.φ t β i

theorem connectionMatrix_apply {n : ℕ} (B : TimeVaryingEigenbasis n) (t : ℝ)
    (α β : Fin (n + 1)) :
    connectionMatrix B t α β = ∑ i : Fin (n + 1), B.φ' t α i * B.φ t β i := by
  simp only [connectionMatrix, Matrix.of_apply]

/-- Expansion of `dφ^{(α)}/dt(t)` in the orthonormal eigenbasis `{φ^{(β)}(t)}`
(Eqs. (13), (17), (A8)). -/
theorem deriv_basis_eq_sum_connection {n : ℕ} (B : TimeVaryingEigenbasis n)
    (t : ℝ) (α i : Fin (n + 1)) :
    B.φ' t α i = ∑ β : Fin (n + 1), connectionMatrix B t α β * B.φ t β i := by
  simp only [connectionMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin (n + 1),
      (∑ β : Fin (n + 1), B.φ' t α j * B.φ t β j * B.φ t β i) =
      B.φ' t α j * if j = i then 1 else 0 := by
    intro j
    have hmul : ∀ β : Fin (n + 1),
        B.φ' t α j * B.φ t β j * B.φ t β i = B.φ' t α j * (B.φ t β j * B.φ t β i) := by
      intro β; ring
    simp_rw [hmul, ← Finset.mul_sum, B.complete t j i]
  simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Skew-symmetry of the connection matrix (Subsections II.A–II.B & Appendix A):
`c_{αβ}(t) + c_{βα}(t) = 0`. -/
theorem connectionMatrix_skewSymmetric {n : ℕ} (B : TimeVaryingEigenbasis n)
    (t : ℝ) (α β : Fin (n + 1)) :
    connectionMatrix B t α β + connectionMatrix B t β α = 0 := by
  have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ i : Fin (n + 1), B.φ τ α i * B.φ τ β i)
      (∑ i : Fin (n + 1), (B.φ' t α i * B.φ t β i + B.φ t α i * B.φ' t β i)) t := by
    have hfn : (∑ i : Fin (n + 1), fun τ : ℝ ↦ B.φ τ α i * B.φ τ β i) =
        fun τ : ℝ ↦ ∑ i : Fin (n + 1), B.φ τ α i * B.φ τ β i := by
      funext τ; exact Finset.sum_apply τ Finset.univ _
    rw [← hfn]
    exact HasDerivAt.sum (u := Finset.univ) fun i _ ↦
      (B.hasDeriv t α i).mul (B.hasDeriv t β i)
  have hconst : (fun τ : ℝ ↦ ∑ i : Fin (n + 1), B.φ τ α i * B.φ τ β i) =
      fun _ : ℝ ↦ (if α = β then (1 : ℝ) else 0) := by
    funext τ; exact B.orthonormal τ α β
  rw [hconst] at hsum
  have h0 : ∑ i : Fin (n + 1), (B.φ' t α i * B.φ t β i + B.φ t α i * B.φ' t β i) = 0 :=
    hsum.unique (hasDerivAt_const t (if α = β then (1 : ℝ) else 0))
  rw [Finset.sum_add_distrib] at h0
  simp only [connectionMatrix_apply]
  convert h0 using 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The zeroth row of the connection matrix vanishes: `c_{0β}(t) = 0`. -/
theorem connectionMatrix_zero_row {n : ℕ} (B : TimeVaryingEigenbasis n)
    (t : ℝ) (β : Fin (n + 1)) :
    connectionMatrix B t 0 β = 0 := by
  have hφ'0 : ∀ i : Fin (n + 1), B.φ' t 0 i = 0 := by
    intro i
    have hd := B.hasDeriv t 0 i
    have hconst : (fun τ : ℝ ↦ B.φ τ 0 i) = fun _ : ℝ ↦ 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      funext τ; exact B.sync_mode_const τ i
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const t _)
  simp [connectionMatrix_apply, hφ'0]

/-- The zeroth column of the connection matrix vanishes: `c_{α0}(t) = 0`. -/
theorem connectionMatrix_zero_col {n : ℕ} (B : TimeVaryingEigenbasis n)
    (t : ℝ) (α : Fin (n + 1)) :
    connectionMatrix B t α 0 = 0 := by
  have hskew := connectionMatrix_skewSymmetric B t α 0
  rw [connectionMatrix_zero_row B t α, add_zero] at hskew
  exact hskew

section ModalProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reconstruction of node perturbations `δx_i = ∑ α, φ^{(α)}_i(t) • δxHat_α`. -/
def basisExpand {n : ℕ} (B : TimeVaryingEigenbasis n) (t : ℝ)
    (δxHat : Fin (n + 1) → E) (i : Fin (n + 1)) : E :=
  ∑ α : Fin (n + 1), (B.φ t α i) • δxHat α

@[simp]
theorem basisExpand_apply {n : ℕ} (B : TimeVaryingEigenbasis n) (t : ℝ)
    (δxHat : Fin (n + 1) → E) (i : Fin (n + 1)) :
    basisExpand B t δxHat i = ∑ α : Fin (n + 1), (B.φ t α i) • δxHat α := by
  simp only [basisExpand]

/-- Projection of node perturbations onto the eigenbasis
`δxHat_β = ∑ i, φ^{(β)}_i(t) • δx_i`. -/
def basisProject {n : ℕ} (B : TimeVaryingEigenbasis n) (t : ℝ)
    (δx : Fin (n + 1) → E) (β : Fin (n + 1)) : E :=
  ∑ i : Fin (n + 1), (B.φ t β i) • δx i

@[simp]
theorem basisProject_apply {n : ℕ} (B : TimeVaryingEigenbasis n) (t : ℝ)
    (δx : Fin (n + 1) → E) (β : Fin (n + 1)) :
    basisProject B t δx β = ∑ i : Fin (n + 1), (B.φ t β i) • δx i := by
  simp only [basisProject]

theorem basisProject_basisExpand {n : ℕ} (B : TimeVaryingEigenbasis n) (t : ℝ)
    (δxHat : Fin (n + 1) → E) (β : Fin (n + 1)) :
    basisProject B t (basisExpand B t δxHat) β = δxHat β := by
  simp only [basisProject_apply, basisExpand_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ α : Fin (n + 1),
      (∑ i : Fin (n + 1), (B.φ t β i * B.φ t α i) • δxHat α) =
      (if α = β then (1 : ℝ) else 0) • δxHat α := by
    intro α
    rw [← Finset.sum_smul]
    congr 1
    simpa [mul_comm] using B.orthonormal t α β
  simp_rw [hterm, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem basisExpand_basisProject {n : ℕ} (B : TimeVaryingEigenbasis n) (t : ℝ)
    (δx : Fin (n + 1) → E) (i : Fin (n + 1)) :
    basisExpand B t (basisProject B t δx) i = δx i := by
  simp only [basisExpand_apply, basisProject_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin (n + 1),
      (∑ α : Fin (n + 1), (B.φ t α i * B.φ t α j) • δx j) =
      (if j = i then (1 : ℝ) else 0) • δx j := by
    intro j
    rw [← Finset.sum_smul]
    congr 1
    simpa [mul_comm] using B.complete t j i
  simp_rw [hterm, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Generalized Master Stability Equation equivalence** (Eqs. (14), (18), and (A9)):
for modal coordinates `δxHat : ℝ → Fin (n + 1) → E` with time derivative `δxHat' t β`, the
node-space perturbation `δx_i(t) = ∑ α, φ^{(α)}_i(t) • δxHat_α(t)` satisfies the linearized
variational equation
`d(δx_i)/dt = J_f δx_i + ∑ j, L_{ij}(t) J_h δx_j`
if and only if `δxHat` satisfies the Generalized Master Stability Equation
`d(δxHat_β)/dt = ∑ α, c_{βα}(t) δxHat_α + [J_f + μ^{(β)}(t) J_h] δxHat_β`. -/
theorem generalized_master_stability_iff {n : ℕ} (B : TimeVaryingEigenbasis n)
    (Jf Jh : E →L[ℝ] E) (δxHat δxHat' : ℝ → Fin (n + 1) → E)
    (hδxHat : ∀ (t : ℝ) (α : Fin (n + 1)),
      HasDerivAt (fun τ ↦ δxHat τ α) (δxHat' t α) t) (t : ℝ) :
    (∀ i : Fin (n + 1),
      HasDerivAt (fun τ ↦ basisExpand B τ (δxHat τ) i)
        (Jf (basisExpand B t (δxHat t) i) +
          ∑ j : Fin (n + 1), (B.L t i j) • Jh (basisExpand B t (δxHat t) j)) t) ↔
    (∀ β : Fin (n + 1),
      δxHat' t β = ∑ α : Fin (n + 1), (connectionMatrix B t β α) • δxHat t α +
        (Jf (δxHat t β) + (B.eigenvalues t β) • Jh (δxHat t β))) := by
  have hderiv_expand : ∀ i : Fin (n + 1),
      HasDerivAt (fun τ ↦ basisExpand B τ (δxHat τ) i)
        (∑ β : Fin (n + 1), (B.φ t β i) •
          (δxHat' t β - ∑ α : Fin (n + 1), (connectionMatrix B t β α) • δxHat t α)) t := by
    intro i
    have hsum : HasDerivAt
        (fun τ ↦ ∑ α : Fin (n + 1), (B.φ τ α i) • δxHat τ α)
        (∑ α : Fin (n + 1), ((B.φ t α i) • δxHat' t α + (B.φ' t α i) • δxHat t α)) t := by
      have hfn : (∑ α : Fin (n + 1), fun τ : ℝ ↦ (B.φ τ α i) • δxHat τ α) =
          fun τ : ℝ ↦ ∑ α : Fin (n + 1), (B.φ τ α i) • δxHat τ α := by
        funext τ; exact Finset.sum_apply τ Finset.univ _
      rw [← hfn]
      exact HasDerivAt.sum (u := Finset.univ) fun α _ ↦
        (B.hasDeriv t α i).smul (hδxHat t α)
    have hrew_d :
        (∑ β : Fin (n + 1), (B.φ t β i) •
          (δxHat' t β - ∑ α : Fin (n + 1), (connectionMatrix B t β α) • δxHat t α)) =
        ∑ α : Fin (n + 1), ((B.φ t α i) • δxHat' t α + (B.φ' t α i) • δxHat t α) := by
      rw [Finset.sum_congr rfl fun β _ ↦ smul_sub _ _ _, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, sub_eq_add_neg, add_right_inj]
      symm
      rw [Finset.sum_congr rfl fun α _ ↦ by
        rw [deriv_basis_eq_sum_connection B t, Finset.sum_smul]]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hskew : connectionMatrix B t α β = -connectionMatrix B t β α :=
        eq_neg_of_add_eq_zero_left (connectionMatrix_skewSymmetric B t α β)
      rw [hskew, neg_mul, mul_comm (connectionMatrix B t β α), neg_smul, smul_smul]
    rw [hrew_d]
    exact hsum
  have hrhs_expand : ∀ i : Fin (n + 1),
      (Jf (basisExpand B t (δxHat t) i) +
        ∑ j : Fin (n + 1), (B.L t i j) • Jh (basisExpand B t (δxHat t) j)) =
      ∑ β : Fin (n + 1), (B.φ t β i) •
        (Jf (δxHat t β) + (B.eigenvalues t β) • Jh (δxHat t β)) := by
    intro i
    simp only [basisExpand_apply, map_sum, map_smul, smul_add, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [mul_comm]
    exact B.isEigenbasis t β i
  constructor
  · intro hnode β
    have hcoeff : ∀ i : Fin (n + 1),
        (∑ γ : Fin (n + 1), (B.φ t γ i) •
          (δxHat' t γ - ∑ α : Fin (n + 1), (connectionMatrix B t γ α) • δxHat t α)) =
        ∑ γ : Fin (n + 1), (B.φ t γ i) •
          (Jf (δxHat t γ) + (B.eigenvalues t γ) • Jh (δxHat t γ)) := by
      intro i
      rw [← hrhs_expand i]
      exact (hderiv_expand i).unique (hnode i)
    have hproj := congr_arg (fun f : Fin (n + 1) → E ↦ basisProject B t f β) (funext hcoeff)
    change basisProject B t (basisExpand B t
        (fun γ ↦ δxHat' t γ - ∑ α : Fin (n + 1), (connectionMatrix B t γ α) • δxHat t α)) β =
      basisProject B t (basisExpand B t
        (fun γ ↦ Jf (δxHat t γ) + (B.eigenvalues t γ) • Jh (δxHat t γ))) β at hproj
    rw [basisProject_basisExpand, basisProject_basisExpand] at hproj
    exact sub_eq_iff_eq_add'.mp hproj
  · intro hmodal i
    have heq :
        (∑ β : Fin (n + 1), (B.φ t β i) •
          (δxHat' t β - ∑ α : Fin (n + 1), (connectionMatrix B t β α) • δxHat t α)) =
        Jf (basisExpand B t (δxHat t) i) +
          ∑ j : Fin (n + 1), (B.L t i j) • Jh (basisExpand B t (δxHat t) j) := by
      rw [hrhs_expand i]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hmodal β, add_sub_cancel_left]
    rw [← heq]
    exact hderiv_expand i

/-- **Natural-coupling Master Stability Equation** (Subsection II.A, Eqs. (11) and (14)):
linearizing the coupled vector field under diffusive-like natural coupling
`h^{(d)}(x,...,x) = h₁(x)` and projecting onto a `TimeVaryingEigenbasis` of
`M(t) = ∑ d, q_d L^{(d+1)}(t)` recovers the Generalized Master Stability Equation
with `Jh = Dh₁(s)`. -/
theorem naturalCoupling_master_stability_iff {n D : ℕ} {f h₁ : E → E} {q : Fin D → ℝ}
    {A : ℝ → ∀ d : Fin D, SymmetricHigherOrderTensor (n + 1) (d.1 + 1)}
    {h : ∀ d : Fin D, (Fin (d.1 + 1) → E) → E}
    (hnat : IsNaturalCoupling h h₁)
    (B : TimeVaryingEigenbasis n)
    (hB : ∀ t, B.L t = effectiveNaturalLaplacian q (A t))
    {s : E} {df : E →L[ℝ] E} (hdf : HasFDerivAt f df s)
    {dh : ∀ d : Fin D, (Fin (d.1 + 1) → E) →L[ℝ] E}
    (hdh : ∀ d : Fin D, HasFDerivAt (h d) (dh d) (fun _ ↦ s))
    {dh₁ : E →L[ℝ] E} (hdh₁ : HasFDerivAt h₁ dh₁ s)
    (δxHat δxHat' : ℝ → Fin (n + 1) → E)
    (hδxHat : ∀ (t : ℝ) (α : Fin (n + 1)), HasDerivAt (fun τ ↦ δxHat τ α) (δxHat' t α) t)
    (t : ℝ) :
    (∀ i : Fin (n + 1),
      HasDerivAt (fun τ ↦ basisExpand B τ (δxHat τ) i)
        (fderiv ℝ (coupledVectorField f q (A t) (fun d ↦ diffusiveCoupling (h d)))
          (fun _ ↦ s) (basisExpand B t (δxHat t)) i) t) ↔
    (∀ β : Fin (n + 1),
      δxHat' t β = ∑ α : Fin (n + 1), (connectionMatrix B t β α) • δxHat t α +
        (df (δxHat t β) + (B.eigenvalues t β) • dh₁ (δxHat t β))) := by
  have hfderiv := (naturalCoupling_linearized_eq (q := q) (A t) hnat hdf hdh hdh₁).fderiv
  have hrhs : ∀ i : Fin (n + 1),
      fderiv ℝ (coupledVectorField f q (A t) (fun d ↦ diffusiveCoupling (h d)))
        (fun _ ↦ s) (basisExpand B t (δxHat t)) i =
      df (basisExpand B t (δxHat t) i) +
        ∑ j : Fin (n + 1), (B.L t i j) • dh₁ (basisExpand B t (δxHat t) j) := by
    intro i
    rw [hfderiv, hB t]
    simp
  simp_rw [hrhs]
  exact generalized_master_stability_iff B df dh₁ δxHat δxHat' hδxHat t

/-- **Regular-topology Master Stability Equation** (Subsection II.B, Eqs. (15) and (18)):
linearizing the coupled vector field on a regular topology `L^{(d+1)}(t) = α_d L₁(t)` and
projecting onto a `TimeVaryingEigenbasis` of `L₁(t)` recovers the Generalized Master Stability
Equation with `Jh = J_{\hat{h}} = weightedCouplingJacobian q α dh`. -/
theorem regularTopology_master_stability_iff {n D : ℕ} {f : E → E} {q α : Fin D → ℝ}
    {A : ℝ → ∀ d : Fin D, SymmetricHigherOrderTensor (n + 1) (d.1 + 1)}
    (B : TimeVaryingEigenbasis n)
    (hreg : ∀ t, IsRegularTopology (A t) (B.L t) α)
    {h : ∀ d : Fin D, (Fin (d.1 + 1) → E) → E}
    {s : E} {df : E →L[ℝ] E} (hdf : HasFDerivAt f df s)
    {dh : ∀ d : Fin D, (Fin (d.1 + 1) → E) →L[ℝ] E}
    (hdh : ∀ d : Fin D, HasFDerivAt (h d) (dh d) (fun _ ↦ s))
    (δxHat δxHat' : ℝ → Fin (n + 1) → E)
    (hδxHat : ∀ (t : ℝ) (α : Fin (n + 1)), HasDerivAt (fun τ ↦ δxHat τ α) (δxHat' t α) t)
    (t : ℝ) :
    (∀ i : Fin (n + 1),
      HasDerivAt (fun τ ↦ basisExpand B τ (δxHat τ) i)
        (fderiv ℝ (coupledVectorField f q (A t) (fun d ↦ diffusiveCoupling (h d)))
          (fun _ ↦ s) (basisExpand B t (δxHat t)) i) t) ↔
    (∀ β : Fin (n + 1),
      δxHat' t β = ∑ γ : Fin (n + 1), (connectionMatrix B t β γ) • δxHat t γ +
        (df (δxHat t β) +
          (B.eigenvalues t β) • weightedCouplingJacobian q α dh (δxHat t β))) := by
  have hfderiv := (regularTopology_linearized_eq (q := q) (A t) (B.L t) (hreg t) hdf hdh).fderiv
  have hrhs : ∀ i : Fin (n + 1),
      fderiv ℝ (coupledVectorField f q (A t) (fun d ↦ diffusiveCoupling (h d)))
        (fun _ ↦ s) (basisExpand B t (δxHat t)) i =
      df (basisExpand B t (δxHat t) i) +
        ∑ j : Fin (n + 1), (B.L t i j) •
          weightedCouplingJacobian q α dh (basisExpand B t (δxHat t) j) := by
    intro i
    rw [hfderiv]
    simp
  simp_rw [hrhs]
  exact generalized_master_stability_iff B df (weightedCouplingJacobian q α dh) δxHat δxHat'
    hδxHat t

/-- **Additive-difference non-invasive Master Stability Equation** (repaired Appendix A,
Eq. (A9)): linearizing `g^{(d)}(x₀,...,x_d) = ∑ ℓ, φ(x₀ - x_{ℓ+1})` and projecting onto a
`TimeVaryingEigenbasis` of `G(t) = effectiveAdditiveLaplacian q (A t)` yields
`d(δxHat_β)/dt = ∑ γ, c_{βγ}(t) δxHat_γ + [Df(s) - μ^{(β)}(t) Dφ(0)] δxHat_β`. -/
theorem additiveDifference_master_stability_iff {n D : ℕ} {f φ : E → E} {q : Fin D → ℝ}
    {A : ℝ → ∀ d : Fin D, SymmetricHigherOrderTensor (n + 1) (d.1 + 1)}
    (hφ0 : φ 0 = 0)
    (B : TimeVaryingEigenbasis n)
    (hB : ∀ t, B.L t = effectiveAdditiveLaplacian q (A t))
    {s : E} {df : E →L[ℝ] E} (hdf : HasFDerivAt f df s)
    {dφ : E →L[ℝ] E} (hdφ : HasFDerivAt φ dφ 0)
    (δxHat δxHat' : ℝ → Fin (n + 1) → E)
    (hδxHat : ∀ (t : ℝ) (α : Fin (n + 1)), HasDerivAt (fun τ ↦ δxHat τ α) (δxHat' t α) t)
    (t : ℝ) :
    (∀ i : Fin (n + 1),
      HasDerivAt (fun τ ↦ basisExpand B τ (δxHat τ) i)
        (fderiv ℝ (coupledVectorField f q (A t) (fun _ ↦ additiveDifferenceCoupling φ))
          (fun _ ↦ s) (basisExpand B t (δxHat t)) i) t) ↔
    (∀ β : Fin (n + 1),
      δxHat' t β = ∑ γ : Fin (n + 1), (connectionMatrix B t β γ) • δxHat t γ +
        (df (δxHat t β) - (B.eigenvalues t β) • dφ (δxHat t β))) := by
  have hfderiv := (additiveDifference_hasFDerivAt (q := q) (A t) hφ0 hdf hdφ).fderiv
  have hrhs : ∀ i : Fin (n + 1),
      fderiv ℝ (coupledVectorField f q (A t) (fun _ ↦ additiveDifferenceCoupling φ))
        (fun _ ↦ s) (basisExpand B t (δxHat t)) i =
      df (basisExpand B t (δxHat t) i) +
        ∑ j : Fin (n + 1), (B.L t i j) • (-dφ) (basisExpand B t (δxHat t) j) := by
    intro i
    rw [hfderiv, hB t]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  simp_rw [hrhs]
  have hmse := generalized_master_stability_iff B df (-dφ) δxHat δxHat' hδxHat t
  simpa [sub_eq_add_neg] using hmse

/-- **Synchronous mode decoupling** (Subsections II.A–II.B): because `μ^{(0)}(t) = 0` and
`c_{0α}(t) = 0`, the synchronous perturbation coordinate `δxHat_0` evolves purely according to
the uncoupled variational equation `d(δxHat_0)/dt = J_f(δxHat_0)`. -/
theorem synchronous_mode_decoupled {n : ℕ} (B : TimeVaryingEigenbasis n)
    (Jf Jh : E →L[ℝ] E) (δxHat δxHat' : ℝ → Fin (n + 1) → E)
    (hmodal : ∀ (t : ℝ) (β : Fin (n + 1)),
      δxHat' t β = ∑ α : Fin (n + 1), (connectionMatrix B t β α) • δxHat t α +
        (Jf (δxHat t β) + (B.eigenvalues t β) • Jh (δxHat t β))) (t : ℝ) :
    δxHat' t 0 = Jf (δxHat t 0) := by
  rw [hmodal t 0]
  simp [connectionMatrix_zero_row, B.eigenvalue_zero]

/-- **Transverse mode closure** (Subsections II.A–II.B): because `c_{β0}(t) = 0`, the `n`
transverse modes `δxHat_{α.succ}` (`α : Fin n`) form a closed non-autonomous linear system
independent of the synchronous mode `δxHat_0`. -/
theorem transverse_modes_closed {n : ℕ} (B : TimeVaryingEigenbasis n)
    (Jf Jh : E →L[ℝ] E) (δxHat δxHat' : ℝ → Fin (n + 1) → E)
    (hmodal : ∀ (t : ℝ) (β : Fin (n + 1)),
      δxHat' t β = ∑ α : Fin (n + 1), (connectionMatrix B t β α) • δxHat t α +
        (Jf (δxHat t β) + (B.eigenvalues t β) • Jh (δxHat t β)))
    (t : ℝ) (β : Fin n) :
    δxHat' t β.succ =
      ∑ α : Fin n, (connectionMatrix B t β.succ α.succ) • δxHat t α.succ +
        (Jf (δxHat t β.succ) + (B.eigenvalues t β.succ) • Jh (δxHat t β.succ)) := by
  rw [hmodal t β.succ, Fin.sum_univ_succ]
  simp [connectionMatrix_zero_col]

end ModalProjection

end MasterStabilityEquation

end

end Papers.arxiv_2307_04568
