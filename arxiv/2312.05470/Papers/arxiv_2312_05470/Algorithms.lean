/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.GershgorinRadius
public import PaperLib.Analysis.Matrix.LogDetSubmodular
public import PaperLib.LinearAlgebra.Matrix.MMatrixSchur
public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import Papers.arxiv_2312_05470.ContractionMatrix
public import Papers.arxiv_2312_05470.OptimalTime
public import Papers.arxiv_2312_05470.RateConstantMatrix
public import Papers.arxiv_2312_05470.SimplexProjection
public import Papers.arxiv_2312_05470.WeightedNorms
public import Papers.arxiv_2312_05470.WeightedSpace
public import Papers.arxiv_2312_05470.WeightedSpectrum

/-!
# RCMC Algorithm, Reference-Time Monotonicity, and Incremental `π`-Cholesky Update

Formalizes Algorithm 1 and the incremental `π`-Cholesky decomposition of `-K` (`main.tex` §3.1,
§5.1; `StabilizationAndDPP` and `RankOneUpdateM` formalize §5.2–§5.3 and `supplement.tex` §E–§F):

1. **Algorithm 1 & reference times (`§3.1`, `alg:improved`, `def:t-k-diag`, `def:t-k-eig`)**:
   `RCMCTimeMode`, rank-1 Schur step `improvedUpdateD` and bridge to `schurComplement`,
   invertibility of `K_{insert j S, insert j S}` for nonzero pivot `D_{jj}`, `rcmcRefTimeDiag`,
   `rcmcRefTimeEigen`, `rcmcRefTimeGershgorin`, `rcmcStepTime`, `rcmcApproxSol`, valid traces
   `IsImprovedRCMCTrace`, executable loop `algImprovedRun`, and monotonicity of `t^{(k)}_{diag}`
   and `t^{(k)}_{eigen}` (`0 = t^{(0)} < t^{(1)} ≤ …` when active).
2. **Incremental `π`-Cholesky update of `-K` (`§5.1`, `prop:incremental-update-cholesky`)**:
   `IsPiCholeskyFactor`, `incrementalCholeskyCol`, `incrementalCholeskyMat`, `eq:update-cholesky`,
   `eq:update-cholesky-L`, `prop_incremental_update_cholesky`, and fast-block Cholesky corollary.
-/

public section
noncomputable section
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2312_05470

private lemma diag_mul_diag_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {u v : ι → ℝ}
    (h : ∀ i, u i * v i = 1) : Matrix.diagonal u * Matrix.diagonal v = 1 := by
  rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ u i * v i) = fun _ ↦ 1 from funext h,
    Matrix.diagonal_one]

private lemma inv_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℝ}
    (hu : ∀ i, u i ≠ 0) : (Matrix.diagonal u)⁻¹ = Matrix.diagonal (fun i ↦ (u i)⁻¹) :=
  Matrix.inv_eq_right_inv (diag_mul_diag_eq_one fun i ↦ mul_inv_cancel₀ (hu i))

private lemma perronRoot_zero_of_isEmpty {α : Type*} [Fintype α] [IsEmpty α]
    (A : Matrix α α ℝ) : A.perronRoot = 0 :=
  le_antisymm (A.perronRoot_le_gershgorinSpectralBound.trans_eq
    (Matrix.gershgorinSpectralBound_of_isEmpty A)) (Matrix.perronRoot_nonneg A)

private lemma perronRoot_neg_eq {α : Type*} [Fintype α] {π : α → ℝ} (hπ : ∀ x, 0 < π x)
    {A : Matrix α α ℝ} (hsa : IsPiSelfAdjoint π A) : (-A).perronRoot = A.perronRoot := by
  rw [← piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπ hsa.neg,
    ← piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπ hsa,
    show (-A : Matrix α α ℝ) = (-1 : ℝ) • A by simp, piOpNorm_smul hπ hπ, abs_neg, abs_one,
    one_mul]

private lemma perronRoot_submatrix_equiv_eq {α β : Type*} [Fintype α] [Fintype β]
    {π : β → ℝ} (hπ : ∀ y, 0 < π y) {A : Matrix β β ℝ} (hsa : IsPiSelfAdjoint π A)
    (e : α ≃ β) : (A.submatrix e e).perronRoot = A.perronRoot := by
  have hπe : ∀ x, 0 < (π ∘ e) x := fun x ↦ hπ (e x)
  rw [← piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπe (hsa.submatrix e),
    ← piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπ hsa]
  refine le_antisymm (piOpNorm_submatrix_le hπ hπ A e.injective e.injective) ?_
  have h := piOpNorm_submatrix_le hπe hπe (A.submatrix e e) e.symm.injective e.symm.injective
  rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id,
    show (π ∘ e) ∘ e.symm = π from funext fun y ↦ by simp] at h

private lemma finsetSchurComplement_congr {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) {I₁ I₂ : Finset α} (hI : I₁ = I₂)
    (u₁ v₁ : ↥(I₁ᶜ : Finset α)) (u₂ v₂ : ↥(I₂ᶜ : Finset α))
    (hu : u₁.1 = u₂.1) (hv : v₁.1 = v₂.1) :
    Matrix.finsetSchurComplement A I₁ u₁ v₁ = Matrix.finsetSchurComplement A I₂ u₂ v₂ := by
  subst hI; obtain rfl : u₁ = u₂ := Subtype.ext hu; obtain rfl : v₁ = v₂ := Subtype.ext hv; rfl

/-! ### 1. Algorithm 1 (`alg:improved`), Reference Time Modes, and Monotonicity (`§3.1`, `§6`) -/

/-- Reference time selection mode in Algorithm 1 (`main.tex:351-363, 1273-1277`). -/
inductive RCMCTimeMode | diag | eigen | gershgorin deriving DecidableEq, Repr

/-- Prefix pivot set `S^{(k)} = {j_0, …, j_{k-1}}` for `k : ℕ` along `j : Fin r → α`. -/
def prefixPivotSet {α : Type*} [DecidableEq α] {r : ℕ} (j : Fin r → α) (k : ℕ) : Finset α :=
  (Finset.univ.filter fun m : Fin r ↦ m.1 < k).image j

theorem prefixPivotSet_def {α : Type*} [DecidableEq α] {r : ℕ} (j : Fin r → α) (k : ℕ) :
    prefixPivotSet j k = (Finset.univ.filter fun m : Fin r ↦ m.1 < k).image j := by rfl

@[simp, grind =]
theorem prefixPivotSet_zero {α : Type*} [DecidableEq α] {r : ℕ} (j : Fin r → α) :
    prefixPivotSet j 0 = ∅ := by ext x; simp [prefixPivotSet_def]

theorem prefixPivotSet_succ {α : Type*} [DecidableEq α] {r : ℕ} (j : Fin r → α) (m : Fin r) :
    prefixPivotSet j (m.1 + 1) = insert (j m) (prefixPivotSet j m.1) := by
  ext x; simp only [prefixPivotSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert]
  refine ⟨fun ⟨t, ht, htx⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
    · exact Or.inr ⟨t, hlt, htx⟩
    · exact Or.inl (htx ▸ congrArg j (Fin.ext heq))
  · rcases h with rfl | ⟨t, ht, rfl⟩
    · exact ⟨m, Nat.lt_succ_self m.1, rfl⟩
    · exact ⟨t, Nat.lt_succ_of_lt ht, rfl⟩

/-- Diagonal reference time `t^{(k)}_{diag} = |D^{(k-1)}_{j_k j_k}|⁻¹` (`def:t-k-diag`). -/
def rcmcRefTimeDiag (piv : ℝ) : ℝ := |piv|⁻¹
theorem rcmcRefTimeDiag_def (piv : ℝ) : rcmcRefTimeDiag piv = |piv|⁻¹ := by rfl

/-- Single-step rank-1 Schur update (`line:improved-D`, `main.tex:327`):
`D_{uv} - D_{uj} D_{jv} / D_{jj}` on `({j}ᶜ : Finset α)`. -/
def improvedUpdateD {α : Type*} [Fintype α] [DecidableEq α] (D : Matrix α α ℝ) (j : α) :
    Matrix ({j}ᶜ : Finset α) ({j}ᶜ : Finset α) ℝ :=
  Matrix.of fun u v ↦ D u.1 v.1 - D u.1 j * D j v.1 / D j j

theorem improvedUpdateD_def {α : Type*} [Fintype α] [DecidableEq α] (D : Matrix α α ℝ) (j : α) :
    improvedUpdateD D j = Matrix.of fun u v ↦ D u.1 v.1 - D u.1 j * D j v.1 / D j j := by rfl

@[simp, grind =]
theorem improvedUpdateD_apply {α : Type*} [Fintype α] [DecidableEq α] (D : Matrix α α ℝ)
    (j : α) (u v : ({j}ᶜ : Finset α)) :
    improvedUpdateD D j u v = D u.1 v.1 - D u.1 j * D j v.1 / D j j := by rfl

/-- Eliminating a single state `j` from `D` via `schurComplement D {j}` coincides entrywise with
`improvedUpdateD D j` whenever `D j j ≠ 0`. -/
theorem schurComplement_singleton_eq_improvedUpdateD {α : Type*} [Fintype α] [DecidableEq α]
    (D : Matrix α α ℝ) {j : α} (hjj : D j j ≠ 0) :
    schurComplement D ({j} : Finset α) = improvedUpdateD D j := by
  let j0 : ({j} : Finset α) := ⟨j, Finset.mem_singleton_self j⟩
  let _ : Unique ({j} : Finset α) := ⟨⟨j0⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  have hinv : D⟦({j} : Finset α), ({j} : Finset α)⟧⁻¹ j0 j0 = (D j j)⁻¹ := by
    have hmul : D⟦({j} : Finset α), ({j} : Finset α)⟧ *
        Matrix.of (fun (_ _ : ({j} : Finset α)) ↦ (D j j)⁻¹) = 1 := by
      ext a b; rw [Subsingleton.elim a j0, Subsingleton.elim b j0]
      simp [Matrix.mul_apply, j0, mul_inv_cancel₀ hjj]
    rw [Matrix.inv_eq_right_inv hmul]; rfl
  ext u v; rw [schurComplement_def, Matrix.finsetSchurComplement_apply, improvedUpdateD_apply]
  have hd : (default : ({j} : Finset α)) = j0 := Subsingleton.elim _ _
  simp only [Matrix.mul_apply, Fintype.sum_unique, hd, Matrix.submatrix_apply, hinv, j0,
    div_eq_mul_inv]; ring

/-- A lower-triangular matrix `C : Matrix (Fin n) (Fin n) ℝ` with nonnegative diagonal is a
**`π`-Cholesky factor** of `A : Matrix α α ℝ` along pivoting bijection `σ : Fin n ≃ α`
(`main.tex:1125-1132`) if `C * piAdjoint (π ∘ σ) (fun _ ↦ 1) C = A.submatrix σ σ`. -/
def IsPiCholeskyFactor {α : Type*} {n : ℕ} (π : α → ℝ) (A : Matrix α α ℝ) (σ : Fin n ≃ α)
    (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  C.IsLowerTriangular ∧ (∀ i : Fin n, 0 ≤ C i i) ∧
    C * piAdjoint (π ∘ σ) (fun _ ↦ 1) C = A.submatrix σ σ

theorem isPiCholeskyFactor_def {α : Type*} {n : ℕ} (π : α → ℝ) (A : Matrix α α ℝ) (σ : Fin n ≃ α)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    IsPiCholeskyFactor π A σ C ↔ C.IsLowerTriangular ∧ (∀ i : Fin n, 0 ≤ C i i) ∧
      C * piAdjoint (π ∘ σ) (fun _ ↦ 1) C = A.submatrix σ σ := Iff.rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical equivalence identifying `(insert j S)ᶜ` with `({⟨j, hj⟩}ᶜ : Finset (Sᶜ))`. -/
def insertComplEquiv (S : Finset ι) {j : ι} (hj : j ∈ (Sᶜ : Finset ι)) :
    ↥((insert j S)ᶜ : Finset ι) ≃ ↥(({⟨j, hj⟩}ᶜ : Finset ↥(Sᶜ : Finset ι))) :=
  (Equiv.subtypeEquivRight fun x ↦ by rw [Finset.insert_eq, Finset.union_comm]) |>.trans
    (Matrix.complSubtypeComplEquiv S {j}).symm |>.trans
    (Equiv.subtypeEquivRight fun y ↦ by
      simp [Finset.mem_compl, Finset.mem_subtype, Subtype.ext_iff])

@[simp, grind =]
theorem insertComplEquiv_apply_val (S : Finset ι) {j : ι} (hj : j ∈ (Sᶜ : Finset ι))
    (u : ↥((insert j S)ᶜ : Finset ι)) : ((insertComplEquiv S hj u).1 : ι) = u.1 := by rfl

/-- **Bordered subblock invertibility**: if `K_{SS}` is invertible and the Schur pivot `D_{jj}`
(`j ∈ Sᶜ`) is nonzero, then `K_{insert j S, insert j S}` is invertible. -/
theorem isUnit_subblock_insert_of_pivot_ne_zero {K : Matrix ι ι ℝ} {S : Finset ι}
    (hS : IsUnit K⟦S, S⟧) {j : ι} (hj : j ∈ (Sᶜ : Finset ι))
    (hpiv : schurComplement K S ⟨j, hj⟩ ⟨j, hj⟩ ≠ 0) :
    IsUnit K⟦insert j S, insert j S⟧ := by
  have hS_ne : K.principalMinor S ≠ 0 := by
    rw [Matrix.principalMinor_def]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hS).ne_zero
  have hpiv_eq : schurComplement K S ⟨j, hj⟩ ⟨j, hj⟩ =
      K j j - (fun s : S ↦ K j s) ⬝ᵥ (K⟦S, S⟧⁻¹ *ᵥ (fun s : S ↦ K s j)) := by
    rw [schurComplement_def, Matrix.finsetSchurComplement_apply]
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine congrArg (K j j - ·) (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_)
    change K j _ * K⟦S, S⟧⁻¹ _ _ * K _ j = _; ring
  have hdet := Matrix.principalMinor_insert_eq_mul_schur K (Finset.mem_compl.mp hj) hS
  rw [← hpiv_eq] at hdet
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.principalMinor_def, hdet]
  exact (mul_ne_zero hS_ne hpiv).isUnit

/-- If `max_{i ∈ T} |D_{ii}| > 0` and `j` attains the maximum (`∀ i, |D_{ii}| ≤ |D_{jj}|`), then
`D_{jj} < 0` and `K_{insert j S, insert j S}` is invertible (`line:improved-j`, `main.tex:325`). -/
theorem pivot_neg_and_isUnit_insert_of_argmax {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    {j : (Sᶜ : Finset ι)} (hmax : ∀ i : (Sᶜ : Finset ι),
      |schurComplement K S i i| ≤ |schurComplement K S j j|)
    (hpos : ∃ i : (Sᶜ : Finset ι), 0 < |schurComplement K S i i|) :
    schurComplement K S j j < 0 ∧ IsUnit K⟦insert j.1 S, insert j.1 S⟧ := by
  obtain ⟨i₀, hi₀⟩ := hpos; have _ : Nonempty (Sᶜ : Finset ι) := ⟨j⟩
  have hD := hK.schurComplement_isRateConstantMatrix S hS
  have hneg : schurComplement K S j j < 0 :=
    lt_of_le_of_ne (hD.diag_nonpos j) (abs_pos.mp (hi₀.trans_le (hmax i₀)))
  exact ⟨hneg, isUnit_subblock_insert_of_pivot_ne_zero hS j.2 hneg.ne⟩

/-- **Single-step Schur update identity (`line:improved-D`, `main.tex:327`)**: `improvedUpdateD`
applied to `D = schurComplement K S` at pivot `j ∈ Sᶜ` (`D_{jj} ≠ 0`) equals
`schurComplement K (insert j S)` reindexed along `insertComplEquiv`. -/
theorem improvedUpdateD_eq_schurComplement_insert {K : Matrix ι ι ℝ} {S : Finset ι}
    (hS : IsUnit K⟦S, S⟧) {j : ι} (hj : j ∈ (Sᶜ : Finset ι))
    (hpiv : schurComplement K S ⟨j, hj⟩ ⟨j, hj⟩ ≠ 0) :
    (improvedUpdateD (schurComplement K S) ⟨j, hj⟩).submatrix
        (insertComplEquiv S hj) (insertComplEquiv S hj) =
      schurComplement K (insert j S) := by
  have hins : IsUnit K⟦insert j S, insert j S⟧ := isUnit_subblock_insert_of_pivot_ne_zero hS hj hpiv
  have hSu : IsUnit K⟦S ∪ {j}, S ∪ {j}⟧ := by rwa [Finset.union_comm, ← Finset.insert_eq]
  have hit := Matrix.finsetSchurComplement_finsetSchurComplement K hS hSu
  have hsub : ({j} : Finset ι).subtype (· ∈ (Sᶜ : Finset ι)) = {⟨j, hj⟩} := by
    ext x; simp [Subtype.ext_iff]
  rw [← schurComplement_singleton_eq_improvedUpdateD _ hpiv]
  ext u v; simp only [Matrix.submatrix_apply, schurComplement_def]
  let u₀ : ↥((({j} : Finset ι).subtype (· ∈ (Sᶜ : Finset ι)))ᶜ : Finset ↥(Sᶜ : Finset ι)) :=
    ⟨(insertComplEquiv S hj u).1, by rw [hsub]; exact (insertComplEquiv S hj u).2⟩
  let v₀ : ↥((({j} : Finset ι).subtype (· ∈ (Sᶜ : Finset ι)))ᶜ : Finset ↥(Sᶜ : Finset ι)) :=
    ⟨(insertComplEquiv S hj v).1, by rw [hsub]; exact (insertComplEquiv S hj v).2⟩
  rw [finsetSchurComplement_congr (Matrix.finsetSchurComplement K S) hsub.symm
      (insertComplEquiv S hj u) (insertComplEquiv S hj v) u₀ v₀ rfl rfl,
    hit, Matrix.submatrix_apply]
  exact finsetSchurComplement_congr K (by rw [Finset.insert_eq, Finset.union_comm]) _ _ u v rfl rfl

/-- Spectral reference time `t^{(k)}_{eigen} = ln 2 / √(σ(K_{SS}) ρ(D))` (`def:t-k-eig`). -/
def rcmcRefTimeEigen (K : Matrix ι ι ℝ) (S : Finset ι) : ℝ :=
  optimalTime (schurComplement K S).perronRoot (minAbsEig K⟦S, S⟧)
theorem rcmcRefTimeEigen_def (K : Matrix ι ι ℝ) (S : Finset ι) :
    rcmcRefTimeEigen K S = optimalTime (schurComplement K S).perronRoot (minAbsEig K⟦S, S⟧) := by
  rfl

/-- Gershgorin reference time `t^{(k)}_{gershgorin} = ln 2 / √(σ̂(K_{SS}) ρ̂(D))`
(`main.tex:1276`). -/
def rcmcRefTimeGershgorin (K : Matrix ι ι ℝ) (S : Finset ι) : ℝ :=
  optimalTime (schurComplement K S).gershgorinSpectralBound K⟦S, S⟧.invGershgorinBound
theorem rcmcRefTimeGershgorin_def (K : Matrix ι ι ℝ) (S : Finset ι) :
    rcmcRefTimeGershgorin K S =
      optimalTime (schurComplement K S).gershgorinSpectralBound K⟦S, S⟧.invGershgorinBound := by rfl

/-- Unified step reference time dispatcher across `diag`, `eigen`, and `gershgorin`. -/
def rcmcStepTime (mode : RCMCTimeMode) (K : Matrix ι ι ℝ) (S : Finset ι) (piv : ℝ) : ℝ :=
  match mode with
  | .diag => rcmcRefTimeDiag piv
  | .eigen => rcmcRefTimeEigen K S
  | .gershgorin => rcmcRefTimeGershgorin K S
theorem rcmcStepTime_def (mode : RCMCTimeMode) (K : Matrix ι ι ℝ) (S : Finset ι) (piv : ℝ) :
    rcmcStepTime mode K S piv = match mode with
      | .diag => rcmcRefTimeDiag piv
      | .eigen => rcmcRefTimeEigen K S
      | .gershgorin => rcmcRefTimeGershgorin K S := by rfl

/-- Approximate solution output `q^{(k)} = proj(V p)` (`line:improved-q`, `main.tex:332`). -/
def rcmcApproxSol [Nonempty ι] (ty : RCMCType) (K : Matrix ι ι ℝ) (π : ι → ℝ)
    (hπ : ∀ i, 0 < π i) (S : Finset ι) (p : ι → ℝ) : ι → ℝ :=
  piSimplexProj π hπ (rcmcMatrix ty K S *ᵥ p)
theorem rcmcApproxSol_def [Nonempty ι] (ty : RCMCType) (K : Matrix ι ι ℝ) (π : ι → ℝ)
    (hπ : ∀ i, 0 < π i) (S : Finset ι) (p : ι → ℝ) :
    rcmcApproxSol ty K π hπ S p = piSimplexProj π hπ (rcmcMatrix ty K S *ᵥ p) := by rfl

/-- For Type A on `p ∈ Δ_n`, `V_A p ∈ Δ_n` (`prop:Vp-in-Delta`), so `proj(V_A p) = V_A p`
(`main.tex:509`). -/
theorem rcmcApproxSol_typeA_eq_mulVec [Nonempty ι] {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {p : ι → ℝ}
    (hp : p ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights)) :
    rcmcApproxSol .typeA K π hK.pi_pos S p = rcmcMatrix .typeA K S *ᵥ p := by
  rw [rcmcApproxSol_def]; exact piSimplexProj_eq_self hK.pi_pos (prop_Vp_mem_stdSimplex hK hS hp)

/-- Valid `r`-step argmax pivot trace `j : Fin r → ι` of Algorithm 1 (`alg:improved`). -/
def IsImprovedRCMCTrace (K : Matrix ι ι ℝ) {r : ℕ} (j : Fin r → ι) : Prop :=
  ∀ k : Fin r, ∃ hj : j k ∈ ((prefixPivotSet j k.1)ᶜ : Finset ι),
    schurComplement K (prefixPivotSet j k.1) ⟨j k, hj⟩ ⟨j k, hj⟩ ≠ 0 ∧
      ∀ u : ((prefixPivotSet j k.1)ᶜ : Finset ι),
        |schurComplement K (prefixPivotSet j k.1) u u| ≤
          |schurComplement K (prefixPivotSet j k.1) ⟨j k, hj⟩ ⟨j k, hj⟩|

theorem isImprovedRCMCTrace_def (K : Matrix ι ι ℝ) {r : ℕ} (j : Fin r → ι) :
    IsImprovedRCMCTrace K j ↔ ∀ k : Fin r, ∃ hj : j k ∈ ((prefixPivotSet j k.1)ᶜ : Finset ι),
      schurComplement K (prefixPivotSet j k.1) ⟨j k, hj⟩ ⟨j k, hj⟩ ≠ 0 ∧
        ∀ u : ((prefixPivotSet j k.1)ᶜ : Finset ι),
          |schurComplement K (prefixPivotSet j k.1) u u| ≤
            |schurComplement K (prefixPivotSet j k.1) ⟨j k, hj⟩ ⟨j k, hj⟩| := Iff.rfl

/-- Executable fuel-bounded loop of Algorithm 1 (`alg:improved`, `main.tex:318-335`). -/
def algImprovedAux [LinearOrder ι] [Nonempty ι] (ty : RCMCType) (mode : RCMCTimeMode)
    (K : Matrix ι ι ℝ) (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (p : ι → ℝ) (tmax : ℝ) :
    ℕ → Finset ι → List (ℝ × (ι → ℝ))
  | 0, _ => []
  | fuel + 1, S =>
    if hne : (Sᶜ : Finset ι).Nonempty then
      let D := schurComplement K S
      let cand : Finset ι := (Sᶜ : Finset ι).filter fun x ↦
        ∃ hx : x ∈ (Sᶜ : Finset ι), |D ⟨x, hx⟩ ⟨x, hx⟩| =
          (Sᶜ : Finset ι).attach.sup' hne.attach fun u ↦ |D u u|
      have hcand : cand.Nonempty := by
        obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' hne.attach fun u ↦ |D u u|
        exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, u.2, hu.symm⟩⟩
      let jk := cand.min' hcand
      have hjk : jk ∈ (Sᶜ : Finset ι) := (Finset.mem_filter.mp (Finset.min'_mem cand hcand)).1
      let piv := D ⟨jk, hjk⟩ ⟨jk, hjk⟩
      if piv = 0 then [] else
        let S' := insert jk S; let tk := rcmcStepTime mode K S' piv
        if tk > tmax then []
        else (tk, rcmcApproxSol ty K π hπ S' p) :: algImprovedAux ty mode K π hπ p tmax fuel S'
    else []

/-- Complete executable Algorithm 1 run (`alg:improved`) emitting `(0, p)` followed by valid steps
up to `t_max`. -/
def algImprovedRun [LinearOrder ι] [Nonempty ι] (ty : RCMCType) (mode : RCMCTimeMode)
    (K : Matrix ι ι ℝ) (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (p : ι → ℝ) (tmax : ℝ) :
    List (ℝ × (ι → ℝ)) :=
  (0, p) :: algImprovedAux ty mode K π hπ p tmax (Fintype.card ι) ∅
theorem algImprovedRun_def [LinearOrder ι] [Nonempty ι] (ty : RCMCType) (mode : RCMCTimeMode)
    (K : Matrix ι ι ℝ) (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (p : ι → ℝ) (tmax : ℝ) :
    algImprovedRun ty mode K π hπ p tmax =
      (0, p) :: algImprovedAux ty mode K π hπ p tmax (Fintype.card ι) ∅ := by rfl

/-- **Diagonal Schur magnitude contraction**: along any single-step elimination of `j ∈ Sᶜ` with
`D_{jj} < 0`, every remaining state `u ∈ (insert j S)ᶜ` satisfies
`|D^{(k)}_{uu}| ≤ |D^{(k-1)}_{uu}|`. -/
theorem abs_schurComplement_insert_diag_le {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    {j : ι} (hj : j ∈ (Sᶜ : Finset ι)) (hjj : schurComplement K S ⟨j, hj⟩ ⟨j, hj⟩ < 0)
    (u : ↥((insert j S)ᶜ : Finset ι)) :
    |schurComplement K (insert j S) u u| ≤
      |schurComplement K S (insertComplEquiv S hj u).1 (insertComplEquiv S hj u).1| := by
  let D := schurComplement K S; let ju : (Sᶜ : Finset ι) := ⟨j, hj⟩
  let u' : (Sᶜ : Finset ι) := (insertComplEquiv S hj u).1
  have _ : Nonempty (Sᶜ : Finset ι) := ⟨ju⟩; have _ : Nonempty ((insert j S)ᶜ : Finset ι) := ⟨u⟩
  have hD := hK.schurComplement_isRateConstantMatrix S hS
  have hD' := hK.schurComplement_isRateConstantMatrix (insert j S)
    (isUnit_subblock_insert_of_pivot_ne_zero hS hj hjj.ne)
  have huj : u' ≠ ju := fun h ↦
    (Finset.mem_compl.mp (insertComplEquiv S hj u).2) (Finset.mem_singleton.mpr h)
  have hquot : D u' ju * D ju u' / D ju ju ≤ 0 := div_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hD.isMetzler.offDiag huj) (hD.isMetzler.offDiag huj.symm)) hjj.le
  have hstep : schurComplement K (insert j S) u u = D u' u' - D u' ju * D ju u' / D ju ju := by
    rw [← improvedUpdateD_eq_schurComplement_insert hS hj hjj.ne]; rfl
  rw [abs_of_nonpos (hD'.diag_nonpos u), abs_of_nonpos (hD.diag_nonpos u'), hstep]; linarith

/-- **Monotonicity of `t^{(k)}_{diag}` (`main.tex:338, 352`)**: if `j_1` maximizes
`|D^{(k-1)}_{ii}|` with `D^{(k-1)}_{j_1 j_1} ≠ 0` and `j_2` is any next pivot with
`D^{(k)}_{j_2 j_2} ≠ 0`, then `0 < rcmcRefTimeDiag D^{(k-1)}_{j_1 j_1} ≤
rcmcRefTimeDiag D^{(k)}_{j_2 j_2}`. -/
theorem rcmcRefTimeDiag_mono {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S : Finset ι} (hS : IsUnit K⟦S, S⟧) {j₁ : (Sᶜ : Finset ι)}
    (hj₁ : schurComplement K S j₁ j₁ ≠ 0)
    (hmax₁ : ∀ i : (Sᶜ : Finset ι), |schurComplement K S i i| ≤ |schurComplement K S j₁ j₁|)
    {j₂ : ↥((insert j₁.1 S)ᶜ : Finset ι)}
    (hj₂ : schurComplement K (insert j₁.1 S) j₂ j₂ ≠ 0) :
    0 < rcmcRefTimeDiag (schurComplement K S j₁ j₁) ∧
      rcmcRefTimeDiag (schurComplement K S j₁ j₁) ≤
        rcmcRefTimeDiag (schurComplement K (insert j₁.1 S) j₂ j₂) := by
  have ⟨hneg₁, _⟩ := pivot_neg_and_isUnit_insert_of_argmax hK hS hmax₁ ⟨j₁, abs_pos.mpr hj₁⟩
  have hle := (abs_schurComplement_insert_diag_le hK hS j₁.2 hneg₁ j₂).trans
    (hmax₁ (insertComplEquiv S j₁.2 j₂).1)
  have hp₁ := abs_pos.mpr hj₁; have hp₂ := abs_pos.mpr hj₂
  rw [rcmcRefTimeDiag_def, rcmcRefTimeDiag_def]
  exact ⟨inv_pos.mpr hp₁, (inv_le_inv₀ hp₁ hp₂).mpr hle⟩

/-- **Cauchy principal-subblock monotonicity of `minAbsEig`**: if `S ⊆ S'` (`S.Nonempty`) and
`K_{S'S'}` is invertible, then `minAbsEig K⟦S', S'⟧ ≤ minAbsEig K⟦S, S⟧`. -/
theorem minAbsEig_subblock_antitone {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S S' : Finset ι} (hSS' : S ⊆ S') (hne : S.Nonempty)
    (hS' : IsUnit K⟦S', S'⟧) : minAbsEig K⟦S', S'⟧ ≤ minAbsEig K⟦S, S⟧ := by
  let _ : Nonempty S := hne.to_subtype; let _ : Nonempty S' := (hne.mono hSS').to_subtype
  let emb : S → S' := fun x ↦ ⟨x.1, hSS' x.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  have hsub_eq : (-K⟦S', S'⟧).submatrix emb emb = -K⟦S, S⟧ := rfl
  have hPD' : IsPiPosDef (π ∘ Subtype.val) (-K⟦S', S'⟧) :=
    (isPiNegDef_def _ _).mp (hK.isPiNegDef_submatrix_of_isUnit hS')
  have hPD : IsPiPosDef (π ∘ Subtype.val) (-K⟦S, S⟧) := by
    simpa [hsub_eq, Function.comp_def] using hPD'.submatrix hemb
  have hπS : ∀ x : S, 0 < (π ∘ Subtype.val) x := fun x ↦ hK.pi_pos x.1
  have hπS' : ∀ x : S', 0 < (π ∘ Subtype.val) x := fun x ↦ hK.pi_pos x.1
  have hS : IsUnit K⟦S, S⟧ := by simpa using (hPD.isUnit hπS).neg
  have hnegS : minAbsEig (-K⟦S, S⟧) = minAbsEig K⟦S, S⟧ := by
    have hinv : (-K⟦S, S⟧)⁻¹ = -K⟦S, S⟧⁻¹ := Matrix.inv_eq_right_inv
      (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)])
    rw [minAbsEig_def, minAbsEig_def, hinv,
      perronRoot_neg_eq hπS ((hK.isPiSelfAdjoint.submatrix Subtype.val).inv fun x ↦ (hπS x).ne')]
  have hnegS' : minAbsEig (-K⟦S', S'⟧) = minAbsEig K⟦S', S'⟧ := by
    have hinv : (-K⟦S', S'⟧)⁻¹ = -K⟦S', S'⟧⁻¹ := Matrix.inv_eq_right_inv
      (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS')])
    rw [minAbsEig_def, minAbsEig_def, hinv,
      perronRoot_neg_eq hπS' ((hK.isPiSelfAdjoint.submatrix Subtype.val).inv fun x ↦ (hπS' x).ne')]
  have hop : piOpNorm (π ∘ Subtype.val) (π ∘ Subtype.val) ((-K⟦S, S⟧)⁻¹) ≤
      piOpNorm (π ∘ Subtype.val) (π ∘ Subtype.val) ((-K⟦S', S'⟧)⁻¹) := by
    obtain ⟨v, hv1, hv_att⟩ := exists_piNorm_mulVec_eq_piOpNorm hπS hπS ((-K⟦S, S⟧)⁻¹)
    let u : S → ℝ := (-K⟦S, S⟧)⁻¹ *ᵥ v
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have hv0 : v = (-K⟦S, S⟧) *ᵥ u := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp (hPD.isUnit hπS)), Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at hv0; rw [hv0, piNorm_zero] at hv1; exact zero_ne_one hv1
    let u' : S' → ℝ := Function.extend emb u 0
    have hsum_eq (ϕ : S' → ℝ) (h0 : ∀ y ∉ Finset.univ.image emb, ϕ y = 0) :
        ∑ y : S', ϕ y = ∑ x : S, ϕ (emb x) := by
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun y _ hy ↦ h0 y hy),
        Finset.sum_image (fun _ _ _ _ h ↦ hemb h)]
    have hu'_zero {y : S'} (hy : y ∉ Finset.univ.image emb) : u' y = 0 :=
      Function.extend_apply' u (0 : S' → ℝ) y (by simpa using hy)
    have hu'_emb (x : S) : u' (emb x) = u x := hemb.extend_apply u (0 : S' → ℝ) x
    have hnorm_u : piNorm (π ∘ Subtype.val) u' = piNorm (π ∘ Subtype.val) u := by
      rw [piNorm_def, piNorm_def]; congr 1; simp only [piInner_def, Function.comp_apply]
      rw [hsum_eq _ fun y hy ↦ by simp [hu'_zero hy]]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hu'_emb]
    have hquad_eq : piInner (π ∘ Subtype.val) u' ((-K⟦S', S'⟧) *ᵥ u') =
        piInner (π ∘ Subtype.val) u v := by
      have hmul (x : S) : ((-K⟦S', S'⟧) *ᵥ u') (emb x) = v x := by
        have hvx : ((-K⟦S, S⟧) *ᵥ u) x = v x := by
          simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
            ((Matrix.isUnit_iff_isUnit_det _).mp (hPD.isUnit hπS))]
        rw [← hvx]; simp only [Matrix.mulVec, dotProduct, ← hsub_eq, Matrix.submatrix_apply]
        rw [hsum_eq _ fun y hy ↦ by simp [hu'_zero hy]]
        exact Finset.sum_congr rfl fun z _ ↦ by rw [hu'_emb]
      simp only [piInner_def, Function.comp_apply]
      rw [hsum_eq _ fun y hy ↦ by simp [hu'_zero hy]]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hmul x, hu'_emb]
    let R' := piSqrt (π ∘ Subtype.val) (-K⟦S', S'⟧)
    have hR'pd := isPiPosDef_piSqrt hπS' hPD'
    have hR'adj :=
      (isPiSelfAdjoint_iff_piAdjoint (fun x ↦ (hπS' x).ne') R').mp hR'pd.isPiSelfAdjoint
    have hRR' : R' * R' = -K⟦S', S'⟧ := piSqrt_mul_piSqrt hπS' hPD'.isPiPosSemidef
    have hR'det := (Matrix.isUnit_iff_isUnit_det R').mp (hR'pd.isUnit hπS')
    have hquad_R : piInner (π ∘ Subtype.val) u' ((-K⟦S', S'⟧) *ᵥ u') =
        piNorm (π ∘ Subtype.val) (R' *ᵥ u') ^ 2 := by
      rw [← hRR', ← Matrix.mulVec_mulVec,
        piInner_mulVec_right (π ∘ Subtype.val) (fun x ↦ (hπS' x).ne') R', hR'adj,
        piNorm_sq fun x ↦ (hπS' x).le]
    have hu'_R : piNorm (π ∘ Subtype.val) u' ≤
        piOpNorm (π ∘ Subtype.val) (π ∘ Subtype.val) R'⁻¹ *
          piNorm (π ∘ Subtype.val) (R' *ᵥ u') := by
      have hu'_id : u' = R'⁻¹ *ᵥ (R' *ᵥ u') := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R' hR'det, Matrix.one_mulVec]
      conv_lhs => rw [hu'_id]
      exact piNorm_mulVec_le hπS' hπS' R'⁻¹ (R' *ᵥ u')
    have hop_R : piOpNorm (π ∘ Subtype.val) (π ∘ Subtype.val) R'⁻¹ ^ 2 =
        piOpNorm (π ∘ Subtype.val) (π ∘ Subtype.val) ((-K⟦S', S'⟧)⁻¹) := by
      have hinv_RR : R'⁻¹ * R'⁻¹ = (-K⟦S', S'⟧)⁻¹ := by rw [← Matrix.mul_inv_rev, hRR']
      have h1 := piOpNorm_piAdjoint_mul_self hπS' hπS' R'⁻¹
      rwa [piAdjoint_inv (fun x ↦ (hπS' x).ne') (fun x ↦ (hπS' x).ne') R', hR'adj, hinv_RR,
        eq_comm] at h1
    have hcs : piNorm (π ∘ Subtype.val) (R' *ᵥ u') ^ 2 ≤ piNorm (π ∘ Subtype.val) u := by
      have h1 := abs_piInner_le_piNorm_mul_piNorm (fun x ↦ (hπS x).le) u v
      rw [hv1, mul_one, ← hquad_eq, hquad_R, abs_of_nonneg (sq_nonneg _)] at h1; exact h1
    have hu_pos : 0 < piNorm (π ∘ Subtype.val) u := by
      by_contra hle; exact hu_ne ((piNorm_eq_zero_iff hπS).mp
        (le_antisymm (not_lt.mp hle) (piNorm_nonneg _ _)))
    have hsq := pow_le_pow_left₀ (piNorm_nonneg _ u') hu'_R 2
    rw [hnorm_u, mul_pow, hop_R] at hsq
    have hcomb := hsq.trans (mul_le_mul_of_nonneg_left hcs (piOpNorm_nonneg _ _ _))
    rw [← hv_att]; exact le_of_mul_le_mul_right (by simpa [sq] using hcomb) hu_pos
  rw [piOpNorm_inv_eq_inv_minAbsEig hπS hPD.isPiSelfAdjoint,
    piOpNorm_inv_eq_inv_minAbsEig hπS' hPD'.isPiSelfAdjoint, hnegS, hnegS'] at hop
  exact (inv_le_inv₀ (minAbsEig_pos_of_isUnit hS) (minAbsEig_pos_of_isUnit hS')).mp hop

/-- **Schur complement spectral radius contraction**: if `S ⊆ S'` and `K_{S'S'}` is invertible,
then `(schurComplement K S').perronRoot ≤ (schurComplement K S).perronRoot`. -/
theorem perronRoot_schurComplement_antitone {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S S' : Finset ι} (hSS' : S ⊆ S')
    (hS' : IsUnit K⟦S', S'⟧) :
    (schurComplement K S').perronRoot ≤ (schurComplement K S).perronRoot := by
  have hSu : S ∪ S' = S' := Finset.union_eq_right.mpr hSS'
  have hS : IsUnit K⟦S, S⟧ := by
    let emb : S → S' := fun x ↦ ⟨x.1, hSS' x.2⟩
    have hns := (hK.neg_submatrix_isNonsingularMMatrix_of_isUnit Subtype.val_injective hS')
      |>.submatrix_injective (f := emb) fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
    exact Matrix.isUnit_of_neg_isNonsingularMMatrix hns
  let J : Finset ↥(Sᶜ : Finset ι) := S'.subtype (· ∈ (Sᶜ : Finset ι))
  let e := Matrix.complSubtypeComplEquiv S S'
  have hit := hK.schurComplement_schurComplement (I := S) (J := S') (by rwa [hSu])
  let D := schurComplement K S; let D' := schurComplement D J
  have hJ_unit : IsUnit D⟦J, J⟧ := by
    let e12 : ↥S ⊕ ↥J ≃ ↥S' :=
      { toFun := fun | .inl x => ⟨x.1, hSS' x.2⟩ | .inr y => ⟨y.1.1, Finset.mem_subtype.mp y.2⟩
        invFun := fun z => if hz : z.1 ∈ S then .inl ⟨z.1, hz⟩
          else .inr ⟨⟨z.1, Finset.mem_compl.mpr hz⟩, Finset.mem_subtype.mpr z.2⟩
        left_inv := fun | .inl x => by simp [x.2] | .inr y => by simp [Finset.mem_compl.mp y.1.2]
        right_inv := fun z => by by_cases hz : z.1 ∈ S <;> simp [hz] }
    have hblk : K⟦S', S'⟧.submatrix e12 e12 = Matrix.fromBlocks K⟦S, S⟧
        (K.submatrix Subtype.val (fun y : J ↦ y.1.1))
        (K.submatrix (fun y : J ↦ y.1.1) Subtype.val)
        (K.submatrix (fun y : J ↦ y.1.1) (fun y : J ↦ y.1.1)) := by ext (r | r) (c | c) <;> rfl
    have hDJ : (K.submatrix (fun y : J ↦ y.1.1) (fun y : J ↦ y.1.1) -
        K.submatrix (fun y : J ↦ y.1.1) Subtype.val * K⟦S, S⟧⁻¹ *
          K.submatrix Subtype.val (fun y : J ↦ y.1.1)) = D⟦J, J⟧ := by
      ext r c; simp [D, schurComplement_def, Matrix.finsetSchurComplement_apply, Matrix.mul_apply]
    have hsub_det : K⟦S', S'⟧.det = K⟦S, S⟧.det * D⟦J, J⟧.det := by
      rw [← Matrix.det_submatrix_equiv_self e12, hblk,
        Matrix.det_fromBlocks_eq_mul_schurComplement₁₁ _ _ _ _ hS, hDJ]
    have hne : K⟦S', S'⟧.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hS').ne_zero
    rw [hsub_det] at hne
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (right_ne_zero_of_mul hne).isUnit
  have hπT : ∀ x : ↥(Sᶜ : Finset ι), 0 < (π ∘ Subtype.val) x := fun x ↦ hK.pi_pos x.1
  have hπJ : ∀ x : J, 0 < ((π ∘ Subtype.val) ∘ Subtype.val) x := fun x ↦ hK.pi_pos x.1.1
  have hπJ' : ∀ x : ↥(Jᶜ : Finset ↥(Sᶜ : Finset ι)),
      0 < ((π ∘ Subtype.val) ∘ Subtype.val) x := fun x ↦ hK.pi_pos x.1.1
  have hJ_nd : IsPiPosDef ((π ∘ Subtype.val) ∘ Subtype.val) (-D⟦J, J⟧) := by
    by_cases hE : IsEmpty ↥(Sᶜ : Finset ι)
    · exact (isPiPosDef_def _ _).mpr
        ⟨((hK.schurComplement_isPiSelfAdjoint S).submatrix Subtype.val).neg,
          fun a ha ↦ absurd (Subsingleton.elim a 0) ha⟩
    · have _ : Nonempty ↥(Sᶜ : Finset ι) := not_isEmpty_iff.mp hE
      have hD_rcm := hK.schurComplement_isRateConstantMatrix S hS
      have hnd := (isPiPosDef_def _ _).mp
        ((isPiNegDef_def _ _).mp (hD_rcm.isPiNegDef_submatrix_of_isUnit hJ_unit))
      have hsum_pos : 0 < ∑ k : ↥(Sᶜ : Finset ι), π k.1 :=
        Finset.sum_pos (fun k _ ↦ hK.pi_pos k.1) Finset.univ_nonempty
      refine (isPiPosDef_def _ _).mpr
        ⟨((hK.schurComplement_isPiSelfAdjoint S).submatrix Subtype.val).neg, fun a ha ↦ ?_⟩
      have hpos := hnd.2 a ha
      have hsc : piInner (normalizedSubweight π (Sᶜ : Finset ι) ∘ Subtype.val) a (-D⟦J, J⟧ *ᵥ a) =
          (∑ k : ↥(Sᶜ : Finset ι), π k.1) *
            piInner ((π ∘ Subtype.val) ∘ Subtype.val) a (-D⟦J, J⟧ *ᵥ a) := by
        simp only [piInner_def, Function.comp_apply, normalizedSubweight_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by field_simp [hsum_pos.ne', hK.pi_ne_zero x.1.1]
      rw [hsc] at hpos; exact pos_of_mul_pos_right hpos hsum_pos.le
  have hsub_psd : IsPiPosSemidef ((π ∘ Subtype.val) ∘ Subtype.val)
      (D⟦Jᶜ, J⟧ * (-D⟦J, J⟧)⁻¹ * D⟦J, Jᶜ⟧) := by
    have hadj : D⟦Jᶜ, J⟧ = piAdjoint ((π ∘ Subtype.val) ∘ Subtype.val)
        ((π ∘ Subtype.val) ∘ Subtype.val) D⟦J, Jᶜ⟧ :=
      (piAdjoint_submatrix_eq_of_isPiSelfAdjoint (fun x ↦ (hπT x).ne')
        (hK.schurComplement_isPiSelfAdjoint S) Subtype.val Subtype.val).symm
    have hinv_pd : IsPiPosSemidef ((π ∘ Subtype.val) ∘ Subtype.val) ((-D⟦J, J⟧)⁻¹) := by
      have hp := (isPiPosDef_iff_posDef_piWhitenMat hπJ _).mp hJ_nd
      rw [isPiPosSemidef_iff_posSemidef_piWhitenMat hπJ, piWhitenMat_inv hπJ]
      exact hp.inv.posSemidef
    rw [hadj]; exact hinv_pd.piAdjoint_mul_mul hπJ hπJ' D⟦J, Jᶜ⟧
  have hD'_le : piLoewnerLe ((π ∘ Subtype.val) ∘ Subtype.val) (-D') (-D⟦Jᶜ, Jᶜ⟧) := by
    rw [piLoewnerLe_def]
    have hneg_inv : (-D⟦J, J⟧)⁻¹ = -D⟦J, J⟧⁻¹ := Matrix.inv_eq_right_inv
      (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ_unit)])
    have heq : -D⟦Jᶜ, Jᶜ⟧ - -D' = D⟦Jᶜ, J⟧ * (-D⟦J, J⟧)⁻¹ * D⟦J, Jᶜ⟧ := by
      dsimp only [D']
      rw [hneg_inv, Matrix.mul_neg, Matrix.neg_mul, schurComplement_def,
        Matrix.finsetSchurComplement_def]
      change -D⟦Jᶜ, Jᶜ⟧ - -(D⟦Jᶜ, Jᶜ⟧ - D⟦Jᶜ, J⟧ * D⟦J, J⟧⁻¹ * D⟦J, Jᶜ⟧) = _
      abel
    rwa [heq]
  have hD'_psd : IsPiPosSemidef ((π ∘ Subtype.val) ∘ Subtype.val) (-D') := by
    have hnsd_u := (isPiNegSemidef_def _ _).mp
      (hK.schurComplement_isPiNegSemidef (S ∪ S') (by rwa [hSu]))
    have hhit_neg : -D' = (-schurComplement K (S ∪ S')).submatrix e e := by
      dsimp only [D']; rw [hit]; rfl
    rw [hhit_neg]; exact hnsd_u.submatrix e
  by_cases hEJ' : IsEmpty ↥(Jᶜ : Finset ↥(Sᶜ : Finset ι))
  · have _ : IsEmpty ↥(S'ᶜ : Finset ι) := by
      let eS' : ↥((S ∪ S')ᶜ : Finset ι) ≃ ↥(S'ᶜ : Finset ι) :=
        Equiv.subtypeEquivRight fun x ↦ by rw [hSu]
      exact (e.trans eS').symm.isEmpty
    rw [perronRoot_zero_of_isEmpty]; exact Matrix.perronRoot_nonneg _
  · have _ : Nonempty ↥(Jᶜ : Finset ↥(Sᶜ : Finset ι)) := not_isEmpty_iff.mp hEJ'
    have hDjc_psd : IsPiPosSemidef ((π ∘ Subtype.val) ∘ Subtype.val) (-D⟦Jᶜ, Jᶜ⟧) :=
      ((isPiNegSemidef_def _ _).mp (hK.schurComplement_isPiNegSemidef S hS)).submatrix Subtype.val
    have heig := piEigenvalues₀_le_of_piLoewnerLe hπJ' hD'_psd.isPiSelfAdjoint
      hDjc_psd.isPiSelfAdjoint hD'_le ⟨0, Fintype.card_pos⟩
    rw [← piOpNorm_eq_piEigenvalues₀_zero_of_isPiPosSemidef hπJ' hD'_psd,
      ← piOpNorm_eq_piEigenvalues₀_zero_of_isPiPosSemidef hπJ' hDjc_psd] at heig
    have hop_le := heig.trans
      (piOpNorm_submatrix_le hπT hπT (-D) Subtype.val_injective Subtype.val_injective)
    have hD'_sa : IsPiSelfAdjoint ((π ∘ Subtype.val) ∘ Subtype.val) D' := by
      simpa using hD'_psd.isPiSelfAdjoint.neg
    rw [piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπJ' hD'_psd.isPiSelfAdjoint,
      piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπT (hK.schurComplement_isPiSelfAdjoint S).neg,
      perronRoot_neg_eq hπJ' hD'_sa,
      perronRoot_neg_eq hπT (hK.schurComplement_isPiSelfAdjoint S)] at hop_le
    have hper_eq : D'.perronRoot = (schurComplement K S').perronRoot := by
      have hper_u : D'.perronRoot = (schurComplement K (S ∪ S')).perronRoot := by
        dsimp only [D']
        rw [hit, perronRoot_submatrix_equiv_eq (fun x ↦ hK.pi_pos x.1)
          (hK.schurComplement_isPiSelfAdjoint (S ∪ S')) e]
      rw [hper_u, hSu]
    rwa [← hper_eq]

/-- **Monotonicity of `t^{(k)}_{eigen}` (`main.tex:338, 359-361`)**: if `S ⊆ S'` (`S.Nonempty`),
`K_{S'S'}` is invertible, and `(schurComplement K S').perronRoot > 0`, then
`0 < rcmcRefTimeEigen K S ≤ rcmcRefTimeEigen K S'`. -/
theorem rcmcRefTimeEigen_mono {K : Matrix ι ι ℝ} {π : ι → ℝ} (hK : IsRateConstantMatrix K π)
    {S S' : Finset ι} (hSS' : S ⊆ S') (hne : S.Nonempty) (hS' : IsUnit K⟦S', S'⟧)
    (hρ' : 0 < (schurComplement K S').perronRoot) :
    0 < rcmcRefTimeEigen K S ∧ rcmcRefTimeEigen K S ≤ rcmcRefTimeEigen K S' := by
  let _ : Nonempty S := hne.to_subtype; let _ : Nonempty S' := (hne.mono hSS').to_subtype
  have hS : IsUnit K⟦S, S⟧ := by
    let emb : S → S' := fun x ↦ ⟨x.1, hSS' x.2⟩
    have hns := (hK.neg_submatrix_isNonsingularMMatrix_of_isUnit Subtype.val_injective hS')
      |>.submatrix_injective (f := emb) fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
    exact Matrix.isUnit_of_neg_isNonsingularMMatrix hns
  have hσ' := minAbsEig_pos_of_isUnit hS'
  have hσ_le := minAbsEig_subblock_antitone hK hSS' hne hS'
  have hρ_le := perronRoot_schurComplement_antitone hK hSS' hS'
  have hprod_pos := mul_pos hρ' hσ'
  have hprod_le := mul_le_mul hρ_le hσ_le hσ'.le (hρ'.le.trans hρ_le)
  have hlog2 := Real.log_pos one_lt_two
  rw [rcmcRefTimeEigen_def, rcmcRefTimeEigen_def, optimalTime_def, optimalTime_def]
  exact ⟨div_pos hlog2 (Real.sqrt_pos.mpr (hprod_pos.trans_le hprod_le)),
    div_le_div_of_nonneg_left hlog2.le (Real.sqrt_pos.mpr hprod_pos) (Real.sqrt_le_sqrt hprod_le)⟩

/-! ### 2. Incremental `π`-Cholesky Update of `-K` (`§5.1`, `prop:incremental-update-cholesky`) -/

/-- Adjoint formula `C^* = Cᵀ * (diagonal (π ∘ σ))⁻¹` (`main.tex:1130`) and Euclidean Cholesky
equivalence `C * Cᵀ = (A * diagonal π).submatrix σ σ` (`main.tex:1126-1131`). -/
theorem isPiCholeskyFactor_iff_mul_transpose {n : ℕ} {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    (A : Matrix ι ι ℝ) (σ : Fin n ≃ ι) (C : Matrix (Fin n) (Fin n) ℝ) :
    piAdjoint (π ∘ σ) (fun _ ↦ 1) C = Cᵀ * (Matrix.diagonal (π ∘ σ))⁻¹ ∧
      (IsPiCholeskyFactor π A σ C ↔
        C.IsLowerTriangular ∧ (∀ i : Fin n, 0 ≤ C i i) ∧
          C * Cᵀ = (A * Matrix.diagonal π).submatrix σ σ) := by
  have hπσ : ∀ k : Fin n, (π ∘ σ) k ≠ 0 := fun k ↦ hπ (σ k)
  have hadj : piAdjoint (π ∘ σ) (fun _ : Fin n ↦ 1) C = Cᵀ * (Matrix.diagonal (π ∘ σ))⁻¹ := by
    rw [piAdjoint_eq_diagonal_mul_inv hπσ,
      show Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) = 1 from Matrix.diagonal_one,
      Matrix.one_mul]
  refine ⟨hadj, and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_⟩
  rw [hadj, inv_diagonal_eq hπσ]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := congrArg (· * Matrix.diagonal (π ∘ σ)) h
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
      diag_mul_diag_eq_one fun k ↦ inv_mul_cancel₀ (hπσ k), Matrix.mul_one] at hm
    exact hm.trans (by ext r c; simp [Matrix.mul_diagonal])
  · have hm := congrArg (· * Matrix.diagonal (fun k ↦ ((π ∘ σ) k)⁻¹)) h
    rw [← Matrix.mul_assoc]
    exact hm.trans (by
      ext r c; simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, Function.comp_apply]
      exact mul_inv_cancel_right₀ (hπ (σ c)) _)

/-- Single-column incremental Cholesky formula (`eq:update-cholesky`, `main.tex:1138-1143`). -/
def incrementalCholeskyCol (K : Matrix ι ι ℝ) (π : ι → ℝ) (S : Finset ι) (jk i : ι) : ℝ :=
  if hi : i ∈ (Sᶜ : Finset ι) then
    if hjk : jk ∈ (Sᶜ : Finset ι) then
      -Real.sqrt (π jk / |schurComplement K S ⟨jk, hjk⟩ ⟨jk, hjk⟩|) *
        schurComplement K S ⟨i, hi⟩ ⟨jk, hjk⟩
    else 0
  else 0
theorem incrementalCholeskyCol_def (K : Matrix ι ι ℝ) (π : ι → ℝ) (S : Finset ι) (jk i : ι) :
    incrementalCholeskyCol K π S jk i =
      if hi : i ∈ (Sᶜ : Finset ι) then
        if hjk : jk ∈ (Sᶜ : Finset ι) then
          -Real.sqrt (π jk / |schurComplement K S ⟨jk, hjk⟩ ⟨jk, hjk⟩|) *
            schurComplement K S ⟨i, hi⟩ ⟨jk, hjk⟩ else 0 else 0 := by rfl

/-- Cumulative `ι × Fin k` matrix `C^{(k)}` built by appending `incrementalCholeskyCol` along
pivots `j : Fin r → ι` (`eq:update-cholesky`, `main.tex:1138-1143`). -/
def incrementalCholeskyMat (K : Matrix ι ι ℝ) (π : ι → ℝ) {r : ℕ} (j : Fin r → ι)
    {k : ℕ} (hk : k ≤ r) : Matrix ι (Fin k) ℝ :=
  Matrix.of fun i m ↦
    incrementalCholeskyCol K π (prefixPivotSet j m.1) (j ⟨m.1, m.2.trans_le hk⟩) i
theorem incrementalCholeskyMat_def (K : Matrix ι ι ℝ) (π : ι → ℝ) {r : ℕ} (j : Fin r → ι)
    {k : ℕ} (hk : k ≤ r) :
    incrementalCholeskyMat K π j hk = Matrix.of fun i m ↦
      incrementalCholeskyCol K π (prefixPivotSet j m.1) (j ⟨m.1, m.2.trans_le hk⟩) i := by rfl

/-- Graph-Laplacian Schur complement `Q^{(k)} = -D^{(k)} Π_{T^{(k)}}` (`main.tex:1151`). -/
def laplacianSchur (K : Matrix ι ι ℝ) (π : ι → ℝ) (S : Finset ι) :
    Matrix (Sᶜ : Finset ι) (Sᶜ : Finset ι) ℝ :=
  -(schurComplement K S * Matrix.diagonal (π ∘ Subtype.val))
theorem laplacianSchur_def (K : Matrix ι ι ℝ) (π : ι → ℝ) (S : Finset ι) :
    laplacianSchur K π S = -(schurComplement K S * Matrix.diagonal (π ∘ Subtype.val)) := by rfl

/-- Identity `Q^{(k)} = finsetSchurComplement L S` (`main.tex:1151`). -/
theorem laplacianSchur_eq_finsetSchurComplement {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : ∀ i, π i ≠ 0) (S : Finset ι) :
    laplacianSchur K π S = Matrix.finsetSchurComplement (graphLaplacian K π) S := by
  have hπS : ∀ x : S, (π ∘ Subtype.val) x ≠ 0 := fun x ↦ hπ x.1
  have hsub_inv : ((graphLaplacian K π)⟦S, S⟧)⁻¹ =
      Matrix.diagonal (fun x : S ↦ (π x.1)⁻¹) * (-K⟦S, S⟧⁻¹) := by
    have hLSS : (graphLaplacian K π)⟦S, S⟧ = (-K⟦S, S⟧) * Matrix.diagonal (π ∘ Subtype.val) := by
      ext r c; simp [graphLaplacian_def, Matrix.mul_diagonal]
    by_cases hS : IsUnit K⟦S, S⟧
    · have hneg_inv : (-K⟦S, S⟧)⁻¹ = -K⟦S, S⟧⁻¹ := Matrix.inv_eq_right_inv
        (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)])
      rw [hLSS, Matrix.mul_inv_rev, inv_diagonal_eq hπS, hneg_inv]; rfl
    · have hdetK : ¬ IsUnit K⟦S, S⟧.det := mt (Matrix.isUnit_iff_isUnit_det _).mpr hS
      have hdetL : ¬ IsUnit (graphLaplacian K π)⟦S, S⟧.det := fun hu ↦ hdetK <| by
        rw [hLSS, Matrix.det_mul, Matrix.det_neg, Matrix.det_diagonal] at hu
        exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hu).1).2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdetK,
        Matrix.nonsing_inv_apply_not_isUnit _ hdetL, neg_zero, Matrix.mul_zero]
  ext u v
  simp only [laplacianSchur_def, schurComplement_def, Matrix.finsetSchurComplement_def,
    Matrix.neg_apply, Matrix.sub_apply, Matrix.mul_diagonal, Function.comp_apply]
  have hprod : ((graphLaplacian K π).submatrix (Subtype.val : ↥(Sᶜ) → ι) (Subtype.val : S → ι) *
      (graphLaplacian K π)⟦S, S⟧⁻¹ *
      (graphLaplacian K π).submatrix (Subtype.val : S → ι) (Subtype.val : ↥(Sᶜ) → ι)) u v =
      -(K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) u v * π v.1 := by
    have h1 : (graphLaplacian K π).submatrix (Subtype.val : ↥(Sᶜ) → ι) (Subtype.val : S → ι) *
        Matrix.diagonal (fun x : S ↦ (π x.1)⁻¹) = -K⟦Sᶜ, S⟧ := by
      ext r s; simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, graphLaplacian_apply,
        Matrix.neg_apply]; rw [neg_mul, mul_assoc, mul_inv_cancel₀ (hπ s.1), mul_one]
    have h2 : (graphLaplacian K π).submatrix (Subtype.val : S → ι) (Subtype.val : ↥(Sᶜ) → ι) =
        -(K⟦S, Sᶜ⟧ * Matrix.diagonal (π ∘ Subtype.val)) := by ext r s; simp [Matrix.mul_diagonal]
    have hm : (graphLaplacian K π).submatrix (Subtype.val : ↥(Sᶜ) → ι) (Subtype.val : S → ι) *
        (graphLaplacian K π)⟦S, S⟧⁻¹ *
        (graphLaplacian K π).submatrix (Subtype.val : S → ι) (Subtype.val : ↥(Sᶜ) → ι) =
        -(K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧ * Matrix.diagonal (π ∘ Subtype.val)) := by
      rw [hsub_inv, ← Matrix.mul_assoc _ (Matrix.diagonal _) (-K⟦S, S⟧⁻¹), h1, h2]
      simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [hm]; simp [Matrix.mul_diagonal]
  change -((K u.1 v.1 - (K⟦Sᶜ, S⟧ * K⟦S, S⟧⁻¹ * K⟦S, Sᶜ⟧) u v) * π v.1) =
    graphLaplacian K π u.1 v.1 - _
  rw [hprod, graphLaplacian_apply]; ring

/-- Laplacian form (`eq:update-cholesky-L`, `main.tex:1154-1158`) of `incrementalCholeskyCol`:
`C_{i, j_k} = Q_{i, j_k} / √Q_{j_k, j_k}` on `T^{(k-1)}`. -/
theorem incrementalCholeskyCol_eq_laplacianSchur {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (S : Finset ι) {jk : ι} (hjk : jk ∈ (Sᶜ : Finset ι))
    (hneg : schurComplement K S ⟨jk, hjk⟩ ⟨jk, hjk⟩ < 0) {i : ι} (hi : i ∈ (Sᶜ : Finset ι)) :
    incrementalCholeskyCol K π S jk i =
      laplacianSchur K π S ⟨i, hi⟩ ⟨jk, hjk⟩ /
        Real.sqrt (laplacianSchur K π S ⟨jk, hjk⟩ ⟨jk, hjk⟩) := by
  simp only [incrementalCholeskyCol_def, hi, hjk, ↓reduceDIte, laplacianSchur_def,
    Matrix.neg_apply, Matrix.mul_diagonal, Function.comp_apply]
  have hd_pos : 0 < -schurComplement K S ⟨jk, hjk⟩ ⟨jk, hjk⟩ := neg_pos.mpr hneg
  have hp_pos : 0 < π jk := hπ jk
  rw [abs_of_neg hneg, show -(schurComplement K S ⟨jk, hjk⟩ ⟨jk, hjk⟩ * π jk) =
      (-schurComplement K S ⟨jk, hjk⟩ ⟨jk, hjk⟩) * π jk by ring,
    Real.sqrt_div hp_pos.le, Real.sqrt_mul hd_pos.le]
  have hsq1 := (Real.sqrt_pos.mpr hd_pos).ne'; have hsq2 := (Real.sqrt_pos.mpr hp_pos).ne'
  have hsq_pi : Real.sqrt (π jk) ^ 2 = π jk := Real.sq_sqrt hp_pos.le
  field_simp [hsq1, hsq2]; rw [hsq_pi]; ring

/-- Single-step outer-product rank-1 identity: subtracting `c_k c_kᵀ` from `Q^{(k-1)}` zeroes row
and column `j_k` and produces `Q^{(k)}` on `(insert j_k S)ᶜ`. -/
theorem incrementalCholeskyCol_outer_add_laplacianSchur {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {S : Finset ι} (hS : IsUnit K⟦S, S⟧)
    {jk : ι} (hjk : jk ∈ (Sᶜ : Finset ι)) (hneg : schurComplement K S ⟨jk, hjk⟩ ⟨jk, hjk⟩ < 0)
    (u v : ι) :
    incrementalCholeskyCol K π S jk u * incrementalCholeskyCol K π S jk v +
        (if hu : u ∈ ((insert jk S)ᶜ : Finset ι) then
          if hv : v ∈ ((insert jk S)ᶜ : Finset ι) then
            laplacianSchur K π (insert jk S) ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0) =
      if hu : u ∈ (Sᶜ : Finset ι) then
        if hv : v ∈ (Sᶜ : Finset ι) then laplacianSchur K π S ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0 := by
  by_cases huS : u ∈ (Sᶜ : Finset ι)
  · by_cases hvS : v ∈ (Sᶜ : Finset ι)
    · have hu_ins : u ∈ ((insert jk S)ᶜ : Finset ι) ↔ u ≠ jk := by
        simp [Finset.mem_compl, Finset.mem_compl.mp huS]
      have hv_ins : v ∈ ((insert jk S)ᶜ : Finset ι) ↔ v ≠ jk := by
        simp [Finset.mem_compl, Finset.mem_compl.mp hvS]
      simp only [huS, hvS, ↓reduceDIte,
        incrementalCholeskyCol_eq_laplacianSchur hK.pi_pos S hjk hneg huS,
        incrementalCholeskyCol_eq_laplacianSchur hK.pi_pos S hjk hneg hvS]
      have hQjj_pos : 0 < laplacianSchur K π S ⟨jk, hjk⟩ ⟨jk, hjk⟩ := by
        rw [laplacianSchur_def]; simp only [Matrix.neg_apply, Matrix.mul_diagonal,
          Function.comp_apply]; nlinarith [hK.pi_pos jk]
      have hQsym : laplacianSchur K π S ⟨jk, hjk⟩ ⟨v, hvS⟩ =
          laplacianSchur K π S ⟨v, hvS⟩ ⟨jk, hjk⟩ := by
        rw [laplacianSchur_def]; simp only [Matrix.neg_apply, Matrix.mul_diagonal,
          Function.comp_apply, neg_inj]
        exact (hK.schurComplement_isPiSelfAdjoint S).apply ⟨jk, hjk⟩ ⟨v, hvS⟩ |>.trans
          (mul_comm _ _)
      rw [div_mul_div_comm, Real.mul_self_sqrt hQjj_pos.le, ← hQsym]
      by_cases huj : u = jk
      · subst huj; have hni : u ∉ ((insert u S)ᶜ : Finset ι) := by simp [Finset.mem_compl]
        simp only [hni, ↓reduceDIte, add_zero]
        exact mul_div_cancel_left₀ _ hQjj_pos.ne'
      · have hu' := hu_ins.mpr huj; simp only [hu', ↓reduceDIte]
        by_cases hvj : v = jk
        · subst hvj; have hnv : v ∉ ((insert v S)ᶜ : Finset ι) := by simp [Finset.mem_compl]
          simp only [hnv, ↓reduceDIte, add_zero]
          exact mul_div_cancel_right₀ _ hQjj_pos.ne'
        · have hv' := hv_ins.mpr hvj; simp only [hv', ↓reduceDIte, laplacianSchur_def,
            Matrix.neg_apply, Matrix.mul_diagonal, Function.comp_apply]
          have hstep : schurComplement K (insert jk S) ⟨u, hu'⟩ ⟨v, hv'⟩ =
              schurComplement K S ⟨u, huS⟩ ⟨v, hvS⟩ - schurComplement K S ⟨u, huS⟩ ⟨jk, hjk⟩ *
                schurComplement K S ⟨jk, hjk⟩ ⟨v, hvS⟩ /
                  schurComplement K S ⟨jk, hjk⟩ ⟨jk, hjk⟩ := by
            rw [← improvedUpdateD_eq_schurComplement_insert hS hjk hneg.ne]; rfl
          rw [hstep]; have hpjk := hK.pi_ne_zero jk; have hdne := hneg.ne
          field_simp [hpjk, hdne]; ring
    · have hv' : v ∉ ((insert jk S)ᶜ : Finset ι) := fun h ↦
        hvS (Finset.mem_compl.mpr fun hm ↦ Finset.mem_compl.mp h (Finset.mem_insert_of_mem hm))
      by_cases hu' : u ∈ ((insert jk S)ᶜ : Finset ι) <;>
        simp [incrementalCholeskyCol_def, huS, hvS]
  · have hu' : u ∉ ((insert jk S)ᶜ : Finset ι) := fun h ↦
      huS (Finset.mem_compl.mpr fun hm ↦ Finset.mem_compl.mp h (Finset.mem_insert_of_mem hm))
    simp [incrementalCholeskyCol_def, huS]

/-- Cumulative partial Cholesky identity: after `k ≤ r` valid pivots (`D^{(m)}_{j_m j_m} < 0`),
`K_{S^{(k)} S^{(k)}}` is invertible and `C^{(k)} (C^{(k)})ᵀ + [0, 0; 0, Q^{(k)}] = L`. -/
theorem incrementalCholeskyMat_mul_transpose_add_laplacianSchur {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) {r : ℕ} {j : Fin r → ι}
    (hpiv : ∀ m : Fin r, ∃ hm : j m ∈ ((prefixPivotSet j m.1)ᶜ : Finset ι),
      schurComplement K (prefixPivotSet j m.1) ⟨j m, hm⟩ ⟨j m, hm⟩ < 0)
    (k : ℕ) (hk : k ≤ r) :
    IsUnit K⟦prefixPivotSet j k, prefixPivotSet j k⟧ ∧
      ∀ u v : ι,
        (incrementalCholeskyMat K π j hk * (incrementalCholeskyMat K π j hk)ᵀ) u v +
          (if hu : u ∈ ((prefixPivotSet j k)ᶜ : Finset ι) then
            if hv : v ∈ ((prefixPivotSet j k)ᶜ : Finset ι) then
              laplacianSchur K π (prefixPivotSet j k) ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0) =
          graphLaplacian K π u v := by
  induction k with
  | zero =>
    have h0_eq : prefixPivotSet j 0 = ∅ := prefixPivotSet_zero j
    refine ⟨by rw [h0_eq]; exact isUnit_of_subsingleton _, fun u v ↦ ?_⟩
    have hu0 : u ∈ ((∅ : Finset ι)ᶜ : Finset ι) := by simp
    have hv0 : v ∈ ((∅ : Finset ι)ᶜ : Finset ι) := by simp
    have hlhs : (incrementalCholeskyMat K π j hk * (incrementalCholeskyMat K π j hk)ᵀ) u v +
        (if hu : u ∈ ((prefixPivotSet j 0)ᶜ : Finset ι) then
          if hv : v ∈ ((prefixPivotSet j 0)ᶜ : Finset ι) then
            laplacianSchur K π (prefixPivotSet j 0) ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0) =
        laplacianSchur K π ∅ ⟨u, hu0⟩ ⟨v, hv0⟩ := by
      have hm0 :
          (incrementalCholeskyMat K π j hk * (incrementalCholeskyMat K π j hk)ᵀ) u v = 0 := by
        simp [Matrix.mul_apply]
      rw [hm0, zero_add]; revert h0_eq; generalize prefixPivotSet j 0 = S₀
      intro hS₀; subst hS₀; simp
    rw [hlhs, laplacianSchur_eq_finsetSchurComplement hK.pi_ne_zero ∅]
    simp [Matrix.finsetSchurComplement_apply, Matrix.mul_apply]
  | succ k ih =>
    have hk_le : k ≤ r := Nat.le_of_succ_le hk
    obtain ⟨hSk, hsum_k⟩ := ih hk_le
    let m : Fin r := ⟨k, hk⟩; obtain ⟨hm, hneg_m⟩ := hpiv m
    have hS_succ : prefixPivotSet j (k + 1) = insert (j m) (prefixPivotSet j k) :=
      prefixPivotSet_succ j m
    refine ⟨by rw [hS_succ]; exact isUnit_subblock_insert_of_pivot_ne_zero hSk hm hneg_m.ne,
      fun u v ↦ ?_⟩
    have hsplit : (incrementalCholeskyMat K π j hk * (incrementalCholeskyMat K π j hk)ᵀ) u v =
        (incrementalCholeskyMat K π j hk_le * (incrementalCholeskyMat K π j hk_le)ᵀ) u v +
          incrementalCholeskyCol K π (prefixPivotSet j k) (j m) u *
            incrementalCholeskyCol K π (prefixPivotSet j k) (j m) v := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, incrementalCholeskyMat_def,
        Matrix.of_apply]; rw [Fin.sum_univ_castSucc]; rfl
    have hQ_eq : (if hu : u ∈ ((prefixPivotSet j (k + 1))ᶜ : Finset ι) then
          if hv : v ∈ ((prefixPivotSet j (k + 1))ᶜ : Finset ι) then
            laplacianSchur K π (prefixPivotSet j (k + 1)) ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0) =
        if hu : u ∈ ((insert (j m) (prefixPivotSet j k))ᶜ : Finset ι) then
          if hv : v ∈ ((insert (j m) (prefixPivotSet j k))ᶜ : Finset ι) then
            laplacianSchur K π (insert (j m) (prefixPivotSet j k)) ⟨u, hu⟩ ⟨v, hv⟩
          else 0 else 0 := by
      revert hS_succ; generalize prefixPivotSet j (k + 1) = S₁; intro hS₁; subst hS₁; rfl
    rw [hsplit, hQ_eq, add_assoc,
      incrementalCholeskyCol_outer_add_laplacianSchur hK hSk hm hneg_m u v, hsum_k u v]

/-- **`prop:incremental-update-cholesky` (`main.tex:1146-1165`)**: along any pivoting bijection
`σ : Fin (Fintype.card ι) ≃ ι` whose first `k` pivots satisfy `D^{(m)}_{j_m j_m} < 0`, there exists
a `π`-Cholesky factor `C` of `-K` along `σ` whose first `k` columns equal `C^{(k)}`
(`C_{[n], S_k}`), and the leading `k × k` block `C^{(k)}_{S_k, S_k}` is a lower-triangular Cholesky
factor of `-K_{S_k, S_k}`. -/
theorem prop_incremental_update_cholesky {K : Matrix ι ι ℝ} {π : ι → ℝ}
    (hK : IsRateConstantMatrix K π) (σ : Fin (Fintype.card ι) ≃ ι)
    {k : ℕ} (hk : k ≤ Fintype.card ι)
    (hpiv : ∀ m : Fin k,
      let jm := σ ⟨m.1, m.2.trans_le hk⟩
      ∃ hm : jm ∈ ((prefixPivotSet (fun t : Fin k ↦ σ ⟨t.1, t.2.trans_le hk⟩) m.1)ᶜ : Finset ι),
        schurComplement K (prefixPivotSet (fun t : Fin k ↦ σ ⟨t.1, t.2.trans_le hk⟩) m.1)
          ⟨jm, hm⟩ ⟨jm, hm⟩ < 0) :
    let j : Fin k → ι := fun t ↦ σ ⟨t.1, t.2.trans_le hk⟩
    let Ck_SS : Matrix (Fin k) (Fin k) ℝ := (incrementalCholeskyMat K π j le_rfl).submatrix j id
    (∃ C : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ,
      IsPiCholeskyFactor π (-K) σ C ∧
      (∀ (i : Fin (Fintype.card ι)) (m : Fin k),
        C i ⟨m.1, m.2.trans_le hk⟩ = incrementalCholeskyMat K π j le_rfl (σ i) m)) ∧
    Ck_SS.IsLowerTriangular ∧
    Ck_SS * piAdjoint (π ∘ j) (fun _ ↦ 1) Ck_SS = (-K).submatrix j j := by
  intro j Ck_SS
  obtain ⟨hSk, hsum⟩ := incrementalCholeskyMat_mul_transpose_add_laplacianSchur hK hpiv k le_rfl
  let Sk := prefixPivotSet j k
  have hmem_Sk (r : Fin (Fintype.card ι)) : σ r ∈ Sk ↔ r.1 < k := by
    simp only [Sk, prefixPivotSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, j]
    exact ⟨fun ⟨t, _, ht⟩ ↦ by
        have heq : (⟨t.1, t.2.trans_le hk⟩ : Fin (Fintype.card ι)) = r := σ.injective ht
        simp [← heq],
      fun hr ↦ ⟨⟨r.1, hr⟩, hr, rfl⟩⟩
  let Tail := {r : Fin (Fintype.card ι) // k ≤ r.1}
  let embT : Tail ↪ ↥(Skᶜ : Finset ι) :=
    ⟨fun r ↦ ⟨σ r.1, Finset.mem_compl.mpr ((hmem_Sk r.1).not.mpr (not_lt.mpr r.2))⟩,
      fun _ _ h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h))⟩
  have hsurjT : Function.Surjective embT := fun y ↦ by
    refine ⟨⟨σ.symm y.1, not_lt.mp fun hlt ↦ Finset.mem_compl.mp y.2 ?_⟩,
      Subtype.ext (σ.apply_symm_apply y.1)⟩
    rw [← σ.apply_symm_apply y.1]; exact (hmem_Sk _).mpr hlt
  let eT : Tail ≃ ↥(Skᶜ : Finset ι) := Equiv.ofBijective embT ⟨embT.injective, hsurjT⟩
  have hQ_psd : ((laplacianSchur K π Sk).submatrix eT eT).PosSemidef := by
    have hnsd := (isPiNegSemidef_def _ _).mp (hK.schurComplement_isPiNegSemidef Sk hSk)
    have h1 := (isPiPosSemidef_iff_posSemidef_mul_diagonal (fun x : ↥(Skᶜ) ↦ hK.pi_pos x.1)
      (-schurComplement K Sk)).mp hnsd
    have hlap : (-schurComplement K Sk) * Matrix.diagonal (fun x : ↥(Skᶜ) ↦ π x.1) =
        laplacianSchur K π Sk := by rw [laplacianSchur_def, Matrix.neg_mul]; rfl
    rw [hlap] at h1; exact h1.submatrix eT
  obtain ⟨R, hR_lt, hR_diag, hRR_sym⟩ := hQ_psd.exists_isLowerTriangular_mul_transpose_self
  have hRR : R * Rᵀ = (laplacianSchur K π Sk).submatrix eT eT := hRR_sym.symm
  let C : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := Matrix.of fun a b ↦
    if hb : b.1 < k then incrementalCholeskyMat K π j le_rfl (σ a) ⟨b.1, hb⟩
    else if ha : k ≤ a.1 then R ⟨a, ha⟩ ⟨b, not_lt.mp hb⟩ else 0
  have hC_lt : C.IsLowerTriangular := fun a b hab ↦ by
    simp only [C, Matrix.of_apply]
    by_cases hb : b.1 < k
    · have ha_lt : a.1 < b.1 := hab
      have ha_mem : σ a ∈ prefixPivotSet j b.1 := by
        simp only [prefixPivotSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, j]; exact ⟨⟨a.1, ha_lt.trans hb⟩, ha_lt, rfl⟩
      have hna : σ a ∉ ((prefixPivotSet j b.1)ᶜ : Finset ι) :=
        Finset.mem_compl.not.mpr (not_not.mpr ha_mem)
      simp only [hb, ↓reduceDIte, incrementalCholeskyMat_def, Matrix.of_apply,
        incrementalCholeskyCol_def, hna]
    · by_cases ha : k ≤ a.1
      · simp only [hb, ha, ↓reduceDIte]; exact hR_lt hab
      · simp [hb, ha]
  have hC_diag : ∀ a : Fin (Fintype.card ι), 0 ≤ C a a := fun a ↦ by
    simp only [C, Matrix.of_apply]
    by_cases ha : a.1 < k
    · simp only [ha, ↓reduceDIte, incrementalCholeskyMat_def, Matrix.of_apply]
      obtain ⟨hm, hneg_m⟩ := hpiv ⟨a.1, ha⟩
      rw [incrementalCholeskyCol_eq_laplacianSchur hK.pi_pos _ hm hneg_m hm]
      have hQpos : 0 < laplacianSchur K π (prefixPivotSet j a.1) ⟨σ a, hm⟩ ⟨σ a, hm⟩ := by
        rw [laplacianSchur_def]; simp only [Matrix.neg_apply, Matrix.mul_diagonal,
          Function.comp_apply]; nlinarith [hK.pi_pos (σ a)]
      exact div_nonneg hQpos.le (Real.sqrt_nonneg _)
    · simp only [ha, not_lt.mp ha, ↓reduceDIte]; exact hR_diag ⟨a, not_lt.mp ha⟩
  have hCCT : C * Cᵀ = ((-K) * Matrix.diagonal π).submatrix σ σ := by
    rw [Matrix.neg_mul, ← graphLaplacian_def]
    ext a b; rw [Matrix.submatrix_apply, ← hsum (σ a) (σ b)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, C, Matrix.of_apply]
    have hsplit_sum :
        (∑ c : Fin (Fintype.card ι),
          (if hc : c.1 < k then incrementalCholeskyMat K π j le_rfl (σ a) ⟨c.1, hc⟩
           else if ha : k ≤ a.1 then R ⟨a, ha⟩ ⟨c, not_lt.mp hc⟩ else 0) *
          (if hc : c.1 < k then incrementalCholeskyMat K π j le_rfl (σ b) ⟨c.1, hc⟩
           else if hb : k ≤ b.1 then R ⟨b, hb⟩ ⟨c, not_lt.mp hc⟩ else 0)) =
        (∑ m : Fin k, incrementalCholeskyMat K π j le_rfl (σ a) m *
          incrementalCholeskyMat K π j le_rfl (σ b) m) +
        (∑ t : Tail, (if ha : k ≤ a.1 then R ⟨a, ha⟩ t else 0) *
          (if hb : k ≤ b.1 then R ⟨b, hb⟩ t else 0)) := by
      let eqv : Fin k ⊕ Tail ≃ Fin (Fintype.card ι) :=
        { toFun := fun | .inl m => ⟨m.1, m.2.trans_le hk⟩ | .inr t => t.1
          invFun := fun c => if hc : c.1 < k then .inl ⟨c.1, hc⟩ else .inr ⟨c, not_lt.mp hc⟩
          left_inv := fun | .inl m => by simp [m.2] | .inr t => by simp [not_lt.mpr t.2]
          right_inv := fun c => by by_cases hc : c.1 < k <;> simp [hc] }
      rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type]; congr 1
      · exact Finset.sum_congr rfl fun m _ ↦ by simp [eqv, m.2]
      · exact Finset.sum_congr rfl fun t _ ↦ by simp [eqv, not_lt.mpr t.2]
    rw [hsplit_sum]; congr 1
    by_cases ha : k ≤ a.1
    · by_cases hb : k ≤ b.1
      · have haS : σ a ∈ (Skᶜ : Finset ι) :=
          Finset.mem_compl.mpr ((hmem_Sk a).not.mpr (not_lt.mpr ha))
        have hbS : σ b ∈ (Skᶜ : Finset ι) :=
          Finset.mem_compl.mpr ((hmem_Sk b).not.mpr (not_lt.mpr hb))
        have hrhs_eq : (if hu : σ a ∈ (Skᶜ : Finset ι) then
            if hv : σ b ∈ (Skᶜ : Finset ι) then laplacianSchur K π Sk ⟨σ a, hu⟩ ⟨σ b, hv⟩
            else 0 else 0) = laplacianSchur K π Sk ⟨σ a, haS⟩ ⟨σ b, hbS⟩ := by simp [haS, hbS]
        rw [hrhs_eq]; simp only [ha, hb, ↓reduceDIte]
        have hrr := congrFun (congrFun hRR ⟨a, ha⟩) ⟨b, hb⟩
        have heT_a : eT ⟨a, ha⟩ = ⟨σ a, haS⟩ := rfl
        have heT_b : eT ⟨b, hb⟩ = ⟨σ b, hbS⟩ := rfl
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, heT_a,
          heT_b] at hrr
        exact hrr
      · have hbS : σ b ∉ ((prefixPivotSet (fun t ↦ σ ⟨t.1, t.2.trans_le hk⟩) k)ᶜ : Finset ι) := by
          rw [Finset.mem_compl, not_not]; exact (hmem_Sk b).mpr (not_le.mp hb)
        simp only [hb, ↓reduceDIte, mul_zero, Finset.sum_const_zero, hbS]; split_ifs <;> rfl
    · have haS : σ a ∉ ((prefixPivotSet (fun t ↦ σ ⟨t.1, t.2.trans_le hk⟩) k)ᶜ : Finset ι) := by
        rw [Finset.mem_compl, not_not]; exact (hmem_Sk a).mpr (not_le.mp ha)
      simp only [ha, ↓reduceDIte, zero_mul, Finset.sum_const_zero, haS]
  have hCk_lt : Ck_SS.IsLowerTriangular := fun a b hab ↦ by
    have hab' : (⟨a.1, a.2.trans_le hk⟩ : Fin (Fintype.card ι)) < ⟨b.1, b.2.trans_le hk⟩ := hab
    have h1 := hC_lt hab'
    simpa [C, b.2, Ck_SS, j] using h1
  have hCk_prod : Ck_SS * piAdjoint (π ∘ j) (fun _ ↦ 1) Ck_SS = (-K).submatrix j j := by
    ext a b
    have hja : j a ∉ (Skᶜ : Finset ι) := by
      rw [Finset.mem_compl, not_not]; exact (hmem_Sk ⟨a.1, a.2.trans_le hk⟩).mpr a.2
    have hsum_ab := hsum (j a) (j b)
    have hzero : (if hu : j a ∈ (Skᶜ : Finset ι) then
        if hv : j b ∈ (Skᶜ : Finset ι) then laplacianSchur K π Sk ⟨j a, hu⟩ ⟨j b, hv⟩
        else 0 else 0) = 0 := by simp [hja]
    rw [hzero, add_zero, graphLaplacian_apply] at hsum_ab
    simp only [Matrix.mul_apply, piAdjoint_apply, one_mul, Function.comp_apply, Ck_SS,
      Matrix.submatrix_apply, id_eq]
    have hfactor : (∑ x : Fin k,
        incrementalCholeskyMat K π j le_rfl (j a) x *
          (incrementalCholeskyMat K π j le_rfl (j b) x * (π (j b))⁻¹)) =
        (∑ x : Fin k, incrementalCholeskyMat K π j le_rfl (j a) x *
          incrementalCholeskyMat K π j le_rfl (j b) x) * (π (j b))⁻¹ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
    have hmul_sum : (∑ x : Fin k,
        incrementalCholeskyMat K π j le_rfl (j a) x *
          incrementalCholeskyMat K π j le_rfl (j b) x) = -(K (j a) (j b) * π (j b)) := hsum_ab
    rw [hfactor, hmul_sum, neg_mul, mul_inv_cancel_right₀ (hK.pi_ne_zero (j b)), Matrix.neg_apply]
  exact ⟨⟨C, ((isPiCholeskyFactor_iff_mul_transpose hK.pi_ne_zero (-K) σ C).2).mpr
    ⟨hC_lt, hC_diag, hCCT⟩, fun i m ↦ by simp [C, m.2]⟩, hCk_lt, hCk_prod⟩

end Papers.arxiv_2312_05470
