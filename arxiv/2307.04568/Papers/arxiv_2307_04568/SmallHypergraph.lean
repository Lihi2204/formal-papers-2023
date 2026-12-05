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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_04568.HigherOrderLaplacian
public import Papers.arxiv_2307_04568.MasterStability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small Time-Varying Hypergraph Construction, Obstruction, and Regular Witnesses

Formalizes Section III.A (Eq. (23)) and Appendix B (Eqs. (B1)–(B6)) of Anwar, Ghosh, and
Carletti, *Global synchronization on time-varying higher-order structures* (`arXiv:2307.04568v1`),
together with an exact impossibility theorem for `n = 3` regular 3-hypergraphs and non-vacuity
witnesses on `n = 4` and `n = 5` vertices.

## Source correspondence & errata

- `CarlettiEtAl.tex`, Subsection III.A (`ssec:difflkregtop`), Eq. (23), and Appendix B
  (`sec:hypergraph`), Eqs. (B1)–(B6), in `arXiv:2307.04568v1`.
- **Erratum (Appendix B, Eq. (B6))**: for `n = 3`, every symmetric 3-tensor `A₂` has constant
  off-diagonal Laplacian entries `L^{(2)}_{ij} = A₂(0, 1, 2)`, so `L^{(2)}(t) = α₂ L^{(1)}(t)`
  has no solution for `α₂ ≠ 0` (`threeNode_regular_obstruction`, `smallHg_eqB6_discrepancy`).
-/

public section

namespace Papers.arxiv_2307_04568

open Finset BigOperators

section Helpers

private lemma inv_sq_sqrt {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x)⁻¹ ^ 2 = 1 / x := by
  rw [inv_pow, Real.sq_sqrt hx, one_div]

private lemma inv_sq_sqrt_two : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := inv_sq_sqrt (by norm_num)
private lemma inv_sq_sqrt_three : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := inv_sq_sqrt (by norm_num)
private lemma inv_sq_sqrt_five : (Real.sqrt 5)⁻¹ ^ 2 = 1 / 5 := inv_sq_sqrt (by norm_num)

private lemma sqrt_six_eq : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private lemma sqrt_twenty_eq : Real.sqrt 20 = 2 * Real.sqrt 5 := by
  rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_three_mul_third : (1 / 3 : ℝ) * Real.sqrt 3 = (Real.sqrt 3)⁻¹ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3n : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp; linarith

private lemma sin_sq_eq (x : ℝ) : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 :=
  eq_sub_of_add_eq (Real.sin_sq_add_cos_sq x)

private lemma sin_cubed_eq (x : ℝ) : Real.sin x ^ 3 = Real.sin x * (1 - Real.cos x ^ 2) := by
  rw [pow_succ', sin_sq_eq]

private lemma sin_mul_sin_eq (x : ℝ) : Real.sin x * Real.sin x = 1 - Real.cos x ^ 2 := by
  rw [← sq, sin_sq_eq]

private lemma mul_sin_sq_eq (x a : ℝ) : a * Real.sin x * Real.sin x = a * (1 - Real.cos x ^ 2) := by
  rw [mul_assoc, ← sq, sin_sq_eq]

private lemma hasDerivAt_rot_cos_sin (Ω t a b : ℝ) :
    HasDerivAt (fun τ ↦ a * Real.cos (Ω * τ) + b * Real.sin (Ω * τ))
      (Ω * (-a * Real.sin (Ω * t) + b * Real.cos (Ω * t))) t := by
  have harg : HasDerivAt (fun τ ↦ Ω * τ) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  have hcos : HasDerivAt (fun τ ↦ Real.cos (Ω * τ)) (-Real.sin (Ω * t) * Ω) t :=
    (Real.hasDerivAt_cos (Ω * t)).comp t harg
  have hsin : HasDerivAt (fun τ ↦ Real.sin (Ω * τ)) (Real.cos (Ω * t) * Ω) t :=
    (Real.hasDerivAt_sin (Ω * t)).comp t harg
  convert (hcos.const_mul a).add (hsin.const_mul b) using 1; ring

private lemma hasDerivAt_rot_neg_sin_cos (Ω t a b : ℝ) :
    HasDerivAt (fun τ ↦ -a * Real.sin (Ω * τ) + b * Real.cos (Ω * τ))
      (-Ω * (a * Real.cos (Ω * t) + b * Real.sin (Ω * t))) t := by
  have harg : HasDerivAt (fun τ ↦ Ω * τ) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  have hcos : HasDerivAt (fun τ ↦ Real.cos (Ω * τ)) (-Real.sin (Ω * t) * Ω) t :=
    (Real.hasDerivAt_cos (Ω * t)).comp t harg
  have hsin : HasDerivAt (fun τ ↦ Real.sin (Ω * τ)) (Real.cos (Ω * t) * Ω) t :=
    (Real.hasDerivAt_sin (Ω * t)).comp t harg
  convert (hsin.const_mul (-a)).add (hcos.const_mul b) using 1; ring

private def hasFin2 {n : ℕ} (x : Fin n) (w : Fin 2 → Fin n) : Bool := (w 0 == x) || (w 1 == x)
private def injFin2 {n : ℕ} (w : Fin 2 → Fin n) : Bool := w 0 != w 1

private lemma hasFin2_iff {n : ℕ} (x : Fin n) (w : Fin 2 → Fin n) :
    hasFin2 x w = true ↔ ∃ r : Fin 2, w r = x := by
  simp only [hasFin2, Bool.or_eq_true, beq_iff_eq, Fin.exists_fin_two]

private lemma injFin2_iff {n : ℕ} (w : Fin 2 → Fin n) :
    injFin2 w = true ↔ Function.Injective w := by
  simp only [injFin2, bne_iff_ne]
  refine ⟨fun h a b hab ↦ ?_, fun h hab ↦ absurd (h hab) (by decide)⟩
  fin_cases a <;> fin_cases b <;> simp_all

private lemma injFin2_eq_false {n : ℕ} {w : Fin 2 → Fin n} (hw : ¬Function.Injective w) :
    injFin2 w = false :=
  Bool.eq_false_iff.mpr fun ht ↦ hw ((injFin2_iff w).mp ht)

private lemma hasFin2_comp {n : ℕ} (x : Fin n) (σ : Equiv.Perm (Fin 2)) (w : Fin 2 → Fin n) :
    hasFin2 x (w ∘ σ) = hasFin2 x w := by
  rw [Bool.eq_iff_iff, hasFin2_iff, hasFin2_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨σ r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨σ.symm r, by simp [hr]⟩⟩

private lemma injFin2_comp {n : ℕ} (σ : Equiv.Perm (Fin 2)) (w : Fin 2 → Fin n) :
    injFin2 (w ∘ σ) = injFin2 w := by
  rw [Bool.eq_iff_iff, injFin2_iff, injFin2_iff]
  exact ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp σ.symm.injective,
    fun h ↦ h.comp σ.injective⟩

private def hasFin3 {n : ℕ} (x : Fin n) (w : Fin 3 → Fin n) : Bool :=
  (w 0 == x) || (w 1 == x) || (w 2 == x)

private def injFin3 {n : ℕ} (w : Fin 3 → Fin n) : Bool :=
  (w 0 != w 1) && (w 0 != w 2) && (w 1 != w 2)

private lemma hasFin3_iff {n : ℕ} (x : Fin n) (w : Fin 3 → Fin n) :
    hasFin3 x w = true ↔ ∃ r : Fin 3, w r = x := by
  simp only [hasFin3, Bool.or_eq_true, beq_iff_eq, or_assoc]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ by fin_cases r <;> simp_all⟩
  rintro (h | h | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

private lemma injFin3_iff {n : ℕ} (w : Fin 3 → Fin n) :
    injFin3 w = true ↔ Function.Injective w := by
  simp only [injFin3, Bool.and_eq_true, bne_iff_ne]
  refine ⟨fun ⟨⟨h01, h02⟩, h12⟩ a b hab ↦ ?_,
    fun h ↦ ⟨⟨fun e ↦ absurd (h e) (by decide), fun e ↦ absurd (h e) (by decide)⟩,
      fun e ↦ absurd (h e) (by decide)⟩⟩
  fin_cases a <;> fin_cases b <;> simp_all

private lemma injFin3_eq_false {n : ℕ} {w : Fin 3 → Fin n} (hw : ¬Function.Injective w) :
    injFin3 w = false :=
  Bool.eq_false_iff.mpr fun ht ↦ hw ((injFin3_iff w).mp ht)

private lemma hasFin3_comp {n : ℕ} (x : Fin n) (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → Fin n) :
    hasFin3 x (w ∘ σ) = hasFin3 x w := by
  rw [Bool.eq_iff_iff, hasFin3_iff, hasFin3_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨σ r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨σ.symm r, by simp [hr]⟩⟩

private lemma injFin3_comp {n : ℕ} (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → Fin n) :
    injFin3 (w ∘ σ) = injFin3 w := by
  rw [Bool.eq_iff_iff, injFin3_iff, injFin3_iff]
  exact ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp σ.symm.injective,
    fun h ↦ h.comp σ.injective⟩

private lemma laplacian_pairwise_offDiag {n : ℕ} (A : SymmetricHigherOrderTensor n 1)
    {i j : Fin n} (hij : i ≠ j) : laplacian A i j = A ![i, j] := by
  rw [laplacian_offDiag A hij, Fintype.sum_unique]; congr 1

private lemma laplacian_triadic_offDiag {n : ℕ} (A : SymmetricHigherOrderTensor n 2)
    {i j : Fin n} (hij : i ≠ j) : laplacian A i j = ∑ k : Fin n, A ![i, j, k] := by
  rw [laplacian_offDiag A hij]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun w ↦ ?_
  congr 1; ext r; fin_cases r <;> rfl

private lemma laplacian_eq_of_offDiag {n d : ℕ} (A : SymmetricHigherOrderTensor n (d + 1))
    (M : Fin n → Fin n → ℝ) (hrow : ∀ i : Fin n, ∑ j : Fin n, M i j = 0)
    (hoff : ∀ {i j : Fin n}, i ≠ j → laplacian A i j = M i j) :
    laplacian A = Matrix.of M := by
  ext i j
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hA := laplacian_row_sum_zero A i
    have hM := hrow i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hA hM
    have herase : (∑ k ∈ Finset.univ.erase i, laplacian A i k) =
        ∑ k ∈ Finset.univ.erase i, M i k :=
      Finset.sum_congr rfl fun k hk ↦ hoff (Finset.ne_of_mem_erase hk).symm
    linarith
  · exact hoff hij

end Helpers

section ThreeNodeRotatingBasis

/-- Constant skew-symmetric eigenvector projection matrix `b(Ω)` on 3 nodes (Eqs. (23), (B1)). -/
def bMatrix (Ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun α β ↦ if α = 1 ∧ β = 2 then Ω else if α = 2 ∧ β = 1 then -Ω else 0

@[simp]
theorem bMatrix_apply (Ω : ℝ) (α β : Fin 3) :
    bMatrix Ω α β = if α = 1 ∧ β = 2 then Ω else if α = 2 ∧ β = 1 then -Ω else 0 := by
  simp [bMatrix]

theorem bMatrix_skewSymmetric (Ω : ℝ) (α β : Fin 3) :
    bMatrix Ω α β + bMatrix Ω β α = 0 := by
  fin_cases α <;> fin_cases β <;> simp

/-- Normalized constant synchronous eigenvector `ψ^{(1)} = (1/√3)(1, 1, 1)ᵀ` (Appendix B). -/
noncomputable def smallHgPsi0 : Fin 3 → ℝ := fun _ ↦ 1 / Real.sqrt 3

/-- First transverse reference vector `v₁ = (1/√6)(1, -2, 1)ᵀ` (Appendix B, Eq. (B2)). -/
noncomputable def smallHgV1 (i : Fin 3) : ℝ :=
  if i = 0 then 1 / Real.sqrt 6 else if i = 1 then -2 / Real.sqrt 6 else 1 / Real.sqrt 6

/-- Second transverse reference vector `v₂ = (1/√2)(-1, 0, 1)ᵀ` (Appendix B, Eq. (B2)). -/
noncomputable def smallHgV2 (i : Fin 3) : ℝ :=
  if i = 0 then -1 / Real.sqrt 2 else if i = 1 then 0 else 1 / Real.sqrt 2

/-- Time-varying orthonormal eigenbasis `ψ^{(α)}(t)` rotating at angular speed `Ω` (Eq. (B2)). -/
noncomputable def smallHgBasis (Ω t : ℝ) (α i : Fin 3) : ℝ :=
  if α = 0 then smallHgPsi0 i
  else if α = 1 then smallHgV1 i * Real.cos (Ω * t) + smallHgV2 i * Real.sin (Ω * t)
  else -smallHgV1 i * Real.sin (Ω * t) + smallHgV2 i * Real.cos (Ω * t)

/-- Time derivative `dψ^{(α)}_i/dt(t)` of the 3-node rotating eigenbasis (Eq. (B1)). -/
noncomputable def smallHgBasisDeriv (Ω t : ℝ) (α i : Fin 3) : ℝ :=
  if α = 0 then 0
  else if α = 1 then Ω * (-smallHgV1 i * Real.sin (Ω * t) + smallHgV2 i * Real.cos (Ω * t))
  else -Ω * (smallHgV1 i * Real.cos (Ω * t) + smallHgV2 i * Real.sin (Ω * t))

/-- Orthonormality `⟨ψ^{(α)}(t), ψ^{(β)}(t)⟩ = δ_{αβ}` for all `Ω, t ∈ ℝ` (Appendix B). -/
theorem smallHgBasis_orthonormal (Ω t : ℝ) (α β : Fin 3) :
    ∑ i : Fin 3, smallHgBasis Ω t α i * smallHgBasis Ω t β i = if α = β then 1 else 0 := by
  fin_cases α <;> fin_cases β <;>
    simp [Fin.sum_univ_three, smallHgBasis, smallHgPsi0, smallHgV1, smallHgV2, sqrt_six_eq] <;>
    ring_nf <;> simp only [inv_sq_sqrt_three, inv_sq_sqrt_two, sin_sq_eq (Ω * t)] <;> ring

/-- Completeness `∑ α, ψ^{(α)}_i(t) ψ^{(α)}_j(t) = δ_{ij}` for all `Ω, t ∈ ℝ`. -/
theorem smallHgBasis_complete (Ω t : ℝ) (i j : Fin 3) :
    ∑ α : Fin 3, smallHgBasis Ω t α i * smallHgBasis Ω t α j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, smallHgBasis, smallHgPsi0, smallHgV1, smallHgV2, sqrt_six_eq] <;>
    ring_nf <;> simp only [inv_sq_sqrt_three, inv_sq_sqrt_two, sin_sq_eq (Ω * t)] <;> ring

/-- Pointwise time differentiability of `smallHgBasis Ω · α i` with derivative
`smallHgBasisDeriv Ω t α i`. -/
theorem smallHgBasis_hasDerivAt (Ω t : ℝ) (α i : Fin 3) :
    HasDerivAt (fun τ ↦ smallHgBasis Ω τ α i) (smallHgBasisDeriv Ω t α i) t := by
  fin_cases α
  · change HasDerivAt (fun _ ↦ smallHgPsi0 i) 0 t; exact hasDerivAt_const t _
  · change HasDerivAt (fun τ ↦ smallHgV1 i * Real.cos (Ω * τ) + smallHgV2 i * Real.sin (Ω * τ))
      (Ω * (-smallHgV1 i * Real.sin (Ω * t) + smallHgV2 i * Real.cos (Ω * t))) t
    exact hasDerivAt_rot_cos_sin Ω t (smallHgV1 i) (smallHgV2 i)
  · change HasDerivAt (fun τ ↦ -smallHgV1 i * Real.sin (Ω * τ) + smallHgV2 i * Real.cos (Ω * τ))
      (-Ω * (smallHgV1 i * Real.cos (Ω * t) + smallHgV2 i * Real.sin (Ω * t))) t
    exact hasDerivAt_rot_neg_sin_cos Ω t (smallHgV1 i) (smallHgV2 i)

/-- Expansion `dψ^{(α)}/dt = ∑ β, b_{αβ}(Ω) ψ^{(β)}` (Appendix B, Eq. (B1)). -/
theorem smallHg_deriv_eq_bMatrix (Ω t : ℝ) (α i : Fin 3) :
    smallHgBasisDeriv Ω t α i = ∑ β : Fin 3, bMatrix Ω α β * smallHgBasis Ω t β i := by
  rw [Fin.sum_univ_three]
  fin_cases α <;> simp [bMatrix_apply, smallHgBasis, smallHgBasisDeriv]

/-- 3-node pairwise Laplacian `L^{(1)}_{ij}(t) = Λ₂ ψ^{(2)}_i(t) ψ^{(2)}_j(t) +
Λ₃ ψ^{(3)}_i(t) ψ^{(3)}_j(t)` with `Λ₁ = 0` (Appendix B, Eq. (B3)). -/
noncomputable def smallHgLaplacian (Ω Λ₂ Λ₃ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    Λ₂ * smallHgBasis Ω t 1 i * smallHgBasis Ω t 1 j +
      Λ₃ * smallHgBasis Ω t 2 i * smallHgBasis Ω t 2 j

@[simp]
theorem smallHgLaplacian_apply (Ω Λ₂ Λ₃ t : ℝ) (i j : Fin 3) :
    smallHgLaplacian Ω Λ₂ Λ₃ t i j =
      Λ₂ * smallHgBasis Ω t 1 i * smallHgBasis Ω t 1 j +
        Λ₃ * smallHgBasis Ω t 2 i * smallHgBasis Ω t 2 j := by
  simp [smallHgLaplacian]

/-- Eigenbasis verification `L^{(1)}(t) ψ^{(α)}(t) = Λ^{(α)} ψ^{(α)}(t)` with eigenvalues
`![0, Λ₂, Λ₃]`. -/
theorem smallHgLaplacian_isEigenbasis (Ω Λ₂ Λ₃ t : ℝ) (α i : Fin 3) :
    ∑ j : Fin 3, smallHgLaplacian Ω Λ₂ Λ₃ t i j * smallHgBasis Ω t α j =
      (![0, Λ₂, Λ₃] α) * smallHgBasis Ω t α i := by
  have horth1 := smallHgBasis_orthonormal Ω t 1 α
  have horth2 := smallHgBasis_orthonormal Ω t 2 α
  simp only [smallHgLaplacian_apply, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin 3, Λ₂ * smallHgBasis Ω t 1 i * smallHgBasis Ω t 1 j *
      smallHgBasis Ω t α j) =
      Λ₂ * smallHgBasis Ω t 1 i * (if (1 : Fin 3) = α then 1 else 0) := by
    rw [← horth1, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ j : Fin 3, Λ₃ * smallHgBasis Ω t 2 i * smallHgBasis Ω t 2 j *
      smallHgBasis Ω t α j) =
      Λ₃ * smallHgBasis Ω t 2 i * (if (2 : Fin 3) = α then 1 else 0) := by
    rw [← horth2, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]; fin_cases α <;> simp

/-- `TimeVaryingEigenbasis 2` instance for the 3-node rotating Laplacian `smallHgLaplacian`. -/
noncomputable def smallHgEigenbasis (Ω Λ₂ Λ₃ : ℝ) : TimeVaryingEigenbasis 2 where
  L := smallHgLaplacian Ω Λ₂ Λ₃
  φ := smallHgBasis Ω
  φ' := smallHgBasisDeriv Ω
  hasDeriv := smallHgBasis_hasDerivAt Ω
  orthonormal := smallHgBasis_orthonormal Ω
  complete := smallHgBasis_complete Ω
  sync_mode_const _ _ := by norm_num [smallHgBasis, smallHgPsi0]
  eigenvalues _ := ![0, Λ₂, Λ₃]
  eigenvalue_zero _ := rfl
  isEigenbasis := smallHgLaplacian_isEigenbasis Ω Λ₂ Λ₃

/-- The connection matrix of `smallHgEigenbasis Ω Λ₂ Λ₃` equals `bMatrix Ω` (Eqs. (23), (B1)). -/
theorem smallHg_connectionMatrix_eq (Ω Λ₂ Λ₃ t : ℝ) :
    connectionMatrix (smallHgEigenbasis Ω Λ₂ Λ₃) t = bMatrix Ω := by
  ext α β
  simp only [connectionMatrix_apply, smallHgEigenbasis, smallHg_deriv_eq_bMatrix Ω t α,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ γ : Fin 3,
      (∑ i : Fin 3, bMatrix Ω α γ * smallHgBasis Ω t γ i * smallHgBasis Ω t β i) =
      bMatrix Ω α γ * (if γ = β then 1 else 0) := by
    intro γ; rw [← smallHgBasis_orthonormal Ω t γ β, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end ThreeNodeRotatingBasis

section PairwiseEdgeWeights

/-- Pairwise link weight `A^{(1)}_{01}(t) = 1/2 - (1/3) cos(π/3 + 2Ωt)` (Eq. (B4)). -/
noncomputable def smallHgEdge01 (Ω t : ℝ) : ℝ :=
  1 / 2 - (1 / 3) * Real.cos (Real.pi / 3 + 2 * Ω * t)

/-- Pairwise link weight `A^{(1)}_{02}(t) = 1/2 + (1/3) cos(2Ωt)` (Eq. (B4)). -/
noncomputable def smallHgEdge02 (Ω t : ℝ) : ℝ :=
  1 / 2 + (1 / 3) * Real.cos (2 * Ω * t)

/-- Pairwise link weight `A^{(1)}_{12}(t) = 1/2 - (1/3) cos(π/3 - 2Ωt)` (Eq. (B4)). -/
noncomputable def smallHgEdge12 (Ω t : ℝ) : ℝ :=
  1 / 2 - (1 / 3) * Real.cos (Real.pi / 3 - 2 * Ω * t)

private lemma smallHgEdge01_trig (Ω t : ℝ) :
    smallHgEdge01 Ω t =
      (1 / 3) * (1 + Real.sin (Ω * t) ^ 2) +
        (1 / Real.sqrt 3) * Real.sin (Ω * t) * Real.cos (Ω * t) := by
  have hcos_add : Real.cos (Real.pi / 3 + 2 * Ω * t) =
      Real.cos (Real.pi / 3) * Real.cos (2 * (Ω * t)) -
        Real.sin (Real.pi / 3) * Real.sin (2 * (Ω * t)) := by
    simpa [mul_assoc] using Real.cos_add (Real.pi / 3) (2 * Ω * t)
  rw [smallHgEdge01, hcos_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
    Real.cos_two_mul, Real.sin_two_mul,
    show 1 / 2 - 1 / 3 * (1 / 2 * (2 * Real.cos (Ω * t) ^ 2 - 1) -
        Real.sqrt 3 / 2 * (2 * Real.sin (Ω * t) * Real.cos (Ω * t))) =
      2 / 3 - 1 / 3 * Real.cos (Ω * t) ^ 2 +
        ((1 / 3) * Real.sqrt 3) * Real.sin (Ω * t) * Real.cos (Ω * t) by ring,
    sqrt_three_mul_third]
  simp only [sin_sq_eq (Ω * t), one_div]; ring

private lemma smallHgEdge02_trig (Ω t : ℝ) :
    smallHgEdge02 Ω t =
      1 / 3 - (1 / 6) * Real.sin (Ω * t) ^ 2 + (1 / 2) * Real.cos (Ω * t) ^ 2 := by
  have hcos2 : Real.cos (2 * Ω * t) = Real.cos (2 * (Ω * t)) := by ring_nf
  rw [smallHgEdge02, hcos2, Real.cos_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (Ω * t); linarith

private lemma smallHgEdge12_trig (Ω t : ℝ) :
    smallHgEdge12 Ω t =
      (1 / 3) * (1 + Real.sin (Ω * t) ^ 2) -
        (1 / Real.sqrt 3) * Real.sin (Ω * t) * Real.cos (Ω * t) := by
  have hcos_sub : Real.cos (Real.pi / 3 - 2 * Ω * t) =
      Real.cos (Real.pi / 3) * Real.cos (2 * (Ω * t)) +
        Real.sin (Real.pi / 3) * Real.sin (2 * (Ω * t)) := by
    simpa [mul_assoc] using Real.cos_sub (Real.pi / 3) (2 * Ω * t)
  rw [smallHgEdge12, hcos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
    Real.cos_two_mul, Real.sin_two_mul,
    show 1 / 2 - 1 / 3 * (1 / 2 * (2 * Real.cos (Ω * t) ^ 2 - 1) +
        Real.sqrt 3 / 2 * (2 * Real.sin (Ω * t) * Real.cos (Ω * t))) =
      2 / 3 - 1 / 3 * Real.cos (Ω * t) ^ 2 -
        ((1 / 3) * Real.sqrt 3) * Real.sin (Ω * t) * Real.cos (Ω * t) by ring,
    sqrt_three_mul_third]
  simp only [sin_sq_eq (Ω * t), one_div]; ring

/-- Exact agreement between `smallHgLaplacian Ω (-1) (-2) t` off-diagonal entries and Eq. (B4). -/
theorem smallHgLaplacian_offDiag_eq (Ω t : ℝ) :
    smallHgLaplacian Ω (-1) (-2) t 0 1 = smallHgEdge01 Ω t ∧
      smallHgLaplacian Ω (-1) (-2) t 0 2 = smallHgEdge02 Ω t ∧
      smallHgLaplacian Ω (-1) (-2) t 1 2 = smallHgEdge12 Ω t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [smallHgEdge01_trig]
    simp [smallHgLaplacian_apply, smallHgBasis, smallHgV1, smallHgV2, sqrt_six_eq]
    ring_nf; simp only [inv_sq_sqrt_three, inv_sq_sqrt_two, sin_sq_eq (Ω * t)]; ring
  · rw [smallHgEdge02_trig]
    simp [smallHgLaplacian_apply, smallHgBasis, smallHgV1, smallHgV2, sqrt_six_eq]
    ring_nf; simp only [inv_sq_sqrt_three, inv_sq_sqrt_two, sin_sq_eq (Ω * t)]; ring
  · rw [smallHgEdge12_trig]
    simp [smallHgLaplacian_apply, smallHgBasis, smallHgV1, smallHgV2, sqrt_six_eq]
    ring_nf; simp only [inv_sq_sqrt_three, inv_sq_sqrt_two, sin_sq_eq (Ω * t)]; ring

/-- Uniform bounds `1/6 ≤ smallHgEdge01 Ω t ≤ 5/6`. -/
theorem smallHgEdge01_mem_Icc (Ω t : ℝ) :
    1 / 6 ≤ smallHgEdge01 Ω t ∧ smallHgEdge01 Ω t ≤ 5 / 6 := by
  have hlo := Real.neg_one_le_cos (Real.pi / 3 + 2 * Ω * t)
  have hhi := Real.cos_le_one (Real.pi / 3 + 2 * Ω * t)
  unfold smallHgEdge01; constructor <;> linarith

/-- Uniform bounds `1/6 ≤ smallHgEdge02 Ω t ≤ 5/6`. -/
theorem smallHgEdge02_mem_Icc (Ω t : ℝ) :
    1 / 6 ≤ smallHgEdge02 Ω t ∧ smallHgEdge02 Ω t ≤ 5 / 6 := by
  have hlo := Real.neg_one_le_cos (2 * Ω * t)
  have hhi := Real.cos_le_one (2 * Ω * t)
  unfold smallHgEdge02; constructor <;> linarith

/-- Uniform bounds `1/6 ≤ smallHgEdge12 Ω t ≤ 5/6`. -/
theorem smallHgEdge12_mem_Icc (Ω t : ℝ) :
    1 / 6 ≤ smallHgEdge12 Ω t ∧ smallHgEdge12 Ω t ≤ 5 / 6 := by
  have hlo := Real.neg_one_le_cos (Real.pi / 3 - 2 * Ω * t)
  have hhi := Real.cos_le_one (Real.pi / 3 - 2 * Ω * t)
  unfold smallHgEdge12; constructor <;> linarith

/-- Symmetric weighted pairwise interaction tensor `A^{(1)}(t)` realizing
`smallHgLaplacian Ω (-1) (-2) t` (Appendix B, Eq. (B4)). -/
noncomputable def smallHgPairwiseTensor (Ω t : ℝ) : SymmetricHigherOrderTensor 3 1 where
  val w :=
    if injFin2 w then
      (if hasFin2 0 w && hasFin2 1 w then smallHgEdge01 Ω t
       else if hasFin2 0 w && hasFin2 2 w then smallHgEdge02 Ω t
       else smallHgEdge12 Ω t)
    else 0
  symm _ _ := by simp only [Nat.reduceAdd, injFin2_comp, hasFin2_comp]
  vanish_of_not_injective w hw := by rw [injFin2_eq_false hw]; rfl

/-- Entrywise non-negativity of `smallHgPairwiseTensor Ω t` for all `Ω, t ∈ ℝ`. -/
theorem smallHgPairwiseTensor_nonneg (Ω t : ℝ) (w : Fin 2 → Fin 3) :
    0 ≤ smallHgPairwiseTensor Ω t w := by
  have h01 : 0 ≤ smallHgEdge01 Ω t := by linarith [(smallHgEdge01_mem_Icc Ω t).1]
  have h02 : 0 ≤ smallHgEdge02 Ω t := by linarith [(smallHgEdge02_mem_Icc Ω t).1]
  have h12 : 0 ≤ smallHgEdge12 Ω t := by linarith [(smallHgEdge12_mem_Icc Ω t).1]
  dsimp [smallHgPairwiseTensor]; split_ifs <;> linarith

private lemma smallHgLaplacian_row_sum_zero (Ω Λ₂ Λ₃ t : ℝ) (i : Fin 3) :
    ∑ j : Fin 3, smallHgLaplacian Ω Λ₂ Λ₃ t i j = 0 := by
  have horth1 := smallHgBasis_orthonormal Ω t 1 0
  have horth2 := smallHgBasis_orthonormal Ω t 2 0
  have h0 : ∀ j : Fin 3, smallHgBasis Ω t 0 j = 1 / Real.sqrt 3 := fun _ ↦ rfl
  have h3ne : (1 / Real.sqrt 3) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  simp only [h0, ← Finset.sum_mul, one_ne_zero, ↓reduceIte] at horth1 horth2
  have hs1 : ∑ j : Fin 3, smallHgBasis Ω t 1 j = 0 :=
    (mul_eq_zero.mp horth1).resolve_right h3ne
  have hs2 : ∑ j : Fin 3, smallHgBasis Ω t 2 j = 0 :=
    (mul_eq_zero.mp horth2).resolve_right h3ne
  simp only [smallHgLaplacian_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    hs1, hs2, mul_zero, add_zero]

/-- Exact equality `laplacian (smallHgPairwiseTensor Ω t) = smallHgLaplacian Ω (-1) (-2) t`. -/
theorem laplacian_smallHgPairwiseTensor (Ω t : ℝ) :
    laplacian (smallHgPairwiseTensor Ω t) = smallHgLaplacian Ω (-1) (-2) t := by
  obtain ⟨h01, h02, h12⟩ := smallHgLaplacian_offDiag_eq Ω t
  have hsymm : ∀ a b : Fin 3,
      smallHgLaplacian Ω (-1) (-2) t a b = smallHgLaplacian Ω (-1) (-2) t b a := fun a b ↦ by
    simp only [smallHgLaplacian_apply]; ring
  refine laplacian_eq_of_offDiag _ (fun i j ↦ smallHgLaplacian Ω (-1) (-2) t i j)
    (smallHgLaplacian_row_sum_zero Ω (-1) (-2) t) fun {i j} hij ↦ ?_
  rw [laplacian_pairwise_offDiag _ hij]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
  · exact absurd rfl hij
  · rw [h01]
    simp [smallHgPairwiseTensor, injFin2, hasFin2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [h02]
    simp [smallHgPairwiseTensor, injFin2, hasFin2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [hsymm, h01]
    simp [smallHgPairwiseTensor, injFin2, hasFin2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact absurd rfl hij
  · rw [h12]
    simp [smallHgPairwiseTensor, injFin2, hasFin2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [hsymm, h02]
    simp [smallHgPairwiseTensor, injFin2, hasFin2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [hsymm, h12]
    simp [smallHgPairwiseTensor, injFin2, hasFin2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact absurd rfl hij

end PairwiseEdgeWeights

section ThreeNodeErratum

/-- On 3 nodes, every symmetric 3-tensor `A₂` has identical off-diagonal Laplacian entries
`laplacian A₂ i j = A₂ ![0, 1, 2]` for all `i ≠ j`. -/
theorem threeNode_triadic_laplacian_offDiag (A₂ : SymmetricHigherOrderTensor 3 2)
    {i j : Fin 3} (hij : i ≠ j) :
    laplacian A₂ i j = A₂ ![0, 1, 2] := by
  rw [laplacian_triadic_offDiag A₂ hij, Fin.sum_univ_three]
  have hrep : ∀ a b : Fin 3, A₂ ![a, a, b] = 0 ∧ A₂ ![a, b, a] = 0 ∧ A₂ ![b, a, a] = 0 := fun a b ↦
    ⟨A₂.vanish_of_not_injective _ fun h ↦
        absurd (h (show ![a, a, b] 0 = ![a, a, b] 1 by rfl)) (by decide),
      A₂.vanish_of_not_injective _ fun h ↦
        absurd (h (show ![a, b, a] 0 = ![a, b, a] 2 by rfl)) (by decide),
      A₂.vanish_of_not_injective _ fun h ↦
        absurd (h (show ![b, a, a] 1 = ![b, a, a] 2 by rfl)) (by decide)⟩
  have hperm : ∀ (a b c : Fin 3) (σ : Equiv.Perm (Fin 3)),
      ![a, b, c] = ![0, 1, 2] ∘ σ → A₂ ![a, b, c] = A₂ ![0, 1, 2] := fun a b c σ h ↦ by
    rw [h, A₂.symm]
  have h102 := hperm 1 0 2 (Equiv.swap (0 : Fin 3) 1) (by ext r; fin_cases r <;> rfl)
  have h021 := hperm 0 2 1 (Equiv.swap (1 : Fin 3) 2) (by ext r; fin_cases r <;> rfl)
  have h210 := hperm 2 1 0 (Equiv.swap (0 : Fin 3) 2) (by ext r; fin_cases r <;> rfl)
  have h201 := hperm 2 0 1 ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2))
    (by ext r; fin_cases r <;> rfl)
  have h120 := hperm 1 2 0 ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1))
    (by ext r; fin_cases r <;> rfl)
  fin_cases i <;> fin_cases j <;> simp_all

/-- On 3 nodes, every symmetric 3-tensor `A₂` has diagonal Laplacian entries
`laplacian A₂ i i = -2 * A₂ ![0, 1, 2]`. -/
theorem threeNode_triadic_laplacian_diag (A₂ : SymmetricHigherOrderTensor 3 2) (i : Fin 3) :
    laplacian A₂ i i = -2 * A₂ ![0, 1, 2] := by
  have hrow := laplacian_row_sum_zero A₂ i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three] at hrow ⊢ <;>
    linarith [threeNode_triadic_laplacian_offDiag A₂ (show (0 : Fin 3) ≠ 1 by decide),
      threeNode_triadic_laplacian_offDiag A₂ (show (0 : Fin 3) ≠ 2 by decide),
      threeNode_triadic_laplacian_offDiag A₂ (show (1 : Fin 3) ≠ 0 by decide),
      threeNode_triadic_laplacian_offDiag A₂ (show (1 : Fin 3) ≠ 2 by decide),
      threeNode_triadic_laplacian_offDiag A₂ (show (2 : Fin 3) ≠ 0 by decide),
      threeNode_triadic_laplacian_offDiag A₂ (show (2 : Fin 3) ≠ 1 by decide)]

/-- **Erratum (`n = 3` regular 3-hypergraph impossibility, Appendix B, Eqs. (B5)–(B6))**:
for every `Ω, t, α₂ ∈ ℝ` with `α₂ ≠ 0` and every symmetric 3-tensor `A₂` on 3 nodes,
`laplacian A₂ ≠ α₂ • smallHgLaplacian Ω (-1) (-2) t`. -/
theorem threeNode_regular_obstruction {Ω t α₂ : ℝ} (hα₂ : α₂ ≠ 0)
    (A₂ : SymmetricHigherOrderTensor 3 2) :
    laplacian A₂ ≠ α₂ • smallHgLaplacian Ω (-1) (-2) t := by
  intro heq
  obtain ⟨h01, h02, h12⟩ := smallHgLaplacian_offDiag_eq Ω t
  have e01 : laplacian A₂ 0 1 = α₂ * smallHgEdge01 Ω t := by
    have h := congr_fun (congr_fun heq 0) 1
    simp only [Matrix.smul_apply, smul_eq_mul, h01] at h; exact h
  have e02 : laplacian A₂ 0 2 = α₂ * smallHgEdge02 Ω t := by
    have h := congr_fun (congr_fun heq 0) 2
    simp only [Matrix.smul_apply, smul_eq_mul, h02] at h; exact h
  have e12 : laplacian A₂ 1 2 = α₂ * smallHgEdge12 Ω t := by
    have h := congr_fun (congr_fun heq 1) 2
    simp only [Matrix.smul_apply, smul_eq_mul, h12] at h; exact h
  rw [threeNode_triadic_laplacian_offDiag A₂ (by decide)] at e01 e02 e12
  have h_eq1 := mul_left_cancel₀ hα₂ (e01.symm.trans e12)
  have h_eq2 := mul_left_cancel₀ hα₂ (e01.symm.trans e02)
  rw [smallHgEdge01_trig, smallHgEdge12_trig] at h_eq1
  rw [smallHgEdge01_trig, smallHgEdge02_trig] at h_eq2
  have h3n : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsc_prod : Real.sin (Ω * t) * Real.cos (Ω * t) = 0 := by
    have hdiff : (2 / Real.sqrt 3) * (Real.sin (Ω * t) * Real.cos (Ω * t)) = 0 := by
      linear_combination h_eq1
    exact (mul_eq_zero.mp hdiff).resolve_left (div_ne_zero (by norm_num) h3n)
  have hsc_sq : Real.sin (Ω * t) ^ 2 = Real.cos (Ω * t) ^ 2 := by
    have hzero : (1 / Real.sqrt 3) * Real.sin (Ω * t) * Real.cos (Ω * t) = 0 := by
      calc (1 / Real.sqrt 3) * Real.sin (Ω * t) * Real.cos (Ω * t)
          = (1 / Real.sqrt 3) * (Real.sin (Ω * t) * Real.cos (Ω * t)) := by ring
        _ = 0 := by rw [hsc_prod, mul_zero]
    linarith
  have hsc := Real.sin_sq_add_cos_sq (Ω * t)
  rcases mul_eq_zero.mp hsc_prod with hs | hc <;> simp_all

/-- Symmetric 3-tensor on 3 nodes with face weight `1 - (2/3) cos(π/3 + 2Ωt)` from Eq. (B6). -/
noncomputable def smallHgEqB6Tensor (Ω t : ℝ) : SymmetricHigherOrderTensor 3 2 :=
  SymmetricHigherOrderTensor.completeUniform 3 2
    (1 - (2 / 3) * Real.cos (Real.pi / 3 + 2 * Ω * t))

/-- Explicit discrepancy in Eq. (B6) for `α₂ = 2`: `L^{(2)}_{01}(t) = 2 L^{(1)}_{01}(t)`
holds for all `t`, whereas at `t = 0`, `L^{(2)}_{02}(0) = 2/3 ≠ 5/3 = 2 L^{(1)}_{02}(0)`. -/
theorem smallHg_eqB6_discrepancy (Ω : ℝ) :
    (∀ t : ℝ, laplacian (smallHgEqB6Tensor Ω t) 0 1 =
      2 * smallHgLaplacian Ω (-1) (-2) t 0 1) ∧
    laplacian (smallHgEqB6Tensor Ω 0) 0 2 ≠
      2 * smallHgLaplacian Ω (-1) (-2) 0 0 2 := by
  have hinj : Function.Injective (![0, 1, 2] : Fin 3 → Fin 3) := by decide
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [threeNode_triadic_laplacian_offDiag _ (by decide), (smallHgLaplacian_offDiag_eq Ω t).1]
    simp [smallHgEqB6Tensor, SymmetricHigherOrderTensor.completeUniform_apply _ hinj,
      smallHgEdge01]; ring
  · rw [threeNode_triadic_laplacian_offDiag _ (by decide), (smallHgLaplacian_offDiag_eq Ω 0).2.1]
    simp [smallHgEqB6Tensor, SymmetricHigherOrderTensor.completeUniform_apply _ hinj,
      smallHgEdge02, Real.cos_pi_div_three]; norm_num

end ThreeNodeErratum

section FourNodeWitness

/-- Static `n = 4` symmetric 3-tensor assigning weight `2` to triples `{0,1,2}`, `{0,1,3}` and
weight `1` to triples `{0,2,3}`, `{1,2,3}`. -/
noncomputable def fourNodeTriadicTensor : SymmetricHigherOrderTensor 4 2 where
  val w := if injFin3 w then (if hasFin3 0 w && hasFin3 1 w then 2 else 1) else 0
  symm _ _ := by simp only [Nat.reduceAdd, injFin3_comp, hasFin3_comp]
  vanish_of_not_injective w hw := by rw [injFin3_eq_false hw]; rfl

/-- Static `n = 4` symmetric pairwise interaction tensor with weights `(1/2) L^{(2)}_{ij}`:
`2` on `(0,1)`, `1` on `(2,3)`, and `3/2` on the remaining four edges. -/
noncomputable def fourNodePairwiseTensor : SymmetricHigherOrderTensor 4 1 where
  val w :=
    if injFin2 w then
      (if hasFin2 0 w && hasFin2 1 w then 2
       else if hasFin2 2 w && hasFin2 3 w then 1
       else 3 / 2)
    else 0
  symm _ _ := by simp only [Nat.reduceAdd, injFin2_comp, hasFin2_comp]
  vanish_of_not_injective w hw := by rw [injFin2_eq_false hw]; rfl

theorem fourNodeTriadicTensor_nonneg (w : Fin 3 → Fin 4) : 0 ≤ fourNodeTriadicTensor w := by
  dsimp [fourNodeTriadicTensor]; split_ifs <;> norm_num

theorem fourNodePairwiseTensor_nonneg (w : Fin 2 → Fin 4) : 0 ≤ fourNodePairwiseTensor w := by
  dsimp [fourNodePairwiseTensor]; split_ifs <;> norm_num

private noncomputable def fourNodePairwiseMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if (i : ℕ) < 2 then -5 else -4)
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
    else 3 / 2

private lemma laplacian_fourNodePairwiseTensor_eq :
    laplacian fourNodePairwiseTensor = fourNodePairwiseMat := by
  refine laplacian_eq_of_offDiag _ fourNodePairwiseMat (fun i ↦ ?_) fun {i j} hij ↦ ?_
  · fin_cases i <;> norm_num [Fin.sum_univ_four, fourNodePairwiseMat]
  · rw [laplacian_pairwise_offDiag _ hij]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | simp [fourNodePairwiseTensor, injFin2, hasFin2, fourNodePairwiseMat]

private lemma fourNode_laplacian_eq :
    laplacian fourNodeTriadicTensor = (2 : ℝ) • laplacian fourNodePairwiseTensor := by
  rw [laplacian_fourNodePairwiseTensor_eq]
  refine laplacian_eq_of_offDiag _ (fun i j ↦ (2 : ℝ) * fourNodePairwiseMat i j)
    (fun i ↦ ?_) fun {i j} hij ↦ ?_
  · fin_cases i <;> norm_num [Fin.sum_univ_four, fourNodePairwiseMat]
  · rw [laplacian_triadic_offDiag _ hij, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | simp [fourNodeTriadicTensor, injFin3, hasFin3, fourNodePairwiseMat]; norm_num

/-- Regular-topology witness on `n = 4` vertices with `α = ![1, 2]`. -/
theorem fourNode_isRegularTopology :
    IsRegularTopology
      (fun d : Fin 2 ↦ match d with | 0 => fourNodePairwiseTensor | 1 => fourNodeTriadicTensor)
      (laplacian fourNodePairwiseTensor) ![1, 2] := by
  rw [isRegularTopology_iff]
  intro d; fin_cases d
  · simp
  · exact fourNode_laplacian_eq

private noncomputable def fourNodeBasis (α i : Fin 4) : ℝ :=
  if α = 0 then 1 / Real.sqrt 4
  else if α = 1 then (if i = 0 then 1 / Real.sqrt 2 else if i = 1 then -1 / Real.sqrt 2 else 0)
  else if α = 2 then (if i = 0 ∨ i = 1 then 1 / 2 else -1 / 2)
  else (if i = 2 then 1 / Real.sqrt 2 else if i = 3 then -1 / Real.sqrt 2 else 0)

/-- Static `TimeVaryingEigenbasis 3` for the `n = 4` regular pairwise Laplacian with three
distinct nonzero transverse eigenvalues `-7, -6, -5` (and `-14, -12, -10` for `L^{(2)}`). -/
noncomputable def fourNodeEigenbasis : TimeVaryingEigenbasis 3 where
  L _ := laplacian fourNodePairwiseTensor
  φ _ := fourNodeBasis
  φ' _ _ _ := 0
  hasDeriv t α i := hasDerivAt_const t (fourNodeBasis α i)
  orthonormal _ α β := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases α <;> fin_cases β <;>
      simp [Fin.sum_univ_four, fourNodeBasis, h4] <;>
      ring_nf <;> simp only [inv_sq_sqrt_two] <;> norm_num
  complete _ i j := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, fourNodeBasis, h4] <;>
      ring_nf <;> simp only [inv_sq_sqrt_two] <;> norm_num
  sync_mode_const _ _ := by norm_num [fourNodeBasis]
  eigenvalues _ := ![0, -7, -6, -5]
  eigenvalue_zero _ := rfl
  isEigenbasis _ α i := by
    rw [laplacian_fourNodePairwiseTensor_eq]
    fin_cases α <;> fin_cases i <;>
      simp [Fin.sum_univ_four, fourNodePairwiseMat, fourNodeBasis] <;> ring

/-- The corresponding `n = 4` triadic Laplacian `laplacian fourNodeTriadicTensor` has the
three distinct nonzero transverse eigenvalues `-14, -12, -10`. -/
theorem fourNodeTriadic_eigenvalues (α i : Fin 4) :
    ∑ j : Fin 4, laplacian fourNodeTriadicTensor i j * fourNodeEigenbasis.φ 0 α j =
      (![0, -14, -12, -10] α) * fourNodeEigenbasis.φ 0 α i := by
  have heig := fourNodeEigenbasis.isEigenbasis 0 α i
  simp only [fourNodeEigenbasis, fourNode_laplacian_eq, Matrix.smul_apply, smul_eq_mul] at heig ⊢
  have hmul : (∑ j : Fin 4, 2 * laplacian fourNodePairwiseTensor i j * fourNodeBasis α j) =
      2 * ∑ j : Fin 4, laplacian fourNodePairwiseTensor i j * fourNodeBasis α j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, heig]
  fin_cases α <;> simp <;> ring

end FourNodeWitness

section FiveNodeTimeVaryingWitness

private noncomputable def fiveNodeC2 (Ω t : ℝ) : ℝ :=
  Real.cos (Ω * t) ^ 2 - Real.sin (Ω * t) ^ 2

private noncomputable def fiveNodeS2 (Ω t : ℝ) : ℝ :=
  2 * Real.sin (Ω * t) * Real.cos (Ω * t)

private lemma fiveNodeC2_S2_sq (Ω t : ℝ) : fiveNodeC2 Ω t ^ 2 + fiveNodeS2 Ω t ^ 2 = 1 := by
  have hsc := Real.sin_sq_add_cos_sq (Ω * t)
  unfold fiveNodeC2 fiveNodeS2; nlinarith

private lemma fiveNodeC2_bounds (Ω t : ℝ) : -1 ≤ fiveNodeC2 Ω t ∧ fiveNodeC2 Ω t ≤ 1 := by
  have hsq : fiveNodeC2 Ω t ^ 2 ≤ 1 := by
    nlinarith [fiveNodeC2_S2_sq Ω t, sq_nonneg (fiveNodeS2 Ω t)]
  constructor <;> nlinarith

private lemma fiveNodeS2_bounds (Ω t : ℝ) : -1 ≤ fiveNodeS2 Ω t ∧ fiveNodeS2 Ω t ≤ 1 := by
  have hsq : fiveNodeS2 Ω t ^ 2 ≤ 1 := by
    nlinarith [fiveNodeC2_S2_sq Ω t, sq_nonneg (fiveNodeC2 Ω t)]
  constructor <;> nlinarith

/-- Time-varying `n = 5` symmetric pairwise interaction tensor `A^{(1)}(t)` constructed from
the rotating eigenmodes `v₁ = (1/√2)(1, -1, 0, 0, 0)ᵀ`, `v₂ = (1/√2)(0, 0, 1, -1, 0)ᵀ`. -/
noncomputable def fiveNodePairwiseTensor (Ω t : ℝ) : SymmetricHigherOrderTensor 5 1 where
  val w :=
    if injFin2 w then
      (if hasFin2 0 w && hasFin2 1 w then 1 + (1 / 40) * fiveNodeC2 Ω t
       else if hasFin2 2 w && hasFin2 3 w then 1 - (1 / 40) * fiveNodeC2 Ω t
       else if (hasFin2 0 w && hasFin2 2 w) || (hasFin2 1 w && hasFin2 3 w) then
         1 - (1 / 40) * fiveNodeS2 Ω t
       else if (hasFin2 0 w && hasFin2 3 w) || (hasFin2 1 w && hasFin2 2 w) then
         1 + (1 / 40) * fiveNodeS2 Ω t
       else 1)
    else 0
  symm _ _ := by simp only [Nat.reduceAdd, injFin2_comp, hasFin2_comp]
  vanish_of_not_injective w hw := by rw [injFin2_eq_false hw]; rfl

/-- Time-varying `n = 5` symmetric 3-tensor `A^{(2)}(t)` obtained by Kneser `KG(5, 2)`
inversion `w_{ijk} = (α₂/2)(L₁(a,b) + ∑_{p∩{a,b}=∅} L₁(p) - (1/3)∑_p L₁(p))`. -/
noncomputable def fiveNodeTriadicTensor (Ω t α₂ : ℝ) : SymmetricHigherOrderTensor 5 2 where
  val w :=
    if injFin3 w then
      (α₂ / 2) *
        (if hasFin3 4 w then
          (if (hasFin3 0 w && hasFin3 1 w) || (hasFin3 2 w && hasFin3 3 w) then 2 / 3
           else if (hasFin3 1 w && hasFin3 3 w) || (hasFin3 0 w && hasFin3 2 w) then
             2 / 3 - (1 / 20) * fiveNodeS2 Ω t
           else 2 / 3 + (1 / 20) * fiveNodeS2 Ω t)
         else
          (if hasFin3 2 w && hasFin3 3 w then 2 / 3 - (1 / 40) * fiveNodeC2 Ω t
           else 2 / 3 + (1 / 40) * fiveNodeC2 Ω t))
    else 0
  symm _ _ := by simp only [Nat.reduceAdd, injFin3_comp, hasFin3_comp]
  vanish_of_not_injective w hw := by rw [injFin3_eq_false hw]; rfl

theorem fiveNodePairwiseTensor_nonneg (Ω t : ℝ) (w : Fin 2 → Fin 5) :
    0 ≤ fiveNodePairwiseTensor Ω t w := by
  obtain ⟨hc1, hc2⟩ := fiveNodeC2_bounds Ω t
  obtain ⟨hs1, hs2⟩ := fiveNodeS2_bounds Ω t
  dsimp [fiveNodePairwiseTensor]; split_ifs <;> linarith

theorem fiveNodeTriadicTensor_nonneg {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (Ω t : ℝ)
    (w : Fin 3 → Fin 5) :
    0 ≤ fiveNodeTriadicTensor Ω t α₂ w := by
  obtain ⟨hc1, hc2⟩ := fiveNodeC2_bounds Ω t
  obtain ⟨hs1, hs2⟩ := fiveNodeS2_bounds Ω t
  dsimp [fiveNodeTriadicTensor]
  split_ifs <;> first | exact le_rfl | exact mul_nonneg (by linarith) (by linarith)

private noncomputable def fiveNodePairwiseMat (Ω t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      (if i = 0 ∨ i = 1 then -4 - (1 / 40) * fiveNodeC2 Ω t
       else if i = 2 ∨ i = 3 then -4 + (1 / 40) * fiveNodeC2 Ω t
       else -4)
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 + (1 / 40) * fiveNodeC2 Ω t
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 - (1 / 40) * fiveNodeC2 Ω t
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then
      1 - (1 / 40) * fiveNodeS2 Ω t
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then
      1 + (1 / 40) * fiveNodeS2 Ω t
    else 1

private lemma laplacian_fiveNodePairwiseTensor_eq (Ω t : ℝ) :
    laplacian (fiveNodePairwiseTensor Ω t) = fiveNodePairwiseMat Ω t := by
  refine laplacian_eq_of_offDiag _ (fiveNodePairwiseMat Ω t) (fun i ↦ ?_) fun {i j} hij ↦ ?_
  · fin_cases i <;> simp [Fin.sum_univ_five, fiveNodePairwiseMat] <;> ring
  · rw [laplacian_pairwise_offDiag _ hij]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | simp [fiveNodePairwiseTensor, injFin2, hasFin2, fiveNodePairwiseMat]

/-- Time-varying regular-topology witness on `n = 5` vertices:
`L^{(2)}(t) = α₂ L^{(1)}(t)` for all `Ω, t, α₂ ∈ ℝ`. -/
theorem fiveNode_isRegularTopology (Ω t α₂ : ℝ) :
    IsRegularTopology
      (fun d : Fin 2 ↦ match d with
        | 0 => fiveNodePairwiseTensor Ω t
        | 1 => fiveNodeTriadicTensor Ω t α₂)
      (laplacian (fiveNodePairwiseTensor Ω t)) ![1, α₂] := by
  rw [isRegularTopology_iff]
  intro d; fin_cases d
  · simp
  · rw [laplacian_fiveNodePairwiseTensor_eq]
    refine laplacian_eq_of_offDiag _ (fun i j ↦ α₂ * fiveNodePairwiseMat Ω t i j)
      (fun i ↦ ?_) fun {i j} hij ↦ ?_
    · fin_cases i <;> simp [Fin.sum_univ_five, fiveNodePairwiseMat] <;> ring
    · rw [laplacian_triadic_offDiag _ hij, Fin.sum_univ_five]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (simp [fiveNodeTriadicTensor, injFin3, hasFin3, fiveNodePairwiseMat]; ring)

private noncomputable def fiveNodeV1 (i : Fin 5) : ℝ :=
  if i = 0 then 1 / Real.sqrt 2 else if i = 1 then -1 / Real.sqrt 2 else 0

private noncomputable def fiveNodeV2 (i : Fin 5) : ℝ :=
  if i = 2 then 1 / Real.sqrt 2 else if i = 3 then -1 / Real.sqrt 2 else 0

private noncomputable def fiveNodeV3 (i : Fin 5) : ℝ :=
  if i = 0 ∨ i = 1 then 1 / 2 else if i = 2 ∨ i = 3 then -1 / 2 else 0

private noncomputable def fiveNodeV4 (i : Fin 5) : ℝ :=
  if i = 4 then -4 / Real.sqrt 20 else 1 / Real.sqrt 20

private noncomputable def fiveNodeBasis (Ω t : ℝ) (α i : Fin 5) : ℝ :=
  if α = 0 then 1 / Real.sqrt 5
  else if α = 1 then fiveNodeV1 i * Real.cos (Ω * t) + fiveNodeV2 i * Real.sin (Ω * t)
  else if α = 2 then -fiveNodeV1 i * Real.sin (Ω * t) + fiveNodeV2 i * Real.cos (Ω * t)
  else if α = 3 then fiveNodeV3 i
  else fiveNodeV4 i

private noncomputable def fiveNodeBasisDeriv (Ω t : ℝ) (α i : Fin 5) : ℝ :=
  if α = 1 then Ω * (-fiveNodeV1 i * Real.sin (Ω * t) + fiveNodeV2 i * Real.cos (Ω * t))
  else if α = 2 then -Ω * (fiveNodeV1 i * Real.cos (Ω * t) + fiveNodeV2 i * Real.sin (Ω * t))
  else 0

private lemma fiveNode_isEigenbasis (Ω t : ℝ) (α i : Fin 5) :
    ∑ j : Fin 5, laplacian (fiveNodePairwiseTensor Ω t) i j * fiveNodeBasis Ω t α j =
      (![0, -5 - 1 / 20, -5 + 1 / 20, -5, -5] α) * fiveNodeBasis Ω t α i := by
  rw [laplacian_fiveNodePairwiseTensor_eq]
  fin_cases α <;> fin_cases i <;>
    simp only [Fin.sum_univ_five, fiveNodePairwiseMat, fiveNodeBasis, fiveNodeV1, fiveNodeV2,
      fiveNodeV3, fiveNodeV4, fiveNodeC2, fiveNodeS2, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero,
      Fin.reduceEq, and_self, false_and, and_false, or_true, or_false, or_self, zero_mul,
      mul_zero, add_zero, zero_add, neg_mul] <;>
    first
    | linear_combination (-1 / 20) * Real.cos (Ω * t) * (Real.sqrt 2)⁻¹ *
        (Real.sin_sq_add_cos_sq (Ω * t))
    | linear_combination (1 / 20) * Real.cos (Ω * t) * (Real.sqrt 2)⁻¹ *
        (Real.sin_sq_add_cos_sq (Ω * t))
    | linear_combination (-1 / 20) * Real.sin (Ω * t) * (Real.sqrt 2)⁻¹ *
        (Real.sin_sq_add_cos_sq (Ω * t))
    | linear_combination (1 / 20) * Real.sin (Ω * t) * (Real.sqrt 2)⁻¹ *
        (Real.sin_sq_add_cos_sq (Ω * t))
    | ring

/-- Time-varying `TimeVaryingEigenbasis 4` for `laplacian (fiveNodePairwiseTensor Ω t)` with
eigenvalues `0, -5 - 1/20, -5 + 1/20, -5, -5`. -/
noncomputable def fiveNodeEigenbasis (Ω : ℝ) : TimeVaryingEigenbasis 4 where
  L t := laplacian (fiveNodePairwiseTensor Ω t)
  φ := fiveNodeBasis Ω
  φ' := fiveNodeBasisDeriv Ω
  hasDeriv t α i := by
    fin_cases α
    · change HasDerivAt (fun _ ↦ 1 / Real.sqrt 5) 0 t; exact hasDerivAt_const t _
    · change HasDerivAt (fun τ ↦ fiveNodeV1 i * Real.cos (Ω * τ) + fiveNodeV2 i * Real.sin (Ω * τ))
        (Ω * (-fiveNodeV1 i * Real.sin (Ω * t) + fiveNodeV2 i * Real.cos (Ω * t))) t
      exact hasDerivAt_rot_cos_sin Ω t (fiveNodeV1 i) (fiveNodeV2 i)
    · change HasDerivAt (fun τ ↦ -fiveNodeV1 i * Real.sin (Ω * τ) + fiveNodeV2 i * Real.cos (Ω * τ))
        (-Ω * (fiveNodeV1 i * Real.cos (Ω * t) + fiveNodeV2 i * Real.sin (Ω * t))) t
      exact hasDerivAt_rot_neg_sin_cos Ω t (fiveNodeV1 i) (fiveNodeV2 i)
    · change HasDerivAt (fun _ ↦ fiveNodeV3 i) 0 t; exact hasDerivAt_const t _
    · change HasDerivAt (fun _ ↦ fiveNodeV4 i) 0 t; exact hasDerivAt_const t _
  orthonormal t α β := by
    fin_cases α <;> fin_cases β <;>
      simp [Fin.sum_univ_five, fiveNodeBasis, fiveNodeV1, fiveNodeV2, fiveNodeV3, fiveNodeV4,
        sqrt_twenty_eq] <;>
      ring_nf <;> simp only [inv_sq_sqrt_two, inv_sq_sqrt_five, sin_sq_eq (Ω * t)] <;> ring
  complete t i j := by
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_five, fiveNodeBasis, fiveNodeV1, fiveNodeV2, fiveNodeV3, fiveNodeV4,
        sqrt_twenty_eq] <;>
      ring_nf <;> simp only [inv_sq_sqrt_two, inv_sq_sqrt_five, sin_sq_eq (Ω * t)] <;> ring
  sync_mode_const _ _ := by norm_num [fiveNodeBasis]
  eigenvalues _ := ![0, -5 - 1 / 20, -5 + 1 / 20, -5, -5]
  eigenvalue_zero _ := rfl
  isEigenbasis := fiveNode_isEigenbasis Ω

/-- For `Ω ≠ 0`, the `n = 5` time-varying eigenbasis has non-vanishing connection matrix
(`connectionMatrix (fiveNodeEigenbasis Ω) t 1 2 = Ω ≠ 0`). -/
theorem fiveNode_connectionMatrix_ne_zero {Ω : ℝ} (hΩ : Ω ≠ 0) (t : ℝ) :
    connectionMatrix (fiveNodeEigenbasis Ω) t ≠ 0 := by
  intro hzero
  have h12 : connectionMatrix (fiveNodeEigenbasis Ω) t 1 2 = 0 := by rw [hzero]; rfl
  rw [connectionMatrix_apply] at h12
  simp [Fin.sum_univ_five, fiveNodeEigenbasis, fiveNodeBasis, fiveNodeBasisDeriv,
    fiveNodeV1, fiveNodeV2] at h12
  ring_nf at h12
  simp only [inv_sq_sqrt_two, sin_sq_eq (Ω * t)] at h12
  exact hΩ (by linarith)

end FiveNodeTimeVaryingWitness

end Papers.arxiv_2307_04568

end
