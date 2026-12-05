module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Laneve, "Quantum Signal Processing,
   Phase Extraction, and Proportional Sampling", arXiv:2303.11077,
   https://arxiv.org/abs/2303.11077. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11077.Defs
public import Papers.arxiv_2303_11077.Smoothing
import Papers.arxiv_2303_11077.Fourier
import Papers.arxiv_2303_11077.HaahAlgebra
import Papers.arxiv_2303_11077.HaahDecomposition
import Papers.arxiv_2303_11077.HaahCompletion
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup

/-!
# Quantum Eigenvalue Transform, LCU Block-Encoding Sum, and Phase Extraction (Section 2)

This module formalizes the end-to-end quantum circuit construction solving **Problem 1**
(Phase Extraction, `main.tex:200-312`) of Lorenzo Laneve,
*"Quantum Signal Processing, Phase Extraction, and Proportional Sampling"* (`arXiv:2303.11077`):

- Qubitized controlled-unitary `controlledPhaseOp U = diag(U, U†)` (`main.tex:589-593`) and
  Quantum Eigenvalue Transform circuit `qetCircuit Qs Q₀ U` (`main.tex:600-605`), proving that
  its `|0⟩⟨0|` ancilla block applies `haahProduct Qs Q₀ (e^{iπH})_{0,0}` spectrally;
- Hadamard LCU block-encoding sum circuit `lcuSumCircuit V₀ V₁`
  (Figure 3, `main.tex:306-312`);
- End-to-end Phase Extraction theorems (`exists_qsp_lcu_block_encoding_smoothedPhase`,
  `solves_phase_extraction_qsp_enhanced`, and `solves_phase_extraction_qsp`) combining
  Jackson's Theorem 6, inductive smoothing (Theorem 8 / Theorem 3), Theorem 10 (Haah completion),
  and Theorem 9 (Haah decomposition).
-/

open scoped Matrix ComplexOrder
open LaurentPolynomial

namespace Papers.arxiv_2303_11077

public section

/-! ## Section 1: QET Circuit (`main.tex:589-605`) and LCU Block-Encoding Sum (Figure 3) -/

/-- The qubitized controlled-unitary `W̃ = diag(U, U†)` acting on `Bool × ι`
(`main.tex:589-593`), applying `U` when the control qubit is `false` (`|0⟩`) and `U†` when
`true` (`|1⟩`). -/
@[expose] def controlledPhaseOp {ι : Type*} (U : Matrix ι ι ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then (if p.1 = false then U p.2 q.2 else (star U) p.2 q.2) else 0

/-- Lift a single-qubit `2 × 2` gate `Q` to `Q ⊗ I` acting on `Bool × ι`. -/
@[expose] def liftSingleQubit {ι : Type*} [DecidableEq ι] (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then Q (if p.1 then 1 else 0) (if q.1 then 1 else 0) else 0

/-- Lift a system operator `V` to `I ⊗ V` acting on `Bool × ι`. -/
@[expose] def liftSystemOp {ι : Type*} (V : Matrix ι ι ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then V p.2 q.2 else 0

/-- The Quantum Eigenvalue Transform (QET) circuit
`(Q_n ⊗ I) W̃ (Q_n† ⊗ I) ⋯ (Q_1 ⊗ I) W̃ (Q_1† ⊗ I) (Q_0 ⊗ I)` (`main.tex:600-605`) using
exactly `Qs.length` calls to `controlledPhaseOp U`. -/
@[expose] noncomputable def qetCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Qs : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (U : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  (Qs.map fun (Q : Matrix.specialUnitaryGroup (Fin 2) ℂ) ↦
    liftSingleQubit (Q : Matrix (Fin 2) (Fin 2) ℂ) *
      controlledPhaseOp U *
      liftSingleQubit (star (Q : Matrix (Fin 2) (Fin 2) ℂ))).prod *
    liftSingleQubit (Q₀ : Matrix (Fin 2) (Fin 2) ℂ)

/-- Hadamard-conjugated LCU block-encoding sum circuit on `(Bool × Bool) × ι`
(Figure 3, `main.tex:306-312`):
applies `(H_A ⊗ I) · select(V₀, V₁) · (H_A ⊗ I)` so that the `|00⟩⟨00|` block equals
`½ (⟨0| V₀ |0⟩ + ⟨0| V₁ |0⟩)`. -/
@[expose] noncomputable def lcuSumCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V₀ V₁ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    Matrix ((Bool × Bool) × ι) ((Bool × Bool) × ι) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let Hgate : Matrix ((Bool × Bool) × ι) ((Bool × Bool) × ι) ℂ :=
    Matrix.of fun p q ↦
      if p.1.2 = q.1.2 ∧ p.2 = q.2 then
        (if p.1.1 = true ∧ q.1.1 = true then -s else s)
      else 0
  let select : Matrix ((Bool × Bool) × ι) ((Bool × Bool) × ι) ℂ :=
    Matrix.of fun p q ↦
      if p.1.1 = q.1.1 then
        (if p.1.1 = false then V₀ (p.1.2, p.2) (q.1.2, q.2) else V₁ (p.1.2, p.2) (q.1.2, q.2))
      else 0
  Hgate * select * Hgate

private lemma controlledPhaseOp_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    controlledPhaseOp U ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [controlledPhaseOp, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq]
  cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    star_zero, star_star, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
    false_and, true_and]
  · simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun h1 i) j
  · simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun h2 i) j

private lemma liftSingleQubit_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    liftSingleQubit Q ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  have h1 : Q * star Q = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [liftSingleQubit, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq]
  have hsum : ∀ c : Bool,
      ∑ x : ι, (if i = x then Q (if a then 1 else 0) (if c then 1 else 0) else 0) *
        star (if j = x then Q (if b then 1 else 0) (if c then 1 else 0) else 0) =
      if i = j then Q (if a then 1 else 0) (if c then 1 else 0) *
        star (Q (if b then 1 else 0) (if c then 1 else 0)) else 0 := by
    intro c
    have hterm : ∀ x : ι,
        (if i = x then Q (if a then 1 else 0) (if c then 1 else 0) else 0) *
          star (if j = x then Q (if b then 1 else 0) (if c then 1 else 0) else 0) =
        if x = i then (if i = j then Q (if a then 1 else 0) (if c then 1 else 0) *
          star (Q (if b then 1 else 0) (if c then 1 else 0)) else 0) else 0 := by
      intro x; by_cases hxi : x = i
      · rw [hxi]; by_cases hij : i = j <;> simp [hij, eq_comm]
      · simp [hxi, Ne.symm hxi]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_ite_eq']
    simp
  rw [Fintype.sum_bool, hsum true, hsum false]
  by_cases hij : i = j
  · subst hij
    have hq := congrFun (congrFun h1 (if a then 1 else 0)) (if b then 1 else 0)
    simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply] at hq
    cases a <;> cases b <;> simp at hq ⊢ <;> linear_combination hq
  · simp [hij]

theorem qetCircuit_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Qs : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    qetCircuit Qs Q₀ U ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  unfold qetCircuit
  refine Submonoid.mul_mem _ ?_
    (liftSingleQubit_mem_unitaryGroup (Matrix.specialUnitaryGroup_le_unitaryGroup Q₀.2))
  refine Submonoid.list_prod_mem _ fun M hM ↦ ?_
  rcases List.mem_map.mp hM with ⟨Q, _, rfl⟩
  have hQ := Matrix.specialUnitaryGroup_le_unitaryGroup Q.2
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (liftSingleQubit_mem_unitaryGroup hQ)
    (controlledPhaseOp_mem_unitaryGroup hU))
    (liftSingleQubit_mem_unitaryGroup (Unitary.star_mem hQ))

private lemma liftSystemOp_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    liftSystemOp V ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  have h1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [liftSystemOp, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq]
  cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    star_zero, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero, false_and, true_and]
  · simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun h1 i) j
  · simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun h1 i) j

/-- Block-diagonal operator on `Bool × ι` applying a `2 × 2` matrix `F j` on each eigenmode `j`. -/
private def diagBlockOp {ι : Type*} [DecidableEq ι] (F : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then F p.2 (if p.1 then 1 else 0) (if q.1 then 1 else 0) else 0

private lemma diagBlockOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F G : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    diagBlockOp F * diagBlockOp G = diagBlockOp (fun j ↦ F j * G j) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [diagBlockOp, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  have hsum : ∀ c : Bool,
      ∑ x : ι, (if i = x then F i (if a then 1 else 0) (if c then 1 else 0) else 0) *
        (if x = j then G x (if c then 1 else 0) (if b then 1 else 0) else 0) =
      if i = j then F i (if a then 1 else 0) (if c then 1 else 0) *
        G i (if c then 1 else 0) (if b then 1 else 0) else 0 := by
    intro c
    have hterm : ∀ x : ι,
        (if i = x then F i (if a then 1 else 0) (if c then 1 else 0) else 0) *
          (if x = j then G x (if c then 1 else 0) (if b then 1 else 0) else 0) =
        if x = i then (if i = j then F i (if a then 1 else 0) (if c then 1 else 0) *
          G i (if c then 1 else 0) (if b then 1 else 0) else 0) else 0 := by
      intro x; by_cases hxi : x = i
      · rw [hxi]; by_cases hij : i = j <;> simp [hij]
      · simp [hxi, Ne.symm hxi]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_ite_eq']
    simp
  rw [Fintype.sum_bool, hsum true, hsum false]
  by_cases hij : i = j
  · subst hij; simp [Fin.sum_univ_two, add_comm]
  · simp [hij]

private lemma diagBlockOp_one {ι : Type*} [DecidableEq ι] :
    diagBlockOp (fun _ : ι ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [diagBlockOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  cases a <;> cases b <;> by_cases hij : i = j <;> simp [hij]

private lemma liftSystemOp_mul_diagBlockOp_mul_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℂ) (F : ι → Matrix (Fin 2) (Fin 2) ℂ) (a b : Bool) (i j : ι) :
    (liftSystemOp V * diagBlockOp F * star (liftSystemOp V)) (a, i) (b, j) =
      (V * Matrix.diagonal (fun k ↦ F k (if a then 1 else 0) (if b then 1 else 0)) *
        star V) i j := by
  have hstar : star (liftSystemOp V) = liftSystemOp (star V) := by
    ext ⟨r, x⟩ ⟨s, y⟩
    simp only [liftSystemOp, Matrix.star_apply, Matrix.of_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, Ne.symm hrs]
  rw [hstar]
  have hleft : ∀ c : Bool, ∀ y : ι,
      (liftSystemOp V * diagBlockOp F) (a, i) (c, y) =
        V i y * F y (if a then 1 else 0) (if c then 1 else 0) := by
    intro c y
    simp only [Matrix.mul_apply, liftSystemOp, diagBlockOp, Matrix.of_apply,
      Fintype.sum_prod_type, Fintype.sum_bool]
    cases a <;> simp
  have hfinal : (liftSystemOp V * diagBlockOp F * liftSystemOp (star V)) (a, i) (b, j) =
      ∑ c : Bool, ∑ y : ι, (liftSystemOp V * diagBlockOp F) (a, i) (c, y) *
        (if c = b then (star V) y j else 0) := by
    simp only [Matrix.mul_apply, liftSystemOp, Matrix.of_apply, Fintype.sum_prod_type]
  rw [hfinal]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [hleft, Fintype.sum_bool, Matrix.mul_diagonal]
  cases b <;> simp

/-- **Spectral QET identity (`main.tex:594-605`)**:
Evaluating `qetCircuit Qs Q₀` on `U = hermitianPhaseUnitary hH = e^{iπH}` yields a block encoding
of `hermitianApply hH (fun λ ↦ haahProduct Qs Q₀ (Circle.exp (π λ)) 0 0)`. -/
theorem qetCircuit_ancillaBlock_eq_hermitianApply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (Qs : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (Q₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ancillaBlock (qetCircuit Qs Q₀ (hermitianPhaseUnitary hH)) false =
      hermitianApply hH (fun lam ↦ haahProduct Qs Q₀ (Circle.exp (Real.pi * lam)) 0 0) := by
  let V : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hV_u : V ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have hLV_u : liftSystemOp V ∈ Matrix.unitaryGroup (Bool × ι) ℂ :=
    liftSystemOp_mem_unitaryGroup hV_u
  have hLV_mul : liftSystemOp V * star (liftSystemOp V) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hLV_u
  have hLV_mul' : star (liftSystemOp V) * liftSystemOp V = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hLV_u
  have hcomm_Q : ∀ Q : Matrix (Fin 2) (Fin 2) ℂ,
      liftSingleQubit Q = liftSystemOp V * diagBlockOp (fun _ ↦ Q) * star (liftSystemOp V) := by
    intro Q
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [liftSystemOp_mul_diagBlockOp_mul_star V (fun _ ↦ Q) a b i j]
    have hdiag : Matrix.diagonal (fun _ : ι ↦ Q (if a then 1 else 0) (if b then 1 else 0)) =
        Q (if a then 1 else 0) (if b then 1 else 0) • (1 : Matrix ι ι ℂ) := by
      ext r s; by_cases hrs : r = s <;> simp [hrs]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mem_unitaryGroup_iff.mp hV_u]
    simp [liftSingleQubit, Matrix.one_apply]
  have hW_diag : controlledPhaseOp (hermitianPhaseUnitary hH) =
      liftSystemOp V * diagBlockOp (fun k ↦ tildeW (Circle.exp (Real.pi * hH.eigenvalues k))) *
        star (liftSystemOp V) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [liftSystemOp_mul_diagBlockOp_mul_star V _ a b i j]
    cases a <;> cases b <;>
      simp only [controlledPhaseOp, Matrix.of_apply, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, tildeW_eq, Matrix.diagonal_apply, Fin.zero_ne_one,
        show (1 : Fin 2) ≠ 0 by decide, hermitianPhaseUnitary_eq, V]
    · rfl
    · have h0 : Matrix.diagonal (fun _ : ι ↦ (0 : ℂ)) = 0 := by ext r s; simp
      rw [h0, Matrix.mul_zero, Matrix.zero_mul]; rfl
    · have h0 : Matrix.diagonal (fun _ : ι ↦ (0 : ℂ)) = 0 := by ext r s; simp
      rw [h0, Matrix.mul_zero, Matrix.zero_mul]; rfl
    · have hdiag_star :
          (Matrix.diagonal fun k ↦ (Circle.exp (Real.pi * hH.eigenvalues k) : ℂ))ᴴ =
          Matrix.diagonal fun k ↦
            (((Circle.exp (Real.pi * hH.eigenvalues k))⁻¹ : Circle) : ℂ) := by
        rw [Matrix.diagonal_conjTranspose]
        congr 1; funext k
        simp only [Pi.star_apply, RCLike.star_def, Circle.coe_inv_eq_conj]
      have hmat : star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (fun k ↦ (Circle.exp (Real.pi * hH.eigenvalues k) : ℂ)) *
            star (hH.eigenvectorUnitary : Matrix ι ι ℂ)) =
          (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (fun k ↦
              (((Circle.exp (Real.pi * hH.eigenvalues k))⁻¹ : Circle) : ℂ)) *
            star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
        simp only [star_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, hdiag_star]
        rw [Matrix.conjTranspose_conjTranspose]
      exact congrFun (congrFun hmat i) j
  have hprod_conj : ∀ (Ls : List (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      (Ls.map fun (Q : Matrix.specialUnitaryGroup (Fin 2) ℂ) ↦
        liftSingleQubit (Q : Matrix (Fin 2) (Fin 2) ℂ) *
          controlledPhaseOp (hermitianPhaseUnitary hH) *
          liftSingleQubit (star (Q : Matrix (Fin 2) (Fin 2) ℂ))).prod =
      liftSystemOp V *
        diagBlockOp (fun k ↦
          (Ls.map fun Q ↦ haahPrimitiveFactor Q (Circle.exp (Real.pi * hH.eigenvalues k))).prod) *
        star (liftSystemOp V) := by
    intro Ls
    induction Ls with
    | nil =>
      simp only [List.map_nil, List.prod_nil, diagBlockOp_one, Matrix.mul_one, hLV_mul]
    | cons Q tail ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih, hcomm_Q (Q : Matrix (Fin 2) (Fin 2) ℂ), hW_diag,
        hcomm_Q (star (Q : Matrix (Fin 2) (Fin 2) ℂ))]
      have hfac1 :
          liftSystemOp V * diagBlockOp (fun _ ↦ (Q : Matrix (Fin 2) (Fin 2) ℂ)) *
            star (liftSystemOp V) *
          (liftSystemOp V *
            diagBlockOp (fun k ↦ tildeW (Circle.exp (Real.pi * hH.eigenvalues k))) *
            star (liftSystemOp V)) *
          (liftSystemOp V * diagBlockOp (fun _ ↦ star (Q : Matrix (Fin 2) (Fin 2) ℂ)) *
            star (liftSystemOp V)) =
          liftSystemOp V *
            diagBlockOp (fun k ↦ haahPrimitiveFactor Q (Circle.exp (Real.pi * hH.eigenvalues k))) *
            star (liftSystemOp V) := by
        simp only [Matrix.mul_assoc]
        have hstep1 : star (liftSystemOp V) * (liftSystemOp V *
            (diagBlockOp (fun k ↦ tildeW (Circle.exp (Real.pi * hH.eigenvalues k))) *
              (star (liftSystemOp V) * (liftSystemOp V *
                (diagBlockOp (fun _ ↦ star (Q : Matrix (Fin 2) (Fin 2) ℂ)) *
                  star (liftSystemOp V)))))) =
            diagBlockOp (fun k ↦ tildeW (Circle.exp (Real.pi * hH.eigenvalues k))) *
              (diagBlockOp (fun _ ↦ star (Q : Matrix (Fin 2) (Fin 2) ℂ)) *
                star (liftSystemOp V)) := by
          rw [← Matrix.mul_assoc (star (liftSystemOp V)), hLV_mul', one_mul]
          congr 1
          rw [← Matrix.mul_assoc (star (liftSystemOp V)), hLV_mul', one_mul]
        rw [hstep1, ← Matrix.mul_assoc (diagBlockOp _), diagBlockOp_mul,
          ← Matrix.mul_assoc (diagBlockOp _), diagBlockOp_mul]
        rfl
      rw [hfac1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (liftSystemOp V)), hLV_mul', one_mul,
        ← Matrix.mul_assoc (diagBlockOp _), diagBlockOp_mul]
  have hfull : qetCircuit Qs Q₀ (hermitianPhaseUnitary hH) =
      liftSystemOp V *
        diagBlockOp (fun k ↦ haahProduct Qs Q₀ (Circle.exp (Real.pi * hH.eigenvalues k))) *
        star (liftSystemOp V) := by
    unfold qetCircuit
    rw [hprod_conj Qs, hcomm_Q (Q₀ : Matrix (Fin 2) (Fin 2) ℂ)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (liftSystemOp V)), hLV_mul', one_mul,
      ← Matrix.mul_assoc (diagBlockOp _), diagBlockOp_mul]
    rfl
  ext i j
  simp only [ancillaBlock_apply, hfull, hermitianApply_eq]
  simpa [V] using liftSystemOp_mul_diagBlockOp_mul_star V
    (fun k ↦ haahProduct Qs Q₀ (Circle.exp (Real.pi * hH.eigenvalues k))) false false i j

theorem lcuSumCircuit_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V₀ V₁ : Matrix (Bool × ι) (Bool × ι) ℂ}
    (hV₀ : V₀ ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (hV₁ : V₁ ∈ Matrix.unitaryGroup (Bool × ι) ℂ) :
    lcuSumCircuit V₀ V₁ ∈ Matrix.unitaryGroup ((Bool × Bool) × ι) ℂ := by
  unfold lcuSumCircuit
  dsimp only
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hs_star : star s = s := by simp [s]
  have hs_sq : s * s = (1 / 2 : ℂ) := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    simp only [s]; field_simp [hne]; rw [h2]
  have hH_u : Matrix.of (fun (p q : (Bool × Bool) × ι) ↦
      if p.1.2 = q.1.2 ∧ p.2 = q.2 then
        (if p.1.1 = true ∧ q.1.1 = true then -s else s) else 0) ∈
      Matrix.unitaryGroup ((Bool × Bool) × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨⟨a₁, b₁⟩, i⟩ ⟨⟨a₂, b₂⟩, j⟩
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Prod.mk.injEq]
    have hinner : ∀ a : Bool,
        ∑ c : Bool, ∑ x : ι,
          (if b₁ = c ∧ i = x then (if a₁ = true ∧ a = true then -s else s) else 0) *
          star (if b₂ = c ∧ j = x then (if a₂ = true ∧ a = true then -s else s) else 0) =
        if b₁ = b₂ ∧ i = j then
          (if a₁ = true ∧ a = true then -s else s) *
            star (if a₂ = true ∧ a = true then -s else s) else 0 := by
      intro a
      rw [Fintype.sum_bool]
      have hrow : ∀ c : Bool,
          ∑ x : ι, (if b₁ = c ∧ i = x then (if a₁ = true ∧ a = true then -s else s) else 0) *
            star (if b₂ = c ∧ j = x then (if a₂ = true ∧ a = true then -s else s) else 0) =
          if b₁ = c ∧ b₂ = c ∧ i = j then
            (if a₁ = true ∧ a = true then -s else s) *
              star (if a₂ = true ∧ a = true then -s else s) else 0 := by
        intro c
        have hterm : ∀ x : ι,
            (if b₁ = c ∧ i = x then (if a₁ = true ∧ a = true then -s else s) else 0) *
              star (if b₂ = c ∧ j = x then (if a₂ = true ∧ a = true then -s else s) else 0) =
            if x = i then (if b₁ = c ∧ b₂ = c ∧ i = j then
              (if a₁ = true ∧ a = true then -s else s) *
                star (if a₂ = true ∧ a = true then -s else s) else 0) else 0 := by
          intro x; by_cases hxi : x = i
          · rw [hxi]; by_cases h1 : b₁ = c <;> by_cases h2 : b₂ = c <;>
              by_cases hij : i = j <;> simp [h1, h2, hij, eq_comm]
          · simp [hxi, Ne.symm hxi]
        rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_ite_eq']
        simp
      rw [hrow true, hrow false]
      cases b₁ <;> cases b₂ <;> simp
    rw [Fintype.sum_bool, hinner true, hinner false]
    by_cases hbj : b₁ = b₂ ∧ i = j
    · rcases hbj with ⟨rfl, rfl⟩
      cases a₁ <;> cases a₂ <;> simp [hs_star, hs_sq] <;> ring
    · simp only [hbj, ↓reduceIte, add_zero]
      by_cases hcond : (a₁ = a₂ ∧ b₁ = b₂) ∧ i = j
      · exact absurd ⟨hcond.1.2, hcond.2⟩ hbj
      · simp [hcond]
  have hS_u : Matrix.of (fun (p q : (Bool × Bool) × ι) ↦
      if p.1.1 = q.1.1 then
        (if p.1.1 = false then V₀ (p.1.2, p.2) (q.1.2, q.2) else V₁ (p.1.2, p.2) (q.1.2, q.2))
      else 0) ∈ Matrix.unitaryGroup ((Bool × Bool) × ι) ℂ := by
    have h0 := Matrix.mem_unitaryGroup_iff.mp hV₀
    have h1 := Matrix.mem_unitaryGroup_iff.mp hV₁
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨⟨a₁, b₁⟩, i⟩ ⟨⟨a₂, b₂⟩, j⟩
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq]
    cases a₁ <;> cases a₂ <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      star_zero, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero, false_and, true_and]
    · simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fintype.sum_prod_type,
        Fintype.sum_bool] using congrFun (congrFun h0 (b₁, i)) (b₂, j)
    · simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fintype.sum_prod_type,
        Fintype.sum_bool] using congrFun (congrFun h1 (b₁, i)) (b₂, j)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hH_u hS_u) hH_u

/-- **Figure 3 LCU block-encoding sum identity**:
the `|00⟩⟨00|` block of `lcuSumCircuit V₀ V₁` equals `½ (⟨0| V₀ |0⟩ + ⟨0| V₁ |0⟩)`. -/
theorem lcuSumCircuit_ancillaBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V₀ V₁ : Matrix (Bool × ι) (Bool × ι) ℂ) :
    ancillaBlock (lcuSumCircuit V₀ V₁) (false, false) =
      (1 / 2 : ℂ) • (ancillaBlock V₀ false + ancillaBlock V₁ false) := by
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hs_sq : s * s = (1 / 2 : ℂ) := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    simp only [s]; field_simp [hne]; rw [h2]
  ext i j
  simp only [ancillaBlock_apply, lcuSumCircuit, Matrix.of_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, true_and, mul_zero, zero_mul, add_zero,
    zero_add, Finset.sum_const_zero, eq_comm (a := i)]
  have hclean : s * V₁ (false, i) (false, j) * s + s * V₀ (false, i) (false, j) * s =
      (1 / 2 : ℂ) * (V₀ (false, i) (false, j) + V₁ (false, i) (false, j)) := by
    linear_combination (V₀ (false, i) (false, j) + V₁ (false, i) (false, j)) * hs_sq
  simpa [s, Finset.sum_ite_eq', Finset.mem_univ] using hclean

/-! ## Section 2: Spectral Operator-Norm Bounds and Odd-Phase Fourier Symmetry -/

/-- Spectral operator-norm bound: if `|f(λ_j)| ≤ M` on all eigenvalues of a Hermitian matrix `H`,
then `‖toEuclideanCLM (hermitianApply hH f)‖ ≤ M`. -/
theorem norm_toEuclideanCLM_hermitianApply_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ j : ι, ‖f (hH.eigenvalues j)‖ ≤ M) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (hermitianApply hH f)‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  have hV_iso : ∀ (U : Matrix ι ι ℂ), U ∈ Matrix.unitaryGroup ι ℂ →
      ∀ v : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U v‖ = ‖v‖ := fun U hU v ↦
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v
  let V : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun j ↦ f (hH.eigenvalues j))
  have hcomp : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (hermitianApply hH f) x =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) D
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (star V) x)) := by
    rw [hermitianApply_eq]; simp [V, D, map_mul]
  rw [hcomp, hV_iso V hH.eigenvectorUnitary.2]
  set y : EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (star V) x
  have hy_norm : ‖y‖ = ‖x‖ := hV_iso (star V) (Unitary.star_mem hH.eigenvectorUnitary.2) x
  rw [← hy_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hDj : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) D y).ofLp j =
      f (hH.eigenvalues j) * y.ofLp j := by
    rw [Matrix.ofLp_toEuclideanCLM]; simp [D, Matrix.mulVec_diagonal]
  rw [hDj, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf j) 2) (sq_nonneg _)

/-- Every eigenvalue of a Hermitian matrix `H` is bounded in absolute value by `‖H‖`. -/
theorem abs_eigenvalue_le_norm_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j : ι) :
    |hH.eigenvalues j| ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ := by
  let v : EuclideanSpace ℂ ι := hH.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have heig : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v =
      ((hH.eigenvalues j : ℝ) : ℂ) • v := by
    ext i
    rw [Matrix.ofLp_toEuclideanCLM]
    simpa [v] using congrFun (hH.mulVec_eigenvectorBasis j) i
  have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H) v
  rw [heig, norm_smul, hv_norm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hle
  exact hle

/-- Spectral reconstruction `hermitianApply hH (fun λ ↦ (λ : ℂ)) = H`. -/
theorem hermitianApply_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hermitianApply hH (fun lam ↦ (lam : ℂ)) = H := by
  rw [hermitianApply_eq]
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem.symm

/-- Linearity of `hermitianApply`: subtracting two functions subtracts the applied matrices. -/
theorem hermitianApply_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f g : ℝ → ℂ) :
    hermitianApply hH f - hermitianApply hH g = hermitianApply hH (fun x ↦ f x - g x) := by
  simp only [hermitianApply_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- An odd continuous real-valued function `φ` has purely imaginary, anti-reciprocal Fourier
coefficients: `c_{-k} = -c_k` and `(c_k).re = 0`. -/
private lemma realFourierCoeff_odd_symm {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hodd : ∀ x, φ (-x) = -φ x) (k : ℤ) :
    realFourierCoeff φ (-k) = -realFourierCoeff φ k ∧ (realFourierCoeff φ k).re = 0 := by
  have hneg : realFourierCoeff φ (-k) = -realFourierCoeff φ k := by
    rw [realFourierCoeff_eq_integral, realFourierCoeff_eq_integral]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ ↦ Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ t : ℂ))
      (a := -Real.pi) (b := Real.pi)
    rw [neg_neg] at hcomp
    have hcongr : ∫ t in (-Real.pi)..Real.pi,
        Complex.exp (-((-k : ℤ) : ℂ) * Complex.I * (t : ℂ)) * (φ t : ℂ) =
        -(∫ t in (-Real.pi)..Real.pi,
          Complex.exp (-(k : ℂ) * Complex.I * ((-t : ℝ) : ℂ)) * (φ (-t) : ℂ)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hodd t, Complex.ofReal_neg (φ t), mul_neg, neg_neg]
      congr 2; push_cast; ring
    rw [hcongr, hcomp]; ring
  have hconj : starRingEnd ℂ (realFourierCoeff φ k) = realFourierCoeff φ (-k) := by
    rw [realFourierCoeff_eq_integral, realFourierCoeff_eq_integral, map_mul, map_inv₀,
      Complex.conj_ofReal]
    congr 1
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ t : ℂ))
        MeasureTheory.volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hcomm :=
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint).symm
    change Complex.conjCLE.toContinuousLinearMap
        (∫ t in (-Real.pi)..Real.pi,
          Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ t : ℂ)) = _
    rw [hcomm]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change starRingEnd ℂ (Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (φ t : ℂ)) = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2; simp
  have hre : (realFourierCoeff φ k).re = 0 := by
    have h1 : starRingEnd ℂ (realFourierCoeff φ k) = -realFourierCoeff φ k := hconj.trans hneg
    have h2 := congrArg Complex.re h1
    simp only [Complex.conj_re, Complex.neg_re] at h2
    linarith
  exact ⟨hneg, hre⟩

/-- If a complex Laurent polynomial `P` has purely imaginary, anti-reciprocal coefficients
(`P.coeff (-k) = -P.coeff k` and `(P.coeff k).re = 0`), then `P^2` is reciprocal and has
real coefficients. -/
private lemma sq_reciprocal_and_realCoeffs_of_imag_antiRecip {P : LaurentPolynomial ℂ}
    (hanti : ∀ k : ℤ, P.coeff (-k) = -P.coeff k) (him : ∀ k : ℤ, (P.coeff k).re = 0) :
    IsReciprocal (P ^ 2) ∧ HasRealCoeffs (P ^ 2) := by
  have hinvP : LaurentPolynomial.invert P = -P := by
    ext k; rw [LaurentPolynomial.invert_apply, laurentCoeff_neg, hanti k]
  refine ⟨?_, ?_⟩
  · rw [isReciprocal_iff, sq, map_mul, hinvP, neg_mul_neg]
  · intro k
    rw [sq, laurentCoeff_mul, Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Complex.mul_im, him x, him (k - x)]
    ring

/-! ## Section 3: End-to-End Phase Extraction via QSP + LCU (Problem 1) -/

/-- **Rescaled QSP + LCU block encoding of the smoothed phase function `g_p`**
(`main.tex:283-312, 550-560`):
For `p ≥ 1`, `0 < δ < π`, `0 < η`, and any Hermitian matrix `H`, setting `d = approxDegree p δ η`
and `γ = 1 / (1 + 4 η)`, there exist two Haah QET circuits (`Qs₀, Q₀₀` and `Qs₁, Q₀₁`, each of
length `≤ d`) whose Hadamard LCU sum `C_U` is unitary on `(Bool × Bool) × ι`, uses at most `2 d`
calls to `controlledPhaseOp (hermitianPhaseUnitary hH)`, and block-encodes
`hermitianApply hH (fun λ ↦ γ * S_d(g_p)(π λ))` uniformly within `5 η` of `g_p(π λ)` on `ℝ`! -/
theorem exists_qsp_lcu_block_encoding_smoothedPhase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (hp : 1 ≤ p) {δ η : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) (hη : 0 < η)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    let d := approxDegree p δ η
    let γ : ℝ := 1 / (1 + 4 * η)
    let U := hermitianPhaseUnitary hH
    ∃ (Qs₀ Qs₁ : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (Q₀₀ Q₀₁ : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      Qs₀.length ≤ d ∧
      Qs₁.length ≤ d ∧
      let C_U := lcuSumCircuit (qetCircuit Qs₀ Q₀₀ U) (qetCircuit Qs₁ Q₀₁ U)
      C_U ∈ Matrix.unitaryGroup ((Bool × Bool) × ι) ℂ ∧
      ancillaBlock C_U (false, false) =
        hermitianApply hH (fun lam ↦
          (γ : ℂ) * laurentEvalCircle (fourierLaurentPoly (smoothedPhase p δ) d)
            (Circle.exp (Real.pi * lam))) ∧
      (∀ x : ℝ,
        |γ * (fourierPartialSum (smoothedPhase p δ) d x).re - smoothedPhase p δ x| ≤ 5 * η) ∧
      (∀ x : ℝ, (fourierPartialSum (smoothedPhase p δ) d x).im = 0) := by
  intro d γ U
  set g : ℝ → ℝ := smoothedPhase p δ
  set S : LaurentPolynomial ℂ := fourierLaurentPoly g d
  set S₀ : LaurentPolynomial ℂ := evenLaurentPart S
  set S₁ : LaurentPolynomial ℂ := oddLaurentPart S
  have hthm8 := theorem_phase_extraction_jackson_rate_enhanced hp hδ0 hδpi hη
  rcases hthm8 with ⟨hd2, hS_deg, hS_err, _⟩
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h1_sub_γ : 1 - γ ≤ 4 * η := by
    have hne : (1 + 4 * η : ℝ) ≠ 0 := by positivity
    have hdiff : 1 - γ = (4 * η) / (1 + 4 * η) := by simp only [γ]; field_simp [hne]; ring
    rw [hdiff]
    exact div_le_self (by positivity) (by linarith)
  have hg_per : Function.Periodic g (2 * Real.pi) := periodic_smoothedPhase hδ0 hδpi
  have hg_cont : Continuous g := (contDiff_smoothedPhase hp hδ0 hδpi).continuous
  have hev_per : Function.Periodic (evenPhasePart g) (2 * Real.pi) := fun x ↦ by
    simp only [evenPhasePart_eq, hg_per x]
    have hshift : x + 2 * Real.pi + Real.pi = (x + Real.pi) + 2 * Real.pi := by ring
    rw [hshift, hg_per]
  have hodd_per : Function.Periodic (oddPhasePart g) (2 * Real.pi) := fun x ↦ by
    simp only [oddPhasePart_eq, hg_per x]
    have hshift : x + 2 * Real.pi + Real.pi = (x + Real.pi) + 2 * Real.pi := by ring
    rw [hshift, hg_per]
  have hev_cont : Continuous (evenPhasePart g) := by
    have heq : evenPhasePart g = fun x ↦ (g x + g (x + Real.pi)) / 2 :=
      funext fun x ↦ evenPhasePart_eq g x
    rw [heq]; fun_prop
  have hodd_cont : Continuous (oddPhasePart g) := by
    have heq : oddPhasePart g = fun x ↦ (g x - g (x + Real.pi)) / 2 :=
      funext fun x ↦ oddPhasePart_eq g x
    rw [heq]; fun_prop
  have hS_real : IsRealValuedOnCircle S :=
    fourierLaurentPoly_isRealValuedOnCircle hg_per hg_cont d
  have hS_im_zero : ∀ x : ℝ, (fourierPartialSum g d x).im = 0 := fun x ↦ by
    rw [← laurentEvalCircle_fourierLaurentPoly_exp]; exact hS_real (Circle.exp x)
  have hS_err_real : ∀ x : ℝ, |(fourierPartialSum g d x).re - g x| ≤ η := by
    intro x
    have hz := hS_err (Circle.exp x)
    rw [laurentEvalCircle_fourierLaurentPoly_exp, smoothedPhaseCircle_exp hδ0 hδpi x] at hz
    have hre : (fourierPartialSum g d x - (g x : ℂ)).re = (fourierPartialSum g d x).re - g x := by
      simp
    calc
      |(fourierPartialSum g d x).re - g x|
        = |(fourierPartialSum g d x - (g x : ℂ)).re| := by rw [hre]
      _ ≤ ‖fourierPartialSum g d x - (g x : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ η := hz
  -- Real-valuedness, parity, symmetry, and strict `< 1` bounds for a₀ = 2γ S₀ and a₁ = 2γ S₁
  let a₀ : LaurentPolynomial ℂ := C ((2 * γ : ℝ) : ℂ) * S₀
  let a₁ : LaurentPolynomial ℂ := C ((2 * γ : ℝ) : ℂ) * S₁
  have hS₀_eq : S₀ = fourierLaurentPoly (evenPhasePart g) d :=
    (fourierLaurentPoly_evenPhasePart hg_per hg_cont d).symm
  have hS₁_eq : S₁ = fourierLaurentPoly (oddPhasePart g) d :=
    (fourierLaurentPoly_oddPhasePart hg_per hg_cont d).symm
  have ha₀_real : IsRealValuedOnCircle a₀ := fun w ↦ by
    simp only [a₀, hS₀_eq, laurentEvalCircle_mul, laurentEvalCircle_C, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      fourierLaurentPoly_isRealValuedOnCircle hev_per hev_cont d w, mul_zero]
  have ha₁_real : IsRealValuedOnCircle a₁ := fun w ↦ by
    simp only [a₁, hS₁_eq, laurentEvalCircle_mul, laurentEvalCircle_C, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      fourierLaurentPoly_isRealValuedOnCircle hodd_per hodd_cont d w, mul_zero]
  -- Evaluate S₀ and S₁ on Circle.exp x via even/odd parts of S(e^{ix})!
  have hS₀_exp : ∀ x : ℝ,
      laurentEvalCircle S₀ (Circle.exp x) =
        (fourierPartialSum g d x + fourierPartialSum g d (x + Real.pi)) / 2 := by
    intro x
    have hneg_exp : (Circle.exp (x + Real.pi) : ℂ) = -(Circle.exp x : ℂ) := by
      rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I]; ring
    have h1 : laurentEvalCircle S (Circle.exp x) = fourierPartialSum g d x :=
      laurentEvalCircle_fourierLaurentPoly_exp g d x
    have h2 : laurentEvalCircle S (Circle.exp (x + Real.pi)) =
        fourierPartialSum g d (x + Real.pi) :=
      laurentEvalCircle_fourierLaurentPoly_exp g d (x + Real.pi)
    rw [← h1, ← h2]
    have hsplit : S = S₀ + S₁ := (evenLaurentPart_add_oddLaurentPart S).symm
    have hS0_neg : laurentEvalCircle S₀ (Circle.exp (x + Real.pi)) =
        laurentEvalCircle S₀ (Circle.exp x) := by
      have hdecomp : S₀ = ∑ k ∈ S₀.coeff.support, C (S₀.coeff k) * T k := by
        ext m; rw [coeff_finset_sum]
        have hterm : ∀ k ∈ S₀.coeff.support,
            (C (S₀.coeff k) * T k).coeff m = if k = m then S₀.coeff k else 0 := fun k _ ↦ by
          simp [coeff_C_mul_T_eq]
        rw [Finset.sum_congr rfl hterm]
        by_cases hm : m ∈ S₀.coeff.support
        · simp [hm]
        · simp [hm, Finsupp.notMem_support_iff.mp hm]
      conv_lhs => rw [hdecomp]
      conv_rhs => rw [hdecomp]
      simp only [laurentEvalCircle_sum, laurentEvalCircle_mul, laurentEvalCircle_C,
        laurentEvalCircle_T, hneg_exp]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hev : Even k := isEvenLaurent_evenLaurentPart S k (Finsupp.mem_support_iff.mp hk)
      rw [Even.neg_zpow hev]
    have hS1_neg : laurentEvalCircle S₁ (Circle.exp (x + Real.pi)) =
        -laurentEvalCircle S₁ (Circle.exp x) := by
      have hdecomp : S₁ = ∑ k ∈ S₁.coeff.support, C (S₁.coeff k) * T k := by
        ext m; rw [coeff_finset_sum]
        have hterm : ∀ k ∈ S₁.coeff.support,
            (C (S₁.coeff k) * T k).coeff m = if k = m then S₁.coeff k else 0 := fun k _ ↦ by
          simp [coeff_C_mul_T_eq]
        rw [Finset.sum_congr rfl hterm]
        by_cases hm : m ∈ S₁.coeff.support
        · simp [hm]
        · simp [hm, Finsupp.notMem_support_iff.mp hm]
      conv_lhs => rw [hdecomp]
      conv_rhs => rw [hdecomp]
      simp only [laurentEvalCircle_sum, laurentEvalCircle_mul, laurentEvalCircle_C,
        laurentEvalCircle_T, hneg_exp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hodd : Odd k := isOddLaurent_oddLaurentPart S k (Finsupp.mem_support_iff.mp hk)
      rw [Odd.neg_zpow hodd, mul_neg]
    conv_rhs => rw [hsplit, laurentEvalCircle_add, laurentEvalCircle_add, hS0_neg, hS1_neg]
    ring
  have hS₁_exp : ∀ x : ℝ,
      laurentEvalCircle S₁ (Circle.exp x) =
        (fourierPartialSum g d x - fourierPartialSum g d (x + Real.pi)) / 2 := by
    intro x
    have hsum : laurentEvalCircle S₀ (Circle.exp x) + laurentEvalCircle S₁ (Circle.exp x) =
        fourierPartialSum g d x := by
      rw [← laurentEvalCircle_add, evenLaurentPart_add_oddLaurentPart,
        laurentEvalCircle_fourierLaurentPoly_exp]
    rw [hS₀_exp x] at hsum
    linear_combination hsum
  have ha₀_strict : ∀ w : Circle, (laurentEvalCircle (a₀ ^ 2 + 0 ^ 2) w).re < 1 := by
    intro w
    rw [← circle_eq_exp_arg w]
    set x : ℝ := Complex.arg (w : ℂ)
    have hbound : |(laurentEvalCircle S₀ (Circle.exp x)).re| ≤ 1 / 2 + η := by
      rw [hS₀_exp x]
      have hre : ((fourierPartialSum g d x + fourierPartialSum g d (x + Real.pi)) / 2).re =
          ((fourierPartialSum g d x).re + (fourierPartialSum g d (x + Real.pi)).re) / 2 := by
        simp
      rw [hre]
      have heven_bd :=
        (abs_evenPhasePart_and_oddPhasePart_smoothedPhase_le_half (p := p) hδ0 hδpi x).1
      rw [evenPhasePart_eq] at heven_bd
      have hdiff : ((fourierPartialSum g d x).re + (fourierPartialSum g d (x + Real.pi)).re) / 2 -
          (g x + g (x + Real.pi)) / 2 =
          ((fourierPartialSum g d x).re - g x) / 2 +
            ((fourierPartialSum g d (x + Real.pi)).re - g (x + Real.pi)) / 2 := by ring
      have herr : |((fourierPartialSum g d x).re + (fourierPartialSum g d (x + Real.pi)).re) / 2 -
          (g x + g (x + Real.pi)) / 2| ≤ η := by
        rw [hdiff]
        calc
          |((fourierPartialSum g d x).re - g x) / 2 +
              ((fourierPartialSum g d (x + Real.pi)).re - g (x + Real.pi)) / 2|
            ≤ |((fourierPartialSum g d x).re - g x) / 2| +
                |((fourierPartialSum g d (x + Real.pi)).re - g (x + Real.pi)) / 2| := abs_add_le _ _
          _ = |(fourierPartialSum g d x).re - g x| / 2 +
                |(fourierPartialSum g d (x + Real.pi)).re - g (x + Real.pi)| / 2 := by
              rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ η / 2 + η / 2 := add_le_add
              (div_le_div_of_nonneg_right (hS_err_real x) (by norm_num))
              (div_le_div_of_nonneg_right (hS_err_real (x + Real.pi)) (by norm_num))
          _ = η := by ring
      have htri := abs_sub_abs_le_abs_sub
        (((fourierPartialSum g d x).re + (fourierPartialSum g d (x + Real.pi)).re) / 2)
        ((g x + g (x + Real.pi)) / 2)
      linarith
    have ha0_abs : |(laurentEvalCircle a₀ (Circle.exp x)).re| < 1 := by
      have hre : (laurentEvalCircle a₀ (Circle.exp x)).re =
          2 * γ * (laurentEvalCircle S₀ (Circle.exp x)).re := by
        simp [a₀]
      rw [hre, abs_mul, abs_of_pos (by positivity : 0 < 2 * γ)]
      have hprod : 2 * γ * |(laurentEvalCircle S₀ (Circle.exp x)).re| ≤
          2 * γ * (1 / 2 + η) := mul_le_mul_of_nonneg_left hbound (by positivity)
      have hlt : 2 * γ * (1 / 2 + η) < 1 := by
        simp only [γ]
        rw [show 2 * (1 / (1 + 4 * η)) * (1 / 2 + η) = (1 + 2 * η) / (1 + 4 * η) by ring]
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    have hsq_re : (laurentEvalCircle (a₀ ^ 2 + 0 ^ 2) (Circle.exp x)).re =
        (laurentEvalCircle a₀ (Circle.exp x)).re ^ 2 := by
      simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, sq, laurentEvalCircle_mul,
        Complex.mul_re, ha₀_real (Circle.exp x), mul_zero, sub_zero]
    rw [hsq_re]
    nlinarith [sq_abs (laurentEvalCircle a₀ (Circle.exp x)).re,
      abs_nonneg (laurentEvalCircle a₀ (Circle.exp x)).re]
  have ha₁_strict : ∀ w : Circle, (laurentEvalCircle (a₁ ^ 2 + 0 ^ 2) w).re < 1 := by
    intro w
    rw [← circle_eq_exp_arg w]
    set x : ℝ := Complex.arg (w : ℂ)
    have hbound : |(laurentEvalCircle S₁ (Circle.exp x)).re| ≤ 1 / 2 + η := by
      rw [hS₁_exp x]
      have hre : ((fourierPartialSum g d x - fourierPartialSum g d (x + Real.pi)) / 2).re =
          ((fourierPartialSum g d x).re - (fourierPartialSum g d (x + Real.pi)).re) / 2 := by
        simp
      rw [hre]
      have hodd_bd :=
        (abs_evenPhasePart_and_oddPhasePart_smoothedPhase_le_half (p := p) hδ0 hδpi x).2
      rw [oddPhasePart_eq] at hodd_bd
      have hdiff : ((fourierPartialSum g d x).re - (fourierPartialSum g d (x + Real.pi)).re) / 2 -
          (g x - g (x + Real.pi)) / 2 =
          ((fourierPartialSum g d x).re - g x) / 2 -
            ((fourierPartialSum g d (x + Real.pi)).re - g (x + Real.pi)) / 2 := by ring
      have herr : |((fourierPartialSum g d x).re - (fourierPartialSum g d (x + Real.pi)).re) / 2 -
          (g x - g (x + Real.pi)) / 2| ≤ η := by
        rw [hdiff]
        calc
          |((fourierPartialSum g d x).re - g x) / 2 -
              ((fourierPartialSum g d (x + Real.pi)).re - g (x + Real.pi)) / 2|
            ≤ |((fourierPartialSum g d x).re - g x) / 2| +
                |((fourierPartialSum g d (x + Real.pi)).re - g (x + Real.pi)) / 2| := abs_sub _ _
          _ = |(fourierPartialSum g d x).re - g x| / 2 +
                |(fourierPartialSum g d (x + Real.pi)).re - g (x + Real.pi)| / 2 := by
              rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ η / 2 + η / 2 := add_le_add
              (div_le_div_of_nonneg_right (hS_err_real x) (by norm_num))
              (div_le_div_of_nonneg_right (hS_err_real (x + Real.pi)) (by norm_num))
          _ = η := by ring
      have htri := abs_sub_abs_le_abs_sub
        (((fourierPartialSum g d x).re - (fourierPartialSum g d (x + Real.pi)).re) / 2)
        ((g x - g (x + Real.pi)) / 2)
      linarith
    have ha1_abs : |(laurentEvalCircle a₁ (Circle.exp x)).re| < 1 := by
      have hre : (laurentEvalCircle a₁ (Circle.exp x)).re =
          2 * γ * (laurentEvalCircle S₁ (Circle.exp x)).re := by
        simp [a₁]
      rw [hre, abs_mul, abs_of_pos (by positivity : 0 < 2 * γ)]
      have hprod : 2 * γ * |(laurentEvalCircle S₁ (Circle.exp x)).re| ≤
          2 * γ * (1 / 2 + η) := mul_le_mul_of_nonneg_left hbound (by positivity)
      have hlt : 2 * γ * (1 / 2 + η) < 1 := by
        simp only [γ]
        rw [show 2 * (1 / (1 + 4 * η)) * (1 / 2 + η) = (1 + 2 * η) / (1 + 4 * η) by ring]
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    have hsq_re : (laurentEvalCircle (a₁ ^ 2 + 0 ^ 2) (Circle.exp x)).re =
        (laurentEvalCircle a₁ (Circle.exp x)).re ^ 2 := by
      simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, sq, laurentEvalCircle_mul,
        Complex.mul_re, ha₁_real (Circle.exp x), mul_zero, sub_zero]
    rw [hsq_re]
    nlinarith [sq_abs (laurentEvalCircle a₁ (Circle.exp x)).re,
      abs_nonneg (laurentEvalCircle a₁ (Circle.exp x)).re]
  -- Anti-reciprocity and purely-imaginary coefficients of a₀, a₁ (since g is odd)
  have hS_anti : ∀ k : ℤ, S.coeff (-k) = -S.coeff k ∧ (S.coeff k).re = 0 := by
    intro k
    rw [fourierLaurentPoly_coeff, fourierLaurentPoly_coeff]
    have hmem : (-k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ)) ↔ (k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    by_cases hk : k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ)
    · have hk' : -k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) := hmem.mpr hk
      simp only [hk, hk', ↓reduceIte]
      exact realFourierCoeff_odd_symm hg_cont (smoothedPhase_neg hδ0) k
    · have hk' : -k ∉ Finset.Icc (-(d : ℤ)) (d : ℤ) := fun h ↦ hk (hmem.mp h)
      simp only [hk, hk', ↓reduceIte]; simp
  have ha₀_sq : IsReciprocal (a₀ ^ 2 + 0 ^ 2) ∧ HasRealCoeffs (a₀ ^ 2 + 0 ^ 2) := by
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero]
    refine sq_reciprocal_and_realCoeffs_of_imag_antiRecip (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [a₀, S₀, laurentCoeff_C_mul, evenLaurentPart_coeff, even_neg]
      split_ifs <;> simp [(hS_anti k).1]
    · simp only [a₀, S₀, laurentCoeff_C_mul, evenLaurentPart_coeff]
      split_ifs <;> simp [(hS_anti k).2]
  have ha₁_sq : IsReciprocal (a₁ ^ 2 + 0 ^ 2) ∧ HasRealCoeffs (a₁ ^ 2 + 0 ^ 2) := by
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero]
    refine sq_reciprocal_and_realCoeffs_of_imag_antiRecip (fun k ↦ ?_) (fun k ↦ ?_)
    · simp only [a₁, S₁, laurentCoeff_C_mul, oddLaurentPart_coeff, odd_neg]
      split_ifs <;> simp [(hS_anti k).1]
    · simp only [a₁, S₁, laurentCoeff_C_mul, oddLaurentPart_coeff]
      split_ifs <;> simp [(hS_anti k).2]
  have hC_even : ∀ z : ℂ, IsEvenLaurent (C z) := fun z ↦ by
    rw [isEvenLaurent_iff_odd_zero]; intro k hk
    have hne : k ≠ 0 := by rcases hk with ⟨r, rfl⟩; omega
    simp [hne]
  have h0_even : IsEvenLaurent (0 : LaurentPolynomial ℂ) := fun _ hk ↦ absurd (by simp) hk
  have h0_odd : IsOddLaurent (0 : LaurentPolynomial ℂ) := fun _ hk ↦ absurd (by simp) hk
  have ha₀_even : IsEvenLaurent a₀ :=
    isEvenLaurent_mul_even (hC_even _) (isEvenLaurent_evenLaurentPart S)
  have ha₁_odd : IsOddLaurent a₁ :=
    isOddLaurent_mul_even_odd (hC_even _) (isOddLaurent_oddLaurentPart S)
  have ha₀_deg : laurentDegree a₀ ≤ d :=
    le_trans (laurentDegree_C_mul_le _ _) (le_trans (laurentDegree_evenLaurentPart_le S) hS_deg)
  have ha₁_deg : laurentDegree a₁ ≤ d :=
    le_trans (laurentDegree_C_mul_le _ _) (le_trans (laurentDegree_oddLaurentPart_le S) hS_deg)
  -- Apply Theorem 10 (definite-parity Haah completion) + Theorem 9 (Haah decomposition) to a₀, a₁
  rcases haah_completion_definite_parity a₀ 0 ha₀_real (fun _ ↦ by simp) ha₀_sq.1 ha₀_sq.2
      ha₀_strict (Or.inl ⟨ha₀_even, h0_even⟩) with ⟨u₀, hu₀_deg, hu₀_unit, hu₀_par, hu₀_00⟩
  rcases haah_completion_definite_parity a₁ 0 ha₁_real (fun _ ↦ by simp) ha₁_sq.1 ha₁_sq.2
      ha₁_strict (Or.inr ⟨ha₁_odd, h0_odd⟩) with ⟨u₁, hu₁_deg, hu₁_unit, hu₁_par, hu₁_00⟩
  rcases haah_decomposition u₀ hu₀_unit hu₀_par with ⟨Qs₀, Q₀₀, hlen₀, heval₀, _⟩
  rcases haah_decomposition u₁ hu₁_unit hu₁_par with ⟨Qs₁, Q₀₁, hlen₁, heval₁, _⟩
  have hdeg0 : laurentDegree (0 : LaurentPolynomial ℂ) = 0 := by
    simpa using laurentDegree_C (0 : ℂ)
  have hQs₀_le : Qs₀.length ≤ d := by rw [hlen₀]; rw [hdeg0] at hu₀_deg; omega
  have hQs₁_le : Qs₁.length ≤ d := by rw [hlen₁]; rw [hdeg0] at hu₁_deg; omega
  refine ⟨Qs₀, Qs₁, Q₀₀, Q₀₁, hQs₀_le, hQs₁_le, ?_, ?_, ?_, hS_im_zero⟩
  · exact lcuSumCircuit_mem_unitaryGroup
      (qetCircuit_mem_unitaryGroup Qs₀ Q₀₀ (hermitianPhaseUnitary_mem_unitaryGroup hH))
      (qetCircuit_mem_unitaryGroup Qs₁ Q₀₁ (hermitianPhaseUnitary_mem_unitaryGroup hH))
  · rw [lcuSumCircuit_ancillaBlock, qetCircuit_ancillaBlock_eq_hermitianApply,
      qetCircuit_ancillaBlock_eq_hermitianApply, hermitianApply_eq, hermitianApply_eq,
      hermitianApply_eq, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      set w : Circle := Circle.exp (Real.pi * hH.eigenvalues i)
      have h0 : haahProduct Qs₀ Q₀₀ w 0 0 = laurentEvalCircle a₀ w := by
        rw [← heval₀ w, hu₀_00 w]; simp
      have h1 : haahProduct Qs₁ Q₀₁ w 0 0 = laurentEvalCircle a₁ w := by
        rw [← heval₁ w, hu₁_00 w]; simp
      rw [h0, h1]
      simp only [a₀, a₁, laurentEvalCircle_mul, laurentEvalCircle_C, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      have hsum : laurentEvalCircle S₀ w + laurentEvalCircle S₁ w = laurentEvalCircle S w := by
        rw [← laurentEvalCircle_add, evenLaurentPart_add_oddLaurentPart]
      linear_combination (γ : ℂ) * hsum
    · simp [hij]
  · intro x
    have herr := hS_err_real x
    have hg_le1 : |g x| ≤ 1 := abs_smoothedPhase_le_one hδ0 hδpi x
    have hsplit : γ * (fourierPartialSum g d x).re - g x =
        γ * ((fourierPartialSum g d x).re - g x) - (1 - γ) * g x := by ring
    rw [hsplit]
    calc
      |γ * ((fourierPartialSum g d x).re - g x) - (1 - γ) * g x|
        ≤ |γ * ((fourierPartialSum g d x).re - g x)| + |(1 - γ) * g x| := abs_sub _ _
      _ = γ * |(fourierPartialSum g d x).re - g x| + (1 - γ) * |g x| := by
          rw [abs_mul, abs_mul, abs_of_pos hγ_pos, abs_of_nonneg (a := 1 - γ) (by linarith)]
      _ ≤ 1 * η + (4 * η) * 1 :=
          add_le_add (mul_le_mul hγ_le1 herr (abs_nonneg _) zero_le_one)
            (mul_le_mul h1_sub_γ hg_le1 (abs_nonneg _) (by positivity))
      _ = 5 * η := by ring

/-- **End-to-end solution of Problem 1 (Enhanced Phase Extraction, Sections 2 & 4)**:
For every `p ≥ 1`, `0 < δ < π`, `ε > 0`, and Hermitian matrix `H` with `‖H‖ ≤ 1 - δ / π`
(in particular `‖H‖ ≤ 1 - δ`), there is an explicit QSP + Hadamard-LCU unitary circuit `C_U`
solving `SolvesPhaseExtraction H ε (false, false) C_U` with at most `2 * approxDegree p δ (ε / 5)`
calls to controlled `U = e^{iπH}` / `U†`, matching the `Õ(A_p (√2)^p δ⁻¹ ε^{-1/(p+1)})` rate
of **Theorem 8**. -/
theorem solves_phase_extraction_qsp_enhanced {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (hp : 1 ≤ p) {δ ε : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) (hε : 0 < ε)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hH_norm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ≤ 1 - δ / Real.pi) :
    let d := approxDegree p δ (ε / 5)
    let U := hermitianPhaseUnitary hH
    let X₀ := (jacksonConst p * (Real.sqrt 2) ^ p / δ) * (5 / ε) ^ (1 / ((p : ℝ) + 1))
    ∃ (Qs₀ Qs₁ : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (Q₀₀ Q₀₁ : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      Qs₀.length ≤ d ∧
      Qs₁.length ≤ d ∧
      SolvesPhaseExtraction H ε (false, false)
        (lcuSumCircuit (qetCircuit Qs₀ Q₀₀ U) (qetCircuit Qs₁ Q₀₁ U)) ∧
      (d : ℝ) ≤ 5 * max X₀ (Real.exp 1) * Real.log (max X₀ (Real.exp 1)) := by
  intro d U X₀
  have hη : 0 < ε / 5 := by positivity
  rcases exists_qsp_lcu_block_encoding_smoothedPhase hp hδ0 hδpi hη hH with
    ⟨Qs₀, Qs₁, Q₀₀, Q₀₁, hlen₀, hlen₁, hCU_u, hblock, herr, him0⟩
  have hdeg_bd := (theorem_phase_extraction_jackson_rate_enhanced hp hδ0 hδpi hη).2.2.2
  refine ⟨Qs₀, Qs₁, Q₀₀, Q₀₁, hlen₀, hlen₁, ⟨hCU_u, ?_⟩, ?_⟩
  · have hdiff : ancillaBlock
        (lcuSumCircuit (qetCircuit Qs₀ Q₀₀ U) (qetCircuit Qs₁ Q₀₁ U)) (false, false) - H =
        hermitianApply hH (fun lam ↦
          ((1 / (1 + 4 * (ε / 5)) : ℝ) : ℂ) *
            laurentEvalCircle (fourierLaurentPoly (smoothedPhase p δ) d)
              (Circle.exp (Real.pi * lam)) - (lam : ℂ)) := by
      rw [hblock, ← hermitianApply_sub hH, hermitianApply_id hH]
    rw [hdiff]
    refine norm_toEuclideanCLM_hermitianApply_le hH _ hε.le fun j ↦ ?_
    have heig_le : |hH.eigenvalues j| ≤ 1 - δ / Real.pi :=
      le_trans (abs_eigenvalue_le_norm_toEuclideanCLM hH j) hH_norm
    rw [abs_le] at heig_le
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have harg1 : -Real.pi + δ ≤ Real.pi * hH.eigenvalues j := by
      have := mul_le_mul_of_nonneg_left heig_le.1 hpi_pos.le
      rw [mul_neg, mul_sub, mul_one, mul_div_cancel₀ _ Real.pi_ne_zero] at this
      linarith
    have harg2 : Real.pi * hH.eigenvalues j ≤ Real.pi - δ := by
      have := mul_le_mul_of_nonneg_left heig_le.2 hpi_pos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ Real.pi_ne_zero] at this
      linarith
    have hg_eq : smoothedPhase p δ (Real.pi * hH.eigenvalues j) = hH.eigenvalues j := by
      rw [smoothedPhase_eq_div_pi hδ0 hδpi harg1 harg2, mul_div_cancel_left₀ _ Real.pi_ne_zero]
    rw [laurentEvalCircle_fourierLaurentPoly_exp]
    set Sval : ℂ := fourierPartialSum (smoothedPhase p δ) d (Real.pi * hH.eigenvalues j)
    have hSval_eq : Sval = (Sval.re : ℂ) :=
      Complex.ext rfl (by simpa [Sval] using him0 (Real.pi * hH.eigenvalues j))
    rw [hSval_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hb := herr (Real.pi * hH.eigenvalues j)
    rw [hg_eq] at hb
    linarith
  · simpa [X₀, one_div_div] using hdeg_bd

/-- **End-to-end solution of Problem 1 (Base Phase Extraction, Section 2, `p = 1`)**:
For `0 < δ < π`, `ε > 0`, and Hermitian `H` with `‖H‖ ≤ 1 - δ / π`, solves
`SolvesPhaseExtraction H ε (false, false) C_U` using at most `2 d` controlled-`U`/`U†` calls
where `d = Õ(δ⁻¹ √(1/ε))` (**Theorem 3**). -/
theorem solves_phase_extraction_qsp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) (hε : 0 < ε)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hH_norm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ≤ 1 - δ / Real.pi) :
    let d := approxDegree 1 δ (ε / 5)
    let U := hermitianPhaseUnitary hH
    let X₁ := (jacksonConst 1 * Real.sqrt 2 / δ) * Real.sqrt (5 / ε)
    ∃ (Qs₀ Qs₁ : List (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (Q₀₀ Q₀₁ : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      Qs₀.length ≤ d ∧
      Qs₁.length ≤ d ∧
      SolvesPhaseExtraction H ε (false, false)
        (lcuSumCircuit (qetCircuit Qs₀ Q₀₀ U) (qetCircuit Qs₁ Q₀₁ U)) ∧
      (d : ℝ) ≤ 5 * max X₁ (Real.exp 1) * Real.log (max X₁ (Real.exp 1)) := by
  have h := solves_phase_extraction_qsp_enhanced (p := 1) le_rfl hδ0 hδpi hε hH hH_norm
  have hsqrt : (5 / ε) ^ (1 / ((1 : ℝ) + 1)) = Real.sqrt (5 / ε) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  simpa only [pow_one, Nat.cast_one, hsqrt] using h

end

end Papers.arxiv_2303_11077
