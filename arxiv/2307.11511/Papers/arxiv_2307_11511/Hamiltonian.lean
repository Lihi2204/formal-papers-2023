module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Frahm, Sascha Gehrmann, Rafael I.
   Nepomechie, Ana L. Retore, "The $D^{(2)}_{3}$ spin chain and its finite-size spectrum",
   arXiv:2307.11511 (v1), https://arxiv.org/abs/2307.11511v1, DOI:
   https://doi.org/10.1007/JHEP11(2023)095. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2307_11511.TransferMatrixIntegrability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hamiltonian, Symmetries, and Conformal Spin of the $D^{(2)}_3$ Spin Chain

Defines `hamMat γ φ₁ φ₂ L` via `matDeriv` of `transferMat`, proves differentiability and
`hamExplicitSum` (with `ξ(0)⁻¹` erratum counterexample), derives $U(1)$, $Z_2$, $W(0)$, and $CP$
symmetries and degeneracies, and proves the eigenvalue log-derivative formula (`L = 1` vacuum
counterexample to Eq. `\eqref{Energy}`) and conformal-spin quantization.

## Source correspondence

* `Paper.tex` (`arXiv:2307.11511v1`, Section 2.4
  `\eqref{eq:Hamil}`–`\eqref{h_Constraint}`, Section 5 `\eqref{Conformal Spin}`–`\eqref{h-barh}`,
  and Appendix A.4 `\eqref{Hamexpl}`–`(1194)`).
-/

public section
noncomputable section
namespace Papers.arxiv_2307_11511

open Complex Matrix
open scoped Kronecker BigOperators Topology

/-! ### Entrywise matrix derivative -/

/-- Entrywise derivative `(d/du M(u))_{i,j} = deriv (fun w ↦ M w i j) u`. -/
def matDeriv {α β : Type*} (f : ℂ → Matrix α β ℂ) (u : ℂ) : Matrix α β ℂ :=
  Matrix.of fun i j ↦ deriv (fun w ↦ f w i j) u

theorem matDeriv_def {α β : Type*} (f : ℂ → Matrix α β ℂ) (u : ℂ) :
    matDeriv f u = Matrix.of fun i j ↦ deriv (fun w ↦ f w i j) u := by rfl

@[simp] theorem matDeriv_apply {α β : Type*} (f : ℂ → Matrix α β ℂ) (u : ℂ) (i : α) (j : β) :
    matDeriv f u i j = deriv (fun w ↦ f w i j) u := by rfl

theorem matDeriv_mul {α β γ : Type*} [Fintype β] (f : ℂ → Matrix α β ℂ)
    (g : ℂ → Matrix β γ ℂ) (u : ℂ) (hf : ∀ i k, DifferentiableAt ℂ (fun w ↦ f w i k) u)
    (hg : ∀ k j, DifferentiableAt ℂ (fun w ↦ g w k j) u) :
    matDeriv (fun w ↦ f w * g w) u = matDeriv f u * g u + f u * matDeriv g u := by
  ext i j; simp only [matDeriv_apply, Matrix.mul_apply, Matrix.add_apply]
  exact (HasDerivAt.fun_sum fun k _ ↦
    (hf i k).hasDerivAt.fun_mul (hg k j).hasDerivAt).deriv.trans Finset.sum_add_distrib

private theorem matDeriv_const_mul {α β γ : Type*} [Fintype β] (A : Matrix α β ℂ)
    (f : ℂ → Matrix β γ ℂ) (u : ℂ) (hf : ∀ i j, DifferentiableAt ℂ (fun w ↦ f w i j) u) :
    matDeriv (fun w ↦ A * f w) u = A * matDeriv f u := by
  ext i j; simp only [matDeriv_apply, Matrix.mul_apply]
  exact (HasDerivAt.fun_sum fun k _ ↦ (hf k j).hasDerivAt.const_mul (A i k)).deriv

private theorem matDeriv_mul_const {α β γ : Type*} [Fintype β] (f : ℂ → Matrix α β ℂ)
    (B : Matrix β γ ℂ) (u : ℂ) (hf : ∀ i j, DifferentiableAt ℂ (fun w ↦ f w i j) u) :
    matDeriv (fun w ↦ f w * B) u = matDeriv f u * B := by
  ext i j; simp only [matDeriv_apply, Matrix.mul_apply]
  exact (HasDerivAt.fun_sum fun k _ ↦ (hf i k).hasDerivAt.mul_const (B k j)).deriv

theorem matDeriv_conj_const {α β γ δ : Type*} [Fintype β] [Fintype γ] (A : Matrix α β ℂ)
    (f : ℂ → Matrix β γ ℂ) (B : Matrix γ δ ℂ) (u : ℂ)
    (hf : ∀ i j, DifferentiableAt ℂ (fun w ↦ f w i j) u) :
    matDeriv (fun w ↦ A * f w * B) u = A * matDeriv f u * B := by
  ext i j; simp only [matDeriv_apply, Matrix.mul_apply]; simp_rw [Finset.sum_mul]
  exact (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun m _ ↦
    ((hf m k).hasDerivAt.const_mul (A i m)).mul_const (B k j)).deriv

theorem matDeriv_partialTraceLeft {α β : Type*} [Fintype α]
    (f : ℂ → Matrix (α × β) (α × β) ℂ) (u : ℂ)
    (hf : ∀ i j, DifferentiableAt ℂ (fun w ↦ f w i j) u) :
    matDeriv (fun w ↦ Matrix.partialTraceLeft (f w)) u =
      Matrix.partialTraceLeft (matDeriv f u) := by
  ext σ τ; simp only [matDeriv_apply, Matrix.partialTraceLeft_apply]
  exact (HasDerivAt.fun_sum fun a _ ↦ (hf (a, σ) (a, τ)).hasDerivAt).deriv

theorem matDeriv_transpose {α β : Type*} (f : ℂ → Matrix α β ℂ) (u : ℂ) :
    matDeriv (fun w ↦ (f w)ᵀ) u = (matDeriv f u)ᵀ := by ext i j; simp

theorem matDeriv_mulVec {α β : Type*} [Fintype β] (f : ℂ → Matrix α β ℂ) (v : β → ℂ) (u : ℂ)
    (hf : ∀ i j, DifferentiableAt ℂ (fun w ↦ f w i j) u) :
    matDeriv f u *ᵥ v = fun i ↦ deriv (fun w ↦ (f w *ᵥ v) i) u := by
  ext i; simp only [Matrix.mulVec, dotProduct, matDeriv_apply]
  exact (HasDerivAt.fun_sum fun j _ ↦ (hf i j).hasDerivAt.mul_const (v j)).deriv.symm

/-! ### Two-site spin-chain operators -/

/-- Embedding of a two-site operator `H` at sites `(i, j)` into the length-`L` spin chain. -/
def pairSiteOp (L : ℕ) (i j : Fin L) (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  Matrix.of fun σ τ ↦
    if (∀ k : Fin L, k ≠ i → k ≠ j → σ k = τ k) then H (σ i, σ j) (τ i, τ j) else 0

theorem pairSiteOp_def (L : ℕ) (i j : Fin L) (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    pairSiteOp L i j H = Matrix.of fun σ τ ↦
      if (∀ k : Fin L, k ≠ i → k ≠ j → σ k = τ k) then H (σ i, σ j) (τ i, τ j) else 0 := by rfl

@[simp] theorem pairSiteOp_apply (L : ℕ) (i j : Fin L)
    (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) (σ τ : Fin L → Fin 6) :
    pairSiteOp L i j H σ τ = if (∀ k : Fin L, k ≠ i → k ≠ j → σ k = τ k) then
      H (σ i, σ j) (τ i, τ j) else 0 := by rfl

/-- Equivalence identifying `{i, j} → Fin 6` (`i ≠ j`) with `Fin 6 × Fin 6`. -/
def pairEquiv (L : ℕ) {i j : Fin L} (hij : i ≠ j) :
    ({x : Fin L // x ∈ ({i, j} : Finset (Fin L))} → Fin 6) ≃ Fin 6 × Fin 6 where
  toFun f := (f ⟨i, by simp⟩, f ⟨j, by simp⟩)
  invFun p x := if x.1 = i then p.1 else p.2
  left_inv f := funext fun ⟨x, hx⟩ ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · rcases Finset.mem_singleton.mp hx with rfl; simp [hij.symm]
  right_inv p := Prod.ext (by simp) (by simp [hij.symm])

theorem pairEquiv_def (L : ℕ) {i j : Fin L} (hij : i ≠ j) :
    ⇑(pairEquiv L hij) = fun f ↦ (f ⟨i, by simp⟩, f ⟨j, by simp⟩) := by rfl

@[simp] theorem pairEquiv_apply (L : ℕ) {i j : Fin L} (hij : i ≠ j)
    (f : {x : Fin L // x ∈ ({i, j} : Finset (Fin L))} → Fin 6) :
    pairEquiv L hij f = (f ⟨i, by simp⟩, f ⟨j, by simp⟩) := by rfl

@[simp] theorem pairEquiv_symm_apply (L : ℕ) {i j : Fin L} (hij : i ≠ j) (p : Fin 6 × Fin 6)
    (x : {x : Fin L // x ∈ ({i, j} : Finset (Fin L))}) :
    (pairEquiv L hij).symm p x = if x.1 = i then p.1 else p.2 := by rfl

/-- Identification of `pairSiteOp L i j H` (`i ≠ j`) with `TauCeti.QuantumSpin.inclusion`. -/
theorem pairSiteOp_eq_inclusion (L : ℕ) {i j : Fin L} (hij : i ≠ j)
    (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    pairSiteOp L i j H = Matrix.reindex
        (Equiv.piCongrLeft' (fun _ ↦ Fin 6) (Equiv.subtypeUnivEquiv fun x : Fin L ↦
          Finset.mem_univ x))
        (Equiv.piCongrLeft' (fun _ ↦ Fin 6) (Equiv.subtypeUnivEquiv fun x : Fin L ↦
          Finset.mem_univ x))
        (TauCeti.QuantumSpin.inclusion (Finset.subset_univ ({i, j} : Finset (Fin L)))
          (Matrix.reindex (pairEquiv L hij).symm (pairEquiv L hij).symm H)) := by
  ext σ τ; simp only [pairSiteOp_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.piCongrLeft'_symm_apply, TauCeti.QuantumSpin.inclusion_apply, Finset.restrict₂_def,
    Equiv.symm_symm, pairEquiv_apply, Equiv.subtypeUnivEquiv_apply]
  refine if_congr ?_ rfl rfl
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Subtype.forall, Finset.mem_univ,
    forall_true_left, and_imp]

@[simp] theorem pairSiteOp_one (L : ℕ) (i j : Fin L) :
    pairSiteOp L i j (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) = 1 := by
  ext σ τ; simp only [pairSiteOp_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : σ = τ
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h]
    by_cases hc : ∀ k : Fin L, k ≠ i → k ≠ j → σ k = τ k
    · have hne : ¬(σ i = τ i ∧ σ j = τ j) := fun ⟨hi, hj⟩ ↦ h (funext fun k ↦
        if hki : k = i then hki ▸ hi else if hkj : k = j then hkj ▸ hj else hc k hki hkj)
      simp [hne]
    · simp [hc]

@[simp] theorem pairSiteOp_mul (L : ℕ) {i j : Fin L} (hij : i ≠ j)
    (H K : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    pairSiteOp L i j (H * K) = pairSiteOp L i j H * pairSiteOp L i j K := by
  rw [pairSiteOp_eq_inclusion L hij, pairSiteOp_eq_inclusion L hij, pairSiteOp_eq_inclusion L hij]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← map_mul]

theorem pairSiteOp_swap21 (L : ℕ) (i j : Fin L) (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    pairSiteOp L j i H = pairSiteOp L i j (swap21 H) := by
  ext σ τ; simp only [pairSiteOp_apply, swap21_apply]
  exact if_congr (forall_congr' fun _ ↦ ⟨fun h h1 h2 ↦ h h2 h1, fun h h1 h2 ↦ h h2 h1⟩) rfl rfl

theorem parityOp_conj_pairSiteOp (L : ℕ) (i j : Fin L)
    (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    parityOp L * pairSiteOp L i j H * parityOp L = pairSiteOp L (Fin.rev i) (Fin.rev j) H := by
  ext σ τ; simp only [Matrix.mul_apply, parityOp_apply, pairSiteOp_apply]
  rw [Finset.sum_eq_single (τ ∘ Fin.rev) (fun _ _ hne ↦ by simp [hne]) (by simp),
    Finset.sum_eq_single (σ ∘ Fin.rev) (fun η _ hne ↦ by
      simp [show σ ≠ η ∘ Fin.rev from fun h ↦ hne (by ext k; simp [h])]) (by simp),
    ite_eq_left_iff.mpr fun hn ↦ absurd (by ext k; simp : σ = (σ ∘ Fin.rev) ∘ Fin.rev) hn]
  simp only [↓reduceIte, mul_one, one_mul, Function.comp_apply]
  refine if_congr ⟨fun h k h1 h2 ↦ ?_, fun h k h1 h2 ↦ ?_⟩ rfl rfl <;>
    simpa using h (Fin.rev k) (fun e ↦ h1 (by simpa using congrArg Fin.rev e))
      (fun e ↦ h2 (by simpa using congrArg Fin.rev e))

private theorem siteOp_eq_pairSiteOp_fst (L : ℕ) {i j : Fin L} (hij : i ≠ j)
    (M : Matrix (Fin 6) (Fin 6) ℂ) :
    siteOp L i M = pairSiteOp L i j (M ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ)) := by
  ext σ τ; simp only [siteOp_apply, pairSiteOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hj : σ j = τ j
  · exact if_congr ⟨fun h k hk _ ↦ h k hk,
      fun h k hk ↦ if hkj : k = j then hkj ▸ hj else h k hk hkj⟩ (by simp [hj]) rfl
  · simp [show ¬∀ k : Fin L, k ≠ i → σ k = τ k from fun H ↦ hj (H j hij.symm), hj]

private theorem siteOp_eq_pairSiteOp_snd (L : ℕ) {i j : Fin L} (hij : i ≠ j)
    (N : Matrix (Fin 6) (Fin 6) ℂ) :
    siteOp L j N = pairSiteOp L i j ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ N) := by
  rw [siteOp_eq_pairSiteOp_fst L hij.symm N, pairSiteOp_swap21, swap21_kronecker]

theorem siteOp_conj_pairSiteOp (L : ℕ) {i j : Fin L} (hij : i ≠ j)
    (M N M' N' : Matrix (Fin 6) (Fin 6) ℂ) (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    (siteOp L i M * siteOp L j N) * pairSiteOp L i j H * (siteOp L i M' * siteOp L j N') =
      pairSiteOp L i j ((M ⊗ₖ N) * H * (M' ⊗ₖ N')) := by
  rw [siteOp_eq_pairSiteOp_fst L hij M, siteOp_eq_pairSiteOp_snd L hij N,
    siteOp_eq_pairSiteOp_fst L hij M', siteOp_eq_pairSiteOp_snd L hij N',
    ← pairSiteOp_mul L hij, ← pairSiteOp_mul L hij, ← pairSiteOp_mul L hij,
    ← pairSiteOp_mul L hij, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private theorem commute_pairSiteOp_siteOp_mul (L : ℕ) {i j : Fin L} (hij : i ≠ j)
    {M N : Matrix (Fin 6) (Fin 6) ℂ} {H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ}
    (hcomm : Commute H (M ⊗ₖ N)) :
    Commute (pairSiteOp L i j H) (siteOp L i M * siteOp L j N) := by
  rw [Commute, SemiconjBy, siteOp_eq_pairSiteOp_fst L hij M, siteOp_eq_pairSiteOp_snd L hij N,
    ← pairSiteOp_mul L hij, ← pairSiteOp_mul L hij, ← pairSiteOp_mul L hij,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hcomm.eq]

private theorem pairSiteOp_add (L : ℕ) (i j : Fin L)
    (H₁ H₂ : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    pairSiteOp L i j (H₁ + H₂) = pairSiteOp L i j H₁ + pairSiteOp L i j H₂ := by
  ext σ τ; simp only [pairSiteOp_apply, Matrix.add_apply]; split_ifs <;> simp

private theorem pairSiteOp_smul (L : ℕ) (i j : Fin L) (c : ℂ)
    (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    pairSiteOp L i j (c • H) = c • pairSiteOp L i j H := by
  ext σ τ; simp only [pairSiteOp_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem tensorPow_conj_pairSiteOp (L : ℕ) {i j : Fin L} (hij : i ≠ j)
    {M N : Matrix (Fin 6) (Fin 6) ℂ} (hMN : M * N = 1)
    (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    tensorPow L M * pairSiteOp L i j H * tensorPow L N =
      pairSiteOp L i j ((M ⊗ₖ M) * H * (N ⊗ₖ N)) := by
  have hNM : tensorPow L N * tensorPow L M = 1 := by
    rw [← tensorPow_mul, mul_eq_one_comm.mp hMN, tensorPow_one]
  have hkron : ∀ A B : Matrix (Fin 6) (Fin 6) ℂ,
      tensorPow L M * pairSiteOp L i j (A ⊗ₖ B) * tensorPow L N =
        pairSiteOp L i j ((M ⊗ₖ M) * (A ⊗ₖ B) * (N ⊗ₖ N)) := fun A B ↦ by
    conv_lhs =>
      rw [← Matrix.mul_one A, ← Matrix.one_mul B, Matrix.mul_kronecker_mul, pairSiteOp_mul L hij,
        ← siteOp_eq_pairSiteOp_fst L hij, ← siteOp_eq_pairSiteOp_snd L hij]
    calc tensorPow L M * (siteOp L i A * siteOp L j B) * tensorPow L N
        = (tensorPow L M * siteOp L i A * tensorPow L N) *
            (tensorPow L M * siteOp L j B * tensorPow L N) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (tensorPow L N) (tensorPow L M), hNM, Matrix.one_mul]
      _ = siteOp L i (M * A * N) * siteOp L j (M * B * N) := by
          rw [tensorPow_conj_siteOp L i hMN A, tensorPow_conj_siteOp L j hMN B]
      _ = pairSiteOp L i j ((M ⊗ₖ M) * (A ⊗ₖ B) * (N ⊗ₖ N)) := by
          rw [siteOp_eq_pairSiteOp_fst L hij, siteOp_eq_pairSiteOp_snd L hij,
            ← pairSiteOp_mul L hij, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hH : H = ∑ p : (Fin 6 × Fin 6) × (Fin 6 × Fin 6), H p.1 p.2 •
      ((Matrix.of fun x y ↦ if x = p.1.1 then if y = p.2.1 then (1 : ℂ) else 0 else 0) ⊗ₖ
       (Matrix.of fun x y ↦ if x = p.1.2 then if y = p.2.2 then (1 : ℂ) else 0 else 0)) := by
    ext ⟨x, y⟩ ⟨z, w⟩; simp [Matrix.sum_apply, Fintype.sum_prod_type]
  have hp : ∀ (s : Finset ((Fin 6 × Fin 6) × (Fin 6 × Fin 6)))
      (f : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) → Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ),
      pairSiteOp L i j (∑ x ∈ s, f x) = ∑ x ∈ s, pairSiteOp L i j (f x) := fun s f ↦ by
    induction s using Finset.induction with
    | empty => ext; simp
    | insert _ _ h ih => simp [Finset.sum_insert h, pairSiteOp_add, ih]
  conv_lhs => rw [hH, hp]
  conv_rhs => rw [hH]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, pairSiteOp_smul,
    hp, hkron]

/-! ### Hamiltonian definitions and differentiability -/

/-- Local two-site Hamiltonian kernel `H_{i,i+1} = P_{12} R'_{12}(0)`. -/
def twoSiteHam (γ : ℂ) : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ :=
  permMat (Fin 6) ℂ * matDeriv (rMat γ) 0

theorem twoSiteHam_def (γ : ℂ) :
    twoSiteHam γ = permMat (Fin 6) ℂ * matDeriv (rMat γ) 0 := by rfl

@[simp] theorem twoSiteHam_apply (γ : ℂ) (a b c d : Fin 6) :
    twoSiteHam γ (a, b) (c, d) = deriv (fun w ↦ rMat γ w (b, a) (c, d)) 0 := by
  simp only [twoSiteHam, Matrix.mul_apply, Fintype.sum_prod_type, permMat_apply, matDeriv_apply]
  rw [Finset.sum_eq_single b (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm])
      (by simp), Finset.sum_eq_single a (fun y _ hy ↦ by simp [hy.symm]) (by simp)]; simp

/-- Twisted $D^{(2)}_3$ spin-chain Hamiltonian `\eqref{eq:Hamil}`. -/
def hamMat (γ φ₁ φ₂ : ℂ) (L : ℕ) : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  Complex.sinh (2 * Complex.I * γ) •
      ((transferMat γ φ₁ φ₂ L 0)⁻¹ * matDeriv (transferMat γ φ₁ φ₂ L) 0) +
    ((L : ℂ) * Complex.sinh (2 * Complex.I * γ) * (Complex.cosh (2 * Complex.I * γ) /
      Complex.sinh (2 * Complex.I * γ) +
        Complex.cosh (4 * Complex.I * γ) / Complex.sinh (4 * Complex.I * γ))) • 1

theorem hamMat_def (γ φ₁ φ₂ : ℂ) (L : ℕ) :
    hamMat γ φ₁ φ₂ L = Complex.sinh (2 * Complex.I * γ) •
        ((transferMat γ φ₁ φ₂ L 0)⁻¹ * matDeriv (transferMat γ φ₁ φ₂ L) 0) +
      ((L : ℂ) * Complex.sinh (2 * Complex.I * γ) * (Complex.cosh (2 * Complex.I * γ) /
        Complex.sinh (2 * Complex.I * γ) +
          Complex.cosh (4 * Complex.I * γ) / Complex.sinh (4 * Complex.I * γ))) • 1 := by rfl

@[simp] theorem hamMat_apply (γ φ₁ φ₂ : ℂ) (L : ℕ) (σ τ : Fin L → Fin 6) :
    hamMat γ φ₁ φ₂ L σ τ = Complex.sinh (2 * Complex.I * γ) *
        ((transferMat γ φ₁ φ₂ L 0)⁻¹ * matDeriv (transferMat γ φ₁ φ₂ L) 0) σ τ +
      (if σ = τ then (L : ℂ) * Complex.sinh (2 * Complex.I * γ) *
        (Complex.cosh (2 * Complex.I * γ) / Complex.sinh (2 * Complex.I * γ) +
          Complex.cosh (4 * Complex.I * γ) / Complex.sinh (4 * Complex.I * γ)) else 0) := by
  simp only [hamMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite,
    mul_one, mul_zero]

/-- Explicit nearest-neighbor sum `∑_{i=0}^{L-2} H_{i,i+1} + K_{L-1}⁻¹ H_{L-1,0} K_{L-1}` from
Eq. `\eqref{Hamexpl}` (for `2 ≤ L`, and `0` otherwise). -/
def hamExplicitSum (γ φ₁ φ₂ : ℂ) (L : ℕ) : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  if hL : 2 ≤ L then
    (∑ i : Fin (L - 1), pairSiteOp L ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (twoSiteHam γ)) +
    siteOp L ⟨L - 1, by omega⟩ (kMat (-φ₁) (-φ₂)) *
      pairSiteOp L ⟨L - 1, by omega⟩ ⟨0, by omega⟩ (twoSiteHam γ) *
      siteOp L ⟨L - 1, by omega⟩ (kMat φ₁ φ₂) else 0

theorem hamExplicitSum_def (γ φ₁ φ₂ : ℂ) (L : ℕ) :
    hamExplicitSum γ φ₁ φ₂ L = if hL : 2 ≤ L then
      (∑ i : Fin (L - 1), pairSiteOp L ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (twoSiteHam γ)) +
      siteOp L ⟨L - 1, by omega⟩ (kMat (-φ₁) (-φ₂)) *
        pairSiteOp L ⟨L - 1, by omega⟩ ⟨0, by omega⟩ (twoSiteHam γ) *
        siteOp L ⟨L - 1, by omega⟩ (kMat φ₁ φ₂) else 0 := by rfl

@[simp] theorem hamExplicitSum_apply (γ φ₁ φ₂ : ℂ) (L : ℕ) (σ τ : Fin L → Fin 6) :
    hamExplicitSum γ φ₁ φ₂ L σ τ = if hL : 2 ≤ L then
      (∑ i : Fin (L - 1),
        pairSiteOp L ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (twoSiteHam γ) σ τ) +
      (siteOp L ⟨L - 1, by omega⟩ (kMat (-φ₁) (-φ₂)) *
        pairSiteOp L ⟨L - 1, by omega⟩ ⟨0, by omega⟩ (twoSiteHam γ) *
        siteOp L ⟨L - 1, by omega⟩ (kMat φ₁ φ₂)) σ τ else 0 := by
  by_cases hL : 2 ≤ L <;> simp [hamExplicitSum, hL, Matrix.sum_apply]

private theorem differentiable_rEntryJ (q : ℂ) (a b c d : Fin 6) :
    Differentiable ℂ (fun x : ℂ ↦ rEntryJ q x a b c d) := by
  rw [funext fun x ↦ rEntryJ_def q x a b c d]; dsimp only
  by_cases h1 : a = c ∧ b = d
  · simp only [eq_true h1, ↓reduceIte]; split_ifs <;> fun_prop
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (!isMidSpin a && !isMidSpin b && decide (b ≠ barSpin a)) = true
    · simp only [h2, ↓reduceIte]; split_ifs <;> fun_prop
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (!isMidSpin a && isMidSpin b) = true
      · simp only [h3, ↓reduceIte]; split_ifs <;> fun_prop
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (isMidSpin a && !isMidSpin b) = true
        · simp only [h4, ↓reduceIte]; split_ifs <;> fun_prop
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (isMidSpin a && isMidSpin b) = true
          · simp only [h5, ↓reduceIte]; split_ifs <;> fun_prop
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (isMidSpin c && isMidSpin d) = true
            · simp only [h6, ↓reduceIte]; split_ifs <;> fun_prop
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> fun_prop

theorem differentiable_rMat_entry (γ : ℂ) (p q : Fin 6 × Fin 6) :
    Differentiable ℂ (fun u ↦ rMat γ u p q) := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩; simp only [rMat_apply]
  exact (Complex.differentiable_exp.comp (by fun_prop)).mul
    ((differentiable_rEntryJ (Complex.exp (Complex.I * γ)) a b c d).comp Complex.differentiable_exp)

private theorem differentiable_auxSiteOp_entry (L : ℕ) (i : Fin L)
    (f : ℂ → Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ)
    (hf : ∀ p q, Differentiable ℂ (fun u ↦ f u p q)) (p q) :
    Differentiable ℂ (fun u ↦ auxSiteOp L i (f u) p q) := by
  rcases p with ⟨a, σ⟩; rcases q with ⟨c, τ⟩; simp only [auxSiteOp_apply]
  split_ifs <;> [exact hf (a, σ i) (c, τ i); exact differentiable_const 0]

private def prefixAux (L : ℕ) (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    ℕ → Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ
  | 0 => 1
  | m + 1 => prefixAux L R m * if hk : m < L then auxSiteOp L ⟨L - 1 - m, by omega⟩ R else 1

private theorem differentiable_prefixAux (L : ℕ)
    (f : ℂ → Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ)
    (hf : ∀ p q, Differentiable ℂ (fun u ↦ f u p q)) (m : ℕ) (p q) :
    Differentiable ℂ (fun u ↦ prefixAux L (f u) m p q) := by
  induction m generalizing p q with
  | zero => simp [prefixAux, differentiable_const]
  | succ m ih =>
    simp only [prefixAux, Matrix.mul_apply]; refine Differentiable.fun_sum fun k _ ↦ (ih p k).mul ?_
    by_cases hm : m < L
    · simp only [hm, ↓reduceDIte]; exact differentiable_auxSiteOp_entry L _ f hf k q
    · simp [hm, differentiable_const]

private theorem monodromy_eq_prefixAux (γ : ℂ) (L : ℕ) (u : ℂ) :
    monodromy γ L u = prefixAux L (rMat γ u) L := by
  have hfold : ∀ m, prefixAux L (rMat γ u) m = ((List.range m).map fun k ↦ if hk : k < L then
      auxSiteOp L ⟨L - 1 - k, by omega⟩ (rMat γ u) else 1).foldl (· * ·) 1 := fun m ↦ by
    induction m with | zero => rfl | succ m ih =>
      rw [prefixAux, ih, List.range_succ, List.map_append, List.map_singleton, List.foldl_concat]
  rw [monodromy_def, hfold]; congr 1
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  have hkL : k < L := by simpa using hk
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, hkL, ↓reduceDIte]
  exact congrArg (fun i ↦ auxSiteOp L i (rMat γ u)) (Fin.ext (by simp [Fin.val_rev]; omega))

private theorem prefixAux_smul (L m : ℕ) (hm : m ≤ L) (c : ℂ)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    prefixAux L (c • R) m = c ^ m • prefixAux L R m := by
  induction m with | zero => simp [prefixAux] | succ m ih =>
    rw [prefixAux, prefixAux, ih (by omega)]
    simp only [(by omega : m < L), ↓reduceDIte, auxSiteOp_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← pow_succ']

theorem differentiable_transferMat_entry (γ φ₁ φ₂ : ℂ) (L : ℕ) (σ τ : Fin L → Fin 6) :
    Differentiable ℂ (fun u ↦ transferMat γ φ₁ φ₂ L u σ τ) := by
  simp only [transferMat_apply, monodromy_eq_prefixAux]
  exact Differentiable.fun_sum fun a _ ↦ (differentiable_const _).mul
    (differentiable_prefixAux L (rMat γ) (differentiable_rMat_entry γ) L (a, σ) (a, τ))

theorem matDeriv_transferMat (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) :
    matDeriv (transferMat γ φ₁ φ₂ L) u = Matrix.partialTraceLeft
      ((kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) *
        matDeriv (monodromy γ L) u) := by
  let F : ℂ → Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ :=
    fun w ↦ (kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) * monodromy γ L w
  have hm : ∀ r q, DifferentiableAt ℂ (fun w ↦ monodromy γ L w r q) u := fun r q ↦ by
    simp_rw [monodromy_eq_prefixAux]
    exact differentiable_prefixAux L (rMat γ) (differentiable_rMat_entry γ) L r q u
  have hF : ∀ p q, DifferentiableAt ℂ (fun w ↦ F w p q) u := fun p q ↦
    DifferentiableAt.fun_sum fun r _ ↦ (differentiableAt_const _).mul (hm r q)
  rw [show transferMat γ φ₁ φ₂ L = fun w ↦ Matrix.partialTraceLeft (F w) from
      funext fun w ↦ transferMat_def γ φ₁ φ₂ L w, matDeriv_partialTraceLeft F u hF]
  exact congrArg Matrix.partialTraceLeft (matDeriv_const_mul _ _ u hm)

/-! ### Explicit nearest-neighbor Hamiltonian and erratum counterexample -/

private def splitAuxEquiv' (L : ℕ) (i : Fin L) :
    Fin 6 × (Fin L → Fin 6) ≃ (Fin 6 × Fin 6) × ({j : Fin L // j ≠ i} → Fin 6) where
  toFun p := ((p.1, p.2 i), fun j ↦ p.2 j.1)
  invFun q := (q.1.1, fun j ↦ if h : j = i then q.1.2 else q.2 ⟨j, h⟩)
  left_inv p := Prod.ext rfl (funext fun j ↦ by by_cases h : j = i <;> simp [h])
  right_inv q := Prod.ext (Prod.ext rfl (by simp)) (funext fun ⟨j, hj⟩ ↦ by simp [hj])

private theorem reindex_auxSiteOp' (L : ℕ) (i : Fin L)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    Matrix.reindex (splitAuxEquiv' L i) (splitAuxEquiv' L i) (auxSiteOp L i R) =
      R ⊗ₖ (1 : Matrix ({j : Fin L // j ≠ i} → Fin 6) ({j : Fin L // j ≠ i} → Fin 6) ℂ) := by
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitAuxEquiv', Equiv.coe_fn_symm_mk,
    auxSiteOp_apply, ↓reduceDIte, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hiff : (∀ j : Fin L, j ≠ i →
      (if h' : j = i then b else σ ⟨j, h'⟩) = (if h' : j = i then d else τ ⟨j, h'⟩)) ↔ σ = τ :=
    ⟨fun H ↦ funext fun ⟨j, hj⟩ ↦ by simpa [hj] using H j hj, fun h j hj ↦ by subst h; simp [hj]⟩
  rw [if_congr hiff rfl rfl]; by_cases h : σ = τ <;> simp [h]

private theorem auxSiteOp_mul (L : ℕ) (i : Fin L)
    (R₁ R₂ : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    auxSiteOp L i (R₁ * R₂) = auxSiteOp L i R₁ * auxSiteOp L i R₂ := by
  apply (Matrix.reindex (splitAuxEquiv' L i) (splitAuxEquiv' L i)).injective
  rw [Matrix.reindex_apply, Matrix.reindex_apply,
    ← Matrix.submatrix_mul_equiv _ _ _ (splitAuxEquiv' L i).symm,
    ← Matrix.reindex_apply, ← Matrix.reindex_apply, ← Matrix.reindex_apply,
    reindex_auxSiteOp', reindex_auxSiteOp', reindex_auxSiteOp',
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private theorem auxSiteOp_permMat_sq (L : ℕ) (i : Fin L) :
    auxSiteOp L i (permMat (Fin 6) ℂ) * auxSiteOp L i (permMat (Fin 6) ℂ) = 1 := by
  rw [← auxSiteOp_mul, permMat_sq, auxSiteOp_one]

private theorem auxSiteOp_permMat_mul_apply (L : ℕ) (b : Fin L)
    (X : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ) (x : Fin 6)
    (σ : Fin L → Fin 6) (y : Fin 6) (τ : Fin L → Fin 6) :
    (auxSiteOp L b (permMat (Fin 6) ℂ) * X) (x, σ) (y, τ) =
      X (σ b, Function.update σ b x) (y, τ) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, auxSiteOp_apply, permMat_apply]
  rw [Finset.sum_eq_single (σ b) (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hu.symm])
      (by simp), Finset.sum_eq_single (Function.update σ b x) (fun η _ hη ↦ by
      by_cases h1 : ∀ j : Fin L, j ≠ b → σ j = η j
      · have hx : x ≠ η b := fun h2 ↦ hη (funext fun j ↦ by
          by_cases hj : j = b <;> simp [hj, h2, h1])
        simp [hx]
      · simp [h1]) (by simp), ite_eq_left_iff.mpr fun hn ↦
    absurd (fun j (hj : j ≠ b) ↦ (Function.update_of_ne hj x σ).symm) hn]; simp

private theorem mul_auxSiteOp_permMat_apply (L : ℕ) (b : Fin L)
    (X : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ) (x : Fin 6)
    (σ : Fin L → Fin 6) (y : Fin 6) (τ : Fin L → Fin 6) :
    (X * auxSiteOp L b (permMat (Fin 6) ℂ)) (x, σ) (y, τ) =
      X (x, σ) (τ b, Function.update τ b y) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, auxSiteOp_apply, permMat_apply]
  rw [Finset.sum_eq_single (τ b) (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hv])
      (by simp), Finset.sum_eq_single (Function.update τ b y) (fun ζ _ hζ ↦ by
      by_cases h1 : ∀ j : Fin L, j ≠ b → ζ j = τ j
      · have hy : ζ b ≠ y := fun h2 ↦ hζ (funext fun j ↦ by
          by_cases hj : j = b <;> simp [hj, h2, h1])
        simp [hy]
      · simp [h1]) (by simp), ite_eq_left_iff.mpr fun hn ↦
    absurd (fun j (hj : j ≠ b) ↦ Function.update_of_ne hj y τ) hn]; simp

private theorem auxSiteOp_permMat_conj_of_ne (L : ℕ) {a b : Fin L} (hab : a ≠ b)
    (M : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    auxSiteOp L b (permMat (Fin 6) ℂ) * auxSiteOp L a M * auxSiteOp L b (permMat (Fin 6) ℂ) =
      (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ pairSiteOp L b a M := by
  ext ⟨x, σ⟩ ⟨y, τ⟩; rw [Matrix.mul_assoc, auxSiteOp_permMat_mul_apply, mul_auxSiteOp_permMat_apply]
  simp only [auxSiteOp_apply, Function.update_of_ne hab, Matrix.kroneckerMap_apply,
    Matrix.one_apply, pairSiteOp_apply]
  have hiff : (∀ j : Fin L, j ≠ a → Function.update σ b x j = Function.update τ b y j) ↔
      (x = y ∧ ∀ k : Fin L, k ≠ b → k ≠ a → σ k = τ k) :=
    ⟨fun h ↦ ⟨by simpa using h b hab.symm, fun k hkb hka ↦ by simpa [hkb] using h k hka⟩,
      fun ⟨hxy, h⟩ j hja ↦ if hjb : j = b then by simp [hjb, hxy] else by simp [hjb, h j hjb hja]⟩
  rw [if_congr hiff rfl rfl]
  by_cases hxy : x = y <;> by_cases hk : ∀ k : Fin L, k ≠ b → k ≠ a → σ k = τ k <;> simp [hxy, hk]

private theorem forall_update_iff {L : ℕ} {k i j : Fin L} (hki : k ≠ i) (hkj : k ≠ j)
    (σ τ : Fin L → Fin 6) (x : Fin 6) :
    (∀ m : Fin L, m ≠ i → m ≠ j → Function.update σ k x m = τ m) ↔
      x = τ k ∧ ∀ m : Fin L, m ≠ i → m ≠ j → m ≠ k → σ m = τ m :=
  ⟨fun h ↦ ⟨by simpa using h k hki hkj, fun m h1 h2 h3 ↦ by simpa [h3] using h m h1 h2⟩,
    fun ⟨hx, h⟩ m h1 h2 ↦
      if h3 : m = k then by subst h3; simp [hx] else by simp [h3, h m h1 h2 h3]⟩

private theorem auxSiteOp_permMat_commute_pairSiteOp (L : ℕ) {k i j : Fin L} (hki : k ≠ i)
    (hkj : k ≠ j) (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    Commute (auxSiteOp L k (permMat (Fin 6) ℂ))
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ pairSiteOp L i j H) := by
  rw [Commute, SemiconjBy]; ext ⟨x, σ⟩ ⟨y, τ⟩
  rw [auxSiteOp_permMat_mul_apply, mul_auxSiteOp_permMat_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, pairSiteOp_apply,
    Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm]
  have hiff2 : (∀ m : Fin L, m ≠ i → m ≠ j → σ m = Function.update τ k y m) ↔
      σ k = y ∧ ∀ m : Fin L, m ≠ i → m ≠ j → m ≠ k → σ m = τ m := by
    simpa only [eq_comm] using forall_update_iff hki hkj τ σ y
  rw [if_congr (forall_update_iff hki hkj σ τ x) rfl rfl, if_congr hiff2 rfl rfl]
  by_cases h1 : σ k = y <;> by_cases h2 : x = τ k <;>
    by_cases hm : ∀ m : Fin L, m ≠ i → m ≠ j → m ≠ k → σ m = τ m <;> simp [h1, h2, hm]

private def nnPair (L : ℕ) (γ : ℂ) (j : ℕ) :
    Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ :=
  if hj : j + 1 < L then
    (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ pairSiteOp L ⟨j, by omega⟩ ⟨j + 1, hj⟩ (twoSiteHam γ)
  else 0

private theorem matDeriv_prefixAux_zero (γ : ℂ) {L m : ℕ} (hm1 : 1 ≤ m) (hmL : m ≤ L) :
    matDeriv (fun u ↦ prefixAux L (rMat γ u) m) 0 =
      xi γ 0 ^ (m - 1) • (prefixAux L (permMat (Fin 6) ℂ) m *
        (auxSiteOp L ⟨L - m, by omega⟩ (twoSiteHam γ) +
          ∑ j ∈ Finset.Ico (L - m) (L - 1), nnPair L γ j)) := by
  have htwo : matDeriv (rMat γ) 0 = permMat (Fin 6) ℂ * twoSiteHam γ := by
    rw [twoSiteHam_def, ← Matrix.mul_assoc, permMat_sq, Matrix.one_mul]
  have haux_d : ∀ i : Fin L, matDeriv (fun u ↦ auxSiteOp L i (rMat γ u)) 0 =
      auxSiteOp L i (permMat (Fin 6) ℂ) * auxSiteOp L i (twoSiteHam γ) := fun i ↦ by
    rw [show matDeriv (fun u ↦ auxSiteOp L i (rMat γ u)) 0 = auxSiteOp L i (matDeriv (rMat γ) 0)
        from by ext ⟨a, σ⟩ ⟨c, τ⟩; simp only [matDeriv_apply, auxSiteOp_apply]; split_ifs <;> simp,
      htwo, auxSiteOp_mul]
  induction m with | zero => omega | succ m ih => cases m with
  | zero =>
    simp only [prefixAux, Matrix.one_mul, (by omega : 0 < L), ↓reduceDIte, Nat.sub_zero,
      Nat.sub_self, pow_zero, one_smul, Finset.Ico_self, Finset.sum_empty, add_zero]
    exact haux_d ⟨L - 1, by omega⟩
  | succ m =>
    let k₀ : Fin L := ⟨L - (m + 2), by omega⟩; let k₁ : Fin L := ⟨L - (m + 1), by omega⟩
    have hk₀ : (⟨L - 1 - (m + 1), by omega⟩ : Fin L) = k₀ := Fin.ext (by dsimp [k₀]; omega)
    have hk01 : k₀ ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
    have hPstep : prefixAux L (permMat (Fin 6) ℂ) (m + 2) =
        prefixAux L (permMat (Fin 6) ℂ) (m + 1) * auxSiteOp L k₀ (permMat (Fin 6) ℂ) := by
      simp only [prefixAux, (by omega : m + 1 < L), ↓reduceDIte, hk₀]
    have hPinv : prefixAux L (permMat (Fin 6) ℂ) (m + 1) =
        prefixAux L (permMat (Fin 6) ℂ) (m + 2) * auxSiteOp L k₀ (permMat (Fin 6) ℂ) := by
      rw [hPstep, Matrix.mul_assoc, auxSiteOp_permMat_sq, Matrix.mul_one]
    have hsum_eq : (∑ j ∈ Finset.Ico (L - (m + 1)) (L - 1), auxSiteOp L k₀ (permMat (Fin 6) ℂ) *
        nnPair L γ j * auxSiteOp L k₀ (permMat (Fin 6) ℂ)) =
        ∑ j ∈ Finset.Ico (L - (m + 1)) (L - 1), nnPair L γ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
      simp only [nnPair, (by omega : j + 1 < L), ↓reduceDIte]
      rw [(auxSiteOp_permMat_commute_pairSiteOp L
        (fun h ↦ by have := congrArg Fin.val h; dsimp [k₀] at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp [k₀] at this; omega) (twoSiteHam γ)).eq,
        Matrix.mul_assoc, auxSiteOp_permMat_sq, Matrix.mul_one]
    have hconj : auxSiteOp L k₀ (permMat (Fin 6) ℂ) * (auxSiteOp L k₁ (twoSiteHam γ) +
          ∑ j ∈ Finset.Ico (L - (m + 1)) (L - 1), nnPair L γ j) *
          auxSiteOp L k₀ (permMat (Fin 6) ℂ) =
        ∑ j ∈ Finset.Ico (L - (m + 2)) (L - 1), nnPair L γ j := by
      have hIco : insert (L - (m + 2)) (Finset.Ico (L - (m + 1)) (L - 1)) =
          Finset.Ico (L - (m + 2)) (L - 1) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [Matrix.mul_add, Matrix.add_mul, auxSiteOp_permMat_conj_of_ne L hk01.symm, Finset.mul_sum,
        Finset.sum_mul, hsum_eq, ← hIco, Finset.sum_insert (by simp; omega)]
      simp only [nnPair, (by omega : L - (m + 2) + 1 < L), ↓reduceDIte]
      rw [show k₀ = ⟨L - (m + 2), by omega⟩ from rfl,
        show k₁ = ⟨L - (m + 2) + 1, by omega⟩ from Fin.ext (by dsimp [k₁]; omega)]
    rw [show (fun u ↦ prefixAux L (rMat γ u) (m + 2)) = fun u ↦ prefixAux L (rMat γ u) (m + 1) *
        auxSiteOp L k₀ (rMat γ u) from funext fun u ↦ by
          simp only [prefixAux, (by omega : m + 1 < L), ↓reduceDIte, hk₀],
      matDeriv_mul _ _ 0 (fun p q ↦ differentiable_prefixAux L (rMat γ)
          (differentiable_rMat_entry γ) (m + 1) p q 0)
        (fun p q ↦ differentiable_auxSiteOp_entry L k₀ (rMat γ)
          (differentiable_rMat_entry γ) p q 0),
      ih (by omega) (by omega), rMat_regularity, prefixAux_smul L (m + 1) (by omega),
      auxSiteOp_smul, haux_d k₀]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ']
    rw [show m + 1 - 1 + 1 = m + 1 by omega, show m + 2 - 1 = m + 1 by omega, ← smul_add]
    congr 1; nth_rw 1 [hPinv]
    rw [← Matrix.mul_assoc (prefixAux L _ (m + 1)), ← hPstep,
      Matrix.mul_assoc (prefixAux L _ (m + 2)), Matrix.mul_assoc (prefixAux L _ (m + 2))]
    dsimp only [k₁] at hconj; rw [hconj, ← Matrix.mul_add]; congr 1; exact add_comm _ _

private theorem partialTraceLeft_kMat_permPrefix {γ : ℂ} (φ₁ φ₂ : ℂ) {L : ℕ} (hL : 1 ≤ L)
    (hxi : xi γ 0 ≠ 0) :
    Matrix.partialTraceLeft ((kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) *
        prefixAux L (permMat (Fin 6) ℂ) L) = shiftOp φ₁ φ₂ L := by
  have htr : transferMat γ φ₁ φ₂ L 0 = (xi γ 0) ^ L • Matrix.partialTraceLeft
      ((kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) *
        prefixAux L (permMat (Fin 6) ℂ) L) := by
    rw [transferMat_def, monodromy_eq_prefixAux, rMat_regularity, prefixAux_smul L L le_rfl,
      Matrix.mul_smul, Matrix.partialTraceLeft_smul]
  rw [transferMat_zero γ φ₁ φ₂ L hL] at htr
  exact (smul_right_injective _ (pow_ne_zero L hxi) htr).symm

private theorem permPrefix_conj_auxSiteOp0 {L : ℕ} (hL : 2 ≤ L)
    (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    prefixAux L (permMat (Fin 6) ℂ) L * auxSiteOp L ⟨0, by omega⟩ H =
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ pairSiteOp L ⟨0, by omega⟩ ⟨1, by omega⟩ H) *
        prefixAux L (permMat (Fin 6) ℂ) L := by
  let a : Fin L := ⟨1, by omega⟩; let b : Fin L := ⟨0, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hsplit : prefixAux L (permMat (Fin 6) ℂ) L = prefixAux L (permMat (Fin 6) ℂ) (L - 2) *
      (auxSiteOp L a (permMat (Fin 6) ℂ) * auxSiteOp L b (permMat (Fin 6) ℂ)) := by
    conv_lhs => arg 3; rw [show L = (L - 2) + 1 + 1 by omega]
    simp only [prefixAux, (by omega : L - 2 < L), (by omega : L - 2 + 1 < L), ↓reduceDIte,
      Matrix.mul_assoc]
    rw [show (⟨L - 1 - (L - 2), by omega⟩ : Fin L) = a from Fin.ext (by dsimp [a]; omega),
      show (⟨L - 1 - (L - 2 + 1), by omega⟩ : Fin L) = b from Fin.ext (by dsimp [b]; omega)]
  have hcomm_hi : ∀ m ≤ L - 2, Commute (prefixAux L (permMat (Fin 6) ℂ) m)
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ pairSiteOp L b a H) := fun m hm ↦ by
    induction m with | zero => simp [prefixAux] | succ m ih =>
      simp only [prefixAux, (by omega : m < L), ↓reduceDIte]
      exact (ih (Nat.le_of_succ_le hm)).mul_left (auxSiteOp_permMat_commute_pairSiteOp L
        (fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega) H)
  have hpair2 : auxSiteOp L a (permMat (Fin 6) ℂ) * auxSiteOp L b (permMat (Fin 6) ℂ) *
        auxSiteOp L b H = ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ pairSiteOp L b a H) *
        (auxSiteOp L a (permMat (Fin 6) ℂ) * auxSiteOp L b (permMat (Fin 6) ℂ)) := by
    calc auxSiteOp L a (permMat (Fin 6) ℂ) * auxSiteOp L b (permMat (Fin 6) ℂ) * auxSiteOp L b H
        = auxSiteOp L a (permMat (Fin 6) ℂ) * (auxSiteOp L b (permMat (Fin 6) ℂ) *
            auxSiteOp L b H * auxSiteOp L b (permMat (Fin 6) ℂ)) *
            auxSiteOp L b (permMat (Fin 6) ℂ) := by
          simp only [Matrix.mul_assoc, auxSiteOp_permMat_sq, Matrix.mul_one]
      _ = (auxSiteOp L a (permMat (Fin 6) ℂ) * auxSiteOp L b (swap21 H) *
            auxSiteOp L a (permMat (Fin 6) ℂ)) *
            (auxSiteOp L a (permMat (Fin 6) ℂ) * auxSiteOp L b (permMat (Fin 6) ℂ)) := by
          rw [← auxSiteOp_mul, ← auxSiteOp_mul, ← swap21_eq_conj_permMat,
            Matrix.mul_assoc (auxSiteOp L a _ * auxSiteOp L b (swap21 H)),
            ← Matrix.mul_assoc (auxSiteOp L a _) (auxSiteOp L a _), auxSiteOp_permMat_sq,
            Matrix.one_mul]
      _ = _ := by rw [auxSiteOp_permMat_conj_of_ne L hab.symm, ← pairSiteOp_swap21]
  rw [hsplit, Matrix.mul_assoc, hpair2, ← Matrix.mul_assoc, (hcomm_hi (L - 2) le_rfl).eq,
    Matrix.mul_assoc]

private theorem shiftOpInv_conj_pair01 (φ₁ φ₂ : ℂ) {L : ℕ} (hL : 2 ≤ L)
    (H : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    shiftOpInv φ₁ φ₂ L * pairSiteOp L ⟨0, by omega⟩ ⟨1, by omega⟩ H * shiftOp φ₁ φ₂ L =
      siteOp L ⟨L - 1, by omega⟩ (kMat (-φ₁) (-φ₂)) *
        pairSiteOp L ⟨L - 1, by omega⟩ ⟨0, by omega⟩ H *
        siteOp L ⟨L - 1, by omega⟩ (kMat φ₁ φ₂) := by
  have hL0 : 0 < L := by omega
  let iL : Fin L := ⟨L - 1, by omega⟩
  let B := siteOp L iL (kMat (-φ₁) (-φ₂)) * pairSiteOp L iL ⟨0, hL0⟩ H * siteOp L iL (kMat φ₁ φ₂)
  have h1 : shiftOp φ₁ φ₂ L * siteOp L iL (kMat (-φ₁) (-φ₂)) = shiftOp 0 0 L := by
    have hi0 : (⟨(iL.val + 1) % L, Nat.mod_lt _ hL0⟩ : Fin L) = ⟨0, hL0⟩ :=
      Fin.ext (by simp [iL, Nat.sub_add_cancel hL0])
    ext σ τ; simp only [Matrix.mul_apply, shiftOp_apply, siteOp_apply, hL0, ↓reduceDIte]
    rw [Finset.sum_eq_single (cyclicShift L σ) (fun α _ hα ↦ by simp [hα]) (by simp)]
    by_cases hτ : τ = cyclicShift L σ
    · subst hτ
      simp only [↓reduceIte, implies_true, cyclicShift_apply, hi0, kMat_apply]
      rw [← Complex.exp_add]; congr 1; ring
    · simp only [hτ, ↓reduceIte]
      by_cases hne : ∀ j : Fin L, j ≠ iL → cyclicShift L σ j = τ j
      · have h0 : cyclicShift L σ iL ≠ τ iL := fun he ↦ hτ (funext fun j ↦
          if hj : j = iL then hj ▸ he.symm else (hne j hj).symm)
        simp only [kMat_apply, h0, ↓reduceIte, ite_self, mul_zero]
      · simp only [hne, ↓reduceIte, mul_zero]
  have h2 : siteOp L iL (kMat φ₁ φ₂) * shiftOpInv φ₁ φ₂ L = shiftOpInv 0 0 L := by
    have hi0 : (⟨(iL.val + 1) % L, Nat.mod_lt _ hL0⟩ : Fin L) = ⟨0, hL0⟩ :=
      Fin.ext (by simp [iL, Nat.sub_add_cancel hL0])
    ext σ τ; simp only [Matrix.mul_apply, siteOp_apply, shiftOpInv_apply, hL0, ↓reduceDIte]
    rw [Finset.sum_eq_single (cyclicShift L τ) (fun α _ hα ↦ by simp [hα]) (by simp)]
    by_cases hσ : σ = cyclicShift L τ
    · subst hσ
      simp only [↓reduceIte, implies_true, cyclicShift_apply, hi0, kMat_apply]
      rw [← Complex.exp_add]; congr 1; ring
    · simp only [hσ, ↓reduceIte]
      by_cases hne : ∀ j : Fin L, j ≠ iL → σ j = cyclicShift L τ j
      · have h0 : σ iL ≠ cyclicShift L τ iL := fun he ↦ hσ (funext fun j ↦
          if hj : j = iL then hj ▸ he else hne j hj)
        simp only [kMat_apply, h0, ↓reduceIte, ite_self, zero_mul]
      · simp only [hne, ↓reduceIte, zero_mul]
  have hS : shiftOp 0 0 L * pairSiteOp L iL ⟨0, hL0⟩ H * shiftOpInv 0 0 L =
      pairSiteOp L ⟨0, hL0⟩ ⟨1, by omega⟩ H := by
    ext σ τ
    have hL1 : (shiftOp 0 0 L * pairSiteOp L iL ⟨0, hL0⟩ H) σ (cyclicShift L τ) =
        pairSiteOp L iL ⟨0, hL0⟩ H (cyclicShift L σ) (cyclicShift L τ) := by
      simp only [Matrix.mul_apply, shiftOp_apply, hL0, ↓reduceDIte]
      rw [Finset.sum_eq_single (cyclicShift L σ) (fun α _ hα ↦ by simp [hα]) (by simp)]; simp
    rw [Matrix.mul_apply, Finset.sum_eq_single (cyclicShift L τ) (fun ρ _ hρ ↦ by
      simp only [shiftOpInv_apply, hL0, ↓reduceDIte]; simp [hρ]) (by simp), shiftOpInv_apply, hL1]
    simp only [hL0, ↓reduceDIte, ↓reduceIte, neg_zero, mul_zero, zero_mul, add_zero,
      Complex.exp_zero, mul_one, pairSiteOp_apply, cyclicShift_apply, iL,
      show (⟨(L - 1 + 1) % L, Nat.mod_lt _ hL0⟩ : Fin L) = ⟨0, hL0⟩ from
        Fin.ext (by simp [Nat.sub_add_cancel hL0]),
      show (⟨(0 + 1) % L, Nat.mod_lt _ hL0⟩ : Fin L) = ⟨1, by omega⟩ from
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < L)])]
    refine if_congr ⟨fun h k hk0 hk1 ↦ ?_, fun h k hkL hk0 ↦ ?_⟩ rfl rfl
    · have : k.val ≠ 0 := fun h0 ↦ hk0 (Fin.ext h0)
      have : k.val ≠ 1 := fun h1 ↦ hk1 (Fin.ext h1)
      simpa [show (⟨((k.val - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = k from
        Fin.ext (by simp [show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt])] using
        h ⟨k.val - 1, by omega⟩ (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
    · have : k.val ≠ L - 1 := fun hL' ↦ hkL (Fin.ext hL')
      have : k.val ≠ 0 := fun h0 ↦ hk0 (Fin.ext h0)
      rw [show (⟨(k.val + 1) % L, Nat.mod_lt _ k.pos⟩ : Fin L) = ⟨k.val + 1, by omega⟩ from
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : k.val + 1 < L)])]
      exact h ⟨k.val + 1, by omega⟩ (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
  calc shiftOpInv φ₁ φ₂ L * pairSiteOp L ⟨0, by omega⟩ ⟨1, by omega⟩ H * shiftOp φ₁ φ₂ L
      = shiftOpInv φ₁ φ₂ L * (shiftOp 0 0 L * pairSiteOp L iL ⟨0, hL0⟩ H * shiftOpInv 0 0 L) *
          shiftOp φ₁ φ₂ L := by rw [hS]
    _ = (shiftOpInv φ₁ φ₂ L * shiftOp φ₁ φ₂ L) * B * (shiftOpInv φ₁ φ₂ L * shiftOp φ₁ φ₂ L) := by
        rw [← h1, ← h2]; simp only [B, Matrix.mul_assoc]
    _ = B := by rw [shiftOpInv_mul_shiftOp, Matrix.one_mul, Matrix.mul_one]

private theorem one_kronecker_sum {α β γ R : Type*} [DecidableEq α] [NonAssocSemiring R]
    (s : Finset γ) (f : γ → Matrix β β R) :
    (1 : Matrix α α R) ⊗ₖ (∑ x ∈ s, f x) = ∑ x ∈ s, (1 : Matrix α α R) ⊗ₖ f x := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.one_apply]
  by_cases hac : a = c <;> simp [hac, Finset.mul_sum]

theorem inv_transferMat_zero_mul_deriv (γ φ₁ φ₂ : ℂ) {L : ℕ} (hL : 2 ≤ L) (hxi : xi γ 0 ≠ 0) :
    (transferMat γ φ₁ φ₂ L 0)⁻¹ * matDeriv (transferMat γ φ₁ φ₂ L) 0 =
      (xi γ 0)⁻¹ • hamExplicitSum γ φ₁ φ₂ L := by
  have hL1 : 1 ≤ L := by omega
  let S_bulk := ∑ j : Fin (L - 1),
    pairSiteOp L ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ (twoSiteHam γ)
  have hmon : matDeriv (monodromy γ L) 0 = xi γ 0 ^ (L - 1) • (prefixAux L (permMat (Fin 6) ℂ) L *
      (auxSiteOp L ⟨0, by omega⟩ (twoSiteHam γ) + (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ S_bulk)) := by
    have hsum : ∑ j ∈ Finset.Ico 0 (L - 1), nnPair L γ j =
        (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ S_bulk := by
      rw [show Finset.Ico 0 (L - 1) = Finset.range (L - 1) by ext x; simp,
        ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ nnPair L γ j) (L - 1)]
      simp only [S_bulk, one_kronecker_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [nnPair, (by omega : j.val + 1 < L)]
    have hm := matDeriv_prefixAux_zero γ hL1 le_rfl; simp only [Nat.sub_self] at hm
    rw [show monodromy γ L = fun u ↦ prefixAux L (rMat γ u) L from
        funext fun u ↦ monodromy_eq_prefixAux γ L u, hm, hsum]
  have htr : matDeriv (transferMat γ φ₁ φ₂ L) 0 = xi γ 0 ^ (L - 1) •
      (pairSiteOp L ⟨0, by omega⟩ ⟨1, by omega⟩ (twoSiteHam γ) * shiftOp φ₁ φ₂ L +
        shiftOp φ₁ φ₂ L * S_bulk) := by
    rw [matDeriv_transferMat, hmon, Matrix.mul_smul, Matrix.partialTraceLeft_smul]
    congr 1; rw [Matrix.mul_add, Matrix.mul_add, Matrix.partialTraceLeft_add]; congr 1
    · rw [permPrefix_conj_auxSiteOp0 hL]
      have hcomm : (kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) *
          ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ
            pairSiteOp L ⟨0, by omega⟩ ⟨1, by omega⟩ (twoSiteHam γ)) =
          ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ
            pairSiteOp L ⟨0, by omega⟩ ⟨1, by omega⟩ (twoSiteHam γ)) *
          (kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul,
          mul_one]
      rw [← Matrix.mul_assoc _ _ (prefixAux L _ L), hcomm, Matrix.mul_assoc _ (kMat _ _ ⊗ₖ _),
        Matrix.partialTraceLeft_one_kronecker_mul, partialTraceLeft_kMat_permPrefix φ₁ φ₂ hL1 hxi]
    · rw [← Matrix.mul_assoc, Matrix.partialTraceLeft_mul_one_kronecker,
        partialTraceLeft_kMat_permPrefix φ₁ φ₂ hL1 hxi]
  have hc : (xi γ 0 ^ L)⁻¹ * xi γ 0 ^ (L - 1) = (xi γ 0)⁻¹ := by
    have := pow_ne_zero L hxi; have := pow_ne_zero (L - 1) hxi
    field_simp; rw [← pow_succ, Nat.sub_add_cancel hL1]
  rw [transferMat_zero_inv_eq γ φ₁ φ₂ L hL1 hxi, htr, smul_mul_smul_comm, ← shiftOp_inv_eq, hc,
    Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, shiftOp_inv_eq,
    shiftOpInv_mul_shiftOp, Matrix.one_mul, shiftOpInv_conj_pair01 φ₁ φ₂ hL, hamExplicitSum_def]
  simp only [hL, ↓reduceDIte, add_comm]; rfl

theorem hamMat_eq_explicit (γ φ₁ φ₂ : ℂ) {L : ℕ} (hL : 2 ≤ L) (hxi : xi γ 0 ≠ 0) :
    hamMat γ φ₁ φ₂ L = (Complex.sinh (2 * Complex.I * γ) / xi γ 0) • hamExplicitSum γ φ₁ φ₂ L +
      ((L : ℂ) * Complex.sinh (2 * Complex.I * γ) * (Complex.cosh (2 * Complex.I * γ) /
        Complex.sinh (2 * Complex.I * γ) +
          Complex.cosh (4 * Complex.I * γ) / Complex.sinh (4 * Complex.I * γ))) • 1 := by
  rw [hamMat_def, inv_transferMat_zero_mul_deriv γ φ₁ φ₂ hL hxi, smul_smul, ← div_eq_mul_inv]

private def diag0Shape (w α β : ℂ) : ℂ :=
  Complex.exp (2 * w - α) - (Complex.exp (-β) + Complex.exp β) + Complex.exp (-2 * w + α)

private theorem hasDerivAt_diag0_shape (α β : ℂ) :
    HasDerivAt (fun w : ℂ ↦ diag0Shape w α β) (-4 * Complex.sinh α) 0 := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 2 * w - α) 2 (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).sub_const α
  have h2 : HasDerivAt (fun w : ℂ ↦ -2 * w + α) (-2) (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-2 : ℂ)).add_const α
  refine ((((Complex.hasDerivAt_exp _).comp (0 : ℂ) h1).sub_const _).add
    ((Complex.hasDerivAt_exp _).comp (0 : ℂ) h2)).congr_deriv ?_
  simp only [mul_zero, zero_sub, zero_add]
  rw [show (-4 : ℂ) * Complex.sinh α = -2 * (2 * Complex.sinh α) by ring, Complex.two_sinh α]; ring

private theorem exp_quad_eq (c a b d y α B₁ B₂ : ℂ) (h1 : c + a + y + y = y - α)
    (h2 : c + a + b + y = B₁) (h3 : c + a + d + y = B₂) (h4 : c + a + b + d = -y + α) :
    Complex.exp c * (Complex.exp a * (Complex.exp y - Complex.exp b) *
        (Complex.exp y - Complex.exp d)) =
      Complex.exp (y - α) - (Complex.exp B₁ + Complex.exp B₂) + Complex.exp (-y + α) := by
  simp only [mul_sub, sub_mul, ← Complex.exp_add]
  rw [show c + (a + y + y) = y - α by linear_combination h1,
    show c + (a + b + y) = B₁ by linear_combination h2,
    show c + (a + y + d) = B₂ by linear_combination h3,
    show c + (a + b + d) = -y + α by linear_combination h4]; ring

private theorem rMat_diag0_entry (γ w : ℂ) (a : Fin 6) :
    rMat γ w (a, 0) (a, 0) = if a = 0 then diag0Shape w (6 * Complex.I * γ) (2 * Complex.I * γ)
      else if a = 5 then diag0Shape w (2 * Complex.I * γ) (2 * Complex.I * γ)
      else diag0Shape w (4 * Complex.I * γ) (4 * Complex.I * γ) := by
  by_cases ha0 : a = 0
  · subst ha0
    suffices Complex.exp (-(2 * w) - 6 * Complex.I * γ) * (Complex.exp 0 * (Complex.exp (2 * w) -
        Complex.exp (4 * (Complex.I * γ))) *
        (Complex.exp (2 * w) - Complex.exp (8 * (Complex.I * γ)))) =
        diag0Shape w (6 * Complex.I * γ) (2 * Complex.I * γ) by
      simpa [rMat_apply, rEntryJ_def, ← Complex.exp_nat_mul] using this
    rw [diag0Shape, show (-2 : ℂ) * w = -(2 * w) by ring]
    refine exp_quad_eq _ _ _ _ (2 * w) (6 * Complex.I * γ) (-(2 * Complex.I * γ))
      (2 * Complex.I * γ) ?_ ?_ ?_ ?_ <;> ring
  · by_cases ha5 : a = 5
    · subst ha5
      suffices Complex.exp (-(2 * w) - 6 * Complex.I * γ) * (Complex.exp (4 * (Complex.I * γ)) *
          (Complex.exp (2 * w) - Complex.exp (4 * (Complex.I * γ))) *
          (Complex.exp (2 * w) - Complex.exp 0)) =
          diag0Shape w (2 * Complex.I * γ) (2 * Complex.I * γ) by
        simpa [rMat_apply, rEntryJ_def, ← Complex.exp_nat_mul] using this
      rw [diag0Shape, show (-2 : ℂ) * w = -(2 * w) by ring,
        add_comm (Complex.exp (-(2 * Complex.I * γ)))]
      refine exp_quad_eq _ _ _ _ (2 * w) (2 * Complex.I * γ) (2 * Complex.I * γ)
        (-(2 * Complex.I * γ)) ?_ ?_ ?_ ?_ <;> ring
    · have hb : (0 : Fin 6) ≠ barSpin a := by fin_cases a <;> simp_all
      suffices Complex.exp (-(2 * w) - 6 * Complex.I * γ) * (Complex.exp (2 * (Complex.I * γ)) *
          (Complex.exp (2 * w) - Complex.exp 0) *
          (Complex.exp (2 * w) - Complex.exp (8 * (Complex.I * γ)))) =
          diag0Shape w (4 * Complex.I * γ) (4 * Complex.I * γ) by
        simpa [rMat_apply, rEntryJ_def, ha0, ha5, hb, ← Complex.exp_nat_mul] using this
      rw [diag0Shape, show (-2 : ℂ) * w = -(2 * w) by ring]
      refine exp_quad_eq _ _ _ _ (2 * w) (4 * Complex.I * γ) (-(4 * Complex.I * γ))
        (4 * Complex.I * γ) ?_ ?_ ?_ ?_ <;> ring

theorem hamExpl_paper_erratum_counterexample :
    xi (Real.pi / 8) 0 ≠ 0 ∧
      (transferMat (Real.pi / 8) 0 0 2 0)⁻¹ * matDeriv (transferMat (Real.pi / 8) 0 0 2) 0 ≠
        hamExplicitSum (Real.pi / 8) 0 0 2 := by
  have hxi : xi (Real.pi / 8) 0 = -2 * (Real.sqrt 2 : ℂ) := by
    rw [xi_def, zero_add, zero_add,
      show 2 * Complex.I * (Real.pi / 8 : ℂ) = ↑(Real.pi / 4) * Complex.I by push_cast; ring,
      show 4 * Complex.I * (Real.pi / 8 : ℂ) = ↑(Real.pi / 2) * Complex.I by push_cast; ring,
      Complex.sinh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
      Real.sin_pi_div_four, Real.sin_pi_div_two]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hne0 : xi (Real.pi / 8) 0 ≠ 0 := by rw [hxi]; norm_num
  have hne1 : xi (Real.pi / 8) 0 ≠ 1 := fun h ↦ by
    have h2 : (-2 * (Real.sqrt 2 : ℂ)) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) (hxi ▸ h)
    have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    ring_nf at h2; rw [hsq] at h2; norm_num at h2
  refine ⟨hne0, fun heq ↦ ?_⟩
  have htwo : twoSiteHam (Real.pi / 8) (0, 0) (0, 0) = -2 * (Real.sqrt 2 : ℂ) * Complex.I := by
    rw [twoSiteHam_apply, show (fun w ↦ rMat (Real.pi / 8) w (0, 0) (0, 0)) = _ from
        funext fun w ↦ by simpa only [Fin.isValue, ↓reduceIte] using rMat_diag0_entry _ w 0,
      (hasDerivAt_diag0_shape _ _).deriv,
      show 6 * Complex.I * (Real.pi / 8 : ℂ) = ↑(3 * Real.pi / 4) * Complex.I by push_cast; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin,
      show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
    push_cast; ring
  let σ₀ : Fin 2 → Fin 6 := fun _ ↦ 0
  have hinv := congrArg (fun M ↦ M σ₀ σ₀)
    ((inv_transferMat_zero_mul_deriv (Real.pi / 8) 0 0 le_rfl hne0).symm.trans heq)
  simp only [Matrix.smul_apply, smul_eq_mul, hamExplicitSum_apply, neg_zero, kMat_zero, siteOp_one,
    Matrix.mul_one, Matrix.one_mul, σ₀, Nat.reduceLeDiff, ↓reduceDIte, pairSiteOp_apply,
    implies_true, ↓reduceIte, htwo] at hinv
  have hnz : (∑ _ : Fin (2 - 1), (-2 * (Real.sqrt 2 : ℂ) * Complex.I)) +
      (-2 * (Real.sqrt 2 : ℂ) * Complex.I) ≠ 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.add_one_sub_one,
      one_nsmul]; ring_nf; norm_num [Complex.I_ne_zero]
  exact hne1 (by simpa [one_mul] using (mul_right_cancel₀ hnz (by simpa [one_mul] using hinv)).symm)

/-! ### Symmetries and charge-sector degeneracies -/

private theorem matrix_inv_commute {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (h : Commute A B) : Commute A⁻¹ B := by
  rw [Commute, SemiconjBy] at h ⊢; by_cases hd : IsUnit A.det
  · rw [← Matrix.mul_one (A⁻¹ * B), ← Matrix.mul_nonsing_inv A hd, ← Matrix.mul_assoc (A⁻¹ * B) A,
      Matrix.mul_assoc A⁻¹ B A, ← h, ← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul A hd,
      Matrix.one_mul]
  · simp [Matrix.inv_def, show A.det = 0 by simpa [isUnit_iff_ne_zero] using hd]

private theorem matrix_conj_inv {n : Type*} [Fintype n] [DecidableEq n] {P A B : Matrix n n ℂ}
    (hP : P * P = 1) (h : P * A * P = B) : P * A⁻¹ * P = B⁻¹ := by
  have hdetP : P.det * P.det = 1 := by rw [← Matrix.det_mul, hP, Matrix.det_one]
  have hdet : B.det = A.det := by
    rw [← h]; simp only [Matrix.det_mul]; linear_combination A.det * hdetP
  by_cases hd : IsUnit A.det
  · refine (Matrix.inv_eq_left_inv ?_).symm; rw [← h]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hP, Matrix.one_mul, ← Matrix.mul_assoc A⁻¹ A,
      Matrix.nonsing_inv_mul A hd, Matrix.one_mul, hP]
  · have hA0 : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hd
    simp [Matrix.inv_def, hA0, hdet.trans hA0]

private theorem hamMat_commute_const (γ φ₁ φ₂ : ℂ) (L : ℕ)
    (C : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)
    (hC : ∀ u : ℂ, Commute (transferMat γ φ₁ φ₂ L u) C) : Commute (hamMat γ φ₁ φ₂ L) C := by
  have hdiff : ∀ σ τ, DifferentiableAt ℂ (fun w ↦ transferMat γ φ₁ φ₂ L w σ τ) 0 :=
    fun σ τ ↦ differentiable_transferMat_entry γ φ₁ φ₂ L σ τ 0
  have hd : Commute (matDeriv (transferMat γ φ₁ φ₂ L) 0) C := by
    rw [Commute, SemiconjBy, ← matDeriv_mul_const _ C 0 hdiff, ← matDeriv_const_mul C _ 0 hdiff]
    congr 1; funext u; exact (hC u).eq
  rw [Commute, SemiconjBy, hamMat_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  rw [Matrix.mul_assoc _ _ C, hd.eq, ← Matrix.mul_assoc _ C, (matrix_inv_commute (hC 0)).eq,
    Matrix.mul_assoc]

theorem hamMat_commute_h1 (γ φ₁ φ₂ : ℂ) (L : ℕ) : Commute (hamMat γ φ₁ φ₂ L) (h1Chain L) :=
  hamMat_commute_const γ φ₁ φ₂ L (h1Chain L) (transferMat_commute_h1 γ φ₁ φ₂ L)

theorem hamMat_commute_h2 (γ φ₁ φ₂ : ℂ) (L : ℕ) : Commute (hamMat γ φ₁ φ₂ L) (h2Chain L) :=
  hamMat_commute_const γ φ₁ φ₂ L (h2Chain L) (transferMat_commute_h2 γ φ₁ φ₂ L)

private theorem hamMat_symm_conj (γ φ₁ φ₂ φ₁' φ₂' : ℂ) (L : ℕ)
    {P : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ} (hP : P * P = 1)
    (hT : ∀ u : ℂ, P * transferMat γ φ₁ φ₂ L u * P = transferMat γ φ₁' φ₂' L u) :
    P * hamMat γ φ₁ φ₂ L * P = hamMat γ φ₁' φ₂' L := by
  have hd : P * matDeriv (transferMat γ φ₁ φ₂ L) 0 * P = matDeriv (transferMat γ φ₁' φ₂' L) 0 := by
    rw [← matDeriv_conj_const P (transferMat γ φ₁ φ₂ L) P 0
      (fun σ τ ↦ differentiable_transferMat_entry γ φ₁ φ₂ L σ τ 0)]; congr 1; funext u; exact hT u
  rw [hamMat_def, hamMat_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP]
  congr 2; rw [← matrix_conj_inv hP (hT 0), ← hd]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P P, hP, Matrix.one_mul]

private theorem commute_of_conj_inv {n : Type*} [Fintype n] [DecidableEq n] {A P : Matrix n n ℂ}
    (hP : P * P = 1) (h : P * A * P = A) : Commute A P := by
  rw [Commute, SemiconjBy]; nth_rw 1 [← h]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hP, Matrix.mul_one]

theorem hamMat_z2_conj (γ φ₁ φ₂ : ℂ) (L : ℕ) :
    tensorPow L uMat * hamMat γ φ₁ φ₂ L * tensorPow L uMat = hamMat γ φ₁ φ₂ L :=
  hamMat_symm_conj γ φ₁ φ₂ φ₁ φ₂ L (by rw [← tensorPow_mul, uMat_sq, tensorPow_one])
    (transferMat_z2 γ φ₁ φ₂ L)

theorem hamMat_commute_z2 (γ φ₁ φ₂ : ℂ) (L : ℕ) : Commute (hamMat γ φ₁ φ₂ L) (tensorPow L uMat) :=
  commute_of_conj_inv (by rw [← tensorPow_mul, uMat_sq, tensorPow_one]) (hamMat_z2_conj γ φ₁ φ₂ L)

theorem hamMat_w_conj (γ φ₁ φ₂ : ℂ) (L : ℕ) :
    tensorPow L (wMat 0) * hamMat γ φ₁ φ₂ L * tensorPow L (wMat 0) = hamMat γ (-φ₂) (-φ₁) L :=
  hamMat_symm_conj γ φ₁ φ₂ (-φ₂) (-φ₁) L (by rw [← tensorPow_mul, wMat_sq, tensorPow_one])
    (transferMat_w_symm γ φ₁ φ₂ L)

theorem hamMat_commute_w (γ φ : ℂ) (L : ℕ) : Commute (hamMat γ φ (-φ) L) (tensorPow L (wMat 0)) :=
  commute_of_conj_inv (by rw [← tensorPow_mul, wMat_sq, tensorPow_one])
    (by simpa using hamMat_w_conj γ φ (-φ) L)

private theorem tensorPow_conj_chain (L : ℕ) {S M N : Matrix (Fin 6) (Fin 6) ℂ} (hS : S * S = 1)
    (hSM : S * M * S = N) :
    tensorPow L S * (∑ i : Fin L, siteOp L i M) * tensorPow L S = ∑ i : Fin L, siteOp L i N := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [tensorPow_conj_siteOp L i hS, hSM]

theorem uMat_chain_commute_h1 (L : ℕ) : Commute (tensorPow L uMat) (h1Chain L) :=
  (commute_of_conj_inv (by rw [← tensorPow_mul, uMat_sq, tensorPow_one]) <| by
    rw [h1Chain_def]; exact tensorPow_conj_chain L uMat_sq <| by
      rw [uMat_commute_h1.eq, Matrix.mul_assoc, uMat_sq, Matrix.mul_one]).symm

theorem uMat_chain_commute_h2 (L : ℕ) : Commute (tensorPow L uMat) (h2Chain L) :=
  (commute_of_conj_inv (by rw [← tensorPow_mul, uMat_sq, tensorPow_one]) <| by
    rw [h2Chain_def]; exact tensorPow_conj_chain L uMat_sq <| by
      rw [uMat_commute_h2.eq, Matrix.mul_assoc, uMat_sq, Matrix.mul_one]).symm

theorem wMat0_chain_conj_h1 (L : ℕ) :
    tensorPow L (wMat 0) * h1Chain L * tensorPow L (wMat 0) = -h2Chain L := by
  rw [h1Chain_def, h2Chain_def, tensorPow_conj_chain L (wMat_sq 0) wMat0_conj_h1]; simp [siteOp_neg]

theorem wMat0_chain_conj_h2 (L : ℕ) :
    tensorPow L (wMat 0) * h2Chain L * tensorPow L (wMat 0) = -h1Chain L := by
  rw [h2Chain_def, h1Chain_def, tensorPow_conj_chain L (wMat_sq 0) wMat0_conj_h2]; simp [siteOp_neg]

private theorem parityOp_commute_tensorPow (L : ℕ) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    Commute (parityOp L) (tensorPow L M) := by
  refine (commute_of_conj_inv (parityOp_sq L) ?_).symm
  ext σ τ; simp only [Matrix.mul_apply, parityOp_apply, tensorPow_apply]
  rw [Finset.sum_eq_single (τ ∘ Fin.rev) (fun _ _ hne ↦ by simp [hne]) (by simp),
    Finset.sum_eq_single (σ ∘ Fin.rev) (fun η _ hne ↦ by
      simp [show σ ≠ η ∘ Fin.rev from fun h ↦ hne (by ext k; simp [h])]) (by simp),
    ite_eq_left_iff.mpr fun hn ↦ absurd (by ext k; simp : σ = (σ ∘ Fin.rev) ∘ Fin.rev) hn]
  simp only [↓reduceIte, mul_one, one_mul, Function.comp_apply]
  exact Fintype.prod_equiv Fin.revPerm _ (fun i ↦ M (σ i) (τ i)) fun _ ↦ rfl

theorem cpOp_sq (γ : ℂ) (L : ℕ) : (tensorPow L (vMat γ) * parityOp L) ^ 2 = 1 := by
  rw [sq, Matrix.mul_assoc, ← Matrix.mul_assoc (parityOp L), (parityOp_commute_tensorPow L _).eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc (tensorPow L _), ← tensorPow_mul, vMat_sq, tensorPow_one,
    Matrix.one_mul, parityOp_sq]

private theorem cpOp_conj_chain (γ : ℂ) (L : ℕ) (M : Matrix (Fin 6) (Fin 6) ℂ)
    (hV : vMat γ * M * vMat γ = -M) :
    tensorPow L (vMat γ) * parityOp L * (∑ i : Fin L, siteOp L i M) *
      parityOp L * tensorPow L (vMat γ) = -(∑ i : Fin L, siteOp L i M) := by
  have hp : parityOp L * (∑ i : Fin L, siteOp L i M) * parityOp L = ∑ i : Fin L, siteOp L i M := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Fintype.sum_equiv Fin.revPerm _ (fun i ↦ siteOp L i M) fun i ↦ parityOp_conj_siteOp L i M
  rw [Matrix.mul_assoc (tensorPow L _) (parityOp L),
    Matrix.mul_assoc (tensorPow L _) (parityOp L * _), hp, tensorPow_conj_chain L (vMat_sq γ) hV]
  simp [siteOp_neg]

theorem cpOp_conj_h1 (γ : ℂ) (L : ℕ) :
    tensorPow L (vMat γ) * parityOp L * h1Chain L * parityOp L * tensorPow L (vMat γ) =
      -h1Chain L := by
  rw [h1Chain_def]; exact cpOp_conj_chain γ L h1Mat (vMat_conj_h1 γ)

theorem cpOp_conj_h2 (γ : ℂ) (L : ℕ) :
    tensorPow L (vMat γ) * parityOp L * h2Chain L * parityOp L * tensorPow L (vMat γ) =
      -h2Chain L := by
  rw [h2Chain_def]; exact cpOp_conj_chain γ L h2Mat (vMat_conj_h2 γ)

theorem twoSiteHam_v_symm (γ : ℂ) :
    (vMat γ ⊗ₖ vMat γ) * twoSiteHam γ * (vMat γ ⊗ₖ vMat γ) = swap21 (twoSiteHam γ) := by
  have hr : ∀ u : ℂ, (vMat γ ⊗ₖ vMat γ) * rMat γ u * (vMat γ ⊗ₖ vMat γ) = swap21 (rMat γ u) := by
    intro u
    have h := congrArg (fun X ↦ ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ) * X *
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ)) (rMat_vProp γ u)
    have hL1 : ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ) *
        (vMat γ ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ)) = vMat γ ⊗ₖ vMat γ := by
      rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]
    have hL2 : (vMat γ ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ)) *
        ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ) = vMat γ ⊗ₖ vMat γ := by
      rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
    have hR : ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ) *
        ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, one_mul, vMat_sq, Matrix.one_kronecker_one]
    have hL' : ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ) *
        ((vMat γ ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ)) * rMat γ u *
          (vMat γ ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ))) *
        ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ) =
        (vMat γ ⊗ₖ vMat γ) * rMat γ u * (vMat γ ⊗ₖ vMat γ) := by
      calc _ = (((1 ⊗ₖ vMat γ) * (vMat γ ⊗ₖ 1)) * rMat γ u) * ((vMat γ ⊗ₖ 1) * (1 ⊗ₖ vMat γ)) := by
            simp only [Matrix.mul_assoc]
        _ = (vMat γ ⊗ₖ vMat γ) * rMat γ u * (vMat γ ⊗ₖ vMat γ) := by rw [hL1, hL2]
    have hR' : ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ) *
        (((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ) * swap21 (rMat γ u) *
          ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ)) *
        ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ vMat γ) = swap21 (rMat γ u) := by
      calc _ = (((1 ⊗ₖ vMat γ) * (1 ⊗ₖ vMat γ)) * swap21 (rMat γ u)) *
              ((1 ⊗ₖ vMat γ) * (1 ⊗ₖ vMat γ)) := by simp only [Matrix.mul_assoc]
        _ = swap21 (rMat γ u) := by rw [hR, Matrix.one_mul, Matrix.mul_one]
    exact hL'.symm.trans (h.trans hR')
  have hd : (vMat γ ⊗ₖ vMat γ) * matDeriv (rMat γ) 0 * (vMat γ ⊗ₖ vMat γ) =
      swap21 (matDeriv (rMat γ) 0) := by
    rw [← matDeriv_conj_const (vMat γ ⊗ₖ vMat γ) (rMat γ) (vMat γ ⊗ₖ vMat γ) 0
      (fun p q ↦ differentiable_rMat_entry γ p q 0)]; ext ⟨a, b⟩ ⟨c, d⟩; simp [hr]
  have hperm : (vMat γ ⊗ₖ vMat γ) * permMat (Fin 6) ℂ =
      permMat (Fin 6) ℂ * (vMat γ ⊗ₖ vMat γ) := by
    have h := swap21_eq_conj_permMat (vMat γ ⊗ₖ vMat γ); rw [swap21_kronecker] at h
    nth_rw 1 [h]; rw [Matrix.mul_assoc, permMat_sq, Matrix.mul_one]
  rw [twoSiteHam_def, ← Matrix.mul_assoc, hperm, Matrix.mul_assoc (permMat _ _),
    Matrix.mul_assoc (permMat _ _), hd, swap21_eq_conj_permMat, swap21_eq_conj_permMat]
  simp only [Matrix.mul_assoc]

theorem twoSiteHam_commute_kMat (γ φ₁ φ₂ : ℂ) :
    Commute (twoSiteHam γ) (kMat φ₁ φ₂ ⊗ₖ kMat φ₁ φ₂) := by
  have hd : Commute (matDeriv (rMat γ) 0) (kMat φ₁ φ₂ ⊗ₖ kMat φ₁ φ₂) := by
    have hdiff : ∀ p q, DifferentiableAt ℂ (fun w ↦ rMat γ w p q) 0 :=
      fun p q ↦ differentiable_rMat_entry γ p q 0
    rw [Commute, SemiconjBy, ← matDeriv_mul_const _ _ 0 hdiff, ← matDeriv_const_mul _ _ 0 hdiff]
    congr 1; funext u; exact (rMat_commute_kMat_kronecker γ u φ₁ φ₂).eq
  have hp : Commute (permMat (Fin 6) ℂ) (kMat φ₁ φ₂ ⊗ₖ kMat φ₁ φ₂) := by
    have h := swap21_eq_conj_permMat (kMat φ₁ φ₂ ⊗ₖ kMat φ₁ φ₂); rw [swap21_kronecker] at h
    rw [Commute, SemiconjBy]; nth_rw 1 [h]
    simp only [← Matrix.mul_assoc, permMat_sq, Matrix.one_mul]
  exact hp.mul_left hd

private theorem conj3_sq {n : Type*} [Fintype n] [DecidableEq n] {P A B C : Matrix n n ℂ}
    (hP : P * P = 1) : (P * A * P) * (P * B * P) * (P * C * P) = P * (A * B * C) * P := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P P, hP, Matrix.one_mul, ← Matrix.mul_assoc P P, hP, Matrix.one_mul]

theorem hamMat_commute_cp (γ φ₁ φ₂ : ℂ) {L : ℕ} (hL : 2 ≤ L) (hxi : xi γ 0 ≠ 0) :
    Commute (hamMat γ φ₁ φ₂ L) (tensorPow L (vMat γ) * parityOp L) := by
  let V := tensorPow L (vMat γ); let P := parityOp L; let CP := V * P
  have hV2 : V * V = 1 := by rw [← tensorPow_mul, vMat_sq, tensorPow_one]
  have hbulk : V * (P * (∑ i : Fin (L - 1),
      pairSiteOp L ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (twoSiteHam γ)) * P) * V =
      ∑ i : Fin (L - 1), pairSiteOp L ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (twoSiteHam γ) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    have hr1 : Fin.rev (⟨i.val, by omega⟩ : Fin L) = ⟨(Fin.rev i).val + 1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    have hr2 : Fin.rev (⟨i.val + 1, by omega⟩ : Fin L) = ⟨(Fin.rev i).val, by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    have hne : (⟨(Fin.rev i).val + 1, by omega⟩ : Fin L) ≠ ⟨(Fin.rev i).val, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this
    rw [parityOp_conj_pairSiteOp, hr1, hr2, tensorPow_conj_pairSiteOp L hne (vMat_sq γ),
      twoSiteHam_v_symm, ← pairSiteOp_swap21]; rfl
  let i₀ : Fin L := ⟨0, by omega⟩; let iL : Fin L := ⟨L - 1, by omega⟩
  have hi0L : i₀ ≠ iL := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, iL] at this; omega
  let K := kMat φ₁ φ₂; let Kinv := kMat (-φ₁) (-φ₂)
  have hVK : V * siteOp L i₀ Kinv * V = siteOp L i₀ K := by
    rw [tensorPow_conj_siteOp L i₀ (vMat_sq γ), vMat_mul_kMat, neg_neg, neg_neg, Matrix.mul_assoc,
      vMat_sq, Matrix.mul_one]
  have hVK' : V * siteOp L i₀ K * V = siteOp L i₀ Kinv := by
    rw [tensorPow_conj_siteOp L i₀ (vMat_sq γ), vMat_mul_kMat, Matrix.mul_assoc, vMat_sq,
      Matrix.mul_one]
  have hcommK : pairSiteOp L iL i₀ (twoSiteHam γ) * (siteOp L iL K * siteOp L i₀ K) =
      siteOp L iL K * siteOp L i₀ K * pairSiteOp L iL i₀ (twoSiteHam γ) :=
    (commute_pairSiteOp_siteOp_mul L hi0L.symm (twoSiteHam_commute_kMat γ φ₁ φ₂)).eq
  have hbd : V * (P * (siteOp L iL Kinv * pairSiteOp L iL i₀ (twoSiteHam γ) *
      siteOp L iL K) * P) * V =
      siteOp L iL Kinv * pairSiteOp L iL i₀ (twoSiteHam γ) * siteOp L iL K := by
    have hrL : Fin.rev iL = i₀ := Fin.ext (by dsimp [iL, i₀]; omega)
    have hr0 : Fin.rev i₀ = iL := Fin.ext (by dsimp [iL, i₀])
    rw [← conj3_sq (parityOp_sq L), parityOp_conj_siteOp, parityOp_conj_pairSiteOp,
      parityOp_conj_siteOp, hrL, hr0, ← conj3_sq hV2, hVK, hVK',
      tensorPow_conj_pairSiteOp L hi0L (vMat_sq γ), twoSiteHam_v_symm, ← pairSiteOp_swap21]
    have hKKinv : siteOp L i₀ K * siteOp L i₀ Kinv = 1 := by rw [← siteOp_mul, kMat_inv, siteOp_one]
    have hKinvK : siteOp L iL Kinv * siteOp L iL K = 1 := by
      rw [← siteOp_mul, kMat_mul, neg_add_cancel, neg_add_cancel, kMat_zero, siteOp_one]
    calc siteOp L i₀ K * pairSiteOp L iL i₀ (twoSiteHam γ) * siteOp L i₀ Kinv
        = siteOp L iL Kinv * ((siteOp L iL K * siteOp L i₀ K) *
            pairSiteOp L iL i₀ (twoSiteHam γ)) * siteOp L i₀ Kinv := by
          nth_rw 1 [← Matrix.one_mul (siteOp L i₀ K), ← hKinvK]; simp only [Matrix.mul_assoc]
      _ = siteOp L iL Kinv * pairSiteOp L iL i₀ (twoSiteHam γ) * siteOp L iL K := by
          rw [← hcommK]; simp only [Matrix.mul_assoc, hKKinv, Matrix.mul_one]
  have hconj_cp : ∀ X : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ,
      CP * X * (P * V) = V * (P * X * P) * V := fun X ↦ by simp only [CP, Matrix.mul_assoc]
  have hsum : CP * hamExplicitSum γ φ₁ φ₂ L * (P * V) = hamExplicitSum γ φ₁ φ₂ L := by
    rw [hamExplicitSum_def]; simp only [hL, ↓reduceDIte, Matrix.mul_add, Matrix.add_mul]
    rw [hconj_cp, hconj_cp, hbulk, hbd]
  have hcp : Commute (hamExplicitSum γ φ₁ φ₂ L) CP := by
    have hcp2 : (P * V) * CP = 1 := by
      simp only [CP, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V V, hV2, Matrix.one_mul, parityOp_sq]
    rw [Commute, SemiconjBy]; nth_rw 1 [← hsum]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hcp2, Matrix.mul_one]
  rw [hamMat_eq_explicit γ φ₁ φ₂ hL hxi, Commute, SemiconjBy, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hcp.eq]

private theorem charge_flip_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {S A B : Matrix n n ℂ} {v : n → ℂ} {c : ℂ} (hv : v ≠ 0) (hS2 : S * S = 1)
    (hA : S * A * S = -B) (hB : B *ᵥ v = c • v) : S *ᵥ v ≠ 0 ∧ A *ᵥ (S *ᵥ v) = (-c) • (S *ᵥ v) := by
  refine ⟨fun h0 ↦ hv ?_, ?_⟩
  · rw [← Matrix.one_mulVec v, ← hS2, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  · have hc : A * S = -S * B := by
      rw [← Matrix.one_mul A, ← hS2]
      simp only [Matrix.mul_assoc, hA, Matrix.mul_neg, Matrix.neg_mul]
    rw [Matrix.mulVec_mulVec, hc, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hB,
      Matrix.mulVec_smul, neg_smul]

theorem hamMat_w_sector_degeneracy (γ φ : ℂ) (L : ℕ) (v : (Fin L → Fin 6) → ℂ) (hv : v ≠ 0)
    (h₁ h₂ E : ℂ) (hh1 : h1Chain L *ᵥ v = h₁ • v) (hh2 : h2Chain L *ᵥ v = h₂ • v)
    (hH : hamMat γ φ (-φ) L *ᵥ v = E • v) : let v' := tensorPow L (wMat 0) *ᵥ v
    v' ≠ 0 ∧ h1Chain L *ᵥ v' = (-h₂) • v' ∧ h2Chain L *ᵥ v' = (-h₁) • v' ∧
      hamMat γ φ (-φ) L *ᵥ v' = E • v' := by
  have hW2 : tensorPow L (wMat 0) * tensorPow L (wMat 0) = 1 := by
    rw [← tensorPow_mul, wMat_sq, tensorPow_one]
  have r1 := charge_flip_eigenvector hv hW2 (wMat0_chain_conj_h1 L) hh2
  have r2 := charge_flip_eigenvector hv hW2 (wMat0_chain_conj_h2 L) hh1
  exact ⟨r1.1, r1.2, r2.2, by
    rw [Matrix.mulVec_mulVec, (hamMat_commute_w γ φ L).eq, ← Matrix.mulVec_mulVec, hH,
      Matrix.mulVec_smul]⟩

theorem hamMat_cp_sector_degeneracy (γ φ₁ φ₂ : ℂ) {L : ℕ} (hL : 2 ≤ L) (hxi : xi γ 0 ≠ 0)
    (v : (Fin L → Fin 6) → ℂ) (hv : v ≠ 0) (h₁ h₂ E : ℂ)
    (hh1 : h1Chain L *ᵥ v = h₁ • v) (hh2 : h2Chain L *ᵥ v = h₂ • v)
    (hH : hamMat γ φ₁ φ₂ L *ᵥ v = E • v) : let v' := (tensorPow L (vMat γ) * parityOp L) *ᵥ v
    v' ≠ 0 ∧ h1Chain L *ᵥ v' = (-h₁) • v' ∧ h2Chain L *ᵥ v' = (-h₂) • v' ∧
      hamMat γ φ₁ φ₂ L *ᵥ v' = E • v' := by
  let CP := tensorPow L (vMat γ) * parityOp L
  have hCP2 : CP * CP = 1 := by simpa [sq] using cpOp_sq γ L
  have hCP_eq : parityOp L * tensorPow L (vMat γ) = CP :=
    (parityOp_commute_tensorPow L (vMat γ)).eq
  have h1 : CP * h1Chain L * CP = -h1Chain L := by
    have h := cpOp_conj_h1 γ L
    rwa [Matrix.mul_assoc (tensorPow L _ * parityOp L * h1Chain L), hCP_eq] at h
  have h2 : CP * h2Chain L * CP = -h2Chain L := by
    have h := cpOp_conj_h2 γ L
    rwa [Matrix.mul_assoc (tensorPow L _ * parityOp L * h2Chain L), hCP_eq] at h
  have r1 := charge_flip_eigenvector hv hCP2 h1 hh1
  have r2 := charge_flip_eigenvector hv hCP2 h2 hh2
  exact ⟨r1.1, r1.2, r2.2, by
    rw [Matrix.mulVec_mulVec, (hamMat_commute_cp γ φ₁ φ₂ hL hxi).eq, ← Matrix.mulVec_mulVec, hH,
      Matrix.mulVec_smul]⟩

theorem hamMat_sector_degeneracies (γ φ : ℂ) {L : ℕ} (hL : 2 ≤ L) (hxi : xi γ 0 ≠ 0)
    (v : (Fin L → Fin 6) → ℂ) (hv : v ≠ 0) (h₁ h₂ E : ℂ)
    (hh1 : h1Chain L *ᵥ v = h₁ • v) (hh2 : h2Chain L *ᵥ v = h₂ • v)
    (hH : hamMat γ φ (-φ) L *ᵥ v = E • v) :
    (let vW := tensorPow L (wMat 0) *ᵥ v;
      vW ≠ 0 ∧ h1Chain L *ᵥ vW = (-h₂) • vW ∧ h2Chain L *ᵥ vW = (-h₁) • vW ∧
        hamMat γ φ (-φ) L *ᵥ vW = E • vW) ∧
    (let vCP := (tensorPow L (vMat γ) * parityOp L) *ᵥ v;
      vCP ≠ 0 ∧ h1Chain L *ᵥ vCP = (-h₁) • vCP ∧ h2Chain L *ᵥ vCP = (-h₂) • vCP ∧
        hamMat γ φ (-φ) L *ᵥ vCP = E • vCP) :=
  ⟨hamMat_w_sector_degeneracy γ φ L v hv h₁ h₂ E hh1 hh2 hH,
    hamMat_cp_sector_degeneracy γ φ (-φ) hL hxi v hv h₁ h₂ E hh1 hh2 hH⟩

/-- Composing $W(0)^{\otimes L}$ and $CP = V^{\otimes L}\Pi$ maps an eigenstate in sector
`(h₁, h₂)` at twists `(φ₁, φ₂)` to an eigenstate of the same energy in sector `(h₂, h₁)` at
twists `(-φ₂, -φ₁)` (in particular preserving `hamMat γ φ (-φ) L`). -/
theorem hamMat_w_cp_sector_swap (γ φ₁ φ₂ : ℂ) {L : ℕ} (hL : 2 ≤ L) (hxi : xi γ 0 ≠ 0)
    (v : (Fin L → Fin 6) → ℂ) (hv : v ≠ 0) (h₁ h₂ E : ℂ)
    (hh1 : h1Chain L *ᵥ v = h₁ • v) (hh2 : h2Chain L *ᵥ v = h₂ • v)
    (hH : hamMat γ φ₁ φ₂ L *ᵥ v = E • v) :
    let v' := (tensorPow L (vMat γ) * parityOp L) *ᵥ (tensorPow L (wMat 0) *ᵥ v);
    v' ≠ 0 ∧ h1Chain L *ᵥ v' = h₂ • v' ∧ h2Chain L *ᵥ v' = h₁ • v' ∧
      hamMat γ (-φ₂) (-φ₁) L *ᵥ v' = E • v' := by
  have hW2 : tensorPow L (wMat 0) * tensorPow L (wMat 0) = 1 := by
    rw [← tensorPow_mul, wMat_sq, tensorPow_one]
  have r1 := charge_flip_eigenvector hv hW2 (wMat0_chain_conj_h1 L) hh2
  have r2 := charge_flip_eigenvector hv hW2 (wMat0_chain_conj_h2 L) hh1
  have hHW : hamMat γ (-φ₂) (-φ₁) L *ᵥ (tensorPow L (wMat 0) *ᵥ v) =
      E • (tensorPow L (wMat 0) *ᵥ v) := by
    have hcomm : hamMat γ (-φ₂) (-φ₁) L * tensorPow L (wMat 0) =
        tensorPow L (wMat 0) * hamMat γ φ₁ φ₂ L := by
      rw [← hamMat_w_conj γ φ₁ φ₂ L, Matrix.mul_assoc, hW2, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hH, Matrix.mulVec_smul]
  have hcp := hamMat_cp_sector_degeneracy γ (-φ₂) (-φ₁) hL hxi _ r1.1 (-h₂) (-h₁) E r1.2 r2.2 hHW
  simpa only [neg_neg] using hcp

/-! ### Eigenvalue log-derivative, `L = 1` vacuum, and conformal spin -/

theorem hamMat_mulVec_of_transferMat_eigenvec (γ φ₁ φ₂ : ℂ) {L : ℕ} (hL : 1 ≤ L)
    (hxi : xi γ 0 ≠ 0) (Λ : ℂ → ℂ) (v : (Fin L → Fin 6) → ℂ) (hdiff : DifferentiableAt ℂ Λ 0)
    (hΛ0 : Λ 0 ≠ 0)
    (heig : ∀ᶠ u in 𝓝 (0 : ℂ), transferMat γ φ₁ φ₂ L u *ᵥ v = Λ u • v) :
    hamMat γ φ₁ φ₂ L *ᵥ v = (Complex.sinh (2 * Complex.I * γ) * (deriv Λ 0 / Λ 0) + (L : ℂ) *
      Complex.sinh (2 * Complex.I * γ) * (Complex.cosh (2 * Complex.I * γ) /
        Complex.sinh (2 * Complex.I * γ) +
          Complex.cosh (4 * Complex.I * γ) / Complex.sinh (4 * Complex.I * γ))) • v := by
  have heq_fn (σ : Fin L → Fin 6) :
      (fun w ↦ (transferMat γ φ₁ φ₂ L w *ᵥ v) σ) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ Λ w * v σ := by
    filter_upwards [heig] with w hw
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hw σ
  have hd : matDeriv (transferMat γ φ₁ φ₂ L) 0 *ᵥ v = deriv Λ 0 • v := by
    rw [matDeriv_mulVec _ _ 0 (fun σ τ ↦ differentiable_transferMat_entry γ φ₁ φ₂ L σ τ 0)]
    ext σ; rw [(heq_fn σ).deriv_eq, (hdiff.hasDerivAt.mul_const (v σ)).deriv]; rfl
  have hinv : (transferMat γ φ₁ φ₂ L 0)⁻¹ *ᵥ v = (Λ 0)⁻¹ • v := by
    have h1 := congrArg ((transferMat γ φ₁ φ₂ L 0)⁻¹ *ᵥ ·) heig.self_of_nhds
    rw [Matrix.mulVec_mulVec, inv_mul_transferMat_zero γ φ₁ φ₂ L hL hxi, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
    simpa [smul_smul, inv_mul_cancel₀ hΛ0] using (congrArg ((Λ 0)⁻¹ • ·) h1).symm
  rw [hamMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul, hinv, smul_smul, smul_smul, add_smul, mul_assoc,
    ← div_eq_mul_inv]

private theorem diag0Shape_eq_four_sinh (w α β : ℂ) :
    diag0Shape w α β =
      4 * Complex.sinh (w - (α + β) / 2) * Complex.sinh (w - (α - β) / 2) := by
  have hs : 4 * Complex.sinh (w - (α + β) / 2) * Complex.sinh (w - (α - β) / 2) =
      (Complex.exp (w - (α + β) / 2) - Complex.exp (-(w - (α + β) / 2))) *
        (Complex.exp (w - (α - β) / 2) - Complex.exp (-(w - (α - β) / 2))) := by
    rw [Complex.sinh, Complex.sinh]; ring
  rw [hs, mul_sub, sub_mul, sub_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, diag0Shape]
  rw [show (w - (α + β) / 2) + (w - (α - β) / 2) = 2 * w - α by ring,
    show -(w - (α + β) / 2) + (w - (α - β) / 2) = β by ring,
    show (w - (α + β) / 2) + -(w - (α - β) / 2) = -β by ring,
    show -(w - (α + β) / 2) + -(w - (α - β) / 2) = -2 * w + α by ring]; ring

private theorem transferMat_L1_vacuum_mulVec (γ u : ℂ) :
    transferMat γ 0 0 1 u *ᵥ Pi.single (fun _ : Fin 1 ↦ (0 : Fin 6)) (1 : ℂ) =
      (∑ a : Fin 6, rMat γ u (a, 0) (a, 0)) •
        Pi.single (fun _ : Fin 1 ↦ (0 : Fin 6)) (1 : ℂ) := by
  let σ₀ : Fin 1 → Fin 6 := fun _ ↦ 0
  have hzero_off : ∀ (a b : Fin 6), b ≠ 0 → rMat γ u (a, b) (a, 0) = 0 := fun a b hb ↦ by
    have hc := congrFun (congrFun (rMat_commute_h1 γ u).eq (a, b)) (a, 0)
    have hd : (h1Mat ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ) + (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ h1Mat) =
        Matrix.diagonal (fun p : Fin 6 × Fin 6 ↦ h1Weight p.1 + h1Weight p.2) := by
      ext ⟨x, y⟩ ⟨z, w⟩; simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, h1Mat_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]; split_ifs <;> simp_all
    rw [hd, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
    have hw : h1Weight b - h1Weight 0 ≠ 0 := by fin_cases b <;> simp at hb ⊢; norm_num
    exact mul_left_cancel₀ hw (by linear_combination -hc)
  ext σ; simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single σ₀ (fun τ _ hτ ↦
      mul_eq_zero_of_right _ (by simp [hτ, σ₀])) (by simp)]
  have hmon : ∀ a : Fin 6, monodromy γ 1 u (a, σ) (a, σ₀) = rMat γ u (a, σ 0) (a, 0) :=
    fun a ↦ by simp [monodromy_def, auxSiteOp_apply, Fin.forall_fin_one, σ₀]
  simp only [transferMat_apply, kMat_zero, Matrix.one_apply, ↓reduceIte, one_mul, hmon,
    Pi.smul_apply, smul_eq_mul, σ₀]
  by_cases hσ : σ = σ₀
  · subst hσ; simp [σ₀]
  · have hs0 : σ 0 ≠ 0 := fun h0 ↦ hσ (funext fun i ↦ by fin_cases i; exact h0)
    have hp : (Pi.single (fun _ : Fin 1 ↦ (0 : Fin 6)) (1 : ℂ) : (Fin 1 → Fin 6) → ℂ) σ = 0 := by
      simp [hσ, σ₀]
    rw [Finset.sum_eq_zero fun a _ ↦ hzero_off a (σ 0) hs0, hp, mul_zero, zero_mul]

/-- Exact action of the $L=1$ transfer matrix and $U(1)$ charges on the pseudo-vacuum vector
`|0⟩ = e₀`. -/
theorem transferMat_L1_vacuum_eigenvector (γ u : ℂ) :
    let v₀ : (Fin 1 → Fin 6) → ℂ := Pi.single (fun _ : Fin 1 ↦ (0 : Fin 6)) (1 : ℂ);
    v₀ ≠ 0 ∧ h1Chain 1 *ᵥ v₀ = (1 : ℂ) • v₀ ∧ h2Chain 1 *ᵥ v₀ = (0 : ℂ) • v₀ ∧
      transferMat γ 0 0 1 u *ᵥ v₀ =
        (4 * Complex.sinh (u - 2 * Complex.I * γ) * Complex.sinh (u - 4 * Complex.I * γ) +
          4 * (4 * Complex.sinh (u - 4 * Complex.I * γ) * Complex.sinh u) +
          4 * Complex.sinh (u - 2 * Complex.I * γ) * Complex.sinh u) • v₀ := by
  intro v₀
  let σ₀ : Fin 1 → Fin 6 := fun _ ↦ 0
  have hv0 : v₀ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by
    have h1 := congrFun h0 σ₀
    dsimp only [v₀] at h1
    simp [σ₀] at h1)
  refine ⟨hv0, ?_, ?_, ?_⟩
  · ext σ; rw [h1Chain_eq_diagonal, Matrix.mulVec_diagonal]
    by_cases hσ : σ = σ₀
    · subst hσ; simp [σ₀]
    · have hp : v₀ σ = 0 := by dsimp only [v₀]; simp [hσ, σ₀]
      simp [hp]
  · ext σ; rw [h2Chain_eq_diagonal, Matrix.mulVec_diagonal]
    by_cases hσ : σ = σ₀
    · subst hσ; simp [σ₀]
    · have hp : v₀ σ = 0 := by dsimp only [v₀]; simp [hσ, σ₀]
      simp [hp]
  · refine (transferMat_L1_vacuum_mulVec γ u).trans (congrArg (· • _) ?_)
    rw [Fin.sum_univ_six]
    simp only [rMat_diag0_entry, Fin.isValue, Fin.reduceEq, ↓reduceIte, diag0Shape_eq_four_sinh]
    rw [show (6 * Complex.I * γ + 2 * Complex.I * γ) / 2 = 4 * Complex.I * γ by ring,
      show (6 * Complex.I * γ - 2 * Complex.I * γ) / 2 = 2 * Complex.I * γ by ring,
      show (2 * Complex.I * γ + 2 * Complex.I * γ) / 2 = 2 * Complex.I * γ by ring,
      show (2 * Complex.I * γ - 2 * Complex.I * γ) / 2 = 0 by ring,
      show (4 * Complex.I * γ + 4 * Complex.I * γ) / 2 = 4 * Complex.I * γ by ring,
      show (4 * Complex.I * γ - 4 * Complex.I * γ) / 2 = 0 by ring, sub_zero]
    ring

theorem hamMat_L1_vacuum_eigenvalue :
    hamMat (Real.pi / 6) 0 0 1 *ᵥ Pi.single (fun _ : Fin 1 ↦ (0 : Fin 6)) (1 : ℂ) =
      (-5 : ℂ) • Pi.single (fun _ : Fin 1 ↦ (0 : Fin 6)) (1 : ℂ) := by
  let γ : ℂ := Real.pi / 6; let σ₀ : Fin 1 → Fin 6 := fun _ ↦ 0
  let v₀ : (Fin 1 → Fin 6) → ℂ := Pi.single σ₀ (1 : ℂ)
  let Λ : ℂ → ℂ := fun u ↦ ∑ a : Fin 6, rMat γ u (a, 0) (a, 0)
  have heig : ∀ u : ℂ, transferMat γ 0 0 1 u *ᵥ v₀ = Λ u • v₀ :=
    transferMat_L1_vacuum_mulVec γ
  have hs2 : Complex.sinh (2 * Complex.I * γ) = Complex.I * (Real.sqrt 3 : ℂ) / 2 := by
    rw [show 2 * Complex.I * γ = ↑(Real.pi / 3) * Complex.I by dsimp [γ]; push_cast; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_three]; push_cast; ring
  have hc2 : Complex.cosh (2 * Complex.I * γ) = 1 / 2 := by
    rw [show 2 * Complex.I * γ = ↑(Real.pi / 3) * Complex.I by dsimp [γ]; push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_three]; push_cast; ring
  have hs4 : Complex.sinh (4 * Complex.I * γ) = Complex.I * (Real.sqrt 3 : ℂ) / 2 := by
    rw [show 4 * Complex.I * γ = ↑(2 * Real.pi / 3) * Complex.I by dsimp [γ]; push_cast; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by
        ring, Real.sin_pi_sub, Real.sin_pi_div_three]; push_cast; ring
  have hc4 : Complex.cosh (4 * Complex.I * γ) = -1 / 2 := by
    rw [show 4 * Complex.I * γ = ↑(2 * Real.pi / 3) * Complex.I by dsimp [γ]; push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by
        ring, Real.cos_pi_sub, Real.cos_pi_div_three]; push_cast; ring
  have hs6 : Complex.sinh (6 * Complex.I * γ) = 0 := by
    rw [show 6 * Complex.I * γ = ↑Real.pi * Complex.I by dsimp [γ]; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi]; simp
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hxi : xi γ 0 = -3 := by
    rw [xi_def, zero_add, zero_add, hs2, hs4]; ring_nf; rw [Complex.I_sq, hsq3]; norm_num
  have hΛ0 : Λ 0 = -3 := by
    dsimp only [Λ]; rw [Fin.sum_univ_six, rMat_regularity γ]; simp [hxi, permMat_apply]
  have hda : ∀ a : Fin 6, HasDerivAt (fun w ↦ rMat γ w (a, 0) (a, 0))
      (if a = 0 then -4 * Complex.sinh (6 * Complex.I * γ)
      else if a = 5 then -4 * Complex.sinh (2 * Complex.I * γ)
      else -4 * Complex.sinh (4 * Complex.I * γ)) 0 := fun a ↦ by
    rw [show (fun w ↦ rMat γ w (a, 0) (a, 0)) = _ from funext fun w ↦ rMat_diag0_entry γ w a]
    fin_cases a <;> exact hasDerivAt_diag0_shape _ _
  have hdΛ : HasDerivAt Λ (-10 * Complex.I * (Real.sqrt 3 : ℂ)) 0 := by
    refine (HasDerivAt.fun_sum fun a _ ↦ hda a).congr_deriv ?_
    simp only [Fin.sum_univ_six, Fin.isValue, Fin.reduceEq, ↓reduceIte, hs6, hs4, hs2]; ring
  have hmain := hamMat_mulVec_of_transferMat_eigenvec γ 0 0 le_rfl (by rw [hxi]; norm_num)
    Λ v₀ hdΛ.differentiableAt (by rw [hΛ0]; norm_num) (Filter.Eventually.of_forall heig)
  rw [hdΛ.deriv, hΛ0, hs2, hc2, hs4, hc4] at hmain; refine hmain.trans (congrArg (· • v₀) ?_)
  have hne_s3 : Complex.I * (Real.sqrt 3 : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr (by positivity))
  field_simp; ring_nf; rw [Complex.I_sq, hsq3]; norm_num

theorem shiftOp_pow_length_mulVec_of_charges (φ₁ φ₂ h₁ h₂ : ℂ) (L : ℕ) (v : (Fin L → Fin 6) → ℂ)
    (hh1 : h1Chain L *ᵥ v = (h₁ : ℂ) • v) (hh2 : h2Chain L *ᵥ v = (h₂ : ℂ) • v) :
    ((shiftOp φ₁ φ₂ L) ^ L) *ᵥ v = Complex.exp (2 * Real.pi * Complex.I *
      (h₁ * (φ₁ / (2 * Real.pi)) + h₂ * (φ₂ / (2 * Real.pi)))) • v := by
  rw [shiftOp_pow_length]; ext σ
  simp only [Matrix.mulVec, dotProduct, tensorPow_apply, kMat_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single σ (fun τ _ hτ ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hτ
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.symm]), zero_mul]) (by simp)]
  simp only [↓reduceIte, ← Complex.exp_sum]
  by_cases hv : v σ = 0
  · simp [hv]
  · have h1s : (∑ i : Fin L, h1Weight (σ i)) = h₁ := mul_right_cancel₀ hv <| by
      simpa [h1Chain_eq_diagonal, Matrix.mulVec_diagonal] using congrFun hh1 σ
    have h2s : (∑ i : Fin L, h2Weight (σ i)) = h₂ := mul_right_cancel₀ hv <| by
      simpa [h2Chain_eq_diagonal, Matrix.mulVec_diagonal] using congrFun hh2 σ
    congr 2; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1s, h2s]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero; field_simp

theorem conformalSpin_mod_one (φ₁ φ₂ h hbar h₁ h₂ : ℂ) {L : ℕ} (hL : 1 ≤ L)
    (v : (Fin L → Fin 6) → ℂ) (hv : v ≠ 0) (hshift : shiftOp φ₁ φ₂ L *ᵥ v =
      Complex.exp (2 * Real.pi * Complex.I / (L : ℂ) * (h - hbar)) • v)
    (hh1 : h1Chain L *ᵥ v = (h₁ : ℂ) • v) (hh2 : h2Chain L *ᵥ v = (h₂ : ℂ) • v) :
    ∃ k : ℤ, h - hbar = h₁ * (φ₁ / (2 * Real.pi)) + h₂ * (φ₂ / (2 * Real.pi)) + (k : ℂ) := by
  have hpow : ∀ k : ℕ, ((shiftOp φ₁ φ₂ L) ^ k) *ᵥ v =
      (Complex.exp (2 * Real.pi * Complex.I / (L : ℂ) * (h - hbar))) ^ k • v := fun k ↦ by
    induction k with | zero => simp [Matrix.one_mulVec] | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hshift, Matrix.mulVec_smul, ih, smul_smul, mul_comm,
        ← pow_succ]
  have hLnz : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq := (hpow L).symm.trans (shiftOp_pow_length_mulVec_of_charges φ₁ φ₂ h₁ h₂ L v hh1 hh2)
  rw [← Complex.exp_nat_mul, show (L : ℂ) * (2 * Real.pi * Complex.I / (L : ℂ) * (h - hbar)) =
      2 * Real.pi * Complex.I * (h - hbar) by field_simp] at heq
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hv
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp <| mul_right_cancel₀ hσ
    (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun heq σ)
  have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact ⟨k, mul_left_cancel₀ h2piI (by linear_combination hk)⟩

end Papers.arxiv_2307_11511
