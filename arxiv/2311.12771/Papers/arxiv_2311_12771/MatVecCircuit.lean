module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willie Aboumrad, Dominic Widdows,
   "Mod2VQLS: a Variational Quantum Algorithm for Solving Systems of Linear Equations Modulo 2",
   arXiv:2311.12771 (v1), https://arxiv.org/abs/2311.12771v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2311_12771.Gates

/-!
# Quantum Circuit for Matrix-Vector Multiplication Modulo 2

This module formalizes Section 3 of `arXiv:2311.12771v1` under
standard Lean axioms, constructing the $(n + m)$-qubit controlled-NOT circuit
$$\mathcal{A} = \prod_{j=1}^n \mathcal{A}_j, \qquad
\mathcal{A}_j = \prod_{i=1}^m \mathrm{CNOT}(j, n + i)^{a_{ij}}$$
implementing binary matrix-vector multiplication $x \mapsto Ax$ over $\mathbb{F}_2$, proving
arbitrary-order permutation invariance of both products, exact gate count $N = \mathrm{nnz}(A)$,
Theorem 1, the worked $2 \times 3$ circuit of Example 1
(`\label{ex:linear_system}`, Figure 3), and the nonlinear $R_X$-CNOT angle-combining adder circuit
of Figure 4.

## Main declarations

- `Papers.arxiv_2311_12771.matVecCnot`: elementary $\mathrm{CNOT}(j, n + i)$ gate connecting
  control qubit $j \in \mathrm{Fin}\,n$ to target ancilla qubit $n + i \in \mathrm{Fin}\,(n + m)$.
- `Papers.arxiv_2311_12771.matVecColCircuit`, `Papers.arxiv_2311_12771.matVecCircuit`:
  column sub-circuit $\mathcal{A}_j$ and full matrix-vector circuit $\mathcal{A}$ (Relation (2)).
- `Papers.arxiv_2311_12771.matVecColCircuit_perm`,
  `Papers.arxiv_2311_12771.matVecCircuit_perm`: invariance of the inner and outer circuit
  compositions under arbitrary gate orderings (`List.Perm`).
- `Papers.arxiv_2311_12771.nnzF2`, `Papers.arxiv_2311_12771.matVecGateCount`,
  `Papers.arxiv_2311_12771.matVecGateCount_eq_nnz`: exact CNOT gate count $N = \mathrm{nnz}(A)$.
- `Papers.arxiv_2311_12771.matVecCircuit_ket_zero`: Theorem 1,
  $\mathcal{A}(|x\rangle|0\rangle) = |x\rangle|Ax\rangle$.
- `Papers.arxiv_2311_12771.exampleMatrix`,
  `Papers.arxiv_2311_12771.exampleMatrix_circuit_action`: Example 1.
- `Papers.arxiv_2311_12771.rxOp`, `Papers.arxiv_2311_12771.adderCircuitState`,
  `Papers.arxiv_2311_12771.adderCircuit_prob_one`: 3-qubit nonlinear angle-combining circuit of
  Figure 4.

## Source correspondence

- `linear_systems_mod_2.tex`, Section 3, Relation (2), Theorem 1, Example 1
  (`\label{ex:linear_system}`, Figure 3
  `\label{fig:mat_vec_prod_qc}`), and Figure 4 (`arXiv:2311.12771v1`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2311_12771

open QuantumInformation

/-! ### 1. Elementary register-to-register CNOT gates and commutativity -/

section RegisterCnot

/-- Control qubit `Fin.castAdd m j` and target qubit `Fin.natAdd n i` are always distinct. -/
lemma matVecCnotIndex {n m : ℕ} (j : Fin n) (i : Fin m) :
    Fin.castAdd m j ≠ Fin.natAdd n i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Elementary CNOT gate $\mathrm{CNOT}(j, n + i)$ on `QubitSpace (n + m)` controlled by input
qubit $j \in \mathrm{Fin}\,n$ and targeting ancilla qubit $n + i \in \mathrm{Fin}\,(n + m)$. -/
def matVecCnot {n m : ℕ} (j : Fin n) (i : Fin m) :
    QubitSpace (n + m) →ₗ[ℂ] QubitSpace (n + m) :=
  cnotOp (matVecCnotIndex j i)

lemma matVecCnot_def {n m : ℕ} (j : Fin n) (i : Fin m) :
    matVecCnot j i = cnotOp (matVecCnotIndex j i) := by rfl

@[simp]
lemma matVecCnot_apply {n m : ℕ} (j : Fin n) (i : Fin m)
    (ψ : QubitSpace (n + m)) (w : Fin (n + m) → Bool) :
    (matVecCnot j i ψ).ofLp w =
      ψ.ofLp (cnotPerm (Fin.castAdd m j) (Fin.natAdd n i) w) := by
  rw [matVecCnot_def, cnotOp_apply]

/-- Action of $\mathrm{CNOT}(j, n + i)$ on a concatenated basis state $|x\rangle|y\rangle$:
$\mathrm{CNOT}(j, n + i)|x\rangle|y\rangle = |x\rangle|y + x_j e_i\rangle$. -/
theorem matVecCnot_ketAppend {n m : ℕ} (j : Fin n) (i : Fin m)
    (x : Fin n → ZMod 2) (y : Fin m → ZMod 2) :
    matVecCnot j i (ketAppend x y) = ketAppend x (y + x j • Pi.single i 1) := by
  ext w
  rw [matVecCnot_apply, ketAppend_apply, ketAppend_apply]
  congr 1
  rw [propext ((cnotPerm_involutive (matVecCnotIndex j i)).eq_iff)]
  suffices h :
      cnotPerm (Fin.castAdd m j) (Fin.natAdd n i) (appendBits (vecToBits x) (vecToBits y)) =
        appendBits (vecToBits x) (vecToBits (y + x j • Pi.single i 1)) by
    simp only [h]
  ext k
  refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) k
  · have hne : Fin.castAdd m r ≠ Fin.natAdd n i := matVecCnotIndex r i
    rw [cnotPerm_apply_of_ne _ _ _ hne]
    simp
  · by_cases hsi : s = i
    · subst hsi
      rw [cnotPerm_apply_target]
      simp only [appendBits_castAdd, appendBits_natAdd, vecToBits_apply, Pi.add_apply,
        Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, zmodToBool_add]
      exact Bool.xor_comm _ _
    · have hne : Fin.natAdd n s ≠ Fin.natAdd n i := fun h ↦ hsi <| Fin.ext <| by
        have hv := congrArg Fin.val h; simp at hv; omega
      rw [cnotPerm_apply_of_ne _ _ _ hne]
      simp [hsi]

/-- Any two gates $\mathrm{CNOT}(j_1, n + i_1)$ and $\mathrm{CNOT}(j_2, n + i_2)$ commute because
the control indices $\{0,\dots,n-1\}$ and target indices $\{n,\dots,n+m-1\}$ are disjoint. -/
theorem matVecCnot_comm {n m : ℕ} (j₁ j₂ : Fin n) (i₁ i₂ : Fin m) :
    matVecCnot j₁ i₁ ∘ₗ matVecCnot j₂ i₂ = matVecCnot j₂ i₂ ∘ₗ matVecCnot j₁ i₁ := by
  ext ψ w
  simp only [LinearMap.comp_apply, matVecCnot_apply]
  refine congrArg ψ.ofLp ?_
  have hc1 : cnotPerm (Fin.castAdd m j₁) (Fin.natAdd n i₁) w (Fin.castAdd m j₂) =
      w (Fin.castAdd m j₂) :=
    cnotPerm_apply_of_ne _ _ w (matVecCnotIndex j₂ i₁)
  have hc2 : cnotPerm (Fin.castAdd m j₂) (Fin.natAdd n i₂) w (Fin.castAdd m j₁) =
      w (Fin.castAdd m j₁) :=
    cnotPerm_apply_of_ne _ _ w (matVecCnotIndex j₁ i₂)
  ext k
  by_cases hk1 : k = Fin.natAdd n i₁
  · subst hk1
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [cnotPerm_apply_target, hc1, hc2]
      cases w (Fin.castAdd m j₁) <;> cases w (Fin.castAdd m j₂) <;>
        cases w (Fin.natAdd n i₁) <;> rfl
    · have hne : Fin.natAdd n i₁ ≠ Fin.natAdd n i₂ := fun h ↦ hi <| Fin.ext <| by
        have hv := congrArg Fin.val h; simp at hv; omega
      simp [cnotPerm_apply_target, cnotPerm_apply_of_ne _ _ _ hne, hc2]
  · by_cases hk2 : k = Fin.natAdd n i₂
    · subst hk2
      simp [cnotPerm_apply_target, cnotPerm_apply_of_ne _ _ _ hk1, hc1]
    · simp [cnotPerm_apply_of_ne _ _ _ hk1, cnotPerm_apply_of_ne _ _ _ hk2]

/-- $\mathrm{CNOT}(j, n + i)$ is self-inverse. -/
theorem matVecCnot_comp_self {n m : ℕ} (j : Fin n) (i : Fin m) :
    matVecCnot j i ∘ₗ matVecCnot j i = LinearMap.id := by
  rw [matVecCnot_def]
  exact cnotOp_comp_self (matVecCnotIndex j i)

/-- $\mathrm{CNOT}(j, n + i)$ preserves inner products on `QubitSpace (n + m)`. -/
theorem inner_matVecCnot {n m : ℕ} (j : Fin n) (i : Fin m) (φ ψ : QubitSpace (n + m)) :
    ⟪matVecCnot j i φ, matVecCnot j i ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [matVecCnot_def]
  exact inner_cnotOp (matVecCnotIndex j i) φ ψ

end RegisterCnot

/-! ### 2. Column sub-circuits $\mathcal{A}_j$, full circuit $\mathcal{A}$, and order invariance -/

section MatrixVectorCircuit

/-- Column sub-circuit $\mathcal{A}_j = \prod_{i=1}^m \mathrm{CNOT}(j, n + i)^{a_{ij}}$ for
column $j$ of $A \in \mathbb{F}_2^{m \times n}$. -/
def matVecColCircuit {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) :
    QubitSpace (n + m) →ₗ[ℂ] QubitSpace (n + m) :=
  (List.finRange m).foldr
    (fun i acc ↦ if A i j = 1 then matVecCnot j i ∘ₗ acc else acc) LinearMap.id

lemma matVecColCircuit_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) :
    matVecColCircuit A j =
      (List.finRange m).foldr
        (fun i acc ↦ if A i j = 1 then matVecCnot j i ∘ₗ acc else acc) LinearMap.id := by rfl

/-- Full matrix-vector product quantum circuit $\mathcal{A} = \prod_{j=1}^n \mathcal{A}_j$ for
$A \in \mathbb{F}_2^{m \times n}$. -/
def matVecCircuit {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    QubitSpace (n + m) →ₗ[ℂ] QubitSpace (n + m) :=
  (List.finRange n).foldr (fun j acc ↦ matVecColCircuit A j ∘ₗ acc) LinearMap.id

lemma matVecCircuit_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matVecCircuit A =
      (List.finRange n).foldr (fun j acc ↦ matVecColCircuit A j ∘ₗ acc) LinearMap.id := by rfl

private lemma matVecCnot_comm_col_fold {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (j₁ j₂ : Fin n) (i₁ : Fin m) (l : List (Fin m)) :
    matVecCnot j₁ i₁ ∘ₗ
      l.foldr (fun i acc ↦ if A i j₂ = 1 then matVecCnot j₂ i ∘ₗ acc else acc) LinearMap.id =
    l.foldr (fun i acc ↦ if A i j₂ = 1 then matVecCnot j₂ i ∘ₗ acc else acc) LinearMap.id ∘ₗ
      matVecCnot j₁ i₁ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    split_ifs with ha
    · set F := t.foldr
        (fun i acc ↦ if A i j₂ = 1 then matVecCnot j₂ i ∘ₗ acc else acc) LinearMap.id
      calc
        matVecCnot j₁ i₁ ∘ₗ (matVecCnot j₂ a ∘ₗ F)
          = (matVecCnot j₁ i₁ ∘ₗ matVecCnot j₂ a) ∘ₗ F := (LinearMap.comp_assoc _ _ _).symm
        _ = (matVecCnot j₂ a ∘ₗ matVecCnot j₁ i₁) ∘ₗ F := by rw [matVecCnot_comm]
        _ = matVecCnot j₂ a ∘ₗ (matVecCnot j₁ i₁ ∘ₗ F) := LinearMap.comp_assoc _ _ _
        _ = matVecCnot j₂ a ∘ₗ (F ∘ₗ matVecCnot j₁ i₁) := by rw [ih]
        _ = (matVecCnot j₂ a ∘ₗ F) ∘ₗ matVecCnot j₁ i₁ := (LinearMap.comp_assoc _ _ _).symm
    · exact ih

/-- Column sub-circuits $\mathcal{A}_{j_1}$ and $\mathcal{A}_{j_2}$ commute for all $j_1, j_2$. -/
theorem matVecColCircuit_comm {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (j₁ j₂ : Fin n) :
    matVecColCircuit A j₁ ∘ₗ matVecColCircuit A j₂ =
      matVecColCircuit A j₂ ∘ₗ matVecColCircuit A j₁ := by
  rw [matVecColCircuit_def, matVecColCircuit_def]
  set G := (List.finRange m).foldr
    (fun i acc ↦ if A i j₂ = 1 then matVecCnot j₂ i ∘ₗ acc else acc) LinearMap.id
  have hfold : ∀ l : List (Fin m),
      l.foldr (fun i acc ↦ if A i j₁ = 1 then matVecCnot j₁ i ∘ₗ acc else acc) LinearMap.id ∘ₗ G =
      G ∘ₗ l.foldr (fun i acc ↦ if A i j₁ = 1 then matVecCnot j₁ i ∘ₗ acc else acc)
        LinearMap.id := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons]
      split_ifs with ha
      · set F := t.foldr
          (fun i acc ↦ if A i j₁ = 1 then matVecCnot j₁ i ∘ₗ acc else acc) LinearMap.id
        calc
          (matVecCnot j₁ a ∘ₗ F) ∘ₗ G
            = matVecCnot j₁ a ∘ₗ (F ∘ₗ G) := LinearMap.comp_assoc _ _ _
          _ = matVecCnot j₁ a ∘ₗ (G ∘ₗ F) := by rw [ih]
          _ = (matVecCnot j₁ a ∘ₗ G) ∘ₗ F := (LinearMap.comp_assoc _ _ _).symm
          _ = (G ∘ₗ matVecCnot j₁ a) ∘ₗ F := by
              rw [matVecCnot_comm_col_fold A j₁ j₂ a (List.finRange m)]
          _ = G ∘ₗ (matVecCnot j₁ a ∘ₗ F) := LinearMap.comp_assoc _ _ _
      · exact ih
  exact hfold (List.finRange m)

/-- The row product defining $\mathcal{A}_j$ may be evaluated in any row permutation order. -/
theorem matVecColCircuit_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n)
    {l₁ l₂ : List (Fin m)} (hp : l₁.Perm l₂) :
    l₁.foldr (fun i acc ↦ if A i j = 1 then matVecCnot j i ∘ₗ acc else acc) LinearMap.id =
      l₂.foldr (fun i acc ↦ if A i j = 1 then matVecCnot j i ∘ₗ acc else acc) LinearMap.id := by
  have hl : LeftCommutative (fun i (acc : QubitSpace (n + m) →ₗ[ℂ] QubitSpace (n + m)) ↦
      if A i j = 1 then matVecCnot j i ∘ₗ acc else acc) := ⟨fun i₁ i₂ acc ↦ by
    split_ifs
    · rw [← LinearMap.comp_assoc, matVecCnot_comm j j i₁ i₂, LinearMap.comp_assoc]
    · rfl
    · rfl
    · rfl⟩
  exact @List.Perm.foldr_eq _ _ _ _ _ hl hp LinearMap.id

/-- The column product defining $\mathcal{A}$ may be evaluated in any column permutation order. -/
theorem matVecCircuit_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    {l₁ l₂ : List (Fin n)} (hp : l₁.Perm l₂) :
    l₁.foldr (fun j acc ↦ matVecColCircuit A j ∘ₗ acc) LinearMap.id =
      l₂.foldr (fun j acc ↦ matVecColCircuit A j ∘ₗ acc) LinearMap.id := by
  have hl : LeftCommutative (fun j (acc : QubitSpace (n + m) →ₗ[ℂ] QubitSpace (n + m)) ↦
      matVecColCircuit A j ∘ₗ acc) := ⟨fun j₁ j₂ acc ↦ by
    rw [← LinearMap.comp_assoc, matVecColCircuit_comm A j₁ j₂, LinearMap.comp_assoc]⟩
  exact @List.Perm.foldr_eq _ _ _ _ _ hl hp LinearMap.id

/-- Inner product preservation for column sub-circuit $\mathcal{A}_j$. -/
theorem inner_matVecColCircuit {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n)
    (φ ψ : QubitSpace (n + m)) :
    ⟪matVecColCircuit A j φ, matVecColCircuit A j ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hfold : ∀ (l : List (Fin m)) (a b : QubitSpace (n + m)),
      ⟪(l.foldr (fun i acc ↦ if A i j = 1 then matVecCnot j i ∘ₗ acc else acc) LinearMap.id) a,
        (l.foldr (fun i acc ↦ if A i j = 1 then matVecCnot j i ∘ₗ acc else acc) LinearMap.id) b⟫_ℂ =
      ⟪a, b⟫_ℂ := by
    intro l a b
    induction l with
    | nil => rfl
    | cons i t ih =>
      simp only [List.foldr_cons]
      split_ifs with hi
      · simp only [LinearMap.comp_apply]
        rw [inner_matVecCnot, ih]
      · exact ih
  rw [matVecColCircuit_def]
  exact hfold (List.finRange m) φ ψ

/-- Inner product preservation for the matrix-vector circuit $\mathcal{A}$. -/
theorem inner_matVecCircuit {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (φ ψ : QubitSpace (n + m)) :
    ⟪matVecCircuit A φ, matVecCircuit A ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hfold : ∀ (l : List (Fin n)) (a b : QubitSpace (n + m)),
      ⟪(l.foldr (fun j acc ↦ matVecColCircuit A j ∘ₗ acc) LinearMap.id) a,
        (l.foldr (fun j acc ↦ matVecColCircuit A j ∘ₗ acc) LinearMap.id) b⟫_ℂ = ⟪a, b⟫_ℂ := by
    intro l a b
    induction l with
    | nil => rfl
    | cons j t ih =>
      simp only [List.foldr_cons, LinearMap.comp_apply]
      rw [inner_matVecColCircuit, ih]
  rw [matVecCircuit_def]
  exact hfold (List.finRange n) φ ψ

/-- $\mathcal{A}_j$ is self-inverse: $\mathcal{A}_j \circ \mathcal{A}_j = \mathrm{id}$. -/
theorem matVecColCircuit_comp_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) :
    matVecColCircuit A j ∘ₗ matVecColCircuit A j = LinearMap.id := by
  have hfold : ∀ l : List (Fin m),
      l.foldr (fun i acc ↦ if A i j = 1 then matVecCnot j i ∘ₗ acc else acc) LinearMap.id ∘ₗ
        l.foldr (fun i acc ↦ if A i j = 1 then matVecCnot j i ∘ₗ acc else acc) LinearMap.id =
      LinearMap.id := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons]
      split_ifs with ha
      · set F := t.foldr
          (fun i acc ↦ if A i j = 1 then matVecCnot j i ∘ₗ acc else acc) LinearMap.id
        calc
          (matVecCnot j a ∘ₗ F) ∘ₗ (matVecCnot j a ∘ₗ F)
            = matVecCnot j a ∘ₗ (F ∘ₗ matVecCnot j a) ∘ₗ F := by
                simp only [LinearMap.comp_assoc]
          _ = matVecCnot j a ∘ₗ (matVecCnot j a ∘ₗ F) ∘ₗ F := by
                rw [matVecCnot_comm_col_fold A j j a t]
          _ = (matVecCnot j a ∘ₗ matVecCnot j a) ∘ₗ (F ∘ₗ F) := by
                simp only [LinearMap.comp_assoc]
          _ = LinearMap.id := by rw [matVecCnot_comp_self, LinearMap.id_comp, ih]
      · exact ih
  rw [matVecColCircuit_def]
  exact hfold (List.finRange m)

/-- $\mathcal{A}$ is self-inverse: $\mathcal{A} \circ \mathcal{A} = \mathrm{id}$. -/
theorem matVecCircuit_comp_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matVecCircuit A ∘ₗ matVecCircuit A = LinearMap.id := by
  have hfold : ∀ l : List (Fin n),
      l.foldr (fun j acc ↦ matVecColCircuit A j ∘ₗ acc) LinearMap.id ∘ₗ
        l.foldr (fun j acc ↦ matVecColCircuit A j ∘ₗ acc) LinearMap.id =
      LinearMap.id := by
    intro l
    induction l with
    | nil => simp
    | cons j t ih =>
      simp only [List.foldr_cons]
      have hcomm : ∀ s : List (Fin n),
          matVecColCircuit A j ∘ₗ
            s.foldr (fun k acc ↦ matVecColCircuit A k ∘ₗ acc) LinearMap.id =
          s.foldr (fun k acc ↦ matVecColCircuit A k ∘ₗ acc) LinearMap.id ∘ₗ
            matVecColCircuit A j := by
        intro s
        induction s with
        | nil => simp
        | cons k r ihr =>
          simp only [List.foldr_cons]
          set G := r.foldr (fun u acc ↦ matVecColCircuit A u ∘ₗ acc) LinearMap.id
          calc
            matVecColCircuit A j ∘ₗ (matVecColCircuit A k ∘ₗ G)
              = (matVecColCircuit A j ∘ₗ matVecColCircuit A k) ∘ₗ G :=
                  (LinearMap.comp_assoc _ _ _).symm
            _ = (matVecColCircuit A k ∘ₗ matVecColCircuit A j) ∘ₗ G := by
                  rw [matVecColCircuit_comm]
            _ = matVecColCircuit A k ∘ₗ (matVecColCircuit A j ∘ₗ G) :=
                  LinearMap.comp_assoc _ _ _
            _ = matVecColCircuit A k ∘ₗ (G ∘ₗ matVecColCircuit A j) := by rw [ihr]
            _ = (matVecColCircuit A k ∘ₗ G) ∘ₗ matVecColCircuit A j :=
                  (LinearMap.comp_assoc _ _ _).symm
      set F := t.foldr (fun k acc ↦ matVecColCircuit A k ∘ₗ acc) LinearMap.id
      calc
        (matVecColCircuit A j ∘ₗ F) ∘ₗ (matVecColCircuit A j ∘ₗ F)
          = matVecColCircuit A j ∘ₗ (F ∘ₗ matVecColCircuit A j) ∘ₗ F := by
              simp only [LinearMap.comp_assoc]
        _ = matVecColCircuit A j ∘ₗ (matVecColCircuit A j ∘ₗ F) ∘ₗ F := by
              rw [hcomm t]
        _ = (matVecColCircuit A j ∘ₗ matVecColCircuit A j) ∘ₗ (F ∘ₗ F) := by
              simp only [LinearMap.comp_assoc]
        _ = LinearMap.id := by rw [matVecColCircuit_comp_self, LinearMap.id_comp, ih]
  rw [matVecCircuit_def]
  exact hfold (List.finRange n)

end MatrixVectorCircuit

/-! ### 3. Exact CNOT gate count $N = \mathrm{nnz}(A)$ -/

section GateCount

/-- Number of non-zero entries $N = \mathrm{nnz}(A)$ of $A \in \mathbb{F}_2^{m \times n}$. -/
def nnzF2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card

lemma nnzF2_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    nnzF2 A =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card := by rfl

/-- Number of CNOT gates in column sub-circuit $\mathcal{A}_j$. -/
def matVecColGateCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) : ℕ :=
  ((List.finRange m).filter fun i ↦ decide (A i j = 1)).length

lemma matVecColGateCount_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) :
    matVecColGateCount A j =
      ((List.finRange m).filter fun i ↦ decide (A i j = 1)).length := by rfl

/-- Total number of CNOT gates in $\mathcal{A} = \prod_{j=1}^n \mathcal{A}_j$. -/
def matVecGateCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  ∑ j : Fin n, matVecColGateCount A j

lemma matVecGateCount_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matVecGateCount A = ∑ j : Fin n, matVecColGateCount A j := by rfl

lemma matVecColGateCount_eq_card {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) :
    matVecColGateCount A j = (Finset.univ.filter fun i : Fin m ↦ A i j = 1).card := by
  rw [matVecColGateCount_def, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1
  ext i
  simp

/-- The matrix-vector circuit $\mathcal{A}$ uses precisely $N = \mathrm{nnz}(A)$ two-qubit CNOT
gates. -/
theorem matVecGateCount_eq_nnz {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    matVecGateCount A = nnzF2 A := by
  simp only [matVecGateCount_def, matVecColGateCount_eq_card, nnzF2_def]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_product_right]

/-- Upper bound $\mathrm{nnz}(A) \le m n$ for $A \in \mathbb{F}_2^{m \times n}$. -/
theorem nnzF2_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    nnzF2 A ≤ m * n := by
  rw [nnzF2_def]
  calc
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card
      ≤ (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_filter_le _ _
    _ = m * n := by simp

end GateCount

/-! ### 4. Main matrix-vector circuit theorem:
$\mathcal{A}(|x\rangle|0\rangle) = |x\rangle|Ax\rangle$ -/

section MainTheorem

/-- Action of column sub-circuit $\mathcal{A}_j$ on $|x\rangle|y\rangle$:
$\mathcal{A}_j(|x\rangle|y\rangle) = |x\rangle|y + x_j A_{\bullet, j}\rangle$. -/
theorem matVecColCircuit_ketAppend {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (j : Fin n) (x : Fin n → ZMod 2) (y : Fin m → ZMod 2) :
    matVecColCircuit A j (ketAppend x y) = ketAppend x (y + x j • fun i ↦ A i j) := by
  have hfold : ∀ (l : List (Fin m)), l.Nodup →
      (l.foldr (fun i acc ↦ if A i j = 1 then matVecCnot j i ∘ₗ acc else acc) LinearMap.id)
        (ketAppend x y) =
      ketAppend x (y + x j • ∑ i ∈ l.toFinset, if A i j = 1 then Pi.single i 1 else 0) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, List.toFinset_cons]
      rw [Finset.sum_insert (List.mem_toFinset.not.mpr hl.1)]
      split_ifs with ha
      · simp only [LinearMap.comp_apply]
        rw [ih hl.2, matVecCnot_ketAppend, smul_add, ← add_assoc, add_right_comm]
      · simp [ih hl.2]
  rw [matVecColCircuit_def, hfold (List.finRange m) (List.nodup_finRange m)]
  suffices hcol : (∑ i ∈ (List.finRange m).toFinset, if A i j = 1 then Pi.single i 1 else 0) =
      fun i ↦ A i j by
    rw [hcol]
  ext i
  have hi : i ∈ (List.finRange m).toFinset := by simp
  rw [Finset.sum_apply i, Finset.sum_eq_single i]
  · rcases zmod_two_eq_zero_or_one (A i j) with hai | hai <;> simp [hai]
  · intro r _ hri
    by_cases har : A r j = 1
    · simp [har, Pi.single_eq_of_ne hri.symm]
    · simp [har]
  · intro hnot
    exact absurd hi hnot

/-- Action of $\mathcal{A}$ on an arbitrary two-register computational basis state
$|x\rangle|y\rangle$: $\mathcal{A}(|x\rangle|y\rangle) = |x\rangle|y + Ax\rangle$. -/
theorem matVecCircuit_ketAppend {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) (y : Fin m → ZMod 2) :
    matVecCircuit A (ketAppend x y) = ketAppend x (y + A.mulVec x) := by
  have hfold : ∀ (l : List (Fin n)), l.Nodup →
      (l.foldr (fun j acc ↦ matVecColCircuit A j ∘ₗ acc) LinearMap.id) (ketAppend x y) =
      ketAppend x (y + ∑ j ∈ l.toFinset, x j • fun i ↦ A i j) := by
    intro l hl
    induction l with
    | nil => simp
    | cons j t ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, LinearMap.comp_apply, List.toFinset_cons]
      rw [ih hl.2, matVecColCircuit_ketAppend,
        Finset.sum_insert (List.mem_toFinset.not.mpr hl.1), ← add_assoc, add_right_comm]
  rw [matVecCircuit_def, hfold (List.finRange n) (List.nodup_finRange n)]
  suffices hsum : (∑ j ∈ (List.finRange n).toFinset, x j • fun i ↦ A i j) = A.mulVec x by
    rw [hsum]
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Applying $\mathcal{A}$ to the concatenated state $|x\rangle|0\rangle$ prepares
$|x\rangle|Ax\rangle$ for every $A \in \mathbb{F}_2^{m \times n}$ and $x \in \mathbb{F}_2^n$. -/
theorem matVecCircuit_ket_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) :
    matVecCircuit A (ketAppend x 0) = ketAppend x (A.mulVec x) := by
  rw [matVecCircuit_ketAppend, zero_add]

end MainTheorem

/-! ### 5. Worked $2 \times 3$ example and nonlinear $R_X$-CNOT adder circuit -/

section WorkedExampleAndAdder

/-- The $2 \times 3$ binary matrix
$A = \begin{bmatrix} 1 & 0 & 1 \\ 1 & 1 & 0 \end{bmatrix}$. -/
def exampleMatrix : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 0, 1], ![1, 1, 0]]

lemma exampleMatrix_def :
    exampleMatrix = Matrix.of ![![(1 : ZMod 2), 0, 1], ![1, 1, 0]] := by rfl

/-- Matrix-vector product $Ax = (x_0 + x_2,\, x_0 + x_1)^\top$ over $\mathbb{F}_2$ for
`exampleMatrix`. -/
theorem exampleMatrix_mulVec (x : Fin 3 → ZMod 2) :
    exampleMatrix.mulVec x = ![x 0 + x 2, x 0 + x 1] := by
  ext i
  fin_cases i <;>
    simp [exampleMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma exampleMatrix_col0 :
    matVecColCircuit exampleMatrix 0 = matVecCnot 0 0 ∘ₗ matVecCnot 0 1 := by
  simp [matVecColCircuit_def, List.finRange_succ, exampleMatrix_def]

lemma exampleMatrix_col1 :
    matVecColCircuit exampleMatrix 1 = matVecCnot 1 1 := by
  simp [matVecColCircuit_def, List.finRange_succ, exampleMatrix_def]

lemma exampleMatrix_col2 :
    matVecColCircuit exampleMatrix 2 = matVecCnot 2 0 := by
  simp [matVecColCircuit_def, List.finRange_succ, exampleMatrix_def]

/-- Sequential composition $\mathcal{A}_3 \circ \mathcal{A}_2 \circ \mathcal{A}_1$ coincides with
`matVecCircuit exampleMatrix` and maps $|x\rangle|0, 0\rangle$ step-by-step through
$|x\rangle|x_0, x_0\rangle$ and $|x\rangle|x_0, x_0 + x_1\rangle$ to
$|x\rangle|x_0 + x_2, x_0 + x_1\rangle$. -/
theorem exampleMatrix_circuit_action (x : Fin 3 → ZMod 2) :
    matVecColCircuit exampleMatrix 0 (ketAppend x 0) = ketAppend x ![x 0, x 0] ∧
      matVecColCircuit exampleMatrix 1 (ketAppend x ![x 0, x 0]) =
        ketAppend x ![x 0, x 0 + x 1] ∧
      matVecColCircuit exampleMatrix 2 (ketAppend x ![x 0, x 0 + x 1]) =
        ketAppend x ![x 0 + x 2, x 0 + x 1] ∧
      matVecCircuit exampleMatrix (ketAppend x 0) =
        ketAppend x ![x 0 + x 2, x 0 + x 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [matVecColCircuit_ketAppend]
    congr 1; ext i; fin_cases i <;> simp [exampleMatrix_def]
  · rw [matVecColCircuit_ketAppend]
    congr 1; ext i; fin_cases i <;> simp [exampleMatrix_def]
  · rw [matVecColCircuit_ketAppend]
    congr 1; ext i; fin_cases i <;> simp [exampleMatrix_def]
  · rw [matVecCircuit_ket_zero, exampleMatrix_mulVec]

/-- `exampleMatrix` has exactly $4$ non-zero entries (`matVecGateCount exampleMatrix = 4`). -/
theorem exampleMatrix_gateCount : matVecGateCount exampleMatrix = 4 := by
  rw [matVecGateCount_eq_nnz, nnzF2_def, exampleMatrix_def]
  decide

/-- Multi-qubit $X$-rotation gate $R_X^j(\alpha) = \exp(-i\frac{\alpha}{2}X_j)$ acting on the
$j$-th qubit of `QubitSpace k`. -/
noncomputable def rxOp {k : ℕ} (j : Fin k) (α : ℝ) : QubitSpace k →ₗ[ℂ] QubitSpace k where
  toFun ψ := WithLp.toLp 2 fun w ↦
    (Real.cos (α / 2) : ℂ) * ψ.ofLp w -
      Complex.I * (Real.sin (α / 2) : ℂ) * ψ.ofLp (bitFlip j w)
  map_add' φ ψ := by
    ext w
    simp only [WithLp.ofLp_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    ext w
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
lemma rxOp_apply {k : ℕ} (j : Fin k) (α : ℝ) (ψ : QubitSpace k) (w : Fin k → Bool) :
    (rxOp j α ψ).ofLp w =
      (Real.cos (α / 2) : ℂ) * ψ.ofLp w -
        Complex.I * (Real.sin (α / 2) : ℂ) * ψ.ofLp (bitFlip j w) := by rfl

/-- Three-qubit angle-combining adder circuit
$\mathrm{CNOT}(1, 2) \circ \mathrm{CNOT}(0, 2) \circ R_X^1(2\varphi) \circ R_X^0(2\theta)$ applied
to $|000\rangle$. -/
noncomputable def adderCircuitState (θ φ : ℝ) : QubitSpace 3 :=
  cnotOp (by decide : (1 : Fin 3) ≠ 2)
    (cnotOp (by decide : (0 : Fin 3) ≠ 2)
      (rxOp 1 (2 * φ) (rxOp 0 (2 * θ) (ketF2 0))))

lemma adderCircuitState_def (θ φ : ℝ) :
    adderCircuitState θ φ =
      cnotOp (by decide : (1 : Fin 3) ≠ 2)
        (cnotOp (by decide : (0 : Fin 3) ≠ 2)
          (rxOp 1 (2 * φ) (rxOp 0 (2 * θ) (ketF2 0)))) := by rfl

private lemma adderCircuitState_coord_true (θ φ : ℝ) (b₀ b₁ : Bool) :
    (adderCircuitState θ φ).ofLp ![b₀, b₁, true] =
      match b₀, b₁ with
      | false, false => 0
      | false, true => -Complex.I * (Real.sin φ : ℂ) * (Real.cos θ : ℂ)
      | true, false => -Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)
      | true, true => 0 := by
  have hθ : (2 * θ) / 2 = θ := by ring
  have hφ : (2 * φ) / 2 = φ := by ring
  have hk : ∀ u : Fin 3 → Bool,
      (ketF2 (0 : Fin 3 → ZMod 2)).ofLp u =
        if u 0 = false ∧ u 1 = false ∧ u 2 = false then 1 else 0 := by
    intro u
    rw [ketF2_apply, vecToBits_zero]
    by_cases hu : u 0 = false ∧ u 1 = false ∧ u 2 = false
    · have hueq : u = fun _ ↦ false := by
        ext i; fin_cases i
        · exact hu.1
        · exact hu.2.1
        · exact hu.2.2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hueq h, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    · have hune : u ≠ fun _ ↦ false := fun hueq ↦ hu ⟨congrFun hueq 0, congrFun hueq 1,
        congrFun hueq 2⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hune, ite_eq_right_iff.mpr fun h ↦ absurd h hu]
  rw [adderCircuitState_def, cnotOp_apply, cnotOp_apply, rxOp_apply, rxOp_apply, rxOp_apply, hθ, hφ]
  simp only [hk, bitFlip_apply, cnotPerm_def]
  cases b₀ <;> cases b₁
  · simp
  · simp
  · simp; ring
  · simp

/-- Probability of measuring target qubit $2$ in state $|1\rangle$ on `adderCircuitState θ φ`
equals $\sin^2(\theta)\cos^2(\varphi) + \cos^2(\theta)\sin^2(\varphi)$, demonstrating the
nonlinearity of CNOT angle combination outside $\{0, \pi/2\}$. -/
theorem adderCircuit_prob_one (θ φ : ℝ) :
    (∑ w : Fin 3 → Bool,
      if w 2 then Complex.normSq ((adderCircuitState θ φ).ofLp w) else 0) =
      Real.sin θ ^ 2 * Real.cos φ ^ 2 + Real.cos θ ^ 2 * Real.sin φ ^ 2 := by
  let e : (Bool × Bool) × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun p ↦ ![p.1.1, p.1.2, p.2]
      invFun := fun w ↦ ((w 0, w 1), w 2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun w ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Bool.false_eq_true, ↓reduceIte, add_zero,
    adderCircuitState_coord_true]
  have hn1 : Complex.normSq (-Complex.I * (Real.sin φ : ℂ) * (Real.cos θ : ℂ)) =
      Real.cos θ ^ 2 * Real.sin φ ^ 2 := by
    rw [map_mul, map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul, Complex.normSq_ofReal,
      Complex.normSq_ofReal, sq, sq, mul_comm]
  have hn2 : Complex.normSq (-Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)) =
      Real.sin θ ^ 2 * Real.cos φ ^ 2 := by
    rw [map_mul, map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul, Complex.normSq_ofReal,
      Complex.normSq_ofReal, sq, sq]
  rw [Complex.normSq_zero, hn1, hn2]
  ring

end WorkedExampleAndAdder

end Papers.arxiv_2311_12771
