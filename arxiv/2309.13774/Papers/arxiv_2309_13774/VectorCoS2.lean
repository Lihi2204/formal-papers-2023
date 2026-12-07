module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v4),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.CoS2
public import Papers.arxiv_2309_13774.MahajanVinayDAG
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vector Variant of CoS-2 and Quantum Hilbert-Space Formulation

Formalizes Section II.D (`main.tex:106-123`, Eqs. (3)-(4)) on `QuantumInformation.QubitSpace`
and `(Fin (2 * n) → Bool) → R` under standard Lean axioms.

## Main declarations

- `proj0Op`, `proj1Op`, `flip01Op`, `flip10Op`, `hadamardBasis`, `qubitSpace_finrank`,
  `bitstring_card`
- `vecP0`, `vecP1`, `vecP0Bar`, `vecP1Bar`, `vecNewHeadOp`, `vecNewHeadFilter_basis`,
  `qubitNewHeadOp`, `qubitNewHeadFilter_ket`
- `vecCos2NodeVal`, `vecCos2Total`, `qubitCos2NodeVal`, `qubitCos2Total`,
  `vecCos2_eval_eq_cos2Graph`, `qubitCos2_eval_eq_cos2Graph`, `qubitCos2_eval_inner_allOnes`
- `IsVecCos2Edge`, `vecCos2_total_nodes`, `vecCos2_edges_card_le`, `vecCos2_classical_ops_le`

Source: `main.tex` (`main.tex:106-123`). Errata: None.
-/

namespace Papers.arxiv_2309_13774

public section

open scoped InnerProductSpace

/-! ### Part 1: Qubit projectors, Pauli identities, and Hadamard basis (`main.tex:108, 120`) -/

/-- Site projector `\hat{P}^0_e = |0⟩_e⟨0|_e` on `QuantumInformation.QubitSpace m`. -/
def proj0Op {m : ℕ} (e : Fin m) :
    QuantumInformation.QubitSpace m →ₗ[ℂ] QuantumInformation.QubitSpace m where
  toFun ψ := WithLp.toLp 2 (fun x ↦ if x e = false then ψ.ofLp x else 0)
  map_add' ψ φ := by ext x; by_cases h : x e = false <;> simp [h]
  map_smul' c ψ := by ext x; by_cases h : x e = false <;> simp [h]

/-- Site projector `\hat{P}^1_e = |1⟩_e⟨1|_e` on `QuantumInformation.QubitSpace m`. -/
def proj1Op {m : ℕ} (e : Fin m) :
    QuantumInformation.QubitSpace m →ₗ[ℂ] QuantumInformation.QubitSpace m where
  toFun ψ := WithLp.toLp 2 (fun x ↦ if x e = true then ψ.ofLp x else 0)
  map_add' ψ φ := by ext x; by_cases h : x e = true <;> simp [h]
  map_smul' c ψ := by ext x; by_cases h : x e = true <;> simp [h]

/-- Site flip operator `\hat{\bar{P}}^0_e = |1⟩_e⟨0|_e = X_e ∘ \hat{P}^0_e`. -/
def flip01Op {m : ℕ} (e : Fin m) :
    QuantumInformation.QubitSpace m →ₗ[ℂ] QuantumInformation.QubitSpace m :=
  QuantumInformation.pauliXOp e ∘ₗ proj0Op e

/-- Site flip operator `\hat{\bar{P}}^1_e = |0⟩_e⟨1|_e = X_e ∘ \hat{P}^1_e`. -/
def flip10Op {m : ℕ} (e : Fin m) :
    QuantumInformation.QubitSpace m →ₗ[ℂ] QuantumInformation.QubitSpace m :=
  QuantumInformation.pauliXOp e ∘ₗ proj1Op e

theorem proj0Op_def {m : ℕ} (e : Fin m) (ψ : QuantumInformation.QubitSpace m) :
    proj0Op e ψ = WithLp.toLp 2 (fun x ↦ if x e = false then ψ.ofLp x else 0) := by rfl
theorem proj1Op_def {m : ℕ} (e : Fin m) (ψ : QuantumInformation.QubitSpace m) :
    proj1Op e ψ = WithLp.toLp 2 (fun x ↦ if x e = true then ψ.ofLp x else 0) := by rfl
theorem flip01Op_def {m : ℕ} (e : Fin m) :
    flip01Op e = QuantumInformation.pauliXOp e ∘ₗ proj0Op e := by rfl
theorem flip10Op_def {m : ℕ} (e : Fin m) :
    flip10Op e = QuantumInformation.pauliXOp e ∘ₗ proj1Op e := by rfl

@[simp] theorem proj0Op_apply {m : ℕ} (e : Fin m) (ψ : QuantumInformation.QubitSpace m)
    (x : Fin m → Bool) : (proj0Op e ψ).ofLp x = if x e = false then ψ.ofLp x else 0 := by rfl
@[simp] theorem proj1Op_apply {m : ℕ} (e : Fin m) (ψ : QuantumInformation.QubitSpace m)
    (x : Fin m → Bool) : (proj1Op e ψ).ofLp x = if x e = true then ψ.ofLp x else 0 := by rfl
@[simp] theorem flip01Op_apply {m : ℕ} (e : Fin m) (ψ : QuantumInformation.QubitSpace m)
    (x : Fin m → Bool) : (flip01Op e ψ).ofLp x =
      if x e = true then ψ.ofLp (QuantumInformation.bitFlip e x) else 0 := by
  rw [flip01Op_def, LinearMap.comp_apply, QuantumInformation.pauliXOp_apply, proj0Op_apply,
    QuantumInformation.bitFlip_same]; cases x e <;> simp
@[simp] theorem flip10Op_apply {m : ℕ} (e : Fin m) (ψ : QuantumInformation.QubitSpace m)
    (x : Fin m → Bool) : (flip10Op e ψ).ofLp x =
      if x e = false then ψ.ofLp (QuantumInformation.bitFlip e x) else 0 := by
  rw [flip10Op_def, LinearMap.comp_apply, QuantumInformation.pauliXOp_apply, proj1Op_apply,
    QuantumInformation.bitFlip_same]; cases x e <;> simp
@[simp] theorem proj0Op_ket {m : ℕ} (e : Fin m) (x : Fin m → Bool) :
    proj0Op e (QuantumInformation.ket x) =
      if x e = false then QuantumInformation.ket x else 0 := by
  ext y; rw [proj0Op_apply, QuantumInformation.ket_apply]
  by_cases hx : x e = false <;> by_cases hy : y = x <;> simp [hx, hy]
@[simp] theorem proj1Op_ket {m : ℕ} (e : Fin m) (x : Fin m → Bool) :
    proj1Op e (QuantumInformation.ket x) =
      if x e = true then QuantumInformation.ket x else 0 := by
  ext y; rw [proj1Op_apply, QuantumInformation.ket_apply]
  by_cases hx : x e = true <;> by_cases hy : y = x <;> simp [hx, hy]

theorem proj0Op_comp_proj0Op {m : ℕ} (e : Fin m) : proj0Op e ∘ₗ proj0Op e = proj0Op e := by
  ext ψ x; cases hx : x e <;> simp [hx]
theorem proj1Op_comp_proj1Op {m : ℕ} (e : Fin m) : proj1Op e ∘ₗ proj1Op e = proj1Op e := by
  ext ψ x; cases hx : x e <;> simp [hx]
theorem proj0Op_comp_proj1Op {m : ℕ} (e : Fin m) : proj0Op e ∘ₗ proj1Op e = 0 := by
  ext ψ x; cases hx : x e <;> simp [hx]
theorem proj1Op_comp_proj0Op {m : ℕ} (e : Fin m) : proj1Op e ∘ₗ proj0Op e = 0 := by
  ext ψ x; cases hx : x e <;> simp [hx]
theorem proj0Op_add_proj1Op {m : ℕ} (e : Fin m) : proj0Op e + proj1Op e = LinearMap.id := by
  ext ψ x; cases hx : x e <;> simp [hx]
theorem proj0Op_eq_pauliZOp {m : ℕ} (e : Fin m) :
    proj0Op e = (1 / 2 : ℂ) • (LinearMap.id + QuantumInformation.pauliZOp e) := by
  ext ψ x; cases hx : x e <;> [ (simp [hx]; ring); simp [hx] ]
theorem proj1Op_eq_pauliZOp {m : ℕ} (e : Fin m) :
    proj1Op e = (1 / 2 : ℂ) • (LinearMap.id - QuantumInformation.pauliZOp e) := by
  ext ψ x; cases hx : x e <;> [ simp [hx]; (simp [hx]; ring) ]
theorem flip01Op_comp_flip10Op {m : ℕ} (e : Fin m) : flip01Op e ∘ₗ flip10Op e = proj1Op e := by
  ext ψ x; cases hx : x e <;> simp [hx, QuantumInformation.bitFlip_same]
theorem flip10Op_comp_flip01Op {m : ℕ} (e : Fin m) : flip10Op e ∘ₗ flip01Op e = proj0Op e := by
  ext ψ x; cases hx : x e <;> simp [hx, QuantumInformation.bitFlip_same]
theorem flip01Op_comp_flip01Op {m : ℕ} (e : Fin m) : flip01Op e ∘ₗ flip01Op e = 0 := by
  ext ψ x; cases hx : x e <;> simp [hx, QuantumInformation.bitFlip_same]
theorem flip10Op_comp_flip10Op {m : ℕ} (e : Fin m) : flip10Op e ∘ₗ flip10Op e = 0 := by
  ext ψ x; cases hx : x e <;> simp [hx, QuantumInformation.bitFlip_same]
theorem proj1Op_commute {m : ℕ} (e₁ e₂ : Fin m) : Commute (proj1Op e₁) (proj1Op e₂) := by
  ext ψ x; simp only [mul_apply_eq_comp, proj1Op_apply]
  by_cases h1 : x e₁ = true <;> by_cases h2 : x e₂ = true <;> simp [h1, h2]

/-- Hadamard basis state `|0⟩_H = (1, 1)^T / √2` (`main.tex:120`). -/
noncomputable def hadamardZero : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
/-- Hadamard basis state `|1⟩_H = (1, -1)^T / √2` (`main.tex:120`). -/
noncomputable def hadamardOne : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
/-- Indexed Hadamard orthonormal basis pair `|0⟩_H, |1⟩_H`. -/
noncomputable def hadamardBasis : Bool → EuclideanSpace ℝ (Fin 2)
  | false => hadamardZero | true => hadamardOne

theorem hadamardZero_def :
    hadamardZero = WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := by rfl
theorem hadamardOne_def :
    hadamardOne = WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := by rfl
theorem norm_hadamardZero : ‖hadamardZero‖ = 1 := by
  nlinarith [norm_nonneg hadamardZero, show ‖hadamardZero‖ ^ 2 = 1 by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, hadamardZero]; norm_num]
theorem norm_hadamardOne : ‖hadamardOne‖ = 1 := by
  nlinarith [norm_nonneg hadamardOne, show ‖hadamardOne‖ ^ 2 = 1 by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, hadamardOne]; norm_num]
theorem isNormalizedState_hadamardZero : QuantumInformation.IsNormalizedState hadamardZero :=
  norm_hadamardZero
theorem isNormalizedState_hadamardOne : QuantumInformation.IsNormalizedState hadamardOne :=
  norm_hadamardOne
theorem inner_hadamardZero_hadamardOne : ⟪hadamardZero, hadamardOne⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, hadamardZero, hadamardOne]
theorem orthonormal_hadamardBasis : Orthonormal ℝ hadamardBasis := by
  rw [orthonormal_iff_ite]; intro i j; cases i <;> cases j
  · simp [hadamardBasis, norm_hadamardZero]
  · simp [hadamardBasis, inner_hadamardZero_hadamardOne]
  · rw [hadamardBasis, hadamardBasis, real_inner_comm]; simp [inner_hadamardZero_hadamardOne]
  · simp [hadamardBasis, norm_hadamardOne]

/-- Complex Hilbert-space dimension of `QuantumInformation.QubitSpace (2 * n)` is `4^n`. -/
theorem qubitSpace_finrank (n : ℕ) :
    Module.finrank ℂ (QuantumInformation.QubitSpace (2 * n)) = 4 ^ n := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
  norm_num
/-- Computational-basis cardinality for `2 * n` qubits is `4^n` (`main.tex:120`). -/
theorem bitstring_card (n : ℕ) : Fintype.card (Fin (2 * n) → Bool) = 4 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]; norm_num

/-! ### Part 2: General `[CommRing R]` operators, bitstring sets, and next-head filter -/

/-- Bitstring-to-subset map `V_x = {e | x e = true}`. -/
def bitstringToFinset {m : ℕ} (x : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun e ↦ x e = true)
@[simp] theorem mem_bitstringToFinset {m : ℕ} (x : Fin m → Bool) (e : Fin m) :
    e ∈ bitstringToFinset x ↔ x e = true := by simp [bitstringToFinset]
theorem bitstringToFinset_update_true {m : ℕ} (x : Fin m → Bool) (e : Fin m) :
    bitstringToFinset (Function.update x e true) = insert e (bitstringToFinset x) := by
  ext a; by_cases ha : a = e <;> simp [ha]
theorem bitstringToFinset_update_false {m : ℕ} (x : Fin m → Bool) (e : Fin m) :
    bitstringToFinset (Function.update x e false) = (bitstringToFinset x).erase e := by
  ext a; by_cases ha : a = e <;> simp [ha]
@[simp] theorem bitstringToFinset_allTrue (m : ℕ) :
    bitstringToFinset (fun _ : Fin m ↦ true) = Finset.univ := by ext e; simp

/-- Standard basis vector `vecBasis x` in `(Fin m → Bool) → R`. -/
def vecBasis {m : ℕ} {R : Type*} [Zero R] [One R] (x : Fin m → Bool) : (Fin m → Bool) → R :=
  fun y ↦ if y = x then 1 else 0
@[simp] theorem vecBasis_apply {m : ℕ} {R : Type*} [Zero R] [One R] (x y : Fin m → Bool) :
    (vecBasis x : (Fin m → Bool) → R) y = if y = x then 1 else 0 := by rfl
theorem ket_ofLp_eq_vecBasis {m : ℕ} (x : Fin m → Bool) :
    (QuantumInformation.ket x).ofLp = (vecBasis x : (Fin m → Bool) → ℂ) := by ext y; simp

/-- Coordinate projector `\hat{P}^0_e` on `(Fin m → Bool) → R`. -/
def vecP0 {m : ℕ} {R : Type*} [CommRing R] (e : Fin m) :
    ((Fin m → Bool) → R) →ₗ[R] ((Fin m → Bool) → R) where
  toFun ψ x := if x e = false then ψ x else 0
  map_add' ψ φ := by ext x; by_cases h : x e = false <;> simp [h]
  map_smul' c ψ := by ext x; by_cases h : x e = false <;> simp [h]
/-- Coordinate projector `\hat{P}^1_e` on `(Fin m → Bool) → R`. -/
def vecP1 {m : ℕ} {R : Type*} [CommRing R] (e : Fin m) :
    ((Fin m → Bool) → R) →ₗ[R] ((Fin m → Bool) → R) where
  toFun ψ x := if x e = true then ψ x else 0
  map_add' ψ φ := by ext x; by_cases h : x e = true <;> simp [h]
  map_smul' c ψ := by ext x; by_cases h : x e = true <;> simp [h]
/-- Coordinate raising flip `\hat{\bar{P}}^0_e` on `(Fin m → Bool) → R`. -/
def vecP0Bar {m : ℕ} {R : Type*} [CommRing R] (e : Fin m) :
    ((Fin m → Bool) → R) →ₗ[R] ((Fin m → Bool) → R) where
  toFun ψ x := if x e = true then ψ (QuantumInformation.bitFlip e x) else 0
  map_add' ψ φ := by ext x; by_cases h : x e = true <;> simp [h]
  map_smul' c ψ := by ext x; by_cases h : x e = true <;> simp [h]
/-- Coordinate lowering flip `\hat{\bar{P}}^1_e` on `(Fin m → Bool) → R`. -/
def vecP1Bar {m : ℕ} {R : Type*} [CommRing R] (e : Fin m) :
    ((Fin m → Bool) → R) →ₗ[R] ((Fin m → Bool) → R) where
  toFun ψ x := if x e = false then ψ (QuantumInformation.bitFlip e x) else 0
  map_add' ψ φ := by ext x; by_cases h : x e = false <;> simp [h]
  map_smul' c ψ := by ext x; by_cases h : x e = false <;> simp [h]

@[simp] theorem vecP0_apply {m : ℕ} {R : Type*} [CommRing R] (e : Fin m)
    (ψ : (Fin m → Bool) → R) (x : Fin m → Bool) :
    vecP0 e ψ x = if x e = false then ψ x else 0 := by rfl
@[simp] theorem vecP1_apply {m : ℕ} {R : Type*} [CommRing R] (e : Fin m)
    (ψ : (Fin m → Bool) → R) (x : Fin m → Bool) :
    vecP1 e ψ x = if x e = true then ψ x else 0 := by rfl
@[simp] theorem vecP0Bar_apply {m : ℕ} {R : Type*} [CommRing R] (e : Fin m)
    (ψ : (Fin m → Bool) → R) (x : Fin m → Bool) :
    vecP0Bar e ψ x = if x e = true then ψ (QuantumInformation.bitFlip e x) else 0 := by rfl
@[simp] theorem vecP1Bar_apply {m : ℕ} {R : Type*} [CommRing R] (e : Fin m)
    (ψ : (Fin m → Bool) → R) (x : Fin m → Bool) :
    vecP1Bar e ψ x = if x e = false then ψ (QuantumInformation.bitFlip e x) else 0 := by rfl

theorem proj0Op_ofLp {m : ℕ} (e : Fin m) (ψ : QuantumInformation.QubitSpace m) :
    (proj0Op e ψ).ofLp = vecP0 e ψ.ofLp := by rfl
theorem proj1Op_ofLp {m : ℕ} (e : Fin m) (ψ : QuantumInformation.QubitSpace m) :
    (proj1Op e ψ).ofLp = vecP1 e ψ.ofLp := by rfl
theorem flip01Op_ofLp {m : ℕ} (e : Fin m) (ψ : QuantumInformation.QubitSpace m) :
    (flip01Op e ψ).ofLp = vecP0Bar e ψ.ofLp := by ext x; simp
theorem flip10Op_ofLp {m : ℕ} (e : Fin m) (ψ : QuantumInformation.QubitSpace m) :
    (flip10Op e ψ).ofLp = vecP1Bar e ψ.ofLp := by ext x; simp

private lemma vecPBar_basis_aux {m : ℕ} {R : Type*} [CommRing R] (e : Fin m) (b : Bool)
    (x : Fin m → Bool) (f : ((Fin m → Bool) → R) → (Fin m → Bool) → R)
    (hf : ∀ ψ y, f ψ y = if y e = b then ψ (QuantumInformation.bitFlip e y) else 0) :
    f (vecBasis x) = if x e = !b then vecBasis (Function.update x e b) else 0 := by
  ext y; rw [hf, vecBasis_apply]; by_cases hx : x e = !b
  · have heq : QuantumInformation.bitFlip e y = x ↔ y = Function.update x e b := by
      rw [← show QuantumInformation.bitFlip e x = Function.update x e b by
        rw [QuantumInformation.bitFlip_apply, hx, Bool.not_not]]
      exact ⟨fun h ↦ by rw [← h, QuantumInformation.bitFlip_bitFlip],
        fun h ↦ by rw [h, QuantumInformation.bitFlip_bitFlip]⟩
    simp only [heq, hx]; by_cases hy : y = Function.update x e b <;> simp [hy]
  · have hxb : x e = b := by cases b <;> cases hxe : x e <;> simp_all
    by_cases hyb : y e = b
    · simp only [hyb, ↓reduceIte, hx]
      split_ifs with h
      · have h' := congr_fun h e
        rw [QuantumInformation.bitFlip_same, hyb, hxb] at h'; cases b <;> simp at h'
      · rfl
    · simp [hx, hyb]

@[simp] theorem vecP0Bar_basis {m : ℕ} {R : Type*} [CommRing R] (e : Fin m) (x : Fin m → Bool) :
    vecP0Bar e (vecBasis x : (Fin m → Bool) → R) =
      if x e = false then vecBasis (Function.update x e true) else 0 :=
  vecPBar_basis_aux e true x (vecP0Bar e) (fun _ _ ↦ rfl)
@[simp] theorem vecP1Bar_basis {m : ℕ} {R : Type*} [CommRing R] (e : Fin m) (x : Fin m → Bool) :
    vecP1Bar e (vecBasis x : (Fin m → Bool) → R) =
      if x e = true then vecBasis (Function.update x e false) else 0 :=
  vecPBar_basis_aux e false x (vecP1Bar e) (fun _ _ ↦ rfl)
@[simp] theorem flip01Op_ket {m : ℕ} (e : Fin m) (x : Fin m → Bool) :
    flip01Op e (QuantumInformation.ket x) =
      if x e = false then QuantumInformation.ket (Function.update x e true) else 0 := by
  ext y; rw [flip01Op_ofLp, ket_ofLp_eq_vecBasis, vecP0Bar_basis]; split_ifs <;> simp
@[simp] theorem flip10Op_ket {m : ℕ} (e : Fin m) (x : Fin m → Bool) :
    flip10Op e (QuantumInformation.ket x) =
      if x e = true then QuantumInformation.ket (Function.update x e false) else 0 := by
  ext y; rw [flip10Op_ofLp, ket_ofLp_eq_vecBasis, vecP1Bar_basis]; split_ifs <;> simp

theorem vecP1_commute {m : ℕ} {R : Type*} [CommRing R] (e₁ e₂ : Fin m) :
    Commute (vecP1 (R := R) e₁) (vecP1 (R := R) e₂) :=
  LinearMap.ext fun ψ ↦ funext fun x ↦ by
    simp only [mul_apply_eq_comp, vecP1_apply]
    by_cases h1 : x e₁ = true <;> by_cases h2 : x e₂ = true <;> simp [h1, h2]

/-- Factor `\hat{P}^1_{\bar{e}} \hat{P}^1_e + \hat{P}^0_e` on `(Fin (2 * n) → Bool) → R`. -/
def vecPairedOrUnvisited {n : ℕ} {R : Type*} [CommRing R] (P : Pairing n) (e : Fin (2 * n)) :
    ((Fin (2 * n) → Bool) → R) →ₗ[R] ((Fin (2 * n) → Bool) → R) :=
  vecP1 (P.bar e) ∘ₗ vecP1 e + vecP0 e
/-- Factor `\hat{P}^1_{\bar{e}} \hat{P}^1_e + \hat{P}^0_e` on `QubitSpace (2 * n)`. -/
def qubitPairedOrUnvisited {n : ℕ} (P : Pairing n) (e : Fin (2 * n)) :
    QuantumInformation.QubitSpace (2 * n) →ₗ[ℂ] QuantumInformation.QubitSpace (2 * n) :=
  proj1Op (P.bar e) ∘ₗ proj1Op e + proj0Op e

@[simp] theorem vecPairedOrUnvisited_apply {n : ℕ} {R : Type*} [CommRing R] (P : Pairing n)
    (e : Fin (2 * n)) (ψ : (Fin (2 * n) → Bool) → R) (x : Fin (2 * n) → Bool) :
    vecPairedOrUnvisited P e ψ x = if x e = false ∨ x (P.bar e) = true then ψ x else 0 := by
  dsimp only [vecPairedOrUnvisited]; simp only [LinearMap.add_apply, Pi.add_apply,
    LinearMap.comp_apply, vecP1_apply, vecP0_apply]; cases x e <;> cases x (P.bar e) <;> simp
@[simp] theorem qubitPairedOrUnvisited_apply {n : ℕ} (P : Pairing n) (e : Fin (2 * n))
    (ψ : QuantumInformation.QubitSpace (2 * n)) (x : Fin (2 * n) → Bool) :
    (qubitPairedOrUnvisited P e ψ).ofLp x =
      if x e = false ∨ x (P.bar e) = true then ψ.ofLp x else 0 := by
  dsimp only [qubitPairedOrUnvisited]; simp only [LinearMap.add_apply, PiLp.add_apply,
    LinearMap.comp_apply, proj1Op_apply, proj0Op_apply]; cases x e <;> cases x (P.bar e) <;> simp

theorem vecPairedOrUnvisited_commute {n : ℕ} {R : Type*} [CommRing R] (P : Pairing n)
    (e₁ e₂ : Fin (2 * n)) :
    Commute (vecPairedOrUnvisited (R := R) P e₁) (vecPairedOrUnvisited (R := R) P e₂) :=
  LinearMap.ext fun ψ ↦ funext fun x ↦ by
    simp only [mul_apply_eq_comp, vecPairedOrUnvisited_apply]; by_cases h1 : x e₁ = false ∨
      x (P.bar e₁) = true <;> by_cases h2 : x e₂ = false ∨ x (P.bar e₂) = true <;> simp [h1, h2]
theorem qubitPairedOrUnvisited_commute {n : ℕ} (P : Pairing n) (e₁ e₂ : Fin (2 * n)) :
    Commute (qubitPairedOrUnvisited P e₁) (qubitPairedOrUnvisited P e₂) := by
  ext ψ x; simp only [mul_apply_eq_comp, qubitPairedOrUnvisited_apply]; by_cases h1 : x e₁ = false
    ∨ x (P.bar e₁) = true <;> by_cases h2 : x e₂ = false ∨ x (P.bar e₂) = true <;> simp [h1, h2]

private lemma vecPairedOrUnvisited_pairwise {n : ℕ} {R : Type*} [CommRing R] (P : Pairing n)
    (S : Finset (Fin (2 * n))) : (S : Set (Fin (2 * n))).Pairwise
      (Function.onFun Commute (vecPairedOrUnvisited (R := R) P)) :=
  fun e₁ _ e₂ _ _ ↦ vecPairedOrUnvisited_commute P e₁ e₂
private lemma qubitPairedOrUnvisited_pairwise {n : ℕ} (P : Pairing n) (S : Finset (Fin (2 * n))) :
    (S : Set (Fin (2 * n))).Pairwise (Function.onFun Commute (qubitPairedOrUnvisited P)) :=
  fun e₁ _ e₂ _ _ ↦ qubitPairedOrUnvisited_commute P e₁ e₂

private theorem qubitNoncommProd_ofLp {m : ℕ} {ι : Type*} (S : Finset ι)
    (Q : ι → QuantumInformation.QubitSpace m →ₗ[ℂ] QuantumInformation.QubitSpace m)
    (V : ι → ((Fin m → Bool) → ℂ) →ₗ[ℂ] ((Fin m → Bool) → ℂ))
    (hQ : (S : Set ι).Pairwise (Function.onFun Commute Q))
    (hV : (S : Set ι).Pairwise (Function.onFun Commute V))
    (hstep : ∀ i ∈ S, ∀ φ : QuantumInformation.QubitSpace m, (Q i φ).ofLp = V i φ.ofLp)
    (ψ : QuantumInformation.QubitSpace m) :
    (S.noncommProd Q hQ ψ).ofLp = S.noncommProd V hV ψ.ofLp := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.noncommProd_cons, mul_apply_eq_comp]
    rw [hstep a (Finset.mem_cons_self ..), ih _ _ (fun i hi ↦ hstep i (Finset.mem_cons_of_mem hi))]

private theorem vecNoncommProd_diag_apply {m : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (S : Finset ι) (F : ι → ((Fin m → Bool) → R) →ₗ[R] ((Fin m → Bool) → R))
    (P : ι → (Fin m → Bool) → Prop) [∀ i x, Decidable (P i x)]
    (hF : ∀ i ∈ S, ∀ ψ x, F i ψ x = if P i x then ψ x else 0)
    (hcomm : (S : Set ι).Pairwise (Function.onFun Commute F))
    (ψ : (Fin m → Bool) → R) (x : Fin m → Bool) :
    (S.noncommProd F hcomm ψ) x = if ∀ i ∈ S, P i x then ψ x else 0 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.noncommProd_cons, mul_apply_eq_comp, hF a (Finset.mem_cons_self ..),
      ih (fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))
        (hcomm.mono fun _ ↦ Finset.mem_cons.2 ∘ .inr)]
    by_cases ha : P a x <;> simp [ha]

/-- New-head filter operator `\hat{\bar{P}}^0_{h₂} \hat{P}^1_{\bar{h}_2}
\prod_{e < \bar{h}_2} [\hat{P}^1_{\bar{e}} \hat{P}^1_e + \hat{P}^0_e]` (`eq:new_head_vector`). -/
def vecNewHeadOp {n : ℕ} {R : Type*} [CommRing R] (P : Pairing n) (h₂ : Fin (2 * n)) :
    ((Fin (2 * n) → Bool) → R) →ₗ[R] ((Fin (2 * n) → Bool) → R) :=
  vecP0Bar h₂ ∘ₗ vecP1 (P.bar h₂) ∘ₗ
    ((Finset.univ.filter (fun e ↦ e < P.bar h₂)).noncommProd
      (vecPairedOrUnvisited P) (vecPairedOrUnvisited_pairwise P _))

/-- New-head filter operator (`eq:new_head_vector`) on `QubitSpace (2 * n)`. -/
def qubitNewHeadOp {n : ℕ} (P : Pairing n) (h₂ : Fin (2 * n)) :
    QuantumInformation.QubitSpace (2 * n) →ₗ[ℂ] QuantumInformation.QubitSpace (2 * n) :=
  flip01Op h₂ ∘ₗ proj1Op (P.bar h₂) ∘ₗ
    ((Finset.univ.filter (fun e ↦ e < P.bar h₂)).noncommProd
      (qubitPairedOrUnvisited P) (qubitPairedOrUnvisited_pairwise P _))

private theorem cos2NextHead?_eq_some_bitstring_iff {n : ℕ} (P : Pairing n)
    (h₂ : Fin (2 * n)) (x : Fin (2 * n) → Bool) :
    cos2NextHead? P (bitstringToFinset x) = some h₂ ↔ x h₂ = false ∧
      x (P.bar h₂) = true ∧ ∀ e < P.bar h₂, x e = false ∨ x (P.bar e) = true := by
  rw [cos2NextHead?_eq_some_iff]; simp only [mem_bitstringToFinset, Bool.not_eq_true]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun e he ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun w hw hnw ↦ ?_⟩⟩
  · by_contra hc; push Not at hc
    exact absurd (h3 e (Bool.eq_true_of_not_eq_false hc.1) (Bool.eq_false_iff.mpr hc.2))
      (not_le_of_gt he)
  · by_contra hlt; rcases h3 w (lt_of_not_ge hlt) with hwf | hbw <;> simp_all

theorem vecNewHeadOp_apply {n : ℕ} {R : Type*} [CommRing R] (P : Pairing n) (h₂ : Fin (2 * n))
    (ψ : (Fin (2 * n) → Bool) → R) (y : Fin (2 * n) → Bool) :
    vecNewHeadOp P h₂ ψ y =
      if y h₂ = true ∧ cos2NextHead? P ((bitstringToFinset y).erase h₂) = some h₂ then
        ψ (Function.update y h₂ false)
      else 0 := by
  dsimp only [vecNewHeadOp]; rw [LinearMap.comp_apply, LinearMap.comp_apply, vecP0Bar_apply]
  by_cases hy : y h₂ = true
  · have hbf : QuantumInformation.bitFlip h₂ y = Function.update y h₂ false := by
      rw [QuantumInformation.bitFlip_apply, hy]; rfl
    rw [vecP1_apply, vecNoncommProd_diag_apply _ _ (fun e x ↦ x e = false ∨ x (P.bar e) = true)
      (fun e _ φ x ↦ vecPairedOrUnvisited_apply P e φ x), hbf]
    have hiff := cos2NextHead?_eq_some_bitstring_iff P h₂ (Function.update y h₂ false)
    rw [bitstringToFinset_update_false, Function.update_self] at hiff
    simp only [hy, ↓reduceIte, true_and, Finset.mem_filter, Finset.mem_univ]
    by_cases hc : cos2NextHead? P ((bitstringToFinset y).erase h₂) = some h₂
    · obtain ⟨_, hb, hlt⟩ := hiff.mp hc
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hb).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), ite_eq_left_iff.mpr (fun h ↦ (h hc).elim)]
    · simp only [hc, ↓reduceIte]
      split_ifs with h1 h2 <;> [exact (hc (hiff.mpr ⟨rfl, h1, h2⟩)).elim; rfl; rfl]
  · simp [hy]

theorem qubitNewHeadOp_ofLp {n : ℕ} (P : Pairing n) (h₂ : Fin (2 * n))
    (ψ : QuantumInformation.QubitSpace (2 * n)) :
    (qubitNewHeadOp P h₂ ψ).ofLp = vecNewHeadOp P h₂ ψ.ofLp := by
  dsimp only [qubitNewHeadOp, vecNewHeadOp]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    flip01Op_ofLp, proj1Op_ofLp]
  congr 2; exact qubitNoncommProd_ofLp _ _ _ _ _ (fun e _ φ ↦ by ext x; simp) ψ

theorem qubitNewHeadOp_apply {n : ℕ} (P : Pairing n) (h₂ : Fin (2 * n))
    (ψ : QuantumInformation.QubitSpace (2 * n)) (y : Fin (2 * n) → Bool) :
    (qubitNewHeadOp P h₂ ψ).ofLp y =
      if y h₂ = true ∧ cos2NextHead? P ((bitstringToFinset y).erase h₂) = some h₂ then
        ψ.ofLp (Function.update y h₂ false)
      else 0 := by rw [qubitNewHeadOp_ofLp, vecNewHeadOp_apply]

/-- Key algebraic filter identity (`eq:new_head_vector`) on `(Fin (2 * n) → Bool) → R`:
`\hat{\bar{P}}^0_{h₂} \hat{P}^1_{\bar{h}_2} \prod_{e < \bar{h}_2} [...] |x⟩` yields
`|Function.update x h₂ true⟩` iff `cos2NextHead? P V_x = some h₂`, and `0` otherwise. -/
theorem vecNewHeadFilter_basis {n : ℕ} {R : Type*} [CommRing R] (P : Pairing n)
    (h₂ : Fin (2 * n)) (x : Fin (2 * n) → Bool) :
    vecNewHeadOp P h₂ (vecBasis x : (Fin (2 * n) → Bool) → R) =
      if cos2NextHead? P (bitstringToFinset x) = some h₂ then
        vecBasis (Function.update x h₂ true)
      else 0 := by
  ext y; rw [vecNewHeadOp_apply]
  by_cases hnext : cos2NextHead? P (bitstringToFinset x) = some h₂
  · have hnot := cos2NextHead?_not_mem hnext
    have hx0 : x h₂ = false := Bool.eq_false_of_not_eq_true (by simpa using hnot)
    simp only [hnext, ↓reduceIte, vecBasis_apply]
    by_cases hy : y = Function.update x h₂ true
    · subst hy; have hup : Function.update (Function.update x h₂ true) h₂ false = x := by
        ext e; by_cases he : e = h₂ <;> simp [he, hx0]
      simp [bitstringToFinset_update_true, Finset.erase_insert hnot, hnext, hup]
    · by_cases hyh : y h₂ = true
      · have hne : Function.update y h₂ false ≠ x := fun h ↦ hy <| by
          ext e; by_cases he : e = h₂ <;>
            [ (subst he; simp [hyh]); simpa [he] using congr_fun h e ]
        simp [hy, hyh, hne]
      · simp [hy, hyh]
  · simp only [hnext, ↓reduceIte, Pi.zero_apply, vecBasis_apply]
    split_ifs with hcond hup <;> try rfl
    exact (hnext (by rw [← hup, bitstringToFinset_update_false]; exact hcond.2)).elim

/-- Key algebraic filter identity (`eq:new_head_vector`) on `QubitSpace (2 * n)`. -/
theorem qubitNewHeadFilter_ket {n : ℕ} (P : Pairing n) (h₂ : Fin (2 * n)) (x : Fin (2 * n) → Bool) :
    qubitNewHeadOp P h₂ (QuantumInformation.ket x) =
      if cos2NextHead? P (bitstringToFinset x) = some h₂ then
        QuantumInformation.ket (Function.update x h₂ true)
      else 0 := by
  ext y; rw [qubitNewHeadOp_ofLp, ket_ofLp_eq_vecBasis, vecNewHeadFilter_basis]; split_ifs <;> simp

/-- Terminal projection `\prod_e \hat{P}^1_e` onto `|1...1⟩` on `(Fin (2 * n) → Bool) → R`. -/
def vecAllOnesProj (n : ℕ) {R : Type*} [CommRing R] :
    ((Fin (2 * n) → Bool) → R) →ₗ[R] ((Fin (2 * n) → Bool) → R) :=
  (Finset.univ : Finset (Fin (2 * n))).noncommProd vecP1 (fun e₁ _ e₂ _ _ ↦ vecP1_commute e₁ e₂)
/-- Terminal projection `\prod_e \hat{P}^1_e` onto `|1...1⟩` on `QubitSpace (2 * n)`. -/
def qubitAllOnesProj (n : ℕ) :
    QuantumInformation.QubitSpace (2 * n) →ₗ[ℂ] QuantumInformation.QubitSpace (2 * n) :=
  (Finset.univ : Finset (Fin (2 * n))).noncommProd proj1Op (fun e₁ _ e₂ _ _ ↦ proj1Op_commute e₁ e₂)

@[simp] theorem vecAllOnesProj_apply (n : ℕ) {R : Type*} [CommRing R]
    (ψ : (Fin (2 * n) → Bool) → R) (x : Fin (2 * n) → Bool) :
    vecAllOnesProj n ψ x = if x = (fun _ ↦ true) then ψ x else 0 := by
  refine (vecNoncommProd_diag_apply Finset.univ vecP1 (fun e x ↦ x e = true)
    (fun e _ φ x ↦ vecP1_apply e φ x) _ ψ x).trans ?_; simp [funext_iff]
theorem vecAllOnesProj_eq_smul_basis (n : ℕ) {R : Type*} [CommRing R]
    (ψ : (Fin (2 * n) → Bool) → R) :
    vecAllOnesProj n ψ = ψ (fun _ ↦ true) • vecBasis (fun _ ↦ true) := by
  ext x; simp [vecBasis_apply]; split_ifs with h <;> simp [h]
theorem qubitAllOnesProj_ofLp (n : ℕ) (ψ : QuantumInformation.QubitSpace (2 * n)) :
    (qubitAllOnesProj n ψ).ofLp = vecAllOnesProj n ψ.ofLp :=
  qubitNoncommProd_ofLp _ _ _ _ _ (fun _ _ _ ↦ rfl) ψ
theorem qubitAllOnesProj_eq_smul_ket (n : ℕ) (ψ : QuantumInformation.QubitSpace (2 * n)) :
    qubitAllOnesProj n ψ =
      ψ.ofLp (fun _ ↦ true) • QuantumInformation.ket (fun _ : Fin (2 * n) ↦ true) := by
  ext x; rw [qubitAllOnesProj_ofLp, vecAllOnesProj_eq_smul_basis]; simp

/-! ### Part 3: Vector CoS-2 layered DP and scalar equivalence (Eqs. (3)-(4)) -/

/-- Initial vector at level `0` of Vector CoS-2 over `(Fin (2 * n) → Bool) → R`. -/
def vecCos2Init (n : ℕ) {R : Type*} [CommRing R] : Option (MVNode n) → ((Fin (2 * n) → Bool) → R)
  | none => if n = 0 then vecBasis (fun _ ↦ true) else 0
  | some u => if hn : 0 < n then
      let v₀ : Fin (2 * n) := ⟨0, by omega⟩
      if u = ⟨v₀, v₀⟩ then vecBasis (fun e ↦ decide (e = v₀)) else 0
    else 0
/-- Initial vector at level `0` of Vector CoS-2 on `QuantumInformation.QubitSpace (2 * n)`. -/
noncomputable def qubitCos2Init (n : ℕ) : Option (MVNode n) → QuantumInformation.QubitSpace (2 * n)
  | none => if n = 0 then QuantumInformation.ket (fun _ ↦ true) else 0
  | some u => if hn : 0 < n then
      let v₀ : Fin (2 * n) := ⟨0, by omega⟩
      if u = ⟨v₀, v₀⟩ then QuantumInformation.ket (fun e ↦ decide (e = v₀)) else 0
    else 0
theorem qubitCos2Init_ofLp (n : ℕ) (a : Option (MVNode n)) :
    (qubitCos2Init n a).ofLp = vecCos2Init n a := by
  rcases a with _ | u <;> dsimp only [qubitCos2Init, vecCos2Init] <;>
    split_ifs <;> simp [ket_ofLp_eq_vecBasis]

/-- Directed edge operator from level `l` to `l + 1` in Vector CoS-2 over
`(Fin (2 * n) → Bool) → R` (Eqs. (3)-(4)). -/
def vecCos2EdgeOp (n : ℕ) (P : Pairing n) (N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (l : Fin (2 * n)) :
    Option (MVNode n) → Option (MVNode n) →
      (((Fin (2 * n) → Bool) → R) →ₗ[R] ((Fin (2 * n) → Bool) → R))
  | some u, some v => if l.val + 1 < 2 * n then
      (if u.head = v.head then g u.curr v.curr • vecP0Bar v.curr else 0) +
        (if v.head = v.curr then (-(N : R) * g u.curr u.head) • vecNewHeadOp P v.head else 0)
    else 0
  | some u, none =>
    if l.val + 1 = 2 * n then (-(N : R) * g u.curr u.head) • vecAllOnesProj n else 0
  | none, _ => 0

/-- Directed edge operator from level `l` to `l + 1` in Vector CoS-2 on `QubitSpace (2 * n)`. -/
def qubitCos2EdgeOp (n : ℕ) (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (l : Fin (2 * n)) :
    Option (MVNode n) → Option (MVNode n) →
      (QuantumInformation.QubitSpace (2 * n) →ₗ[ℂ] QuantumInformation.QubitSpace (2 * n))
  | some u, some v => if l.val + 1 < 2 * n then
      (if u.head = v.head then g u.curr v.curr • flip01Op v.curr else 0) +
        (if v.head = v.curr then (-(N : ℂ) * g u.curr u.head) • qubitNewHeadOp P v.head else 0)
    else 0
  | some u, none =>
    if l.val + 1 = 2 * n then (-(N : ℂ) * g u.curr u.head) • qubitAllOnesProj n else 0
  | none, _ => 0

theorem vecCos2EdgeOp_newElement {n : ℕ} (P : Pairing n) (N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (l : Fin (2 * n)) (hl : l.val + 1 < 2 * n)
    (u v : MVNode n) (hhead : u.head = v.head) (hne : v.head ≠ v.curr) :
    vecCos2EdgeOp n P N g l (some u) (some v) = g u.curr v.curr • vecP0Bar v.curr := by
  simp [vecCos2EdgeOp, hl, hhead, hne]
theorem qubitCos2EdgeOp_newElement {n : ℕ} (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (l : Fin (2 * n)) (hl : l.val + 1 < 2 * n)
    (u v : MVNode n) (hhead : u.head = v.head) (hne : v.head ≠ v.curr) :
    qubitCos2EdgeOp n P N g l (some u) (some v) = g u.curr v.curr • flip01Op v.curr := by
  simp [qubitCos2EdgeOp, hl, hhead, hne]
theorem vecCos2EdgeOp_N1_newHead {n : ℕ} (P : Pairing n) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (l : Fin (2 * n)) (hl : l.val + 1 < 2 * n)
    (u v : MVNode n) (hne : u.head ≠ v.head) (hvv : v.head = v.curr) :
    vecCos2EdgeOp n P 1 g l (some u) (some v) = -g u.curr u.head • vecNewHeadOp P v.head := by
  simp [vecCos2EdgeOp, hl, hvv, hvv ▸ hne]
theorem qubitCos2EdgeOp_N1_newHead {n : ℕ} (P : Pairing n)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (l : Fin (2 * n)) (hl : l.val + 1 < 2 * n)
    (u v : MVNode n) (hne : u.head ≠ v.head) (hvv : v.head = v.curr) :
    qubitCos2EdgeOp n P 1 g l (some u) (some v) = -g u.curr u.head • qubitNewHeadOp P v.head := by
  simp [qubitCos2EdgeOp, hl, hvv, hvv ▸ hne]
theorem qubitCos2EdgeOp_ofLp {n : ℕ} (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (l : Fin (2 * n))
    (a b : Option (MVNode n)) (ψ : QuantumInformation.QubitSpace (2 * n)) :
    (qubitCos2EdgeOp n P N g l a b ψ).ofLp = vecCos2EdgeOp n P N g l a b ψ.ofLp := by
  rcases a with _ | u <;> rcases b with _ | v
  · simp [qubitCos2EdgeOp, vecCos2EdgeOp]
  · simp [qubitCos2EdgeOp, vecCos2EdgeOp]
  · dsimp only [qubitCos2EdgeOp, vecCos2EdgeOp]; split_ifs <;> simp [qubitAllOnesProj_ofLp]
  · dsimp only [qubitCos2EdgeOp, vecCos2EdgeOp]
    split_ifs <;> simp [flip01Op_ofLp, qubitNewHeadOp_ofLp]

/-- DP state vectors at each level and node of Vector CoS-2 over `(Fin (2 * n) → Bool) → R`. -/
noncomputable def vecCos2NodeVal (n : ℕ) (P : Pairing n) (N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    Fin (2 * n + 1) → Option (MVNode n) → ((Fin (2 * n) → Bool) → R) :=
  Fin.induction (vecCos2Init n)
    (fun l ih b ↦ ∑ a : Option (MVNode n), vecCos2EdgeOp n P N g l a b (ih a))
/-- DP state vectors at each level and node of Vector CoS-2 on `QubitSpace (2 * n)`. -/
noncomputable def qubitCos2NodeVal (n : ℕ) (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    Fin (2 * n + 1) → Option (MVNode n) → QuantumInformation.QubitSpace (2 * n) :=
  Fin.induction (qubitCos2Init n)
    (fun l ih b ↦ ∑ a : Option (MVNode n), qubitCos2EdgeOp n P N g l a b (ih a))

@[simp] theorem vecCos2NodeVal_zero (n : ℕ) (P : Pairing n) (N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (a : Option (MVNode n)) :
    vecCos2NodeVal n P N g 0 a = vecCos2Init n a := by simp [vecCos2NodeVal]
@[simp] theorem vecCos2NodeVal_succ (n : ℕ) (P : Pairing n) (N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (l : Fin (2 * n)) (b : Option (MVNode n)) :
    vecCos2NodeVal n P N g l.succ b = ∑ a : Option (MVNode n),
      vecCos2EdgeOp n P N g l a b (vecCos2NodeVal n P N g l.castSucc a) := by simp [vecCos2NodeVal]
@[simp] theorem qubitCos2NodeVal_zero (n : ℕ) (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (a : Option (MVNode n)) :
    qubitCos2NodeVal n P N g 0 a = qubitCos2Init n a := by simp [qubitCos2NodeVal]
@[simp] theorem qubitCos2NodeVal_succ (n : ℕ) (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (l : Fin (2 * n)) (b : Option (MVNode n)) :
    qubitCos2NodeVal n P N g l.succ b = ∑ a : Option (MVNode n), qubitCos2EdgeOp n P N g l a b
      (qubitCos2NodeVal n P N g l.castSucc a) := by simp [qubitCos2NodeVal]
theorem qubitCos2NodeVal_ofLp (n : ℕ) (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) (l : Fin (2 * n + 1)) (a : Option (MVNode n)) :
    (qubitCos2NodeVal n P N g l a).ofLp = vecCos2NodeVal n P N g l a := by
  induction l using Fin.induction generalizing a with
  | zero => simp [qubitCos2Init_ofLp]
  | succ l ih =>
    ext x; simp only [qubitCos2NodeVal_succ, vecCos2NodeVal_succ, WithLp.ofLp_sum,
      Finset.sum_apply]; exact Finset.sum_congr rfl fun b _ ↦ by rw [qubitCos2EdgeOp_ofLp, ih b]

/-- Terminal result vector `|ψ_result⟩` stored at `none` on the final level `2 * n`. -/
noncomputable def vecCos2Total (n : ℕ) (P : Pairing n) (N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : (Fin (2 * n) → Bool) → R :=
  vecCos2NodeVal n P N g (Fin.last (2 * n)) none
/-- Terminal result ket `|ψ_result⟩` on `QuantumInformation.QubitSpace (2 * n)`. -/
noncomputable def qubitCos2Total (n : ℕ) (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) : QuantumInformation.QubitSpace (2 * n) :=
  qubitCos2NodeVal n P N g (Fin.last (2 * n)) none
theorem qubitCos2Total_ofLp (n : ℕ) (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    (qubitCos2Total n P N g).ofLp = vecCos2Total n P N g :=
  qubitCos2NodeVal_ofLp n P N g (Fin.last (2 * n)) none

/-- Transparent scalar CoS-2 layered DAG over `CoS2Node n`, matching `cos2Graph`. -/
def scalarCos2Graph (n : ℕ) (P : Pairing n) (N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : LayeredDAG (2 * n) (CoS2Node n) R where
  init x := if hn : 0 < n then
      let v₀ : Fin (2 * n) := ⟨0, by omega⟩; if x = some ⟨v₀, v₀, {v₀}⟩ then 1 else 0
    else if x = none then 1 else 0
  weight l a b := if l.val + 1 < 2 * n then match a, b with
      | some s, some s' =>
        (if cos2Step P s false s'.curr = some s' then g s.curr s'.curr else 0) +
          (if cos2Step P s true s'.curr = some s' then -(N : R) * g s.curr s.head else 0)
      | _, _ => 0
    else match a, b with
      | some s, none => if s.visited = Finset.univ then -(N : R) * g s.curr s.head else 0
      | _, _ => 0

private def coS2StateEquiv (n : ℕ) : CoS2State n ≃ MVNode n × Finset (Fin (2 * n)) where
  toFun s := (⟨s.head, s.curr⟩, s.visited)
  invFun p := ⟨p.1.head, p.1.curr, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem scalarCos2Graph_eval_eq_connected_sum (n : ℕ) (P : Pairing n)
    [DecidablePred (IsConnectedPerm P)] (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (scalarCos2Graph n P N g).totalVal =
      ∑ σ ∈ Finset.univ.filter (IsConnectedPerm P),
        (Equiv.Perm.sign σ : R) * (N : R) ^ permNumCycles σ * permWeight g σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htot : (scalarCos2Graph 0 P N g).totalVal = 1 := by
      rw [LayeredDAG.totalVal_def, Fin.last_zero, Fintype.sum_option]; simp [scalarCos2Graph]
    have hfilt : (Finset.univ.filter (IsConnectedPerm P) : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Equiv.ext fun x ↦ Fin.elim0 x,
        fun h ↦ by subst h; rw [isConnectedPerm_def]; intro x; exact Fin.elim0 x⟩
    rw [htot, hfilt, Finset.sum_singleton, permNumCycles_zero_one, permWeight_def]; simp
  let s₀ : CoS2State n := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
  rw [optionDAG_totalVal_eq_sum_walks hn (N : R) g s₀ CoS2State.curr CoS2State.head rfl rfl
    (cos2Step P) (cos2Step_curr P) (cos2Step_head P) (cos2Step_disj P)
    (fun s : CoS2State n ↦ s.visited = Finset.univ) (scalarCos2Graph n P N g)
    (fun x ↦ by simp [scalarCos2Graph, hn, s₀]) (fun l hl s s' ↦ by simp [scalarCos2Graph, hl])
    (fun l hl a b ↦ by
      simp only [scalarCos2Graph, show ¬ l.val + 1 < 2 * n by omega, ↓reduceIte]
      cases a <;> cases b <;> simp)
    (fun l b ↦ by simp only [scalarCos2Graph]; split_ifs <;> rfl)
    (fun l hl a ↦ by simp only [scalarCos2Graph, hl, ↓reduceIte])]
  refine sum_cos2Walks_eq_perm_sum hn P N g s₀ (cos2Step P)
    (fun s : CoS2State n ↦ s.visited = Finset.univ) (IsConnectedPerm P) (fun w ↦ ?_) (fun _ h ↦ h)
  have hs := evalStepSeq_cos2Step_spec hn P w
  refine ⟨fun ⟨s, hev, hvis⟩ ↦ ?_, fun ⟨hcan, huniv, _⟩ ↦ ?_⟩
  · have huniv : ∀ x, x ∈ (walkCycles w).flatten := fun x ↦
      List.mem_toFinset.mp ((hs.2 s hev).1 ▸ hvis ▸ Finset.mem_univ x)
    exact ⟨(hs.1.mp ⟨s, hev⟩).2, huniv, isCoS2CycleList_connected hn P (hs.1.mp ⟨s, hev⟩).2 huniv⟩
  · obtain ⟨s, hev⟩ := hs.1.mpr ⟨walkCycles_head_zero_of_isCoS2 hcan, hcan⟩
    exact ⟨s, hev, (hs.2 s hev).1 ▸
      Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (huniv x)⟩

theorem scalarCos2Graph_totalVal_eq_cos2Graph (n : ℕ) (P : Pairing n) (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (scalarCos2Graph n P N g).totalVal = (cos2Graph n P N g).totalVal := by
  classical
  rw [scalarCos2Graph_eval_eq_connected_sum, cos2Graph_eval_eq_connected_sum]

private lemma cos2Step_props {n : ℕ} {P : Pairing n} {s s' : CoS2State n} {b : Bool}
    {v : Fin (2 * n)} (hs : cos2Step P s b v = some s') :
    v ∉ s.visited ∧ s'.visited = insert v s.visited ∧ s'.curr = v ∧
      (s'.head = s.head ∨ s'.head = v) := by
  cases b <;> [obtain ⟨hnv, _, rfl⟩ := (cos2Step_false_eq_some_iff P s v s').mp hs;
    obtain ⟨hnv, _, rfl⟩ := (cos2Step_true_eq_some_iff P s v s').mp hs] <;> simp [hnv]

private lemma cos2Step_eq_bitstring_iff {n : ℕ} {P : Pairing n} {u v : MVNode n}
    {V : Finset (Fin (2 * n))} {y : Fin (2 * n) → Bool} {b : Bool} :
    cos2Step P ⟨u.head, u.curr, V⟩ b v.curr =
        some ⟨v.head, v.curr, bitstringToFinset y⟩ ↔
      y v.curr = true ∧ V = (bitstringToFinset y).erase v.curr ∧
        (if b then v.head = v.curr ∧ cos2NextHead? P V = some v.curr
         else u.head = v.head ∧ v.curr ≠ v.head) := by
  cases b <;> [rw [cos2Step_false_eq_some_iff]; rw [cos2Step_true_eq_some_iff]] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨fun ⟨hnv, hc, h⟩ ↦ ?_, fun ⟨hyv, hV, h1, hc⟩ ↦ ?_⟩
  · have h1 := (CoS2State.mk.inj h).1; have h3 := (CoS2State.mk.inj h).2.2
    exact ⟨(mem_bitstringToFinset y v.curr).mp (h3 ▸ Finset.mem_insert_self _ _),
      by rw [← Finset.erase_insert hnv, ← h3], h1.symm, h1 ▸ hc⟩
  · subst hV; exact ⟨Finset.notMem_erase _ _, h1 ▸ hc,
      by rw [h1, Finset.insert_erase ((mem_bitstringToFinset y v.curr).mpr hyv)]⟩
  · have h1 := (CoS2State.mk.inj h).1; have h3 := (CoS2State.mk.inj h).2.2
    exact ⟨(mem_bitstringToFinset y v.curr).mp (h3 ▸ Finset.mem_insert_self _ _),
      by rw [← Finset.erase_insert hnv, ← h3], h1, hc⟩
  · subst hV; exact ⟨Finset.notMem_erase _ _, hc,
      by rw [h1, Finset.insert_erase ((mem_bitstringToFinset y v.curr).mpr hyv)]⟩

private theorem scalarCos2Graph_nodeVal_eq_zero_of_inv {n : ℕ} (P : Pairing n) (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    ∀ (l : Fin (2 * n + 1)) (s : CoS2State n),
      (s.head ∉ s.visited ∨ s.curr ∉ s.visited ∨ s.visited.card ≠ l.val + 1) →
      (scalarCos2Graph n P N g).nodeVal l (some s) = 0 := by
  intro l; induction l using Fin.induction with
  | zero =>
    intro s hs; rw [LayeredDAG.nodeVal_zero]; dsimp only [scalarCos2Graph]
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte, Option.some.injEq]
      split_ifs with heq <;> [ (subst heq; rcases hs with h | h | h <;> simp at h); rfl ]
    · simp [hn]
  | succ l ih =>
    intro s' hs'; rw [LayeredDAG.nodeVal_succ]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases a with _ | s; · simp [scalarCos2Graph]
    by_cases hinv : s.head ∉ s.visited ∨ s.curr ∉ s.visited ∨ s.visited.card ≠ l.castSucc.val + 1
    · rw [ih s hinv, zero_mul]
    · push Not at hinv; dsimp only [scalarCos2Graph]
      by_cases hlt : l.val + 1 < 2 * n
      · have hne : ∀ b : Bool, cos2Step P s b s'.curr ≠ some s' := fun b hstep ↦ by
          obtain ⟨hnv, hvis, _, hhd⟩ := cos2Step_props hstep
          rcases hs' with h | h | h
          · exact h (hvis ▸ hhd.elim (fun e ↦ e ▸ Finset.mem_insert_of_mem hinv.1)
              (fun e ↦ e ▸ Finset.mem_insert_self _ _))
          · exact h (hvis ▸ Finset.mem_insert_self _ _)
          · exact h (by rw [hvis, Finset.card_insert_of_notMem hnv, hinv.2.2]; rfl)
        simp [hlt, hne false, hne true]
      · simp [hlt]

private theorem scalarCos2Graph_step_sum {n : ℕ} (P : Pairing n) (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (l : Fin (2 * n)) (hlt : l.val + 1 < 2 * n) (v : MVNode n) (y : Fin (2 * n) → Bool) :
    let G := scalarCos2Graph n P N g
    (∑ a : CoS2Node n, G.nodeVal l.castSucc a *
        G.weight l a (some ⟨v.head, v.curr, bitstringToFinset y⟩)) =
    ∑ u : MVNode n, if y v.curr = true then
        G.nodeVal l.castSucc (some ⟨u.head, u.curr, (bitstringToFinset y).erase v.curr⟩) *
          ((if u.head = v.head ∧ v.curr ≠ v.head then g u.curr v.curr else 0) +
            (if v.head = v.curr ∧
                cos2NextHead? P ((bitstringToFinset y).erase v.curr) = some v.curr then
              -(N : R) * g u.curr u.head else 0))
      else 0 := by
  intro G; rw [Fintype.sum_option]
  rw [show G.nodeVal l.castSucc none *
      G.weight l none (some ⟨v.head, v.curr, bitstringToFinset y⟩) = 0 by
        simp [G, scalarCos2Graph],
    zero_add, Fintype.sum_equiv (coS2StateEquiv n) _ (fun p ↦ G.nodeVal l.castSucc
      (some ⟨p.1.head, p.1.curr, p.2⟩) * G.weight l (some ⟨p.1.head, p.1.curr, p.2⟩)
      (some ⟨v.head, v.curr, bitstringToFinset y⟩)) (fun ⟨_, _, _⟩ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; by_cases hyv : y v.curr = true
  · simp only [hyv, ↓reduceIte]; rw [Finset.sum_eq_single ((bitstringToFinset y).erase v.curr)]
    · simp [G, scalarCos2Graph, hlt, cos2Step_eq_bitstring_iff, hyv]
    · intro V _ hVne; simp [G, scalarCos2Graph, hlt, cos2Step_eq_bitstring_iff, hVne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hyv, Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_eq_zero fun V _ ↦ by
      simp [G, scalarCos2Graph, hlt, cos2Step_eq_bitstring_iff, hyv]

/-- Level-by-level coordinate equivalence between `vecCos2NodeVal` and `scalarCos2Graph`:
at every level `l`, node `some u`, and bitstring `x`, the vector amplitude equals
`(scalarCos2Graph n P N g).nodeVal l (some ⟨u.head, u.curr, bitstringToFinset x⟩)`. -/
theorem vecCos2NodeVal_eq_scalarCos2Graph_nodeVal (n : ℕ) (P : Pairing n) (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    ∀ (l : Fin (2 * n + 1)) (u : MVNode n) (x : Fin (2 * n) → Bool),
      vecCos2NodeVal n P N g l (some u) x =
        (scalarCos2Graph n P N g).nodeVal l (some ⟨u.head, u.curr, bitstringToFinset x⟩) := by
  intro l; induction l using Fin.induction with
  | zero =>
    intro u x; rw [vecCos2NodeVal_zero, LayeredDAG.nodeVal_zero]
    dsimp only [vecCos2Init, scalarCos2Graph]; by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte, Option.some.injEq, CoS2State.mk.injEq]
      by_cases hu : u = ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
      · subst hu; by_cases hx : x = fun e ↦ decide (e = ⟨0, by omega⟩)
        · subst hx; simp [Finset.ext_iff]
        · have hne : bitstringToFinset x ≠ {⟨0, by omega⟩} := fun h ↦ hx <| funext fun e ↦ by
            have := Finset.ext_iff.mp h e
            simp only [mem_bitstringToFinset, Finset.mem_singleton] at this
            cases hxe : x e <;> simp_all
          simp [vecBasis_apply, hx, hne]
      · have hne : ¬ (u.head = ⟨0, by omega⟩ ∧ u.curr = ⟨0, by omega⟩ ∧
            bitstringToFinset x = {⟨0, by omega⟩}) := fun ⟨h1, h2, _⟩ ↦ hu (MVNode.ext h1 h2)
        simp [hu, hne]
    · simp [hn]
  | succ l ih =>
    intro v y; rw [vecCos2NodeVal_succ, LayeredDAG.nodeVal_succ]
    by_cases hlt : l.val + 1 < 2 * n
    · have hlhs : ∀ u : MVNode n, (vecCos2EdgeOp n P N g l (some u) (some v)
          (vecCos2NodeVal n P N g l.castSucc (some u))) y = (if u.head = v.head then
            g u.curr v.curr * (vecP0Bar v.curr (vecCos2NodeVal n P N g l.castSucc (some u))) y
          else 0) + (if v.head = v.curr then (-(N : R) * g u.curr u.head) *
            (vecNewHeadOp P v.head (vecCos2NodeVal n P N g l.castSucc (some u))) y else 0) :=
        fun u ↦ by dsimp only [vecCos2EdgeOp]; simp only [hlt, ↓reduceIte, LinearMap.add_apply,
          Pi.add_apply]; split_ifs <;> simp
      rw [Finset.sum_apply, Fintype.sum_option,
        show (vecCos2EdgeOp n P N g l none (some v) (vecCos2NodeVal n P N g l.castSucc none)) y = 0
          by simp [vecCos2EdgeOp], zero_add, scalarCos2Graph_step_sum P N g l hlt v y]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [hlhs u]; by_cases hyv : y v.curr = true
      · have hp0 : (vecP0Bar v.curr (vecCos2NodeVal n P N g l.castSucc (some u))) y =
            (scalarCos2Graph n P N g).nodeVal l.castSucc
              (some ⟨u.head, u.curr, (bitstringToFinset y).erase v.curr⟩) := by
          rw [vecP0Bar_apply, ite_eq_left_iff.mpr (fun h ↦ (h hyv).elim),
            show QuantumInformation.bitFlip v.curr y = Function.update y v.curr false by
              rw [QuantumInformation.bitFlip_apply, hyv]; rfl,
            ih u, bitstringToFinset_update_false]
        simp only [hyv, ↓reduceIte, hp0]; by_cases hvv : v.head = v.curr
        · by_cases huv : u.head = v.curr
          · have hz : (scalarCos2Graph n P N g).nodeVal l.castSucc
                (some ⟨u.head, u.curr, (bitstringToFinset y).erase v.curr⟩) = 0 :=
              scalarCos2Graph_nodeVal_eq_zero_of_inv P N g l.castSucc _
                (Or.inl (huv ▸ Finset.notMem_erase _ _))
            simp only [vecNewHeadOp_apply, hvv, hyv, true_and, ne_self_iff_false, and_false,
              ih u, bitstringToFinset_update_false, hz]; split_ifs <;> simp
          · simp only [vecNewHeadOp_apply, hvv, hyv, true_and, huv, ↓reduceIte, zero_add,
              ne_self_iff_false, and_false, ih u, bitstringToFinset_update_false]
            split_ifs <;> ring
        · by_cases huv : u.head = v.head <;> simp [huv, hvv, Ne.symm hvv, mul_comm]
      · by_cases hvv : v.head = v.curr <;> simp [hyv, hvv, vecNewHeadOp_apply]
    · rw [Finset.sum_apply]; simp [vecCos2EdgeOp, scalarCos2Graph, hlt]

/-- Vector-to-scalar DP equivalence: the terminal result vector of Vector CoS-2 equals
`(cos2Graph n P N g).totalVal • vecBasis (fun _ ↦ true)` (`main.tex:118`). -/
theorem vecCos2_eval_eq_cos2Graph (n : ℕ) (P : Pairing n) (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    vecCos2Total n P N g = (cos2Graph n P N g).totalVal • vecBasis (fun _ ↦ true) := by
  rw [← scalarCos2Graph_totalVal_eq_cos2Graph]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htot : (scalarCos2Graph 0 P N g).totalVal = 1 := by
      rw [LayeredDAG.totalVal_def, Fin.last_zero, Fintype.sum_option]; simp [scalarCos2Graph]
    rw [htot, vecCos2Total, Fin.last_zero, vecCos2NodeVal_zero, one_smul]; rfl
  · let l : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
    have hl_last : Fin.last (2 * n) = l.succ := by ext; simp [l]; omega
    have hl_eq : l.val + 1 = 2 * n := by dsimp [l]; omega
    have hl_not : ¬ l.val + 1 < 2 * n := by omega
    have hvec : vecCos2Total n P N g =
        (∑ u : MVNode n, (-(N : R) * g u.curr u.head) *
          (scalarCos2Graph n P N g).nodeVal l.castSucc (some ⟨u.head, u.curr, Finset.univ⟩)) •
          vecBasis (fun _ ↦ true) := by
      rw [vecCos2Total, hl_last, vecCos2NodeVal_succ, Fintype.sum_option]
      change 0 + _ = _; rw [zero_add, Finset.sum_smul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; dsimp only [vecCos2EdgeOp]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hl_eq).elim), LinearMap.smul_apply,
        vecAllOnesProj_eq_smul_basis, smul_smul, vecCos2NodeVal_eq_scalarCos2Graph_nodeVal,
        bitstringToFinset_allTrue]
    have hcos : (scalarCos2Graph n P N g).totalVal =
        ∑ u : MVNode n, (-(N : R) * g u.curr u.head) *
          (scalarCos2Graph n P N g).nodeVal l.castSucc (some ⟨u.head, u.curr, Finset.univ⟩) := by
      rw [LayeredDAG.totalVal_def, hl_last, Fintype.sum_option]
      have hsome : ∀ s' : CoS2State n, (scalarCos2Graph n P N g).nodeVal l.succ (some s') = 0 :=
        fun _ ↦ by rw [LayeredDAG.nodeVal_succ]; exact Finset.sum_eq_zero fun a _ ↦ (by
          rcases a with _ | s <;> simp [scalarCos2Graph, hl_not])
      simp_rw [hsome, Finset.sum_const_zero, add_zero, LayeredDAG.nodeVal_succ, Fintype.sum_option]
      rw [show (scalarCos2Graph n P N g).nodeVal l.castSucc none *
          (scalarCos2Graph n P N g).weight l none none = 0 by simp [scalarCos2Graph], zero_add,
        Fintype.sum_equiv (coS2StateEquiv n) _ (fun p ↦ (scalarCos2Graph n P N g).nodeVal
          l.castSucc (some ⟨p.1.head, p.1.curr, p.2⟩) * (scalarCos2Graph n P N g).weight l
          (some ⟨p.1.head, p.1.curr, p.2⟩) none) (fun ⟨_, _, _⟩ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_eq_single Finset.univ]
      · dsimp only [scalarCos2Graph]; simp only [hl_not, ↓reduceIte]; rw [mul_comm]
      · intro V _ hVne; dsimp only [scalarCos2Graph]; simp [hl_not, hVne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hvec, hcos]

/-- Vector CoS-2 equals the connected permutation sum over any commutative ring `R`. -/
theorem vecCos2_eval_eq_connected_sum (n : ℕ) (P : Pairing n)
    [DecidablePred (IsConnectedPerm P)] (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    vecCos2Total n P N g = (∑ σ ∈ Finset.univ.filter (IsConnectedPerm P),
        (Equiv.Perm.sign σ : R) * (N : R) ^ permNumCycles σ * permWeight g σ) •
        vecBasis (fun _ ↦ true) := by
  rw [vecCos2_eval_eq_cos2Graph, cos2Graph_eval_eq_connected_sum]

/-- `N = 1` specialization of Vector CoS-2 matching Eq. (`\ref{eq:new_head_vector}`) with `-g`. -/
theorem vecCos2_N1_eval_eq_connected_sum (n : ℕ) (P : Pairing n)
    [DecidablePred (IsConnectedPerm P)] {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    vecCos2Total n P 1 g = (∑ σ ∈ Finset.univ.filter (IsConnectedPerm P),
        (Equiv.Perm.sign σ : R) * permWeight g σ) • vecBasis (fun _ ↦ true) := by
  rw [vecCos2_eval_eq_connected_sum]; simp

/-- Qubit-space Vector CoS-2 equivalence on `QuantumInformation.QubitSpace (2 * n)`. -/
theorem qubitCos2_eval_eq_cos2Graph (n : ℕ) (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    qubitCos2Total n P N g =
      (cos2Graph n P N g).totalVal • QuantumInformation.ket (fun _ : Fin (2 * n) ↦ true) := by
  ext x; rw [qubitCos2Total_ofLp, vecCos2_eval_eq_cos2Graph]; simp

/-- Qubit-space Vector CoS-2 equals the connected permutation sum. -/
theorem qubitCos2_eval_eq_connected_sum (n : ℕ) (P : Pairing n)
    [DecidablePred (IsConnectedPerm P)] (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    qubitCos2Total n P N g = (∑ σ ∈ Finset.univ.filter (IsConnectedPerm P),
        (Equiv.Perm.sign σ : ℂ) * (N : ℂ) ^ permNumCycles σ * permWeight g σ) •
        QuantumInformation.ket (fun _ : Fin (2 * n) ↦ true) := by
  rw [qubitCos2_eval_eq_cos2Graph, cos2Graph_eval_eq_connected_sum]

/-- `N = 1` specialization on `QuantumInformation.QubitSpace (2 * n)` (`main.tex:116`). -/
theorem qubitCos2_N1_eval_eq_connected_sum (n : ℕ) (P : Pairing n)
    [DecidablePred (IsConnectedPerm P)] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    qubitCos2Total n P 1 g = (∑ σ ∈ Finset.univ.filter (IsConnectedPerm P),
        (Equiv.Perm.sign σ : ℂ) * permWeight g σ) •
        QuantumInformation.ket (fun _ : Fin (2 * n) ↦ true) := by
  rw [qubitCos2_eval_eq_connected_sum]; simp

/-- Quantum measurement amplitude `⟨1...1 | ψ_result⟩` equals `(cos2Graph n P N g).totalVal`. -/
theorem qubitCos2_eval_inner_allOnes (n : ℕ) (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) :
    ⟪QuantumInformation.ket (fun _ : Fin (2 * n) ↦ true), qubitCos2Total n P N g⟫_ℂ =
      (cos2Graph n P N g).totalVal := by
  rw [QuantumInformation.inner_ket_left, qubitCos2_eval_eq_cos2Graph]; simp

/-! ### Part 4: Polynomial base-graph size and `O(n^4 4^n)` classical cost (`main.tex:120`) -/

/-- Decidable structural edge predicate of the Vector CoS-2 layered DAG. -/
def IsVecCos2Edge (n : ℕ) (l : Fin (2 * n)) : Option (MVNode n) → Option (MVNode n) → Prop
  | some u, some v => l.val + 1 < 2 * n ∧ (u.head = v.head ∨ v.head = v.curr)
  | some _, none => l.val + 1 = 2 * n
  | none, _ => False

instance instDecidableIsVecCos2Edge (n : ℕ) (l : Fin (2 * n))
    (a b : Option (MVNode n)) : Decidable (IsVecCos2Edge n l a b) :=
  match a, b with
  | some u, some v => decidable_of_iff (l.val + 1 < 2 * n ∧ (u.head = v.head ∨ v.head = v.curr))
      (by dsimp [IsVecCos2Edge]; rfl)
  | some _, none => decidable_of_iff (l.val + 1 = 2 * n) (by dsimp [IsVecCos2Edge]; rfl)
  | none, _ => isFalse (by dsimp [IsVecCos2Edge]; exact id)

theorem vecCos2EdgeOp_eq_zero_of_not_isVecCos2Edge {n : ℕ} (P : Pairing n) (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    {l : Fin (2 * n)} {a b : Option (MVNode n)} (h : ¬ IsVecCos2Edge n l a b) :
    vecCos2EdgeOp n P N g l a b = 0 := by
  rcases a with _ | u <;> rcases b with _ | v <;>
    [rfl; rfl; (simp only [IsVecCos2Edge] at h; simp [vecCos2EdgeOp, h]);
     (simp only [IsVecCos2Edge, not_and, not_or] at h
      by_cases hlt : l.val + 1 < 2 * n <;> simp [vecCos2EdgeOp, hlt, h])]

theorem qubitCos2EdgeOp_eq_zero_of_not_isVecCos2Edge {n : ℕ} (P : Pairing n) (N : ℕ)
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    {l : Fin (2 * n)} {a b : Option (MVNode n)} (h : ¬ IsVecCos2Edge n l a b) :
    qubitCos2EdgeOp n P N g l a b = 0 := by
  ext ψ x; rw [qubitCos2EdgeOp_ofLp, vecCos2EdgeOp_eq_zero_of_not_isVecCos2Edge P N g h]; simp

/-- Base-graph total `(level, node)` count is `(2 * n + 1) * ((2 * n)^2 + 1)` (`O(n^3)`). -/
theorem vecCos2_total_nodes (n : ℕ) :
    Fintype.card (Fin (2 * n + 1) × Option (MVNode n)) = (2 * n + 1) * ((2 * n) ^ 2 + 1) :=
  mvGraph_total_nodes n

/-- For `1 ≤ n`, total base-graph nodes are at most `15 * n ^ 3` (`O(n^3)`). -/
theorem vecCos2_total_nodes_le {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Fin (2 * n + 1) × Option (MVNode n)) ≤ 15 * n ^ 3 := by
  rw [vecCos2_total_nodes]; exact (show (2 * n + 1) * ((2 * n) ^ 2 + 1) ≤ (3 * n) * (5 * n ^ 2)
    from Nat.mul_le_mul (by omega) (by nlinarith)).trans_eq (by ring)

/-- Total number of active structural edges in Vector CoS-2 is at most `64 * n ^ 4` (`O(n^4)`). -/
theorem vecCos2_edges_card_le (n : ℕ) :
    (Finset.univ.filter (fun e : Fin (2 * n) × Option (MVNode n) × Option (MVNode n) ↦
      IsVecCos2Edge n e.1 e.2.1 e.2.2)).card ≤ 64 * n ^ 4 := by
  let S := Fin (2 * n) × MVNode n × (Fin (2 * n) ⊕ Fin (2 * n) ⊕ Unit)
  have hsub : Finset.univ.filter (fun e : Fin (2 * n) × Option (MVNode n) × Option (MVNode n) ↦
      IsVecCos2Edge n e.1 e.2.1 e.2.2) ⊆ Finset.univ.image (fun s : S ↦ match s.2.2 with
        | Sum.inl e' => (s.1, some s.2.1, some ⟨s.2.1.head, e'⟩)
        | Sum.inr (Sum.inl h') => (s.1, some s.2.1, some ⟨h', h'⟩)
        | Sum.inr (Sum.inr ()) => (s.1, some s.2.1, none)) := by
    intro ⟨l, a, b⟩ he
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at he ⊢
    rcases a with _ | u; · exact he.elim
    rcases b with _ | v
    · exact ⟨⟨l, u, Sum.inr (Sum.inr ())⟩, rfl⟩
    · rcases he.2 with h1 | h2
      · refine ⟨⟨l, u, Sum.inl v.curr⟩, ?_⟩; ext <;> simp [h1]
      · have hv : (⟨v.head, v.head⟩ : MVNode n) = v := by ext <;> simp [h2]
        exact ⟨⟨l, u, Sum.inr (Sum.inl v.head)⟩, by simp [hv]⟩
  have hcard : (Finset.univ.filter (fun e : Fin (2 * n) × Option (MVNode n) × Option (MVNode n) ↦
      IsVecCos2Edge n e.1 e.2.1 e.2.2)).card ≤
      (2 * n) * ((2 * n) * (2 * n)) * (2 * n + (2 * n + 1)) := by
    rw [← show Fintype.card S = (2 * n) * ((2 * n) * (2 * n)) * (2 * n + (2 * n + 1)) by
      simp [S, Fintype.card_prod, Fintype.card_sum, Fintype.card_congr (mvNodeEquivProd n),
        mul_assoc]]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  rcases n with _ | n
  · simp at hcard ⊢
  · calc _ ≤ (2 * (n + 1)) * ((2 * (n + 1)) * (2 * (n + 1))) *
            (2 * (n + 1) + (2 * (n + 1) + 1)) := hcard
      _ ≤ (2 * (n + 1)) * ((2 * (n + 1)) * (2 * (n + 1))) * (8 * (n + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 64 * (n + 1) ^ 4 := by ring

/-- Classical vector operation bound `O(n^4 4^n)` (`main.tex:120`): active edges times vector
dimension `4^n` is at most `64 * n^4 * 4^n`. -/
theorem vecCos2_classical_ops_le (n : ℕ) :
    (Finset.univ.filter (fun e : Fin (2 * n) × Option (MVNode n) × Option (MVNode n) ↦
      IsVecCos2Edge n e.1 e.2.1 e.2.2)).card * Fintype.card (Fin (2 * n) → Bool) ≤
      64 * n ^ 4 * 4 ^ n := by
  rw [bitstring_card]; exact Nat.mul_le_mul_right _ (vecCos2_edges_card_le n)

end

end Papers.arxiv_2309_13774
