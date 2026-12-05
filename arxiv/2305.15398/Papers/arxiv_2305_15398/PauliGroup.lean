module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Leone, Salvatore F. E. Oliviero,
   Alioscia Hamma, "Learning t-doped stabilizer states", arXiv:2305.15398,
   https://arxiv.org/abs/2305.15398, DOI: https://doi.org/10.22331/q-2024-05-27-1361. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The $n$-Qubit Pauli Group and Pauli Expectation Values

This module formalizes the phaseless $n$-qubit Pauli group $\mathbb{P}_n \cong \mathbb{F}_2^{2n}$
(`PauliLabel n`), its symplectic inner product `sympForm` and orthogonal complement `sympOrtho`,
the Hermitian Pauli matrices `pauliMat` built over `Cslib.Quantum.pauliString`, and Pauli
expectation values `pauliExpect` for pure $n$-qubit states (Appendix A.1 and Section 2 of
Leone, Oliviero, and Hamma, `arXiv:2305.15398`).
-/

public section

namespace Papers.arxiv_2305_15398

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped ComplexOrder

/-! ### Bit-vector conversion between `ZMod 2` and `Bool` -/

/-- The quotient Pauli group $\mathbb{P}_n \cong \mathbb{F}_2^n \times \mathbb{F}_2^n$.
The first coordinate records the $X$-support and the second records the $Z$-support. -/
abbrev PauliLabel (n : ℕ) : Type := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- Convert a scalar in `ZMod 2` to a `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmodToBool (a : ZMod 2) : Bool := decide (a = 1)

/-- Convert a `Bool` to a scalar in `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Equivalence between `ZMod 2` and `Bool`. -/
def zmodEquivBool : ZMod 2 ≃ Bool where
  toFun := zmodToBool
  invFun := boolToZMod
  left_inv a := by fin_cases a <;> rfl
  right_inv b := by cases b <;> rfl

/-- Coordinatewise conversion from `Fin n → ZMod 2` to `Fin n → Bool`. -/
def vecToBool {n : ℕ} (v : Fin n → ZMod 2) : Fin n → Bool :=
  fun i ↦ zmodToBool (v i)

/-- Coordinatewise conversion from `Fin n → Bool` to `Fin n → ZMod 2`. -/
def boolToVec {n : ℕ} (v : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i ↦ boolToZMod (v i)

/-- Equivalence between `Fin n → ZMod 2` and `Fin n → Bool`. -/
def vecEquivBool (n : ℕ) : (Fin n → ZMod 2) ≃ (Fin n → Bool) :=
  Equiv.piCongrRight fun _ ↦ zmodEquivBool

@[simp] theorem zmodToBool_zero : zmodToBool 0 = false := by
  unfold zmodToBool; decide

@[simp] theorem zmodToBool_one : zmodToBool 1 = true := by
  unfold zmodToBool; decide

@[simp] theorem boolToZMod_false : boolToZMod false = 0 := by
  unfold boolToZMod; rfl

@[simp] theorem boolToZMod_true : boolToZMod true = 1 := by
  unfold boolToZMod; rfl

@[simp] theorem zmodToBool_boolToZMod (b : Bool) : zmodToBool (boolToZMod b) = b :=
  zmodEquivBool.apply_symm_apply b

@[simp] theorem boolToZMod_zmodToBool (a : ZMod 2) : boolToZMod (zmodToBool a) = a :=
  zmodEquivBool.symm_apply_apply a

theorem zmodToBool_add (a b : ZMod 2) :
    zmodToBool (a + b) = zmodToBool a + zmodToBool b := by
  fin_cases a <;> fin_cases b <;> decide

theorem zmodToBool_mul (a b : ZMod 2) :
    zmodToBool (a * b) = zmodToBool a * zmodToBool b := by
  fin_cases a <;> fin_cases b <;> decide

@[simp] theorem vecToBool_zero {n : ℕ} : vecToBool (0 : Fin n → ZMod 2) = 0 := by
  ext i; exact zmodToBool_zero

theorem vecToBool_add {n : ℕ} (u v : Fin n → ZMod 2) :
    vecToBool (u + v) = vecToBool u + vecToBool v := by
  ext i; exact zmodToBool_add (u i) (v i)

@[simp] theorem vecToBool_boolToVec {n : ℕ} (v : Fin n → Bool) :
    vecToBool (boolToVec v) = v := by
  ext i; exact zmodToBool_boolToZMod (v i)

@[simp] theorem boolToVec_vecToBool {n : ℕ} (v : Fin n → ZMod 2) :
    boolToVec (vecToBool v) = v := by
  ext i; exact boolToZMod_zmodToBool (v i)

theorem vecToBool_injective {n : ℕ} : Function.Injective (@vecToBool n) :=
  (vecEquivBool n).injective

theorem vecToBool_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    vecToBool v i = zmodToBool (v i) := by
  unfold vecToBool; rfl

theorem vecToBool_single_dotProduct {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    vecToBool (Pi.single i (1 : ZMod 2)) ⬝ᵥ x = x i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp only [vecToBool_apply, Pi.single_eq_same, zmodToBool_one]; cases x i <;> rfl
  · intro j _ hji
    simp only [vecToBool_apply, Pi.single_eq_of_ne hji, zmodToBool_zero]; cases x j <;> rfl
  · intro h; exact absurd (Finset.mem_univ i) h

theorem dotProduct_vecToBool {n : ℕ} (u v : Fin n → ZMod 2) :
    vecToBool u ⬝ᵥ vecToBool v = zmodToBool (u ⬝ᵥ v) := by
  simp only [dotProduct]
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty =>
      simp only [Finset.sum_empty, zmodToBool_zero]
      rfl
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, zmodToBool_add, ← ih, zmodToBool_mul]
      rfl

theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pauliLabel_add_self {n : ℕ} (p : PauliLabel n) : p + p = 0 := by
  ext i
  · change p.1 i + p.1 i = 0; generalize p.1 i = a; fin_cases a <;> decide
  · change p.2 i + p.2 i = 0; generalize p.2 i = a; fin_cases a <;> decide

theorem card_pauliLabel (n : ℕ) : Fintype.card (PauliLabel n) = 4 ^ n := by
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
  norm_num

/-! ### Symplectic bilinear form on `PauliLabel n` -/

/-- The standard symplectic inner product
$\langle (x, z), (x', z') \rangle = x \cdot z' + z \cdot x'$ on $\mathbb{P}_n$. -/
def sympForm {n : ℕ} (p q : PauliLabel n) : ZMod 2 :=
  p.1 ⬝ᵥ q.2 + p.2 ⬝ᵥ q.1

theorem sympForm_apply {n : ℕ} (p q : PauliLabel n) :
    sympForm p q = p.1 ⬝ᵥ q.2 + p.2 ⬝ᵥ q.1 := by
  unfold sympForm; rfl

/-- `sympForm` bundled as an $\mathbb{F}_2$-bilinear map. -/
def sympBilin (n : ℕ) : PauliLabel n →ₗ[ZMod 2] PauliLabel n →ₗ[ZMod 2] ZMod 2 where
  toFun p :=
    { toFun := fun q ↦ sympForm p q
      map_add' := fun q₁ q₂ ↦ by
        simp only [sympForm, Prod.fst_add, Prod.snd_add, dotProduct_add]
        ring
      map_smul' := fun c q ↦ by
        simp only [sympForm, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul,
          RingHom.id_apply]
        ring }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ by
    change sympForm (p₁ + p₂) q = sympForm p₁ q + sympForm p₂ q
    simp only [sympForm, Prod.fst_add, Prod.snd_add, add_dotProduct]
    ring
  map_smul' c p := LinearMap.ext fun q ↦ by
    change sympForm (c • p) q = c * sympForm p q
    simp only [sympForm, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
    ring

@[simp] theorem sympBilin_apply {n : ℕ} (p q : PauliLabel n) :
    sympBilin n p q = sympForm p q := by
  unfold sympBilin; rfl

theorem sympForm_comm {n : ℕ} (p q : PauliLabel n) : sympForm p q = sympForm q p := by
  simp only [sympForm, dotProduct_comm]
  ring

theorem sympForm_self {n : ℕ} (p : PauliLabel n) : sympForm p p = 0 := by
  simp only [sympForm, dotProduct_comm p.2 p.1]
  generalize p.1 ⬝ᵥ p.2 = a
  fin_cases a <;> decide

theorem sympForm_nondegenerate {n : ℕ} {p : PauliLabel n} (h : ∀ q, sympForm p q = 0) :
    p = 0 := by
  ext i
  · have hq := h (0, Pi.single i 1)
    simpa [sympForm, dotProduct_single] using hq
  · have hq := h (Pi.single i 1, 0)
    simpa [sympForm, dotProduct_single] using hq

theorem sympBilin_injective (n : ℕ) : Function.Injective (sympBilin n) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  exact sympForm_nondegenerate fun q ↦ by
    have := LinearMap.congr_fun hp q
    simpa using this

/-- The symplectic orthogonal complement
$W^\perp = \{p \in \mathbb{P}_n \mid \forall w \in W, \langle p, w \rangle = 0\}$. -/
def sympOrtho {n : ℕ} (W : Submodule (ZMod 2) (PauliLabel n)) :
    Submodule (ZMod 2) (PauliLabel n) where
  carrier := { p | ∀ w ∈ W, sympForm p w = 0 }
  zero_mem' w _ := by simp [sympForm]
  add_mem' {p₁ p₂} h₁ h₂ w hw := by
    have h := LinearMap.congr_fun (map_add (sympBilin n) p₁ p₂) w
    simp only [LinearMap.add_apply, sympBilin_apply] at h
    rw [h, h₁ w hw, h₂ w hw, add_zero]
  smul_mem' c {p} hp w hw := by
    have h := LinearMap.congr_fun (map_smul (sympBilin n) c p) w
    simp only [LinearMap.smul_apply, sympBilin_apply, smul_eq_mul] at h
    rw [h, hp w hw, mul_zero]

theorem mem_sympOrtho_iff {n : ℕ} {W : Submodule (ZMod 2) (PauliLabel n)} {p : PauliLabel n} :
    p ∈ sympOrtho W ↔ ∀ w ∈ W, sympForm p w = 0 := Iff.rfl

theorem finrank_pauliLabel (n : ℕ) : Module.finrank (ZMod 2) (PauliLabel n) = 2 * n := by
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
  ring

/-- The dimension formula $\dim W + \dim W^\perp = 2n$. -/
theorem finrank_add_finrank_sympOrtho {n : ℕ} (W : Submodule (ZMod 2) (PauliLabel n)) :
    Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) (sympOrtho W) = 2 * n := by
  let f : PauliLabel n →ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
    (Submodule.subtype W).dualMap.comp (sympBilin n)
  have hker : LinearMap.ker f = sympOrtho W := by
    ext p
    simp only [LinearMap.mem_ker, mem_sympOrtho_iff, f, LinearMap.comp_apply]
    constructor
    · intro hp w hw
      have := LinearMap.congr_fun hp ⟨w, hw⟩
      simpa using this
    · intro hp
      ext ⟨w, hw⟩
      simpa using hp w hw
  have hsurj : Function.Surjective f := by
    intro φ
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let ψ : Module.Dual (ZMod 2) (PauliLabel n) :=
      φ.comp (Submodule.projectionOnto W W' hW')
    have hbij : Function.Bijective (sympBilin n) := by
      refine ⟨sympBilin_injective n, ?_⟩
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Subspace.dual_finrank_eq])).mp (sympBilin_injective n)
    obtain ⟨p, hp⟩ := hbij.2 ψ
    refine ⟨p, ?_⟩
    ext ⟨w, hw⟩
    change sympBilin n p w = φ ⟨w, hw⟩
    rw [hp]
    change φ (Submodule.projectionOnto W W' hW' w) = φ ⟨w, hw⟩
    congr 1
    exact Submodule.projectionOnto_apply_left hW' ⟨w, hw⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    finrank_pauliLabel] at hrk
  exact hrk

/-- An isotropic subspace $W \subseteq W^\perp$ of $\mathbb{P}_n$ has dimension at most $n$. -/
theorem finrank_le_of_isotropic {n : ℕ} {W : Submodule (ZMod 2) (PauliLabel n)}
    (hW : W ≤ sympOrtho W) : Module.finrank (ZMod 2) W ≤ n := by
  have hle : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (sympOrtho W) :=
    Submodule.finrank_mono hW
  have hsum := finrank_add_finrank_sympOrtho W
  omega

/-- Cardinality of a subspace $W \le \mathbb{P}_n$ is $2^{\dim W}$. -/
theorem natCard_submodule_pauliLabel {n : ℕ} (W : Submodule (ZMod 2) (PauliLabel n)) :
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
  classical
  rw [Nat.card_eq_fintype_card]
  simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := W)

/-- Cardinality of the symplectic orthogonal complement: $|W^\perp| = 2^{2n - \dim W}$. -/
theorem natCard_sympOrtho {n : ℕ} (W : Submodule (ZMod 2) (PauliLabel n)) :
    Nat.card (sympOrtho W) = 2 ^ (2 * n - Module.finrank (ZMod 2) W) := by
  rw [natCard_submodule_pauliLabel]
  have hsum := finrank_add_finrank_sympOrtho W
  congr 1
  omega

/-! ### Hermitian $n$-qubit Pauli matrices -/

/-- Number of qubit positions where a Pauli label has both $X$ and $Z$ bits set ($Y$-count). -/
def yCount {n : ℕ} (p : PauliLabel n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ p.1 i = 1 ∧ p.2 i = 1).card

/-- The Hermitian $n$-qubit Pauli matrix $P = \bigotimes_{j=1}^n \sigma_j$ corresponding to
`p = (x, z) ∈ PauliLabel n`, defined as $i^{\mathrm{yCount}(p)} X^x Z^z$ over
`Cslib.Quantum.pauliString`. -/
noncomputable def pauliMat {n : ℕ} (p : PauliLabel n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (Complex.I ^ yCount p) • Cslib.Quantum.pauliString (vecToBool p.1) (vecToBool p.2)

theorem yCount_mod_two {n : ℕ} (p : PauliLabel n) :
    (yCount p : ZMod 2) = p.1 ⬝ᵥ p.2 := by
  simp only [yCount, dotProduct, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize p.1 i = a
  generalize p.2 i = b
  fin_cases a <;> fin_cases b <;> decide

theorem signVal_dotProduct_eq_neg_one_pow {n : ℕ} (u v : Fin n → ZMod 2) :
    (signVal (vecToBool u ⬝ᵥ vecToBool v) : ℂ) = (-1 : ℂ) ^ (u ⬝ᵥ v).val := by
  rw [dotProduct_vecToBool]
  rcases zmod2_eq_zero_or_one (u ⬝ᵥ v) with h | h <;> rw [h]
  · rw [zmodToBool_zero, signVal_false, ZMod.val_zero, pow_zero, Complex.ofReal_one]
  · rw [zmodToBool_one, signVal_true, ZMod.val_one, pow_one, Complex.ofReal_neg, Complex.ofReal_one]

theorem neg_one_pow_yCount {n : ℕ} (p : PauliLabel n) :
    (-1 : ℂ) ^ yCount p = (signVal (vecToBool p.1 ⬝ᵥ vecToBool p.2) : ℂ) := by
  rw [signVal_dotProduct_eq_neg_one_pow, ← yCount_mod_two]
  have hmod : (yCount p : ZMod 2).val = yCount p % 2 := ZMod.val_natCast 2 (yCount p)
  rw [hmod]
  rcases Nat.even_or_odd (yCount p) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hrem : (k + k) % 2 = 0 := by omega
    rw [hk, hrem, pow_zero, ← two_mul, pow_mul]
    norm_num
  · have hrem : (2 * k + 1) % 2 = 1 := by omega
    rw [hk, hrem, pow_one, pow_add, pow_mul]
    norm_num

@[simp] theorem yCount_zero {n : ℕ} : yCount (0 : PauliLabel n) = 0 := by
  simp [yCount]

theorem yCount_zero_fst {n : ℕ} (z : Fin n → ZMod 2) : yCount ((0, z) : PauliLabel n) = 0 := by
  simp [yCount]

theorem yCount_zero_snd {n : ℕ} (x : Fin n → ZMod 2) : yCount ((x, 0) : PauliLabel n) = 0 := by
  simp [yCount]

theorem yCount_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : PauliLabel n) :
    yCount (p.1 ∘ σ, p.2 ∘ σ) = yCount p := by
  simp only [yCount]
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi; simp_all
  · intro i₁ _ i₂ _ h; exact σ.injective h
  · intro j hj; exact ⟨σ.symm j, by simp_all, by simp⟩

theorem yCount_swap_coord {n : ℕ} (q : Fin n) (p : PauliLabel n) :
    yCount (Function.update p.1 q (p.2 q), Function.update p.2 q (p.1 q)) = yCount p := by
  simp only [yCount]
  congr 1
  ext i
  by_cases hi : i = q
  · subst hi; simp [and_comm]
  · simp [hi]

theorem yCount_add_single_snd_of_zero {n : ℕ} (q : Fin n) (p : PauliLabel n)
    (hx : p.1 q = 1) (hz : p.2 q = 0) :
    yCount (p.1, p.2 + Pi.single q 1) = yCount p + 1 := by
  simp only [yCount]
  have hmem : q ∉ Finset.univ.filter (fun i : Fin n ↦ p.1 i = 1 ∧ p.2 i = 1) := by
    simp [hz]
  have hset : Finset.univ.filter
      (fun i : Fin n ↦ p.1 i = 1 ∧ (p.2 + (Pi.single q 1 : Fin n → ZMod 2)) i = 1) =
      insert q (Finset.univ.filter fun i : Fin n ↦ p.1 i = 1 ∧ p.2 i = 1) := by
    ext i
    by_cases hi : i = q
    · subst hi; simp [hx, hz]
    · simp [hi]
  rw [hset, Finset.card_insert_of_notMem hmem]

theorem yCount_add_single_snd_of_one {n : ℕ} (q : Fin n) (p : PauliLabel n)
    (hx : p.1 q = 1) (hz : p.2 q = 1) :
    yCount p = yCount (p.1, p.2 + Pi.single q 1) + 1 := by
  simp only [yCount]
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hmem : q ∉ Finset.univ.filter
      (fun i : Fin n ↦ p.1 i = 1 ∧ (p.2 + (Pi.single q 1 : Fin n → ZMod 2)) i = 1) := by
    simp [hz, h11]
  have hset : Finset.univ.filter (fun i : Fin n ↦ p.1 i = 1 ∧ p.2 i = 1) =
      insert q (Finset.univ.filter fun i : Fin n ↦
        p.1 i = 1 ∧ (p.2 + (Pi.single q 1 : Fin n → ZMod 2)) i = 1) := by
    ext i
    by_cases hi : i = q
    · subst hi; simp [hx, hz]
    · simp [hi]
  rw [hset, Finset.card_insert_of_notMem hmem]

theorem yCount_single_pair {n : ℕ} (q : Fin n) :
    yCount ((Pi.single q 1, Pi.single q 1) : PauliLabel n) = 1 := by
  simp only [yCount]
  have hset : Finset.univ.filter
      (fun i : Fin n ↦ (Pi.single q 1 : Fin n → ZMod 2) i = 1 ∧
        (Pi.single q 1 : Fin n → ZMod 2) i = 1) = {q} := by
    ext i
    by_cases hi : i = q
    · subst hi; simp
    · simp [hi]
  rw [hset, Finset.card_singleton]

theorem yCount_eq_sum {n : ℕ} (p : PauliLabel n) :
    yCount p = ∑ i : Fin n, if p.1 i = 1 ∧ p.2 i = 1 then 1 else 0 := by
  rw [yCount, Finset.card_filter]

@[simp] theorem pauliMat_zero {n : ℕ} : pauliMat (0 : PauliLabel n) = 1 := by
  simp [pauliMat, Cslib.Quantum.pauliString, Cslib.Quantum.pauliXPow_zero,
    Cslib.Quantum.pauliZPow_zero]

theorem pauliMat_apply {n : ℕ} (p : PauliLabel n) (y z : Fin n → Bool) :
    pauliMat p y z =
      if z = y + vecToBool p.1 then
        Complex.I ^ yCount p * (signVal (vecToBool p.2 ⬝ᵥ z) : ℂ)
      else 0 := by
  simp only [pauliMat, Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.pauliString_apply]
  split_ifs <;> simp

/-- Every Pauli operator `pauliMat p` is Hermitian ($P^\dagger = P$). -/
theorem pauliMat_isHermitian {n : ℕ} (p : PauliLabel n) : (pauliMat p).IsHermitian := by
  rw [Matrix.IsHermitian, pauliMat, conjTranspose_smul, Cslib.Quantum.pauliString,
    conjTranspose_mul, (Cslib.Quantum.pauliXPow_isHermitian _).eq,
    (Cslib.Quantum.pauliZPow_isHermitian _).eq, Cslib.Quantum.pauliZPow_mul_pauliXPow,
    smul_smul, ← neg_one_pow_yCount]
  congr 1
  simp only [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
  congr 1
  ring

@[simp] theorem conjTranspose_pauliMat {n : ℕ} (p : PauliLabel n) :
    (pauliMat p)ᴴ = pauliMat p :=
  (pauliMat_isHermitian p).eq

/-- Every Pauli operator squares to the identity ($P^2 = I$). -/
theorem pauliMat_mul_self {n : ℕ} (p : PauliLabel n) : pauliMat p * pauliMat p = 1 := by
  rw [pauliMat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Cslib.Quantum.pauliString,
    Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow _), Cslib.Quantum.pauliZPow_mul_pauliXPow,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliXPow _), Cslib.Quantum.pauliXPow_mul_self, one_mul,
    Cslib.Quantum.pauliZPow_mul_self, ← neg_one_pow_yCount]
  have hI : Complex.I ^ yCount p * Complex.I ^ yCount p * (-1 : ℂ) ^ yCount p = 1 := by
    rw [← mul_pow, ← mul_pow]
    have : Complex.I * Complex.I * (-1 : ℂ) = 1 := by simp [Complex.I_mul_I]
    rw [this, one_pow]
  rw [hI, one_smul]

/-- Every Pauli operator is unitary. -/
theorem pauliMat_mem_unitaryGroup {n : ℕ} (p : PauliLabel n) :
    pauliMat p ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change pauliMat p * (pauliMat p)ᴴ = 1
  rw [conjTranspose_pauliMat, pauliMat_mul_self]

/-- The explicit phase $\omega(p, q) \in \{\pm 1, \pm i\}$ such that
`pauliMat p * pauliMat q = pauliMulPhase p q • pauliMat (p + q)`. -/
noncomputable def pauliMulPhase {n : ℕ} (p q : PauliLabel n) : ℂ :=
  Complex.I ^ yCount p * Complex.I ^ yCount q *
    (signVal (vecToBool q.1 ⬝ᵥ vecToBool p.2) : ℂ) * (-Complex.I) ^ yCount (p + q)

/-- Multiplication of two Hermitian Pauli operators produces the sum label up to a phase in
$\{\pm 1, \pm i\}$. -/
theorem pauliMat_mul {n : ℕ} (p q : PauliLabel n) :
    pauliMat p * pauliMat q = pauliMulPhase p q • pauliMat (p + q) := by
  have hinv : (-Complex.I) ^ yCount (p + q) * Complex.I ^ yCount (p + q) = 1 := by
    rw [← mul_pow]
    have : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [this, one_pow]
  rw [pauliMat, pauliMat, pauliMat, smul_smul, pauliMulPhase,
    mul_assoc (Complex.I ^ yCount p * Complex.I ^ yCount q * _), hinv, mul_one]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Cslib.Quantum.pauliString,
    Cslib.Quantum.pauliString, Cslib.Quantum.pauliString, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliZPow _), Cslib.Quantum.pauliZPow_mul_pauliXPow,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliXPow _), Cslib.Quantum.pauliXPow_mul,
    Cslib.Quantum.pauliZPow_mul, ← vecToBool_add, ← vecToBool_add]
  rfl

private theorem neg_one_pow_mem_pm_one (m : ℕ) :
    (-1 : ℂ) ^ m = 1 ∨ (-1 : ℂ) ^ m = -1 := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; rw [hk, ← two_mul, pow_mul]; norm_num
  · right; rw [hk, pow_add, pow_mul]; norm_num

private theorem I_pow_mem_fourth_roots (k : ℕ) :
    Complex.I ^ k = 1 ∨ Complex.I ^ k = -1 ∨
      Complex.I ^ k = Complex.I ∨ Complex.I ^ k = -Complex.I := by
  rw [Complex.I_pow_eq_pow_mod k]
  have hk : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  interval_cases (k % 4) <;> simp [pow_succ]

theorem pauliMulPhase_mem_fourth_roots {n : ℕ} (p q : PauliLabel n) :
    pauliMulPhase p q = 1 ∨ pauliMulPhase p q = -1 ∨
      pauliMulPhase p q = Complex.I ∨ pauliMulPhase p q = -Complex.I := by
  have hpow' : ∀ k : ℕ, (-Complex.I) ^ k = 1 ∨ (-Complex.I) ^ k = -1 ∨
      (-Complex.I) ^ k = Complex.I ∨ (-Complex.I) ^ k = -Complex.I := fun k ↦ by
    rw [neg_pow]
    rcases neg_one_pow_mem_pm_one k with hs | hs <;>
    rcases I_pow_mem_fourth_roots k with h | h | h | h <;>
    simp [hs, h]
  have hsign : (signVal (vecToBool q.1 ⬝ᵥ vecToBool p.2) : ℂ) = 1 ∨
      (signVal (vecToBool q.1 ⬝ᵥ vecToBool p.2) : ℂ) = -1 := by
    cases vecToBool q.1 ⬝ᵥ vecToBool p.2 <;> simp [signVal_false, signVal_true]
  unfold pauliMulPhase
  rcases I_pow_mem_fourth_roots (yCount p) with h1 | h1 | h1 | h1 <;>
  rcases I_pow_mem_fourth_roots (yCount q) with h2 | h2 | h2 | h2 <;>
  rcases hsign with h3 | h3 <;>
  rcases hpow' (yCount (p + q)) with h4 | h4 | h4 | h4 <;>
  simp [h1, h2, h3, h4, Complex.I_mul_I]

theorem norm_pauliMulPhase {n : ℕ} (p q : PauliLabel n) : ‖pauliMulPhase p q‖ = 1 := by
  rcases pauliMulPhase_mem_fourth_roots p q with h | h | h | h <;> simp [h]

/-- Commutation relation: $P Q = (-1)^{\langle p, q \rangle} Q P$. -/
theorem pauliMat_mul_comm {n : ℕ} (p q : PauliLabel n) :
    pauliMat p * pauliMat q = ((-1 : ℂ) ^ (sympForm p q).val) • (pauliMat q * pauliMat p) := by
  rw [pauliMat_mul, pauliMat_mul, smul_smul, add_comm q p]
  congr 1
  unfold pauliMulPhase
  rw [signVal_dotProduct_eq_neg_one_pow, signVal_dotProduct_eq_neg_one_pow, sympForm, add_comm q p]
  have hsym : (-1 : ℂ) ^ (p.1 ⬝ᵥ q.2 + p.2 ⬝ᵥ q.1).val =
      (-1 : ℂ) ^ (p.1 ⬝ᵥ q.2).val * (-1 : ℂ) ^ (p.2 ⬝ᵥ q.1).val := by
    rcases zmod2_eq_zero_or_one (p.1 ⬝ᵥ q.2) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (p.2 ⬝ᵥ q.1) with h2 | h2 <;>
    rw [h1, h2]
    · simp
    · simp
    · simp
    · rw [show (1 + 1 : ZMod 2) = 0 from by decide]
      simp [ZMod.val_one]
  rw [hsym, dotProduct_comm q.1 p.2, dotProduct_comm p.1 q.2]
  have hsq : (-1 : ℂ) ^ (q.2 ⬝ᵥ p.1).val * (-1 : ℂ) ^ (q.2 ⬝ᵥ p.1).val = 1 := by
    rw [← mul_pow]; norm_num
  calc Complex.I ^ yCount p * Complex.I ^ yCount q * (-1 : ℂ) ^ (p.2 ⬝ᵥ q.1).val *
        (-Complex.I) ^ yCount (p + q)
      = ((-1 : ℂ) ^ (q.2 ⬝ᵥ p.1).val * (-1 : ℂ) ^ (q.2 ⬝ᵥ p.1).val) *
        (Complex.I ^ yCount p * Complex.I ^ yCount q * (-1 : ℂ) ^ (p.2 ⬝ᵥ q.1).val *
          (-Complex.I) ^ yCount (p + q)) := by rw [hsq, one_mul]
    _ = (-1 : ℂ) ^ (q.2 ⬝ᵥ p.1).val * (-1 : ℂ) ^ (p.2 ⬝ᵥ q.1).val *
        (Complex.I ^ yCount q * Complex.I ^ yCount p * (-1 : ℂ) ^ (q.2 ⬝ᵥ p.1).val *
          (-Complex.I) ^ yCount (p + q)) := by ring

/-- Two Pauli operators commute iff their symplectic inner product vanishes. -/
theorem commute_pauliMat_iff {n : ℕ} (p q : PauliLabel n) :
    Commute (pauliMat p) (pauliMat q) ↔ sympForm p q = 0 := by
  constructor
  · intro h
    have hmul := pauliMat_mul_comm p q
    rw [h.eq] at hmul
    have hmul' := congrArg (fun M ↦ M * pauliMat p * pauliMat q) hmul
    have hqp : pauliMat q * pauliMat p * pauliMat p * pauliMat q = 1 := by
      rw [Matrix.mul_assoc (pauliMat q), pauliMat_mul_self, mul_one, pauliMat_mul_self]
    have h1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        ((-1 : ℂ) ^ (sympForm p q).val) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      simpa [Matrix.smul_mul, hqp] using hmul'
    have h00 := congrFun (congrFun h1 0) 0
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h00
    rcases zmod2_eq_zero_or_one (sympForm p q) with ha | ha
    · exact ha
    · exfalso; rw [ha, ZMod.val_one, pow_one] at h00; norm_num at h00
  · intro h
    rw [Commute, SemiconjBy, pauliMat_mul_comm, h]
    simp

/-- When `p` and `q` commute, their multiplication phase is real ($\pm 1$). -/
theorem pauliMulPhase_eq_pm_one_of_sympForm_eq_zero {n : ℕ} {p q : PauliLabel n}
    (h : sympForm p q = 0) : pauliMulPhase p q = 1 ∨ pauliMulPhase p q = -1 := by
  have hcomm : pauliMat p * pauliMat q = pauliMat q * pauliMat p :=
    (commute_pauliMat_iff p q).mpr h
  have hherm : (pauliMat p * pauliMat q)ᴴ = pauliMat p * pauliMat q := by
    rw [conjTranspose_mul, conjTranspose_pauliMat, conjTranspose_pauliMat, hcomm]
  rw [pauliMat_mul, conjTranspose_smul, conjTranspose_pauliMat] at hherm
  have hmul := congrArg (fun M ↦ M * pauliMat (p + q)) hherm
  simp only [Matrix.smul_mul, pauliMat_mul_self] at hmul
  have h00 := congrFun (congrFun hmul 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  rcases pauliMulPhase_mem_fourth_roots p q with hp | hp | hp | hp
  · exact Or.inl hp
  · exact Or.inr hp
  · exfalso
    rw [hp] at h00
    have him := congrArg Complex.im h00
    simp at him
    linarith
  · exfalso
    rw [hp] at h00
    have him := congrArg Complex.im h00
    simp at him
    linarith

/-- Entrywise complex conjugation of a Pauli operator: $P^* = (-1)^{\mathrm{yCount}(p)} P$. -/
theorem pauliMat_conj {n : ℕ} (p : PauliLabel n) :
    (pauliMat p).map (starRingEnd ℂ) = ((-1 : ℂ) ^ yCount p) • pauliMat p := by
  ext y z
  simp only [Matrix.map_apply, pauliMat_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
    rw [← mul_assoc, ← mul_pow]
    have : (-1 : ℂ) * Complex.I = -Complex.I := by ring
    rw [this]
  · simp

/-- Trace of a single Pauli operator: $\mathrm{tr}(P) = 2^n$ if $P = I$ and $0$ otherwise. -/
theorem trace_pauliMat {n : ℕ} (p : PauliLabel n) :
    (pauliMat p).trace = if p = 0 then (2 ^ n : ℂ) else 0 := by
  rw [Matrix.trace]
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte, pauliMat_zero, diag_apply, one_apply_eq, sum_const, card_univ,
      Fintype.card_pi, Fintype.card_bool, prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hp, ↓reduceIte]
    by_cases hx : p.1 = 0
    · have hz : p.2 ≠ 0 := fun hz ↦ hp (Prod.ext hx hz)
      have hzBool : vecToBool p.2 ≠ 0 := fun h ↦ hz (vecToBool_injective (by simpa using h))
      have hy : yCount p = 0 := by simp [yCount, hx]
      have hdiag : ∀ y : Fin n → Bool, pauliMat p y y = (signVal (vecToBool p.2 ⬝ᵥ y) : ℂ) := by
        intro y
        rw [pauliMat_apply, hx, vecToBool_zero, add_zero]
        simp [hy]
      simp only [diag_apply, hdiag]
      rw [← Complex.ofReal_sum]
      have h0 : ∑ y : Fin n → Bool, signVal (vecToBool p.2 ⬝ᵥ y) = 0 := by
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, vecToBool p.2 i₀ = true := by
          by_contra hall
          push Not at hall
          apply hzBool
          ext i
          cases hb : vecToBool p.2 i
          · rfl
          · exact absurd hb (hall i)
        let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun y ↦ Function.update y i₀ (!y i₀)
            invFun := fun y ↦ Function.update y i₀ (!y i₀)
            left_inv := fun y ↦ by ext j; by_cases hj : j = i₀ <;> simp [hj]
            right_inv := fun y ↦ by ext j; by_cases hj : j = i₀ <;> simp [hj] }
        have hneg : ∀ y : Fin n → Bool,
            signVal (vecToBool p.2 ⬝ᵥ flip y) = -signVal (vecToBool p.2 ⬝ᵥ y) := by
          intro y
          have hdot : vecToBool p.2 ⬝ᵥ flip y = !(vecToBool p.2 ⬝ᵥ y) := by
            have hdiff : vecToBool p.2 ⬝ᵥ flip y + vecToBool p.2 ⬝ᵥ y = true := by
              rw [← dotProduct_add]
              have hupd : flip y + y = Pi.single i₀ true := by
                ext j
                by_cases hj : j = i₀
                · subst hj; simp [flip]; cases y j <;> rfl
                · simp [flip, hj]; cases y j <;> rfl
              rw [hupd, dotProduct_single, hi₀]
              rfl
            cases h1 : vecToBool p.2 ⬝ᵥ flip y <;> cases h2 : vecToBool p.2 ⬝ᵥ y <;>
              simp_all [Bool.add_eq_xor]
          rw [hdot, signVal_not]
        have hsum : ∑ y : Fin n → Bool, signVal (vecToBool p.2 ⬝ᵥ y) =
            ∑ y : Fin n → Bool, signVal (vecToBool p.2 ⬝ᵥ flip y) :=
          (Equiv.sum_comp flip _).symm
        simp only [hneg, Finset.sum_neg_distrib] at hsum
        linarith
      rw [h0, Complex.ofReal_zero]
    · have hxBool : vecToBool p.1 ≠ 0 := fun h ↦ hx (vecToBool_injective (by simpa using h))
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp only [diag_apply, pauliMat_apply]
      have hne : y ≠ y + vecToBool p.1 := by
        intro h
        apply hxBool
        have := congrArg (fun v ↦ y + v) h
        simp only [Cslib.BitString.add_self, Cslib.BitString.add_cancel_left] at this
        exact this.symm
      simp [hne]

/-- Trace orthogonality of Pauli operators: $\mathrm{tr}(P Q) = 2^n \delta_{P, Q}$. -/
theorem trace_pauliMat_mul {n : ℕ} (p q : PauliLabel n) :
    (pauliMat p * pauliMat q).trace = if p = q then (2 ^ n : ℂ) else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, pauliMat_mul_self, Matrix.trace_one, Fintype.card_pi,
      Fintype.card_bool, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hpq, ↓reduceIte]
    rw [pauliMat_mul, Matrix.trace_smul, trace_pauliMat]
    have hne : p + q ≠ 0 := by
      intro h0
      apply hpq
      have h2 : p + (p + q) = p + 0 := congrArg (p + ·) h0
      rw [← add_assoc, pauliLabel_add_self, zero_add, add_zero] at h2
      exact h2.symm
    simp [hne]

/-- Pauli twirl identity in terms of Hermitian Pauli operators:
$\sum_{P \in \mathbb{P}_n} P \rho P = 2^n \mathrm{tr}(\rho) I$. -/
theorem sum_pauliMat_twirl {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∑ p : PauliLabel n, pauliMat p * ρ * pauliMat p =
      ((2 ^ n : ℂ) * ρ.trace) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  have hterm : ∀ p : PauliLabel n,
      pauliMat p * ρ * pauliMat p =
        pauliString (vecToBool p.1) (vecToBool p.2) * ρ *
          (pauliString (vecToBool p.1) (vecToBool p.2))ᴴ := by
    intro p
    have hphase : star (Complex.I ^ yCount p) * Complex.I ^ yCount p = 1 := by
      rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
      have : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
      rw [this, one_pow]
    calc pauliMat p * ρ * pauliMat p
        = pauliMat p * ρ * (pauliMat p)ᴴ := by rw [conjTranspose_pauliMat]
      _ = (star (Complex.I ^ yCount p) * Complex.I ^ yCount p) •
            (pauliString (vecToBool p.1) (vecToBool p.2) * ρ *
              (pauliString (vecToBool p.1) (vecToBool p.2))ᴴ) := by
          simp only [pauliMat, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = pauliString (vecToBool p.1) (vecToBool p.2) * ρ *
            (pauliString (vecToBool p.1) (vecToBool p.2))ᴴ := by rw [hphase, one_smul]
  simp_rw [hterm]
  let eqv : PauliLabel n ≃ (Fin n → Bool) × (Fin n → Bool) :=
    Equiv.prodCongr (vecEquivBool n) (vecEquivBool n)
  rw [show (∑ p : PauliLabel n, pauliString (vecToBool p.1) (vecToBool p.2) * ρ *
      (pauliString (vecToBool p.1) (vecToBool p.2))ᴴ) =
      ∑ ab : (Fin n → Bool) × (Fin n → Bool),
        pauliString ab.1 ab.2 * ρ * (pauliString ab.1 ab.2)ᴴ from
    Fintype.sum_equiv eqv _ _ fun _ ↦ rfl]
  rw [Fintype.sum_prod_type, Cslib.Quantum.sum_pauliTwirl]
  simp [Fintype.card_fin]

/-- Entrywise completeness of the Hermitian Pauli basis:
$\sum_{P \in \mathbb{P}_n} P_{a, b} P_{y, z} = 2^n \delta_{a, z} \delta_{b, y}$. -/
theorem sum_pauliMat_entry_mul {n : ℕ} (a b y z : Fin n → Bool) :
    ∑ p : PauliLabel n, pauliMat p a b * pauliMat p y z =
      if a = z ∧ b = y then (2 ^ n : ℂ) else 0 := by
  have htw := congrFun (congrFun (sum_pauliMat_twirl (Matrix.single b y (1 : ℂ))) a) z
  have htr : (Matrix.single b y (1 : ℂ)).trace = if b = y then 1 else 0 := by
    rw [Matrix.trace]
    by_cases hby : b = y
    · subst hby
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hxb; simp [hxb.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    · simp only [hby, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [diag_apply, Matrix.single_apply]
      by_cases hbx : b = x
      · subst hbx; simp [Ne.symm hby]
      · simp [hbx]
  have hterm : ∀ p : PauliLabel n,
      (pauliMat p * Matrix.single b y (1 : ℂ) * pauliMat p) a z =
        pauliMat p a b * pauliMat p y z := by
    intro p
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single y]
    · rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro x _ hxy
      have h0 : (pauliMat p * Matrix.single b y (1 : ℂ)) a x = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hxy.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ y) h
  simp only [Matrix.sum_apply, hterm, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, htr] at htw
  rw [htw]
  by_cases h1 : a = z <;> by_cases h2 : b = y <;> simp [h1, h2]

/-- Pauli basis expansion of any $2^n \times 2^n$ complex matrix:
$A = 2^{-n} \sum_{P \in \mathbb{P}_n} \mathrm{tr}(P A) P$. -/
theorem eq_sum_trace_pauliMat {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliLabel n, (pauliMat p * A).trace • pauliMat p := by
  ext y z
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  have hrew : ∑ p : PauliLabel n, (∑ x, ∑ w, pauliMat p x w * A w x) * pauliMat p y z =
      ∑ x, ∑ w, A w x * ∑ p : PauliLabel n, pauliMat p x w * pauliMat p y z := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hrew]
  simp_rw [sum_pauliMat_entry_mul]
  have hsimp : ∑ x : Fin n → Bool, ∑ w : Fin n → Bool,
      A w x * (if x = z ∧ w = y then (2 ^ n : ℂ) else 0) = A y z * (2 ^ n : ℂ) := by
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro w _ hwy; simp [hwy]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro x _ hxz
      refine Finset.sum_eq_zero fun w _ ↦ by simp [hxz]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  rw [hsimp]
  have h2 : (2 ^ n : ℂ) ≠ 0 := by positivity
  field_simp [h2]

/-! ### Pauli expectation values of pure quantum states -/

/-- The real Pauli expectation value $\mathrm{tr}(P |\psi\rangle\langle\psi|) \in \mathbb{R}$. -/
noncomputable def pauliExpect {n : ℕ} (ψ : Qubits n) (p : PauliLabel n) : ℝ :=
  ((pauliMat p * pureState ψ).trace).re

/-- Formula $\mathrm{tr}(P |\psi\rangle\langle\psi|) = \langle \psi | P | \psi \rangle$. -/
theorem trace_pauliMat_mul_pureState_eq_inner {n : ℕ} (ψ : Qubits n) (p : PauliLabel n) :
    (pauliMat p * pureState ψ).trace =
      inner ℂ ψ (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ψ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
    PiLp.inner_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The trace $\mathrm{tr}(P |\psi\rangle\langle\psi|)$ is real and equals `pauliExpect ψ p`. -/
theorem trace_pauliMat_mul_pureState {n : ℕ} (ψ : Qubits n) (p : PauliLabel n) :
    (pauliMat p * pureState ψ).trace = (pauliExpect ψ p : ℂ) := by
  have hconj : star (pauliMat p * pureState ψ).trace = (pauliMat p * pureState ψ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, conjTranspose_pauliMat,
      (posSemidef_pureState ψ).isHermitian.eq, Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hconj)).symm

@[simp] theorem pauliExpect_zero {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    pauliExpect ψ 0 = 1 := by
  have h := trace_pauliMat_mul_pureState ψ 0
  rw [pauliMat_zero, one_mul, trace_pureState, hψ] at h
  norm_num at h
  exact_mod_cast h.symm

/-- For any unit state, $|\mathrm{tr}(P \psi)| \le 1$. -/
theorem abs_pauliExpect_le_one {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (p : PauliLabel n) :
    |pauliExpect ψ p| ≤ 1 := by
  have hnorm : ‖(pauliExpect ψ p : ℂ)‖ ≤ 1 := by
    rw [← trace_pauliMat_mul_pureState, trace_pauliMat_mul_pureState_eq_inner]
    calc ‖inner ℂ ψ (unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ψ)‖
        ≤ ‖ψ‖ * ‖unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ * ‖ψ‖ := by rw [(unitaryEquiv _).norm_map]
      _ = 1 := by rw [hψ, mul_one]
  simpa [Complex.norm_real] using hnorm

/-- Characterization of stabilizing Pauli operators: $|\mathrm{tr}(P \psi)| = 1$ iff
$P |\psi\rangle = \pm |\psi\rangle$. -/
theorem pauliExpect_eq_pm_one_iff {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (p : PauliLabel n) :
    |pauliExpect ψ p| = 1 ↔
      (pauliMat p *ᵥ ψ.ofLp = ψ.ofLp ∨ pauliMat p *ᵥ ψ.ofLp = -ψ.ofLp) := by
  let U : Matrix.unitaryGroup (Fin n → Bool) ℂ := ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩
  let φ : Qubits n := unitaryEquiv U ψ
  have hφ_norm : ‖φ‖ = 1 := by rw [(unitaryEquiv U).norm_map, hψ]
  have hinner : inner ℂ ψ φ = (pauliExpect ψ p : ℂ) := by
    rw [← trace_pauliMat_mul_pureState, trace_pauliMat_mul_pureState_eq_inner]
  constructor
  · intro habs
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with hpos | hneg
    · left
      have hdiff : ‖φ - ψ‖ ^ 2 = 0 := by
        rw [@norm_sub_sq ℂ, hφ_norm, hψ]
        have hre : RCLike.re (inner ℂ φ ψ) = 1 := by
          rw [← inner_conj_symm, hinner, hpos]; simp
        linarith
      have h0 : φ - ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
      exact congrArg WithLp.ofLp (sub_eq_zero.mp h0)
    · right
      have hsum : ‖φ + ψ‖ ^ 2 = 0 := by
        rw [@norm_add_sq ℂ, hφ_norm, hψ]
        have hre : RCLike.re (inner ℂ φ ψ) = -1 := by
          rw [← inner_conj_symm, hinner, hneg]; simp
        linarith
      have h0 : φ + ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsum)
      exact congrArg WithLp.ofLp (eq_neg_of_add_eq_zero_left h0)
  · rintro (hpos | hneg)
    · have hφeq : φ = ψ := WithLp.ofLp_injective _ hpos
      rw [hφeq, inner_self_eq_norm_sq_to_K, hψ] at hinner
      norm_num at hinner
      have : pauliExpect ψ p = 1 := by exact_mod_cast hinner.symm
      rw [this, abs_one]
    · have hφeq : φ = -ψ := WithLp.ofLp_injective _ hneg
      rw [hφeq, inner_neg_right, inner_self_eq_norm_sq_to_K, hψ] at hinner
      norm_num at hinner
      have : pauliExpect ψ p = -1 := by exact_mod_cast hinner.symm
      rw [this, abs_neg, abs_one]

theorem pauliMat_mulVec_of_abs_pauliExpect_eq_one {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    {p : PauliLabel n} (hp : |pauliExpect ψ p| = 1) :
    pauliMat p *ᵥ ψ.ofLp = (pauliExpect ψ p : ℂ) • ψ.ofLp := by
  rcases (pauliExpect_eq_pm_one_iff hψ p).mp hp with hpos | hneg
  · have h1 : pauliExpect ψ p = 1 := by
      have hi := trace_pauliMat_mul_pureState_eq_inner ψ p
      rw [trace_pauliMat_mul_pureState] at hi
      have hφ : unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ψ = ψ :=
        WithLp.ofLp_injective _ hpos
      rw [hφ, inner_self_eq_norm_sq_to_K, hψ] at hi
      norm_num at hi
      exact_mod_cast hi
    rw [h1]; simpa using hpos
  · have h1 : pauliExpect ψ p = -1 := by
      have hi := trace_pauliMat_mul_pureState_eq_inner ψ p
      rw [trace_pauliMat_mul_pureState] at hi
      have hφ : unitaryEquiv ⟨pauliMat p, pauliMat_mem_unitaryGroup p⟩ ψ = -ψ :=
        WithLp.ofLp_injective _ hneg
      rw [hφ, inner_neg_right, inner_self_eq_norm_sq_to_K, hψ] at hi
      norm_num at hi
      exact_mod_cast hi
    rw [h1]; simpa using hneg

theorem pauliMat_mul_pureState_of_abs_pauliExpect_eq_one {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    {p : PauliLabel n} (hp : |pauliExpect ψ p| = 1) :
    pauliMat p * pureState ψ = (pauliExpect ψ p : ℂ) • pureState ψ := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul]
  have hmv := congrFun (pauliMat_mulVec_of_abs_pauliExpect_eq_one hψ hp) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmv
  calc ∑ k, pauliMat p i k * (ψ.ofLp k * star (ψ.ofLp j))
      = (∑ k, pauliMat p i k * ψ.ofLp k) * star (ψ.ofLp j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (pauliExpect ψ p : ℂ) * (ψ.ofLp i * star (ψ.ofLp j)) := by rw [hmv, mul_assoc]

/-- Unit purity in the Pauli basis: $\sum_{P \in \mathbb{P}_n} \mathrm{tr}(P \psi)^2 = 2^n$. -/
theorem sum_sq_pauliExpect {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    ∑ p : PauliLabel n, (pauliExpect ψ p) ^ 2 = (2 ^ n : ℝ) := by
  have h1 : (pureState ψ * pureState ψ).trace = 1 := by
    rw [pureState_mul_self_of_norm_eq_one ψ hψ, trace_pureState, hψ]; norm_num
  have hmul : (pureState ψ * pureState ψ).trace =
      ((2 ^ n : ℂ)⁻¹) * ∑ p : PauliLabel n, ((pauliExpect ψ p : ℂ) ^ 2) := by
    conv_lhs => arg 1; arg 1; rw [eq_sum_trace_pauliMat (pureState ψ)]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliMat_mul_pureState, sq]
  rw [h1] at hmul
  have h2 : (2 ^ n : ℂ) ≠ 0 := by positivity
  have hsumC : ((∑ p : PauliLabel n, (pauliExpect ψ p) ^ 2 : ℝ) : ℂ) = ((2 ^ n : ℝ) : ℂ) := by
    have := congrArg ((2 ^ n : ℂ) * ·) hmul
    simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ h2, one_mul] at this
    simpa [Complex.ofReal_sum, Complex.ofReal_pow] using this.symm
  exact Complex.ofReal_injective hsumC

end Papers.arxiv_2305_15398
