module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.ToricCode
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Characteristic Functions, Stabilizer Conditions, and Minimum Distance of 2D-SC Codes

Formalization of Section IV.B (`Characteristic Function`, Theorem 2, Remark 5, and the
unnumbered characteristic-function examples in eqs. (34)–(35), `eqn: other example base`) of
Siyi Yang and Robert Calderbank, *Spatially-Coupled QLDPC Codes* (`arXiv:2305.00137v6`);
minimum distance (Theorem 3 and Example 5) follows in
`Papers.arxiv_2305_00137.MinimumDistance`:

* Cyclic bivariate quotient group algebra `CyclicBiLaurent L₁ L₂`
  ($\mathbb{F}_2[U, V] / \langle U^{L_1} - 1, V^{L_2} - 1 \rangle$), coordinate inversion
  `cyclicInv`, the canonical quotient ring homomorphism `biLaurentToCyclic`, and cyclic Pauli
  matrices (`CyclicPauliMatrix`, `cyclicSymplectic`, `cyclicCharFunc`);
* Toric characteristic-function expansion, equivalence with the five component conditions, and
  Remark 5 (`toric_charFunc_symplectic_expansion`, `toric_charFunc_symplectic_iff`,
  `remark5_toric_charFunc_symplectic_eq_zero`);
* Theorem 2 (`laurentSymplectic_charFunc_eq_zero_iff`, `theorem2_cyclic_symplectic_iff`,
  `theorem2_cyclic_isStabilizerGroup_iff`, `theorem2_laurent_symplectic_iff`,
  `theorem2_laurent_isStabilizerGroup_iff`, plus CSS and row-independent corollaries) and the
  small-coupling counterexample `counterexample_theorem2_small_coupling`;
* Worked stabilizer code constructions from the unnumbered displays eqs. (34)–(35)
  (`example5_charFunc`, `example6_charFunc`).

## Formalization Notes
In Theorem 2, necessity (`→`) of the unquotiented bivariate Laurent condition
$\langle \mathbf{F}(U,V), \mathbf{F}(U^{-1},V^{-1}) \rangle_s = 0$ requires $2 m_1 < L_1$ and
$2 m_2 < L_2$ (`theorem2_laurent_symplectic_iff`); when $L_1 \le 2 m_1$ or $L_2 \le 2 m_2$, wrap
around modulo $(L_1, L_2)$ can cancel nonzero Laurent terms
(`counterexample_theorem2_small_coupling`), while the quotient condition over
`CyclicBiLaurent L₁ L₂` is necessary and sufficient for all $m_1 < L_1, m_2 < L_2$
(`theorem2_cyclic_symplectic_iff`). As in Theorem 1, promoting pairwise commutation to
`IsStabilizerGroup` uses `-I ∉ S` (automatic for CSS or row-independent check matrices).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators Matrix
open QuantumInformation PaperLib

/-! ### Section 1: Cyclic bivariate quotient ring `CyclicBiLaurent L₁ L₂` -/

/-- The cyclic bivariate polynomial quotient ring
$\mathbb{F}_2[U, V] / \langle U^{L_1} - 1, V^{L_2} - 1 \rangle$, realized canonically as the
group algebra `AddMonoidAlgebra (ZMod 2) (ZMod L₁ × ZMod L₂)`. -/
abbrev CyclicBiLaurent (L₁ L₂ : ℕ) : Type :=
  AddMonoidAlgebra (ZMod 2) (ZMod L₁ × ZMod L₂)

/-- Coordinate-inversion ring endomorphism `(U, V) ↦ (U⁻¹, V⁻¹)` on `CyclicBiLaurent L₁ L₂`,
mapping `single (a, b) c` to `single (-a, -b) c`. -/
noncomputable def cyclicInv (L₁ L₂ : ℕ) :
    CyclicBiLaurent L₁ L₂ →+* CyclicBiLaurent L₁ L₂ :=
  (AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2)
    (AddEquiv.neg (ZMod L₁ × ZMod L₂))).toRingHom

theorem cyclicInv_def (L₁ L₂ : ℕ) :
    cyclicInv L₁ L₂ =
      (AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2)
        (AddEquiv.neg (ZMod L₁ × ZMod L₂))).toRingHom := by rfl

@[simp]
theorem cyclicInv_single (L₁ L₂ : ℕ) (p : ZMod L₁ × ZMod L₂) (c : ZMod 2) :
    cyclicInv L₁ L₂ (AddMonoidAlgebra.single p c) = AddMonoidAlgebra.single (-p) c := by
  simp [cyclicInv_def]

@[simp]
theorem coeff_cyclicInv (L₁ L₂ : ℕ) (x : CyclicBiLaurent L₁ L₂) (p : ZMod L₁ × ZMod L₂) :
    (cyclicInv L₁ L₂ x).coeff p = x.coeff (-p) := by
  simp [cyclicInv_def]

@[simp]
theorem cyclicInv_cyclicInv (L₁ L₂ : ℕ) (x : CyclicBiLaurent L₁ L₂) :
    cyclicInv L₁ L₂ (cyclicInv L₁ L₂ x) = x := by
  ext p
  simp

private noncomputable def cyclicUnitX (L₁ L₂ : ℕ) : (CyclicBiLaurent L₁ L₂)ˣ where
  val := AddMonoidAlgebra.single (1, 0) 1
  inv := AddMonoidAlgebra.single (-1, 0) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have h0 : ((1 : ZMod L₁), (0 : ZMod L₂)) + (-1, 0) = 0 := by ext <;> simp
    rw [h0, AddMonoidAlgebra.one_def]
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have h0 : ((-1 : ZMod L₁), (0 : ZMod L₂)) + (1, 0) = 0 := by ext <;> simp
    rw [h0, AddMonoidAlgebra.one_def]

private noncomputable def cyclicUnitY (L₁ L₂ : ℕ) : (CyclicBiLaurent L₁ L₂)ˣ where
  val := AddMonoidAlgebra.single (0, 1) 1
  inv := AddMonoidAlgebra.single (0, -1) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have h0 : ((0 : ZMod L₁), (1 : ZMod L₂)) + (0, -1) = 0 := by ext <;> simp
    rw [h0, AddMonoidAlgebra.one_def]
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have h0 : ((0 : ZMod L₁), (-1 : ZMod L₂)) + (0, 1) = 0 := by ext <;> simp
    rw [h0, AddMonoidAlgebra.one_def]

private theorem cyclicUnitX_zpow_val (L₁ L₂ : ℕ) (i : ℤ) :
    ((cyclicUnitX L₁ L₂ ^ i : (CyclicBiLaurent L₁ L₂)ˣ) : CyclicBiLaurent L₁ L₂) =
      AddMonoidAlgebra.single ((i : ZMod L₁), 0) 1 := by
  have hval : ((cyclicUnitX L₁ L₂ : (CyclicBiLaurent L₁ L₂)ˣ) : CyclicBiLaurent L₁ L₂) =
      AddMonoidAlgebra.single (1, 0) 1 := rfl
  have hinv : (((cyclicUnitX L₁ L₂)⁻¹ : (CyclicBiLaurent L₁ L₂)ˣ) : CyclicBiLaurent L₁ L₂) =
      AddMonoidAlgebra.single (-1, 0) 1 := rfl
  induction i using Int.induction_on with
  | zero =>
    simp [AddMonoidAlgebra.one_def]; rfl
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, hval,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; ext <;> simp
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, hinv,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; ext <;> simp

private theorem cyclicUnitY_zpow_val (L₁ L₂ : ℕ) (j : ℤ) :
    ((cyclicUnitY L₁ L₂ ^ j : (CyclicBiLaurent L₁ L₂)ˣ) : CyclicBiLaurent L₁ L₂) =
      AddMonoidAlgebra.single (0, (j : ZMod L₂)) 1 := by
  have hval : ((cyclicUnitY L₁ L₂ : (CyclicBiLaurent L₁ L₂)ˣ) : CyclicBiLaurent L₁ L₂) =
      AddMonoidAlgebra.single (0, 1) 1 := rfl
  have hinv : (((cyclicUnitY L₁ L₂)⁻¹ : (CyclicBiLaurent L₁ L₂)ˣ) : CyclicBiLaurent L₁ L₂) =
      AddMonoidAlgebra.single (0, -1) 1 := rfl
  induction j using Int.induction_on with
  | zero =>
    simp [AddMonoidAlgebra.one_def]; rfl
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, hval,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; ext <;> simp
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih, hinv,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; ext <;> simp

/-- Canonical quotient ring homomorphism `BiLaurentF2 →+* CyclicBiLaurent L₁ L₂` reducing
exponents of `U` modulo `L₁` and exponents of `V` modulo `L₂`. -/
noncomputable def biLaurentToCyclic (L₁ L₂ : ℕ) :
    BiLaurentF2 →+* CyclicBiLaurent L₁ L₂ :=
  LaurentPolynomial.evalTwo
    (AddMonoidAlgebra.singleZeroRingHom : ZMod 2 →+* CyclicBiLaurent L₁ L₂)
    (cyclicUnitX L₁ L₂) (cyclicUnitY L₁ L₂)

@[simp]
theorem biLaurentToCyclic_C_C (L₁ L₂ : ℕ) (s : ZMod 2) :
    biLaurentToCyclic L₁ L₂ (LaurentPolynomial.C (LaurentPolynomial.C s)) =
      AddMonoidAlgebra.single (0, 0) s := by
  simp [biLaurentToCyclic]; rfl

@[simp]
theorem biLaurentToCyclic_varX (L₁ L₂ : ℕ) :
    biLaurentToCyclic L₁ L₂ (LaurentPolynomial.varX (ZMod 2)) =
      AddMonoidAlgebra.single (1, 0) 1 := by
  simp [biLaurentToCyclic, cyclicUnitX]

@[simp]
theorem biLaurentToCyclic_varY (L₁ L₂ : ℕ) :
    biLaurentToCyclic L₁ L₂ (LaurentPolynomial.varY (ZMod 2)) =
      AddMonoidAlgebra.single (0, 1) 1 := by
  simp [biLaurentToCyclic, cyclicUnitY]

@[simp]
theorem biLaurentToCyclic_monomial (L₁ L₂ : ℕ) (i j : ℤ) :
    biLaurentToCyclic L₁ L₂ (LaurentPolynomial.monomial (ZMod 2) i j) =
      AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) 1 := by
  simp only [biLaurentToCyclic, LaurentPolynomial.evalTwo_monomial,
    cyclicUnitX_zpow_val, cyclicUnitY_zpow_val, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1; ext <;> simp

@[simp]
theorem biLaurentToCyclic_C_C_mul_monomial (L₁ L₂ : ℕ) (s : ZMod 2) (i j : ℤ) :
    biLaurentToCyclic L₁ L₂
        (LaurentPolynomial.C (LaurentPolynomial.C s) *
          LaurentPolynomial.monomial (ZMod 2) i j) =
      AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) s := by
  rw [map_mul, biLaurentToCyclic_C_C, biLaurentToCyclic_monomial,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1; ext <;> simp

/-- `biLaurentToCyclic` intertwines `biLaurentInv` and `cyclicInv`. -/
theorem biLaurentToCyclic_comm_inv (L₁ L₂ : ℕ) (p : BiLaurentF2) :
    biLaurentToCyclic L₁ L₂ (biLaurentInv p) =
      cyclicInv L₁ L₂ (biLaurentToCyclic L₁ L₂ p) := by
  induction p using LaurentPolynomial.bivariate_induction_on with
  | add p q hp hq => simp [hp, hq]
  | C_C_mul_monomial i j s =>
    rw [map_mul, biLaurentInv_C_C, biLaurentInv_monomial,
      biLaurentToCyclic_C_C_mul_monomial, biLaurentToCyclic_C_C_mul_monomial,
      cyclicInv_single]
    congr 1; ext <;> simp

/-- An `r × n` Pauli matrix over the cyclic bivariate quotient ring `CyclicBiLaurent L₁ L₂`,
represented by its `(X, Z)` component pair. -/
abbrev CyclicPauliMatrix (L₁ L₂ r n : ℕ) : Type :=
  Matrix (Fin r) (Fin n) (CyclicBiLaurent L₁ L₂) ×
    Matrix (Fin r) (Fin n) (CyclicBiLaurent L₁ L₂)

/-- Apply `(U, V) ↦ (U⁻¹, V⁻¹)` entrywise to a `CyclicPauliMatrix`. -/
noncomputable def CyclicPauliMatrix.invUV {L₁ L₂ r n : ℕ}
    (P : CyclicPauliMatrix L₁ L₂ r n) : CyclicPauliMatrix L₁ L₂ r n :=
  (P.1.map (cyclicInv L₁ L₂), P.2.map (cyclicInv L₁ L₂))

@[simp]
theorem CyclicPauliMatrix.invUV_fst {L₁ L₂ r n : ℕ} (P : CyclicPauliMatrix L₁ L₂ r n) :
    P.invUV.1 = P.1.map (cyclicInv L₁ L₂) := by rfl

@[simp]
theorem CyclicPauliMatrix.invUV_snd {L₁ L₂ r n : ℕ} (P : CyclicPauliMatrix L₁ L₂ r n) :
    P.invUV.2 = P.2.map (cyclicInv L₁ L₂) := by rfl

@[simp]
theorem CyclicPauliMatrix.invUV_invUV {L₁ L₂ r n : ℕ} (P : CyclicPauliMatrix L₁ L₂ r n) :
    P.invUV.invUV = P := by
  rcases P with ⟨PX, PZ⟩
  ext a b <;> simp [CyclicPauliMatrix.invUV_fst, CyclicPauliMatrix.invUV_snd]

/-- Symplectic inner product of two Pauli matrices over `CyclicBiLaurent L₁ L₂`. -/
noncomputable def cyclicSymplectic {L₁ L₂ r₁ r₂ n : ℕ}
    (P : CyclicPauliMatrix L₁ L₂ r₁ n) (Q : CyclicPauliMatrix L₁ L₂ r₂ n) :
    Matrix (Fin r₁) (Fin r₂) (CyclicBiLaurent L₁ L₂) :=
  P.1 * Q.2ᵀ + P.2 * Q.1ᵀ

theorem cyclicSymplectic_def {L₁ L₂ r₁ r₂ n : ℕ}
    (P : CyclicPauliMatrix L₁ L₂ r₁ n) (Q : CyclicPauliMatrix L₁ L₂ r₂ n) :
    cyclicSymplectic P Q = P.1 * Q.2ᵀ + P.2 * Q.1ᵀ := by rfl

/-- Characteristic function of a 2D-SC code reduced modulo `(U ^ L₁ - 1, V ^ L₂ - 1)` in
`CyclicPauliMatrix L₁ L₂ r n`. -/
noncomputable def cyclicCharFunc (L₁ L₂ : ℕ) {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    CyclicPauliMatrix L₁ L₂ r n :=
  ((charFunc H).1.map (biLaurentToCyclic L₁ L₂),
   (charFunc H).2.map (biLaurentToCyclic L₁ L₂))

@[simp]
theorem cyclicCharFunc_fst {L₁ L₂ r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    (cyclicCharFunc L₁ L₂ H).1 = (charFunc H).1.map (biLaurentToCyclic L₁ L₂) := by rfl

@[simp]
theorem cyclicCharFunc_snd {L₁ L₂ r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    (cyclicCharFunc L₁ L₂ H).2 = (charFunc H).2.map (biLaurentToCyclic L₁ L₂) := by rfl

theorem cyclicCharFunc_invUV {L₁ L₂ r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    (cyclicCharFunc L₁ L₂ H).invUV =
      ((charFunc H).invUV.1.map (biLaurentToCyclic L₁ L₂),
       (charFunc H).invUV.2.map (biLaurentToCyclic L₁ L₂)) := by
  ext a b <;> simp [biLaurentToCyclic_comm_inv]

theorem map_biLaurentToCyclic_laurentSymplectic (L₁ L₂ : ℕ) {r₁ r₂ n : ℕ}
    (P : PauliLaurentMatrix r₁ n) (Q : PauliLaurentMatrix r₂ n) :
    (laurentSymplectic P Q).map (biLaurentToCyclic L₁ L₂) =
      cyclicSymplectic
        (P.1.map (biLaurentToCyclic L₁ L₂), P.2.map (biLaurentToCyclic L₁ L₂))
        (Q.1.map (biLaurentToCyclic L₁ L₂), Q.2.map (biLaurentToCyclic L₁ L₂)) := by
  rw [laurentSymplectic_def, cyclicSymplectic_def]
  ext a b
  simp [Matrix.mul_apply]

private theorem biLaurent_coeff_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → BiLaurentF2)
    (k l : ℤ) : (((∑ i ∈ s, f i).coeff l).coeff k) = ∑ i ∈ s, ((f i).coeff l).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.coeff_zero]
  | @insert a s has _ => simp [Finset.sum_insert has]

private theorem biLaurent_eq_sum_support (p : BiLaurentF2) (S₁ S₂ : Finset ℤ)
    (hS : ∀ i j : ℤ, (p.coeff j).coeff i ≠ 0 → i ∈ S₁ ∧ j ∈ S₂) :
    p = ∑ i ∈ S₁, ∑ j ∈ S₂,
      LaurentPolynomial.C (LaurentPolynomial.C ((p.coeff j).coeff i)) *
        LaurentPolynomial.monomial (ZMod 2) i j := by
  refine LaurentPolynomial.bivariate_ext fun k l ↦ ?_
  simp only [biLaurent_coeff_coeff_sum, LaurentPolynomial.coeff_coeff_C_C_mul_monomial]
  by_cases hmem : k ∈ S₁ ∧ l ∈ S₂
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro j _ hjl; simp [hjl]
      · intro hl; exact absurd hmem.2 hl
    · intro i _ hik; exact Finset.sum_eq_zero fun j _ ↦ by simp [hik]
    · intro hk; exact absurd hmem.1 hk
  · have h0 : (p.coeff l).coeff k = 0 := by_contra fun hne ↦ hmem (hS k l hne)
    rw [h0]; symm
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    split_ifs with h
    · exact absurd ⟨h.2 ▸ hi, h.1 ▸ hj⟩ hmem
    · rfl

private theorem cyclic_coeff_sum {ι : Type*} {L₁ L₂ : ℕ} (s : Finset ι)
    (f : ι → CyclicBiLaurent L₁ L₂) (p : ZMod L₁ × ZMod L₂) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.coeff_zero]
  | @insert a s has _ => simp [Finset.sum_insert has]

private theorem cyclic_coeff_single {L₁ L₂ : ℕ} (p q : ZMod L₁ × ZMod L₂) (c : ZMod 2) :
    (AddMonoidAlgebra.single p c : CyclicBiLaurent L₁ L₂).coeff q = if p = q then c else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem charFunc_fst_eq_sum {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (a : Fin r) (b : Fin n) :
    (charFunc H).1 a b = ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
      LaurentPolynomial.C (LaurentPolynomial.C (H i j a b).xBit) *
        LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ) := by
  refine LaurentPolynomial.bivariate_ext fun k l ↦ ?_
  have hx : (((charFunc H).1 a b).coeff l).coeff k = ((charFunc H).coeffMatrix k l a b).xBit := by
    rw [PauliLaurentMatrix.coeffMatrix_apply, PauliSymbol.xBit_ofBits]
  rw [hx, charFunc_coeffMatrix]
  simp only [biLaurent_coeff_coeff_sum, LaurentPolynomial.coeff_coeff_C_C_mul_monomial]
  split_ifs with h
  · rcases h with ⟨⟨hk0, hkm⟩, ⟨hl0, hlm⟩⟩
    let i₀ : Fin (m₁ + 1) := ⟨k.toNat, by omega⟩
    let j₀ : Fin (m₂ + 1) := ⟨l.toNat, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · have hi₀ : (i₀ : ℤ) = k := by simp [i₀]; omega
        have hj₀ : (j₀ : ℤ) = l := by simp [j₀]; omega
        simp [hi₀, hj₀, i₀, j₀]
      · intro j' _ hj'
        have : (j' : ℤ) ≠ l := fun heq ↦ hj' (Fin.ext (by simp [j₀]; omega))
        simp [this]
      · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have : (i' : ℤ) ≠ k := fun heq ↦ hi' (Fin.ext (by simp [i₀]; omega))
      simp [this]
    · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
  · symm
    refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) h

private theorem charFunc_snd_eq_sum {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (a : Fin r) (b : Fin n) :
    (charFunc H).2 a b = ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
      LaurentPolynomial.C (LaurentPolynomial.C (H i j a b).zBit) *
        LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ) := by
  refine LaurentPolynomial.bivariate_ext fun k l ↦ ?_
  have hz : (((charFunc H).2 a b).coeff l).coeff k = ((charFunc H).coeffMatrix k l a b).zBit := by
    rw [PauliLaurentMatrix.coeffMatrix_apply, PauliSymbol.zBit_ofBits]
  rw [hz, charFunc_coeffMatrix]
  simp only [biLaurent_coeff_coeff_sum, LaurentPolynomial.coeff_coeff_C_C_mul_monomial]
  split_ifs with h
  · rcases h with ⟨⟨hk0, hkm⟩, ⟨hl0, hlm⟩⟩
    let i₀ : Fin (m₁ + 1) := ⟨k.toNat, by omega⟩
    let j₀ : Fin (m₂ + 1) := ⟨l.toNat, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · have hi₀ : (i₀ : ℤ) = k := by simp [i₀]; omega
        have hj₀ : (j₀ : ℤ) = l := by simp [j₀]; omega
        simp [hi₀, hj₀, i₀, j₀]
      · intro j' _ hj'
        have : (j' : ℤ) ≠ l := fun heq ↦ hj' (Fin.ext (by simp [j₀]; omega))
        simp [this]
      · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have : (i' : ℤ) ≠ k := fun heq ↦ hi' (Fin.ext (by simp [i₀]; omega))
      simp [this]
    · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
  · symm
    refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) h

theorem cyclicCharFunc_fst_apply {L₁ L₂ r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (a : Fin r) (b : Fin n) :
    (cyclicCharFunc L₁ L₂ H).1 a b =
      ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
        AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (H i j a b).xBit := by
  simp only [cyclicCharFunc_fst, Matrix.map_apply, charFunc_fst_eq_sum, map_sum,
    biLaurentToCyclic_C_C_mul_monomial, Int.cast_natCast]

theorem cyclicCharFunc_snd_apply {L₁ L₂ r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (a : Fin r) (b : Fin n) :
    (cyclicCharFunc L₁ L₂ H).2 a b =
      ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
        AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (H i j a b).zBit := by
  simp only [cyclicCharFunc_snd, Matrix.map_apply, charFunc_snd_eq_sum, map_sum,
    biLaurentToCyclic_C_C_mul_monomial, Int.cast_natCast]

/-! ### Section 2: Laurent correlation bridge, toric characteristic function, and Remark 5 -/

private theorem sum_Icc_zero_eq_sum_fin {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℤ → M) :
    ∑ k ∈ Finset.Icc (0 : ℤ) m, f k = ∑ u : Fin (m + 1), f (u : ℤ) := by
  refine Finset.sum_bij (fun (k : ℤ) (hk : k ∈ Finset.Icc (0 : ℤ) m) ↦
      ⟨k.toNat, by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x hx y hy hxy ↦ by
      rw [Finset.mem_Icc] at hx hy
      have := congrArg (Fin.val (n := m + 1)) hxy; dsimp only at this; omega)
    (fun u _ ↦ ⟨(u : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; dsimp only; omega)

/-- Every `(k₁, k₂)` Laurent coefficient matrix of
`laurentSymplectic (charFunc H) (charFunc H).invUV` equals `scSymplecticCorr H k₁ k₂`. -/
theorem laurentSymplectic_charFunc_coeff_coeff {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) (k₁ k₂ : ℤ) :
    Matrix.of (fun a b ↦
      ((laurentSymplectic (charFunc H) (charFunc H).invUV a b).coeff k₂).coeff k₁) =
      scSymplecticCorr H k₁ k₂ := by
  have hS : ∀ i j : ℤ, (charFunc H).coeffMatrix i j ≠ 0 →
      i ∈ Finset.Icc (0 : ℤ) m₁ ∧ j ∈ Finset.Icc (0 : ℤ) m₂ := fun i j hne ↦ by
    rw [charFunc_coeffMatrix] at hne
    by_cases h : (0 ≤ i ∧ i ≤ m₁) ∧ (0 ≤ j ∧ j ≤ m₂)
    · exact ⟨Finset.mem_Icc.mpr h.1, Finset.mem_Icc.mpr h.2⟩
    · simp [h] at hne
  rw [laurentSymplectic_coeff_coeff (charFunc H) (charFunc H).invUV _ _ hS k₁ k₂,
    sum_Icc_zero_eq_sum_fin]
  simp_rw [fun u₁ : Fin (m₁ + 1) ↦ sum_Icc_zero_eq_sum_fin m₂ (fun j ↦
    pauliMatrixSymplectic ((charFunc H).coeffMatrix (u₁ : ℤ) j)
      ((charFunc H).invUV.coeffMatrix (k₁ - (u₁ : ℤ)) (k₂ - j)))]
  rw [scSymplecticCorr_def]
  refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
  rw [charFunc_coeffMatrix_fin, PauliLaurentMatrix.coeffMatrix_invUV]
  have hneg1 : -(k₁ - (u₁ : ℤ)) = (u₁ : ℤ) - k₁ := by ring
  have hneg2 : -(k₂ - (u₂ : ℤ)) = (u₂ : ℤ) - k₂ := by ring
  rw [hneg1, hneg2, charFunc_coeffMatrix]
  split_ifs with h
  · rcases h with ⟨⟨hu₁0, hu₁m⟩, ⟨hu₂0, hu₂m⟩⟩
    let v₁₀ : Fin (m₁ + 1) := ⟨((u₁ : ℤ) - k₁).toNat, by omega⟩
    let v₂₀ : Fin (m₂ + 1) := ⟨((u₂ : ℤ) - k₂).toNat, by omega⟩
    symm
    rw [Finset.sum_eq_single v₁₀]
    · rw [Finset.sum_eq_single v₂₀]
      · have hv₁ : (u₁ : ℤ) - (v₁₀ : ℤ) = k₁ := by simp [v₁₀]; omega
        have hv₂ : (u₂ : ℤ) - (v₂₀ : ℤ) = k₂ := by simp [v₂₀]; omega
        simp only [hv₁, hv₂, and_self, ↓reduceIte]; rfl
      · intro v₂ _ hv₂
        have : ¬((u₂ : ℤ) - (v₂ : ℤ) = k₂) := fun e ↦ hv₂ (Fin.ext (by simp [v₂₀]; omega))
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ v₂₀) hm
    · intro v₁ _ hv₁
      refine Finset.sum_eq_zero fun v₂ _ ↦ ?_
      have : ¬((u₁ : ℤ) - (v₁ : ℤ) = k₁) := fun e ↦ hv₁ (Fin.ext (by simp [v₁₀]; omega))
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ v₁₀) hm
  · rw [pauliMatrixSymplectic_zero_right]; symm
    refine Finset.sum_eq_zero fun v₁ _ ↦ Finset.sum_eq_zero fun v₂ _ ↦ ?_
    exact ite_eq_right_iff.mpr fun heq ↦ absurd ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ h

/-- Embed a binary matrix into `Matrix α β BiLaurentF2` at monomial $U^{k_1} V^{k_2}$. -/
noncomputable def scaleBiLaurentMonomial {α β : Type*} (k₁ k₂ : ℤ)
    (M : Matrix α β (ZMod 2)) : Matrix α β BiLaurentF2 :=
  M.map fun c ↦
    LaurentPolynomial.C (LaurentPolynomial.C c) * LaurentPolynomial.monomial (ZMod 2) k₁ k₂

@[simp]
theorem scaleBiLaurentMonomial_apply {α β : Type*} (k₁ k₂ : ℤ)
    (M : Matrix α β (ZMod 2)) (a : α) (b : β) :
    scaleBiLaurentMonomial k₁ k₂ M a b =
      LaurentPolynomial.C (LaurentPolynomial.C (M a b)) *
        LaurentPolynomial.monomial (ZMod 2) k₁ k₂ := by rfl

theorem laurentSymplectic_charFunc_eq_sum_corr {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    laurentSymplectic (charFunc H) (charFunc H).invUV =
      ∑ k₁ ∈ Finset.Icc (-(m₁ : ℤ)) m₁, ∑ k₂ ∈ Finset.Icc (-(m₂ : ℤ)) m₂,
        scaleBiLaurentMonomial k₁ k₂ (scSymplecticCorr H k₁ k₂) := by
  refine Matrix.ext fun a b ↦ ?_
  have hcoeff : ∀ k₁ k₂ : ℤ,
      ((laurentSymplectic (charFunc H) (charFunc H).invUV a b).coeff k₂).coeff k₁ =
        scSymplecticCorr H k₁ k₂ a b := fun k₁ k₂ ↦ by
    simpa using congrFun (congrFun (laurentSymplectic_charFunc_coeff_coeff H k₁ k₂) a) b
  have hsupp : ∀ k₁ k₂ : ℤ,
      ((laurentSymplectic (charFunc H) (charFunc H).invUV a b).coeff k₂).coeff k₁ ≠ 0 →
        k₁ ∈ Finset.Icc (-(m₁ : ℤ)) m₁ ∧ k₂ ∈ Finset.Icc (-(m₂ : ℤ)) m₂ := fun k₁ k₂ hne ↦ by
    rw [hcoeff] at hne
    by_cases hr : (-(m₁ : ℤ) ≤ k₁ ∧ k₁ ≤ m₁) ∧ (-(m₂ : ℤ) ≤ k₂ ∧ k₂ ≤ m₂)
    · exact ⟨Finset.mem_Icc.mpr hr.1, Finset.mem_Icc.mpr hr.2⟩
    · exfalso; apply hne
      rw [scSymplecticCorr_eq_zero_of_out_of_range H hr, Matrix.zero_apply]
  conv_lhs => rw [biLaurent_eq_sum_support _ _ _ hsupp]
  simp only [Matrix.sum_apply, scaleBiLaurentMonomial_apply, hcoeff]

/-- Nine-term Laurent expansion of $\langle \mathbf{F}(U,V), \mathbf{F}(U^{-1},V^{-1}) \rangle_s$
for any `m₁ = m₂ = 1` component array `![![A, B], ![C, D]]`. -/
theorem toric_charFunc_symplectic_expansion {r n : ℕ}
    (A B C D : Matrix (Fin r) (Fin n) PauliSymbol) :
    laurentSymplectic (charFunc ![![A, B], ![C, D]])
        (charFunc ![![A, B], ![C, D]]).invUV =
      scaleBiLaurentMonomial 0 0
        (pauliMatrixSymplectic A A + pauliMatrixSymplectic B B +
          pauliMatrixSymplectic C C + pauliMatrixSymplectic D D) +
      scaleBiLaurentMonomial 0 (-1)
        (pauliMatrixSymplectic A B + pauliMatrixSymplectic C D) +
      scaleBiLaurentMonomial 0 1
        (pauliMatrixSymplectic B A + pauliMatrixSymplectic D C) +
      scaleBiLaurentMonomial (-1) 0
        (pauliMatrixSymplectic A C + pauliMatrixSymplectic B D) +
      scaleBiLaurentMonomial 1 0
        (pauliMatrixSymplectic C A + pauliMatrixSymplectic D B) +
      scaleBiLaurentMonomial (-1) (-1) (pauliMatrixSymplectic A D) +
      scaleBiLaurentMonomial 1 1 (pauliMatrixSymplectic D A) +
      scaleBiLaurentMonomial (-1) 1 (pauliMatrixSymplectic B C) +
      scaleBiLaurentMonomial 1 (-1) (pauliMatrixSymplectic C B) := by
  rw [laurentSymplectic_charFunc_eq_sum_corr]
  change ∑ k₁ ∈ Finset.Icc (-1 : ℤ) 1, ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
    scaleBiLaurentMonomial k₁ k₂ (scSymplecticCorr ![![A, B], ![C, D]] k₁ k₂) = _
  have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, Int.reduceNeg, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, zero_ne_one]
  have h00 : scSymplecticCorr ![![A, B], ![C, D]] 0 0 =
      pauliMatrixSymplectic A A + pauliMatrixSymplectic B B +
        pauliMatrixSymplectic C C + pauliMatrixSymplectic D D := by
    rw [scSymplecticCorr_def]; simp [Fin.sum_univ_two, add_assoc]
  have h0n : scSymplecticCorr ![![A, B], ![C, D]] 0 (-1) =
      pauliMatrixSymplectic A B + pauliMatrixSymplectic C D := by
    rw [scSymplecticCorr_def]; simp [Fin.sum_univ_two]
  have h0p : scSymplecticCorr ![![A, B], ![C, D]] 0 1 =
      pauliMatrixSymplectic B A + pauliMatrixSymplectic D C := by
    rw [scSymplecticCorr_def]; simp [Fin.sum_univ_two]
  have hn0 : scSymplecticCorr ![![A, B], ![C, D]] (-1) 0 =
      pauliMatrixSymplectic A C + pauliMatrixSymplectic B D := by
    rw [scSymplecticCorr_def]; simp [Fin.sum_univ_two]
  have hp0 : scSymplecticCorr ![![A, B], ![C, D]] 1 0 =
      pauliMatrixSymplectic C A + pauliMatrixSymplectic D B := by
    rw [scSymplecticCorr_def]; simp [Fin.sum_univ_two]
  have hnn : scSymplecticCorr ![![A, B], ![C, D]] (-1) (-1) = pauliMatrixSymplectic A D := by
    rw [scSymplecticCorr_def]; simp [Fin.sum_univ_two]
  have hpp : scSymplecticCorr ![![A, B], ![C, D]] 1 1 = pauliMatrixSymplectic D A := by
    rw [scSymplecticCorr_def]; simp [Fin.sum_univ_two]
  have hnp : scSymplecticCorr ![![A, B], ![C, D]] (-1) 1 = pauliMatrixSymplectic B C := by
    rw [scSymplecticCorr_def]; simp [Fin.sum_univ_two]
  have hpn : scSymplecticCorr ![![A, B], ![C, D]] 1 (-1) = pauliMatrixSymplectic C B := by
    rw [scSymplecticCorr_def]; simp [Fin.sum_univ_two]
  rw [hnn, hn0, hnp, h0n, h00, h0p, hpn, hp0, hpp]
  abel

/-- Algebraic equivalence between the bivariate Laurent condition
$\langle \mathbf{F}(U,V), \mathbf{F}(U^{-1},V^{-1}) \rangle_s = 0$ and
`Satisfies2DSCCommConditions H`. -/
theorem laurentSymplectic_charFunc_eq_zero_iff {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    laurentSymplectic (charFunc H) (charFunc H).invUV = 0 ↔ Satisfies2DSCCommConditions H := by
  rw [satisfies2DSCCommConditions_iff_corr_eq_zero]
  constructor
  · intro h0 k₁ k₂
    rw [← laurentSymplectic_charFunc_coeff_coeff, h0]
    ext a b
    simp [AddMonoidAlgebra.coeff_zero]
  · intro hcorr
    refine Matrix.ext fun a b ↦ LaurentPolynomial.bivariate_ext fun k₁ k₂ ↦ ?_
    have hab := congrFun (congrFun (laurentSymplectic_charFunc_coeff_coeff H k₁ k₂) a) b
    simp only [Matrix.of_apply] at hab
    rw [hab, hcorr k₁ k₂, Matrix.zero_apply, Matrix.zero_apply]
    simp [AddMonoidAlgebra.coeff_zero]

/-- Remark 5 (general `m₁ = m₂ = 1` equivalence): for any `r × n` Pauli matrices `A, B, C, D`,
$\langle \mathbf{F}(U,V), \mathbf{F}(U^{-1},V^{-1}) \rangle_s = 0$ is equivalent to the five
component commutation conditions of Example 4. -/
theorem toric_charFunc_symplectic_iff {r n : ℕ} (A B C D : Matrix (Fin r) (Fin n) PauliSymbol) :
    laurentSymplectic (charFunc ![![A, B], ![C, D]])
        (charFunc ![![A, B], ![C, D]]).invUV = 0 ↔
      pauliMatrixSymplectic A D = 0 ∧
      pauliMatrixSymplectic B C = 0 ∧
      pauliMatrixSymplectic A C + pauliMatrixSymplectic B D = 0 ∧
      pauliMatrixSymplectic A B + pauliMatrixSymplectic C D = 0 ∧
      pauliMatrixSymplectic A A + pauliMatrixSymplectic B B +
        pauliMatrixSymplectic C C + pauliMatrixSymplectic D D = 0 :=
  (laurentSymplectic_charFunc_eq_zero_iff ![![A, B], ![C, D]]).trans
    (remark3_m1_m2_one_iff A B C D)

/-- Remark 5 for the $d \times d$ toric code: its characteristic function satisfies
$\langle \mathbf{F}(U,V), \mathbf{F}(U^{-1},V^{-1}) \rangle_s = 0$. -/
theorem remark5_toric_charFunc_symplectic_eq_zero :
    laurentSymplectic (charFunc toricComponents) (charFunc toricComponents).invUV = 0 := by
  rw [toricComponents_def, toric_charFunc_symplectic_iff]
  exact example4_toric_conditions

/-! ### Section 3: Theorem 2 (cyclic and bivariate Laurent forms) and counterexample -/

/-- Exact `(x₁, x₂)` coefficient formula for
`cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV` in terms of
`scSymplecticCorr` reduced modulo `(L₁, L₂)`. -/
theorem cyclicSymplectic_cyclicCharFunc_coeff {L₁ L₂ r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (a b : Fin r) (x₁ : ZMod L₁) (x₂ : ZMod L₂) :
    (cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV a b).coeff
        (x₁, x₂) =
      ∑ k₁ ∈ Finset.Icc (-(m₁ : ℤ)) m₁, ∑ k₂ ∈ Finset.Icc (-(m₂ : ℤ)) m₂,
        if (k₁ : ZMod L₁) = x₁ ∧ (k₂ : ZMod L₂) = x₂ then
          scSymplecticCorr H k₁ k₂ a b
        else 0 := by
  have hmap : cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV =
      (laurentSymplectic (charFunc H) (charFunc H).invUV).map (biLaurentToCyclic L₁ L₂) := by
    rw [cyclicCharFunc_invUV, map_biLaurentToCyclic_laurentSymplectic]; rfl
  rw [hmap, Matrix.map_apply, laurentSymplectic_charFunc_eq_sum_corr]
  simp only [Matrix.sum_apply, scaleBiLaurentMonomial_apply, map_sum,
    biLaurentToCyclic_C_C_mul_monomial, cyclic_coeff_sum, cyclic_coeff_single, Prod.mk.injEq]

/-- **Theorem 2 (cyclic quotient symplectic form)**: for all `m₁ < L₁` and `m₂ < L₂`, the
flattened 2D-SC check matrix has pairwise commuting rows if and only if
`cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV = 0`. -/
theorem theorem2_cyclic_symplectic_iff {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    pauliMatrixSymplectic (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H))
        (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)) = 0 ↔
      cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV = 0 := by
  have : NeZero L₁ := ⟨by omega⟩
  have : NeZero L₂ := ⟨by omega⟩
  rw [pauliMatrixSymplectic_flatten2DMatrix_eq_zero_iff]
  constructor
  · intro hblk
    refine Matrix.ext fun a b ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ fun ⟨x₁, x₂⟩ ↦ ?_)
    rw [Matrix.zero_apply, AddMonoidAlgebra.coeff_zero]
    let i₁ : Fin L₁ := ⟨x₁.val, x₁.val_lt⟩
    let j₁ : Fin L₁ := ⟨0, by omega⟩
    let i₂ : Fin L₂ := ⟨x₂.val, x₂.val_lt⟩
    let j₂ : Fin L₂ := ⟨0, by omega⟩
    have hx₁ : ((i₁ : ℕ) : ZMod L₁) - ((j₁ : ℕ) : ZMod L₁) = x₁ := by simp [i₁, j₁]
    have hx₂ : ((i₂ : ℕ) : ZMod L₂) - ((j₂ : ℕ) : ZMod L₂) = x₂ := by simp [i₂, j₂]
    have h0 := congrFun (congrFun hblk (i₁, i₂, a)) (j₁, j₂, b)
    rw [Matrix.zero_apply, twoDimSCMatrixTB_symplectic_eq_sum_corr hm₁ hm₂, hx₁, hx₂] at h0
    rw [cyclicSymplectic_cyclicCharFunc_coeff, h0]
    simp
  · intro hcyc
    ext ⟨i₁, i₂, a⟩ ⟨j₁, j₂, b⟩
    have h0 : (cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV a b).coeff
        (((i₁ : ℕ) : ZMod L₁) - (j₁ : ℕ), ((i₂ : ℕ) : ZMod L₂) - (j₂ : ℕ)) = 0 := by
      simp [hcyc]
    rw [Matrix.zero_apply, twoDimSCMatrixTB_symplectic_eq_sum_corr hm₁ hm₂,
      ← cyclicSymplectic_cyclicCharFunc_coeff, h0]

private theorem isStabilizerGroup_iff_symplectic_eq_zero {N R : ℕ}
    (M : Matrix (Fin R) (Fin N) PauliSymbol)
    (hneg : -LinearMap.id ∉ generatedGroup (fun i ↦ pauliOp (M i))) :
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ↔
      pauliMatrixSymplectic M M = 0 := by
  let c : Fin R → Fin N → ZMod 2 := fun i k ↦ (M i k).xBit
  let d : Fin R → Fin N → ZMod 2 := fun i k ↦ (M i k).zBit
  have hgens : (fun i ↦ (1 : ℂ) • pauliE (c i) (d i)) = (fun i ↦ pauliOp (M i)) := by
    funext i; simp [pauliOp_def, c, d]
  constructor
  · intro hS
    ext i j
    have hvec := symplecticInnerVec_eq_zero_of_isStabilizerGroup (fun _ ↦ (1 : ℂ)) c d
      (fun _ ↦ one_ne_zero) (by rwa [hgens]) i j
    rw [Matrix.zero_apply, pauliMatrixSymplectic_apply_eq_zero_iff_comm,
      pauliOp_def, pauliOp_def, pauliE_commute_iff]
    exact hvec
  · intro hsymp
    have hcomm : ∀ i j, symplecticInnerVec (c i) (d i) (c j) (d j) = 0 := fun i j ↦
      (pauliE_commute_iff (c i) (d i) (c j) (d j)).mp
        ((pauliMatrixSymplectic_apply_eq_zero_iff_comm M M i j).mp (by rw [hsymp]; rfl))
    have hmain := (finrank_stabilizerCode_ge_of_comm (fun _ ↦ (1 : ℂ)) c d
      (fun _ ↦ Or.inl rfl) hcomm (by rwa [hgens])).1
    simpa only [hgens] using hmain

/-- **Theorem 2 (cyclic quotient stabilizer-group form)**: for all `m₁ < L₁` and `m₂ < L₂`,
under `-I ∉ S`, the 2D-SC code is a stabilizer code if and only if
`cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV = 0`. -/
theorem theorem2_cyclic_isStabilizerGroup_iff {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hneg : -LinearMap.id ∉ generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) i))) :
    IsStabilizerGroup (generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) i))) ↔
      cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV = 0 :=
  (isStabilizerGroup_iff_symplectic_eq_zero _ hneg).trans
    (theorem2_cyclic_symplectic_iff hm₁ hm₂ H)

/-- Unconditional CSS corollary of Theorem 2 (cyclic quotient form). -/
theorem theorem2_cyclic_css_iff {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hcss : ∀ a : Fin r,
      (∀ i j k, (H i j a k).IsXType) ∨ (∀ i j k, (H i j a k).IsZType)) :
    IsStabilizerGroup (generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) i))) ↔
      cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV = 0 := by
  let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
  have hMcss : ∀ i : Fin (L₁ * L₂ * r),
      (∀ j, (M i j).IsXType) ∨ (∀ j, (M i j).IsZType) := fun i ↦ by
    rcases hi : (flatten2DEquiv L₁ L₂ r).symm i with ⟨i₁, i₂, a⟩
    rcases hcss a with hX | hZ
    · refine Or.inl fun j ↦ ?_
      rcases hj : (flatten2DEquiv L₁ L₂ n).symm j with ⟨c₁, c₂, k⟩
      simp only [M, flatten2DMatrix_apply, hi, hj, twoDimSCMatrixTB_apply]
      split_ifs
      · exact hX _ _ _
      · simp [PauliSymbol.zero_eq_I, PauliSymbol.isXType_iff]
      · simp [PauliSymbol.zero_eq_I, PauliSymbol.isXType_iff]
    · refine Or.inr fun j ↦ ?_
      rcases hj : (flatten2DEquiv L₁ L₂ n).symm j with ⟨c₁, c₂, k⟩
      simp only [M, flatten2DMatrix_apply, hi, hj, twoDimSCMatrixTB_apply]
      split_ifs
      · exact hZ _ _ _
      · simp [PauliSymbol.zero_eq_I, PauliSymbol.isZType_iff]
      · simp [PauliSymbol.zero_eq_I, PauliSymbol.isZType_iff]
  rw [← theorem2_cyclic_symplectic_iff hm₁ hm₂ H]
  refine ⟨fun hS ↦ (isStabilizerGroup_iff_symplectic_eq_zero M hS.neg_id_notMem).mp hS,
    fun hsymp ↦ (isStabilizerGroup_of_css M hMcss hsymp).1⟩

/-- Unconditional row-independent corollary of Theorem 2 (cyclic quotient form). -/
theorem theorem2_cyclic_indep_iff {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hind : LinearIndependent (ZMod 2) (fun i ↦
      let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
      (fun k ↦ (M i k).xBit, fun k ↦ (M i k).zBit))) :
    let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
    (IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ↔
      cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV = 0) ∧
    (cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV = 0 →
      Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) =
        2 ^ (L₁ * L₂ * n - L₁ * L₂ * r)) := by
  intro M
  let c : Fin (L₁ * L₂ * r) → Fin (L₁ * L₂ * n) → ZMod 2 := fun i k ↦ (M i k).xBit
  let d : Fin (L₁ * L₂ * r) → Fin (L₁ * L₂ * n) → ZMod 2 := fun i k ↦ (M i k).zBit
  have hgens : (fun i ↦ (1 : ℂ) • pauliE (c i) (d i)) = (fun i ↦ pauliOp (M i)) := by
    funext i; simp [pauliOp_def, c, d]
  have hfrom : pauliMatrixSymplectic M M = 0 →
      IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
        Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) =
          2 ^ (L₁ * L₂ * n - L₁ * L₂ * r) := fun hsymp ↦ by
    have hcomm : ∀ i j, symplecticInnerVec (c i) (d i) (c j) (d j) = 0 := fun i j ↦
      (pauliE_commute_iff (c i) (d i) (c j) (d j)).mp
        ((pauliMatrixSymplectic_apply_eq_zero_iff_comm M M i j).mp (by rw [hsymp]; rfl))
    have hmain := isStabilizerGroup_of_indep (fun _ ↦ (1 : ℂ)) c d (fun _ ↦ Or.inl rfl) hcomm hind
    rw [← hgens]
    exact hmain
  refine ⟨?_, fun hcyc ↦ (hfrom ((theorem2_cyclic_symplectic_iff hm₁ hm₂ H).mpr hcyc)).2⟩
  rw [← theorem2_cyclic_symplectic_iff hm₁ hm₂ H]
  exact ⟨fun hS ↦ (isStabilizerGroup_iff_symplectic_eq_zero M hS.neg_id_notMem).mp hS,
    fun hsymp ↦ (hfrom hsymp).1⟩

private theorem int_eq_of_Icc_zmod_eq {m L : ℕ} (hmL : 2 * m < L)
    {k k' : ℤ} (hk : k ∈ Finset.Icc (-(m : ℤ)) m) (hk' : k' ∈ Finset.Icc (-(m : ℤ)) m)
    (heq : (k : ZMod L) = (k' : ZMod L)) : k = k' := by
  rw [Finset.mem_Icc] at hk hk'
  have hsub : ((k - k' : ℤ) : ZMod L) = 0 := by rw [Int.cast_sub, heq, sub_self]
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (k - k') L).mp hsub with ⟨q, hq⟩
  have hlt1 : -(L : ℤ) < k - k' := by omega
  have hlt2 : k - k' < L := by omega
  have hq0 : q = 0 := by
    by_contra hq0
    rcases lt_or_gt_of_ne hq0 with hneg | hpos
    · have hle : q ≤ -1 := by omega
      nlinarith
    · have hge : 1 ≤ q := by omega
      nlinarith
  rw [hq0, mul_zero] at hq
  omega

/-- When `2 * m₁ < L₁` and `2 * m₂ < L₂`, the cyclic quotient condition and unquotiented
bivariate Laurent condition are equivalent. -/
theorem cyclicSymplectic_eq_zero_iff_laurentSymplectic_eq_zero {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : 2 * m₁ < L₁) (hm₂ : 2 * m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV = 0 ↔
      laurentSymplectic (charFunc H) (charFunc H).invUV = 0 := by
  constructor
  · intro hcyc
    rw [laurentSymplectic_charFunc_eq_zero_iff, satisfies2DSCCommConditions_iff_corr_eq_zero]
    intro k₁ k₂
    by_cases hr : (-(m₁ : ℤ) ≤ k₁ ∧ k₁ ≤ m₁) ∧ (-(m₂ : ℤ) ≤ k₂ ∧ k₂ ≤ m₂)
    · have hk₁ : k₁ ∈ Finset.Icc (-(m₁ : ℤ)) m₁ := Finset.mem_Icc.mpr hr.1
      have hk₂ : k₂ ∈ Finset.Icc (-(m₂ : ℤ)) m₂ := Finset.mem_Icc.mpr hr.2
      ext a b
      have h0 : (cyclicSymplectic (cyclicCharFunc L₁ L₂ H)
          (cyclicCharFunc L₁ L₂ H).invUV a b).coeff ((k₁ : ZMod L₁), (k₂ : ZMod L₂)) = 0 := by
        simp [hcyc]
      rw [cyclicSymplectic_cyclicCharFunc_coeff] at h0
      rw [Finset.sum_eq_single k₁] at h0
      · rw [Finset.sum_eq_single k₂] at h0
        · simpa using h0
        · intro k₂' hk₂' hne₂
          have : ¬(k₂' : ZMod L₂) = (k₂ : ZMod L₂) := fun e ↦
            hne₂ (int_eq_of_Icc_zmod_eq hm₂ hk₂' hk₂ e)
          simp [this]
        · intro hm; exact absurd hk₂ hm
      · intro k₁' hk₁' hne₁
        refine Finset.sum_eq_zero fun k₂' _ ↦ ?_
        have : ¬(k₁' : ZMod L₁) = (k₁ : ZMod L₁) := fun e ↦
          hne₁ (int_eq_of_Icc_zmod_eq hm₁ hk₁' hk₁ e)
        simp [this]
      · intro hm; exact absurd hk₁ hm
    · exact scSymplecticCorr_eq_zero_of_out_of_range H hr
  · intro hlaur
    have hmap : cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (cyclicCharFunc L₁ L₂ H).invUV =
        (laurentSymplectic (charFunc H) (charFunc H).invUV).map (biLaurentToCyclic L₁ L₂) := by
      rw [cyclicCharFunc_invUV, map_biLaurentToCyclic_laurentSymplectic]; rfl
    rw [hmap, hlaur]
    exact Matrix.ext fun a b ↦ by simp

/-- **Theorem 2 (unquotiented bivariate Laurent symplectic form)**: when `2 * m₁ < L₁` and
`2 * m₂ < L₂`, the flattened 2D-SC check matrix has pairwise commuting rows if and only if
`laurentSymplectic (charFunc H) (charFunc H).invUV = 0`. -/
theorem theorem2_laurent_symplectic_iff {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : 2 * m₁ < L₁) (hm₂ : 2 * m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    pauliMatrixSymplectic (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H))
        (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)) = 0 ↔
      laurentSymplectic (charFunc H) (charFunc H).invUV = 0 :=
  (theorem2_cyclic_symplectic_iff (by omega) (by omega) H).trans
    (cyclicSymplectic_eq_zero_iff_laurentSymplectic_eq_zero hm₁ hm₂ H)

/-- **Theorem 2 (unquotiented bivariate Laurent stabilizer-group form)**: when `2 * m₁ < L₁` and
`2 * m₂ < L₂` and `-I ∉ S`, the 2D-SC code is a stabilizer code if and only if
`laurentSymplectic (charFunc H) (charFunc H).invUV = 0`. -/
theorem theorem2_laurent_isStabilizerGroup_iff {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : 2 * m₁ < L₁) (hm₂ : 2 * m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hneg : -LinearMap.id ∉ generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) i))) :
    IsStabilizerGroup (generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) i))) ↔
      laurentSymplectic (charFunc H) (charFunc H).invUV = 0 :=
  (theorem2_cyclic_isStabilizerGroup_iff (by omega) (by omega) H hneg).trans
    (cyclicSymplectic_eq_zero_iff_laurentSymplectic_eq_zero hm₁ hm₂ H)

/-- Unconditional CSS corollary of Theorem 2 (bivariate Laurent form,
`2 * m₁ < L₁, 2 * m₂ < L₂`). -/
theorem theorem2_laurent_css_iff {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : 2 * m₁ < L₁) (hm₂ : 2 * m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hcss : ∀ a : Fin r,
      (∀ i j k, (H i j a k).IsXType) ∨ (∀ i j k, (H i j a k).IsZType)) :
    IsStabilizerGroup (generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) i))) ↔
      laurentSymplectic (charFunc H) (charFunc H).invUV = 0 :=
  (theorem2_cyclic_css_iff (by omega) (by omega) H hcss).trans
    (cyclicSymplectic_eq_zero_iff_laurentSymplectic_eq_zero hm₁ hm₂ H)

/-- Unconditional row-independent corollary of Theorem 2 (bivariate Laurent form,
`2 * m₁ < L₁, 2 * m₂ < L₂`). -/
theorem theorem2_laurent_indep_iff {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : 2 * m₁ < L₁) (hm₂ : 2 * m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hind : LinearIndependent (ZMod 2) (fun i ↦
      let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
      (fun k ↦ (M i k).xBit, fun k ↦ (M i k).zBit))) :
    IsStabilizerGroup (generatedGroup
      (fun i ↦ pauliOp (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) i))) ↔
      laurentSymplectic (charFunc H) (charFunc H).invUV = 0 :=
  (theorem2_cyclic_indep_iff (by omega) (by omega) H hind).1.trans
    (cyclicSymplectic_eq_zero_iff_laurentSymplectic_eq_zero hm₁ hm₂ H)

/-- Small-coupling counterexample to the necessity (`→`) of the unquotiented bivariate Laurent
condition in Theorem 2 when $L_1 \le 2 m_1$: with $(m_1, m_2, L_1, L_2, r, n) = (1, 1, 2, 3, 1, 2)$,
$\mathbf{H}_{0,0} = [X, I]$, $\mathbf{H}_{1,0} = [Z, I]$, and $\mathbf{H}_{0,1} = \mathbf{H}_{1,1}
= 0$, we have $m_1 < L_1 \wedge m_2 < L_2$, linearly independent check rows, a genuine `[[12, 6]]`
stabilizer code of dimension $64$, and vanishing cyclic symplectic product over
`CyclicBiLaurent 2 3`, yet $\langle \mathbf{F}(U,V), \mathbf{F}(U^{-1},V^{-1}) \rangle_s \neq 0$
over `BiLaurentF2`. -/
theorem counterexample_theorem2_small_coupling :
    let H : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 2) PauliSymbol :=
      ![![Matrix.of ![![.X, .I]], 0], ![Matrix.of ![![.Z, .I]], 0]]
    let M := flatten2DMatrix (twoDimSCMatrixTB 1 1 2 3 H)
    (1 < 2 ∧ 1 < 3) ∧
      LinearIndependent (ZMod 2) (fun i ↦ (fun k ↦ (M i k).xBit, fun k ↦ (M i k).zBit)) ∧
      IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
      Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) = 64 ∧
      cyclicSymplectic (cyclicCharFunc 2 3 H) (cyclicCharFunc 2 3 H).invUV = 0 ∧
      laurentSymplectic (charFunc H) (charFunc H).invUV ≠ 0 := by
  intro H M
  have hx_diag : ∀ (i₁ c₁ : Fin 2) (i₂ c₂ : Fin 3),
      (M (flatten2DEquiv 2 3 1 (i₁, i₂, 0)) (flatten2DEquiv 2 3 2 (c₁, c₂, 0))).xBit =
        if i₁ = c₁ ∧ i₂ = c₂ then 1 else 0 := fun i₁ c₁ i₂ c₂ ↦ by
    simp only [M, flatten2DMatrix_apply, Equiv.symm_apply_apply, twoDimSCMatrixTB_apply, H]
    fin_cases i₁ <;> fin_cases c₁ <;> fin_cases i₂ <;> fin_cases c₂ <;> decide
  have hind : LinearIndependent (ZMod 2)
      (fun i ↦ (fun k ↦ (M i k).xBit, fun k ↦ (M i k).zBit)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨⟨i₁, i₂, a⟩, rfl⟩ := (flatten2DEquiv 2 3 1).surjective i
    obtain rfl : a = 0 := Subsingleton.elim a 0
    have hcol := congrFun (congrArg Prod.fst hg) (flatten2DEquiv 2 3 2 (i₁, i₂, 0))
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcol
    rw [← Fintype.sum_equiv (flatten2DEquiv 2 3 1) _ _ (fun _ ↦ rfl)] at hcol
    rw [Finset.sum_eq_single (i₁, i₂, 0)] at hcol
    · simpa [hx_diag] using hcol
    · rintro ⟨r₁, r₂, b⟩ _ hne
      obtain rfl : b = 0 := Subsingleton.elim b 0
      have hne' : ¬(r₁ = i₁ ∧ r₂ = i₂) := fun h ↦ hne (by rw [h.1, h.2])
      simp [hx_diag, hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcorr : ∀ k₁ k₂ : ℤ, scSymplecticCorr H k₁ k₂ 0 0 =
      if (k₁ = 1 ∨ k₁ = -1) ∧ k₂ = 0 then 1 else 0 := fun k₁ k₂ ↦ by
    by_cases hr : (-(1 : ℤ) ≤ k₁ ∧ k₁ ≤ 1) ∧ (-(1 : ℤ) ≤ k₂ ∧ k₂ ≤ 1)
    · have hk₁ : k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1 := by omega
      have hk₂ : k₂ = -1 ∨ k₂ = 0 ∨ k₂ = 1 := by omega
      rcases hk₁ with rfl | rfl | rfl <;> rcases hk₂ with rfl | rfl | rfl <;>
        (rw [scSymplecticCorr_def];
         simp [H, Fin.sum_univ_two, pauliMatrixSymplectic_apply, PauliSymbol.symplecticInner_def])
    · have h0 := scSymplecticCorr_eq_zero_of_out_of_range H (by simpa using hr)
      rw [h0, Matrix.zero_apply]
      have hfalse : ¬((k₁ = 1 ∨ k₁ = -1) ∧ k₂ = 0) := by omega
      simp [hfalse]
  have hcyc : cyclicSymplectic (cyclicCharFunc 2 3 H) (cyclicCharFunc 2 3 H).invUV = 0 := by
    refine Matrix.ext fun a b ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ fun ⟨x₁, x₂⟩ ↦ ?_)
    obtain rfl : a = 0 := Subsingleton.elim a 0
    obtain rfl : b = 0 := Subsingleton.elim b 0
    rw [Matrix.zero_apply, AddMonoidAlgebra.coeff_zero, cyclicSymplectic_cyclicCharFunc_coeff]
    change ∑ k₁ ∈ Finset.Icc (-1 : ℤ) 1, ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
      (if (k₁ : ZMod 2) = x₁ ∧ (k₂ : ZMod 3) = x₂ then scSymplecticCorr H k₁ k₂ 0 0 else 0) = 0
    have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [hIcc]
    fin_cases x₁ <;> fin_cases x₂ <;> (simp only [hcorr]; decide)
  have hlaur : laurentSymplectic (charFunc H) (charFunc H).invUV ≠ 0 := fun h0 ↦ by
    have h10 := congrFun (congrFun (laurentSymplectic_charFunc_coeff_coeff H 1 0) 0) 0
    simp only [Matrix.of_apply, h0, Matrix.zero_apply, AddMonoidAlgebra.coeff_zero, hcorr] at h10
    exact zero_ne_one h10
  have hind_res := theorem2_cyclic_indep_iff (by omega) (by omega) H hind
  have hstab : IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) :=
    hind_res.1.mpr hcyc
  have hdim : Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) = 64 := by
    simpa using hind_res.2 hcyc
  exact ⟨⟨by omega, by omega⟩, hind, hstab, hdim, hcyc, hlaur⟩

/-! ### Section 4: Worked unnumbered examples (eqs. (34)–(35); `example5_*`, `example6_*`) -/

private theorem biLaurent_two_eq_zero : (2 : BiLaurentF2) = 0 := by
  have h1 : (1 : BiLaurentF2) = LaurentPolynomial.C (LaurentPolynomial.C (1 : ZMod 2)) := rfl
  have h0 : (0 : BiLaurentF2) = LaurentPolynomial.C (LaurentPolynomial.C (0 : ZMod 2)) := by simp
  rw [show (2 : BiLaurentF2) = 1 + 1 by ring, h1, ← map_add, ← map_add]
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [h2, h0]

private theorem biLaurent_four_eq_zero : (4 : BiLaurentF2) = 0 := by
  rw [show (4 : BiLaurentF2) = 2 + 2 by ring, biLaurent_two_eq_zero, add_zero]

private theorem biLaurent_one_add_one : (1 : BiLaurentF2) + 1 = 0 := by
  rw [show (1 : BiLaurentF2) + 1 = 2 by ring, biLaurent_two_eq_zero]

private theorem coeff_coeff_monomial_flat (i j k l : ℤ) :
    ((LaurentPolynomial.monomial (ZMod 2) i j).coeff l).coeff k =
      if j = l ∧ i = k then 1 else 0 := by
  simpa using LaurentPolynomial.coeff_coeff_C_C_mul_monomial (S := ZMod 2) 1 i j k l

/-- The $3 \times 3$ Pauli bivariate Laurent characteristic matrix from the first unnumbered
display eq. (34) (`eqn: other example base`, `SC_QLDPC_QuantumJournal.tex:678-686`;
`m₁ = m₂ = 2`). -/
noncomputable def example5_charFunc : PauliLaurentMatrix 3 3 :=
  let m := LaurentPolynomial.monomial (ZMod 2)
  (Matrix.of ![![1 + m 1 0, 1 + m 0 1, 0],
               ![m 1 1, 0, 1 + m 1 1],
               ![0, m 0 1 + m 1 2 + m 2 2, m 2 1 + m 1 0]],
   Matrix.of ![![0, 1 + m 0 1, 1],
               ![m 1 1, m 0 1, 0],
               ![m 1 0 + m 1 1 + m 2 2, 0, m 2 1 + m 1 0]])

/-- The $3 \times 3$ component matrices `H_{i,j}` (`0 ≤ i, j ≤ 2`) extracted from eq. (34)
(`example5_charFunc`). -/
noncomputable def example5_components : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) PauliSymbol :=
  fun i j ↦ example5_charFunc.coeffMatrix (i : ℤ) (j : ℤ)

private theorem coeff_coeff_add (p q : BiLaurentF2) (k l : ℤ) :
    ((p + q).coeff l).coeff k = (p.coeff l).coeff k + (q.coeff l).coeff k := rfl

private theorem biLaurent_two_mul_right (p : BiLaurentF2) : p * 2 = 0 := by
  rw [biLaurent_two_eq_zero, mul_zero]

private theorem biLaurent_four_mul_right (p : BiLaurentF2) : p * 4 = 0 := by
  rw [biLaurent_four_eq_zero, mul_zero]

private theorem biLaurent_six_mul_right (p : BiLaurentF2) : p * 6 = 0 := by
  have h6 : (6 : BiLaurentF2) = 2 * 3 := by norm_num
  rw [h6, biLaurent_two_eq_zero, zero_mul, mul_zero]

private theorem biLaurent_one_eq_monomial :
    (1 : BiLaurentF2) = LaurentPolynomial.monomial (ZMod 2) 0 0 :=
  LaurentPolynomial.monomial_zero_zero.symm

private theorem zmod2_biLaurent_cancel (a b : Fin 3) :
    laurentSymplectic example5_charFunc example5_charFunc.invUV a b = 0 := by
  rw [laurentSymplectic_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    · dsimp [example5_charFunc, PauliLaurentMatrix.invUV_fst, PauliLaurentMatrix.invUV_snd,
        Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue,
        biLaurent_one_eq_monomial, map_add, map_zero, biLaurentInv_monomial,
        add_mul, mul_add, zero_mul, mul_zero, add_zero, zero_add,
        LaurentPolynomial.monomial_mul_monomial]
      ring_nf
      simp only [biLaurent_two_eq_zero, biLaurent_four_eq_zero, mul_zero, add_zero]

/-- The eq. (34) construction (`example5_charFunc`) satisfies
$\langle \mathbf{F}(U,V), \mathbf{F}(U^{-1},V^{-1}) \rangle_s = 0$. -/
theorem example5_laurentSymplectic_eq_zero :
    laurentSymplectic example5_charFunc example5_charFunc.invUV = 0 :=
  Matrix.ext zmod2_biLaurent_cancel

theorem charFunc_example5_components : charFunc example5_components = example5_charFunc := by
  have hsupp : ∀ (M : BiLaurentF2),
      M ∈ ({1 + LaurentPolynomial.monomial (ZMod 2) 1 0,
            1 + LaurentPolynomial.monomial (ZMod 2) 0 1,
            0, 1,
            LaurentPolynomial.monomial (ZMod 2) 1 1,
            1 + LaurentPolynomial.monomial (ZMod 2) 1 1,
            LaurentPolynomial.monomial (ZMod 2) 0 1,
            LaurentPolynomial.monomial (ZMod 2) 0 1 +
              LaurentPolynomial.monomial (ZMod 2) 1 2 +
              LaurentPolynomial.monomial (ZMod 2) 2 2,
            LaurentPolynomial.monomial (ZMod 2) 2 1 +
              LaurentPolynomial.monomial (ZMod 2) 1 0,
            LaurentPolynomial.monomial (ZMod 2) 1 0 +
              LaurentPolynomial.monomial (ZMod 2) 1 1 +
              LaurentPolynomial.monomial (ZMod 2) 2 2} : Set BiLaurentF2) →
      ∀ k l : ℤ, (M.coeff l).coeff k ≠ 0 → (0 ≤ k ∧ k ≤ 2) ∧ (0 ≤ l ∧ l ≤ 2) := by
    intro M hM k l hne
    have h1 : (1 : BiLaurentF2) = LaurentPolynomial.monomial (ZMod 2) 0 0 :=
      LaurentPolynomial.monomial_zero_zero.symm
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h1, coeff_coeff_add, coeff_coeff_monomial_flat, coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
    · rw [h1, coeff_coeff_add, coeff_coeff_monomial_flat, coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
    · simp [AddMonoidAlgebra.coeff_zero] at hne
    · rw [h1, coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
    · rw [coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
    · rw [h1, coeff_coeff_add, coeff_coeff_monomial_flat, coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
    · rw [coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
    · rw [coeff_coeff_add, coeff_coeff_add, coeff_coeff_monomial_flat,
        coeff_coeff_monomial_flat, coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
    · rw [coeff_coeff_add, coeff_coeff_monomial_flat, coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
    · rw [coeff_coeff_add, coeff_coeff_add, coeff_coeff_monomial_flat,
        coeff_coeff_monomial_flat, coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
  have hext : ∀ P Q : PauliLaurentMatrix 3 3,
      (∀ k l : ℤ, P.coeffMatrix k l = Q.coeffMatrix k l) → P = Q := fun P Q h ↦ by
    rcases P with ⟨PX, PZ⟩; rcases Q with ⟨QX, QZ⟩
    refine Prod.ext (Matrix.ext fun a b ↦ ?_) (Matrix.ext fun a b ↦ ?_)
    · refine LaurentPolynomial.bivariate_ext fun k l ↦ ?_
      have hab := congrArg PauliSymbol.xBit (congrFun (congrFun (h k l) a) b)
      simpa [PauliLaurentMatrix.coeffMatrix_apply] using hab
    · refine LaurentPolynomial.bivariate_ext fun k l ↦ ?_
      have hab := congrArg PauliSymbol.zBit (congrFun (congrFun (h k l) a) b)
      simpa [PauliLaurentMatrix.coeffMatrix_apply] using hab
  refine hext _ _ fun k l ↦ ?_
  rw [charFunc_coeffMatrix]
  split_ifs with h
  · simp only [example5_components]
    congr 1 <;> omega
  · symm
    ext a b
    rw [Matrix.zero_apply, PauliLaurentMatrix.coeffMatrix_apply, PauliSymbol.zero_eq_I]
    have hx0 : ((example5_charFunc.1 a b).coeff l).coeff k = 0 := by
      by_contra hne; apply h
      refine hsupp (example5_charFunc.1 a b) ?_ k l hne
      fin_cases a <;> fin_cases b <;> simp [example5_charFunc]
    have hz0 : ((example5_charFunc.2 a b).coeff l).coeff k = 0 := by
      by_contra hne; apply h
      refine hsupp (example5_charFunc.2 a b) ?_ k l hne
      fin_cases a <;> fin_cases b <;> simp [example5_charFunc]
    rw [hx0, hz0]; rfl

/-- The component matrices of eq. (34) (`example5_components`) satisfy
`Satisfies2DSCCommConditions` and yield pairwise commuting 2D-SC check matrices for all
coupling lengths `L₁ > 2, L₂ > 2`. -/
theorem example5_satisfies_comm_conditions :
    Satisfies2DSCCommConditions example5_components ∧
      ∀ L₁ L₂ : ℕ, 2 < L₁ → 2 < L₂ →
        pauliMatrixSymplectic (flatten2DMatrix (twoDimSCMatrixTB 2 2 L₁ L₂ example5_components))
          (flatten2DMatrix (twoDimSCMatrixTB 2 2 L₁ L₂ example5_components)) = 0 := by
  have hcond : Satisfies2DSCCommConditions example5_components := by
    rw [← laurentSymplectic_charFunc_eq_zero_iff, charFunc_example5_components]
    exact example5_laurentSymplectic_eq_zero
  exact ⟨hcond, fun L₁ L₂ hL₁ hL₂ ↦
    theorem1_twoDimSC_symplectic_eq_zero hL₁ hL₂ example5_components hcond⟩

/-- The $4 \times 4$ Pauli bivariate Laurent characteristic matrix from the second unnumbered
display eq. (35) (`SC_QLDPC_QuantumJournal.tex:687-696`; `m₁ = m₂ = 1`). -/
noncomputable def example6_charFunc : PauliLaurentMatrix 4 4 :=
  let m := LaurentPolynomial.monomial (ZMod 2)
  (Matrix.of ![![1 + m 1 1, 0, 0, 1 + m 1 0],
               ![0, 0, m 0 1 + m 1 1, m 1 0 + m 0 1],
               ![m 0 1 + m 1 1, m 1 0 + m 0 1, 0, 0],
               ![0, 1 + m 1 0, 1 + m 1 1, 0]],
   Matrix.of ![![1 + m 1 1, 0, m 1 0 + m 0 1, 0],
               ![0, 1 + m 1 1, 0, m 1 0 + m 0 1],
               ![0, m 1 0 + m 0 1, 0, 1 + m 1 1],
               ![m 1 0 + m 0 1, 0, 1 + m 1 1, 0]])

/-- The $4 \times 4$ component matrices `H_{i,j}` (`0 ≤ i, j ≤ 1`) extracted from eq. (35)
(`example6_charFunc`). -/
noncomputable def example6_components : Fin 2 → Fin 2 → Matrix (Fin 4) (Fin 4) PauliSymbol :=
  fun i j ↦ example6_charFunc.coeffMatrix (i : ℤ) (j : ℤ)

private theorem example6_entry_eq_zero (a b : Fin 4) :
    laurentSymplectic example6_charFunc example6_charFunc.invUV a b = 0 := by
  rw [laurentSymplectic_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    · dsimp [example6_charFunc, PauliLaurentMatrix.invUV_fst, PauliLaurentMatrix.invUV_snd,
        Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.isValue, biLaurent_one_eq_monomial, map_add, map_zero,
        biLaurentInv_monomial, add_mul, mul_add, zero_mul, mul_zero, add_zero, zero_add,
        LaurentPolynomial.monomial_mul_monomial]
      ring_nf
      simp only [biLaurent_two_eq_zero, biLaurent_four_eq_zero, mul_zero, add_zero]

/-- The eq. (35) construction (`example6_charFunc`) satisfies
$\langle \mathbf{F}(U,V), \mathbf{F}(U^{-1},V^{-1}) \rangle_s = 0$. -/
theorem example6_laurentSymplectic_eq_zero :
    laurentSymplectic example6_charFunc example6_charFunc.invUV = 0 :=
  Matrix.ext example6_entry_eq_zero

theorem charFunc_example6_components : charFunc example6_components = example6_charFunc := by
  have hsupp : ∀ (M : BiLaurentF2),
      M ∈ ({0,
            1 + LaurentPolynomial.monomial (ZMod 2) 1 1,
            1 + LaurentPolynomial.monomial (ZMod 2) 1 0,
            LaurentPolynomial.monomial (ZMod 2) 0 1 +
              LaurentPolynomial.monomial (ZMod 2) 1 1,
            LaurentPolynomial.monomial (ZMod 2) 1 0 +
              LaurentPolynomial.monomial (ZMod 2) 0 1} : Set BiLaurentF2) →
      ∀ k l : ℤ, (M.coeff l).coeff k ≠ 0 → (0 ≤ k ∧ k ≤ 1) ∧ (0 ≤ l ∧ l ≤ 1) := by
    intro M hM k l hne
    have h1 : (1 : BiLaurentF2) = LaurentPolynomial.monomial (ZMod 2) 0 0 :=
      LaurentPolynomial.monomial_zero_zero.symm
    rcases hM with rfl | rfl | rfl | rfl | rfl
    · simp [AddMonoidAlgebra.coeff_zero] at hne
    · rw [h1, coeff_coeff_add, coeff_coeff_monomial_flat, coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
    · rw [h1, coeff_coeff_add, coeff_coeff_monomial_flat, coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
    · rw [coeff_coeff_add, coeff_coeff_monomial_flat, coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
    · rw [coeff_coeff_add, coeff_coeff_monomial_flat, coeff_coeff_monomial_flat] at hne
      by_contra hbad; apply hne; split_ifs <;> first | rfl | omega
  have hext : ∀ P Q : PauliLaurentMatrix 4 4,
      (∀ k l : ℤ, P.coeffMatrix k l = Q.coeffMatrix k l) → P = Q := fun P Q h ↦ by
    rcases P with ⟨PX, PZ⟩; rcases Q with ⟨QX, QZ⟩
    refine Prod.ext (Matrix.ext fun a b ↦ ?_) (Matrix.ext fun a b ↦ ?_)
    · refine LaurentPolynomial.bivariate_ext fun k l ↦ ?_
      have hab := congrArg PauliSymbol.xBit (congrFun (congrFun (h k l) a) b)
      simpa [PauliLaurentMatrix.coeffMatrix_apply] using hab
    · refine LaurentPolynomial.bivariate_ext fun k l ↦ ?_
      have hab := congrArg PauliSymbol.zBit (congrFun (congrFun (h k l) a) b)
      simpa [PauliLaurentMatrix.coeffMatrix_apply] using hab
  refine hext _ _ fun k l ↦ ?_
  rw [charFunc_coeffMatrix]
  split_ifs with h
  · simp only [example6_components]
    congr 1 <;> omega
  · symm
    ext a b
    rw [Matrix.zero_apply, PauliLaurentMatrix.coeffMatrix_apply, PauliSymbol.zero_eq_I]
    have hx0 : ((example6_charFunc.1 a b).coeff l).coeff k = 0 := by
      by_contra hne; apply h
      refine hsupp (example6_charFunc.1 a b) ?_ k l hne
      fin_cases a <;> fin_cases b <;> simp [example6_charFunc]
    have hz0 : ((example6_charFunc.2 a b).coeff l).coeff k = 0 := by
      by_contra hne; apply h
      refine hsupp (example6_charFunc.2 a b) ?_ k l hne
      fin_cases a <;> fin_cases b <;> simp [example6_charFunc]
    rw [hx0, hz0]; rfl

/-- The component matrices of eq. (35) (`example6_components`) satisfy
`Satisfies2DSCCommConditions` and yield pairwise commuting 2D-SC check matrices for all
coupling lengths `L₁ > 1, L₂ > 1`. -/
theorem example6_satisfies_comm_conditions :
    Satisfies2DSCCommConditions example6_components ∧
      ∀ L₁ L₂ : ℕ, 1 < L₁ → 1 < L₂ →
        pauliMatrixSymplectic (flatten2DMatrix (twoDimSCMatrixTB 1 1 L₁ L₂ example6_components))
          (flatten2DMatrix (twoDimSCMatrixTB 1 1 L₁ L₂ example6_components)) = 0 := by
  have hcond : Satisfies2DSCCommConditions example6_components := by
    rw [← laurentSymplectic_charFunc_eq_zero_iff, charFunc_example6_components]
    exact example6_laurentSymplectic_eq_zero
  exact ⟨hcond, fun L₁ L₂ hL₁ hL₂ ↦
    theorem1_twoDimSC_symplectic_eq_zero hL₁ hL₂ example6_components hcond⟩

end Papers.arxiv_2305_00137
