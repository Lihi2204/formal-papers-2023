module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhao, Yu-Chun Wu, Guo-Ping Guo,
   "Quantum memory error correction computation based on Chamon model", arXiv:2303.05267 (v1),
   https://arxiv.org/abs/2303.05267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05267.Model
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Logical Qubits and Half-Plane Operators

This module formalizes the logical qubit formalism and Section 3.1 of Zhao, Wu, and Guo
(`arXiv:2303.05267v1`), proved under standard Lean axioms. Section 3.2 (square and tiled
square logical operators and Corollaries 1–3) is formalized in `SquareOperators.lean`.

## Main definitions and results
- `IsLogicalQubitFamily`, `logicalY`: anticommuting logical $X, Z$ operator families in the
  normalizer of `chamonStabilizer`, together with symplectic linear independence modulo
  `chamonStabSpace` and the finrank dimension bound.
- `coordParity`, `baseGen`, `halfPlaneXVecAt`, `halfPlaneZVecAt`, `halfPlaneXVec`,
  `halfPlaneZVec`, `halfPlaneXOp`, `halfPlaneZOp`: half-plane operators, plane decomposition,
  cardinalities, stabilizer commutation, and translation invariance.
- `theorem1_halfPlane_logicalQubits`: Theorem 1 (repaired with `Odd αy`).
- `theorem1_even_alphaY_counterexample`: counterexample at `(3, 2, 5)` when `αy` is even.
-/

namespace Papers.arxiv_2303_05267

open _root_.Matrix QuantumCode

public section

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma ite_zmod2_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ZMod 2) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

/-! ### Section 1: Logical qubit predicates and symplectic independence -/

/-- A family `(XL, ZL)` of Pauli operators forms logical qubits for the Chamon stabilizer code
when each operator squares to $I$, lies in the normalizer of `chamonStabilizer`, operators of
like type commute pairwise, and `XL k` anticommutes with `ZL l` iff `k = l`. -/
def IsLogicalQubitFamily {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {κ : Type*} (XL ZL : κ → Matrix.pauliGroup (ChamonData αx αy αz)) : Prop :=
  (∀ k, (XL k) ^ 2 = 1 ∧ (ZL k) ^ 2 = 1) ∧
  (∀ k, XL k ∈ Subgroup.normalizer
      ((chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) :
        Set (Matrix.pauliGroup (ChamonData αx αy αz))) ∧
    ZL k ∈ Subgroup.normalizer
      ((chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) :
        Set (Matrix.pauliGroup (ChamonData αx αy αz)))) ∧
  (∀ k l, Commute (XL k) (XL l) ∧ Commute (ZL k) (ZL l)) ∧
  (∀ k, (XL k).1.1 * (ZL k).1.1 = -((ZL k).1.1 * (XL k).1.1)) ∧
  (∀ k l, k ≠ l → Commute (XL k) (ZL l))

/-- Logical $Y$ operator defined by $Y_L = Z_L X_L$. -/
noncomputable def logicalY {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (X Z : Matrix.pauliGroup (ChamonData αx αy αz)) :
    Matrix.pauliGroup (ChamonData αx αy αz) :=
  Z * X

theorem logicalY_def {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (X Z : Matrix.pauliGroup (ChamonData αx αy αz)) :
    logicalY X Z = Z * X := by rfl

private lemma pauliGroup_anticomm_iff_symplectic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.pauliGroup ι) :
    U.1.1 * V.1.1 = -(V.1.1 * U.1.1) ↔
      symplecticPairing (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2
        (pauliSymplecticRepr V).1 (pauliSymplecticRepr V).2 = 1 := by
  have hcomm := Matrix.pauliGroup_mul_comm U V
  have hunit : (V.1.1 * U.1.1) * (V.1.1 * U.1.1)ᴴ = 1 := by
    have hV : V.1.1 * V.1.1ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.1.2
    have hU : U.1.1 * U.1.1ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.1.2
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.1.1, hU,
      Matrix.one_mul, hV]
  generalize symplecticPairing (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2
    (pauliSymplecticRepr V).1 (pauliSymplecticRepr V).2 = p at hcomm ⊢
  rcases zmod2_cases p with rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, one_smul] at hcomm
    constructor
    · intro h
      have h1 : (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = -1 := by
        calc (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
            = (V.1.1 * U.1.1) * (V.1.1 * U.1.1)ᴴ := hunit.symm
          _ = (U.1.1 * V.1.1) * (V.1.1 * U.1.1)ᴴ := by rw [hcomm]
          _ = -(V.1.1 * U.1.1) * (V.1.1 * U.1.1)ᴴ := by rw [h]
          _ = -((V.1.1 * U.1.1) * (V.1.1 * U.1.1)ᴴ) := by rw [Matrix.neg_mul]
          _ = -1 := by rw [hunit]
      have h00 := congrArg (fun M => M 0 0) h1
      simp only [Matrix.one_apply_eq, Matrix.neg_apply] at h00
      norm_num at h00
    · intro h; exact absurd h (by decide)
  · simp only [ZMod.val_one, pow_one, neg_smul, one_smul] at hcomm
    exact ⟨fun _ => rfl, fun _ => hcomm⟩

theorem IsLogicalQubitFamily.mul_XL_ZL {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {κ : Type*} [DecidableEq κ]
    {XL ZL : κ → Matrix.pauliGroup (ChamonData αx αy αz)}
    (h : IsLogicalQubitFamily XL ZL) (k l : κ) :
    (XL k).1.1 * (ZL l).1.1 =
      (-1 : ℂ) ^ (if k = l then 1 else 0) • ((ZL l).1.1 * (XL k).1.1) := by
  by_cases hkl : k = l
  · subst hkl; simp [h.2.2.2.1 k]
  · simp only [hkl, ↓reduceIte, pow_zero, one_smul]
    exact congrArg (fun U => U.1.1) (h.2.2.2.2 k l hkl).eq

theorem IsLogicalQubitFamily.symplecticPairing_XL_XL {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {κ : Type*}
    {XL ZL : κ → Matrix.pauliGroup (ChamonData αx αy αz)}
    (h : IsLogicalQubitFamily XL ZL) (k l : κ) :
    symplecticPairing (pauliSymplecticRepr (XL k)).1 (pauliSymplecticRepr (XL k)).2
      (pauliSymplecticRepr (XL l)).1 (pauliSymplecticRepr (XL l)).2 = 0 :=
  (Matrix.mem_pauliGroup_comm_iff _ _).mp (h.2.2.1 k l).1

theorem IsLogicalQubitFamily.symplecticPairing_ZL_ZL {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {κ : Type*}
    {XL ZL : κ → Matrix.pauliGroup (ChamonData αx αy αz)}
    (h : IsLogicalQubitFamily XL ZL) (k l : κ) :
    symplecticPairing (pauliSymplecticRepr (ZL k)).1 (pauliSymplecticRepr (ZL k)).2
      (pauliSymplecticRepr (ZL l)).1 (pauliSymplecticRepr (ZL l)).2 = 0 :=
  (Matrix.mem_pauliGroup_comm_iff _ _).mp (h.2.2.1 k l).2

theorem IsLogicalQubitFamily.symplecticPairing_XL_ZL {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {κ : Type*} [DecidableEq κ]
    {XL ZL : κ → Matrix.pauliGroup (ChamonData αx αy αz)}
    (h : IsLogicalQubitFamily XL ZL) (k l : κ) :
    symplecticPairing (pauliSymplecticRepr (XL k)).1 (pauliSymplecticRepr (XL k)).2
      (pauliSymplecticRepr (ZL l)).1 (pauliSymplecticRepr (ZL l)).2 =
      if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simpa using (pauliGroup_anticomm_iff_symplectic (XL k) (ZL k)).mp (h.2.2.2.1 k)
  · simp only [hkl, ↓reduceIte]
    exact (Matrix.mem_pauliGroup_comm_iff _ _).mp (h.2.2.2.2 k l hkl)

/-- Constructor for `IsLogicalQubitFamily` from pure-$X$ and pure-$Z$ indicator families. -/
theorem isLogicalQubitFamily_of_pureXZ {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {κ : Type*} [DecidableEq κ]
    (xVec zVec : κ → ChamonData αx αy αz → ZMod 2)
    (hXstab : ∀ k s, symplecticPairing (stabXVec s) (stabZVec s) (xVec k) 0 = 0)
    (hZstab : ∀ k s, symplecticPairing (stabXVec s) (stabZVec s) 0 (zVec k) = 0)
    (hdot : ∀ k l, xVec k ⬝ᵥ zVec l = if k = l then 1 else 0) :
    IsLogicalQubitFamily (fun k => pauliXUnitary (xVec k)) (fun k => pauliZUnitary (zVec k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k; simp [pauliXUnitary_def, pauliZUnitary_def]
  · intro k
    rw [mem_normalizer_chamon_iff, mem_normalizer_chamon_iff]
    simp [pauliXUnitary_def, pauliZUnitary_def, hXstab, hZstab]
  · intro k l
    simp only [pauliXUnitary_def, pauliZUnitary_def, pauliHermUnitary_comm_iff,
      symplecticPairing_def, dotProduct_zero, zero_dotProduct, add_zero, and_self]
  · intro k
    rw [pauliGroup_anticomm_iff_symplectic]
    simp [pauliXUnitary_def, pauliZUnitary_def, symplecticPairing_def, hdot]
  · intro k l hkl
    dsimp only
    rw [pauliXUnitary_def, pauliZUnitary_def, pauliHermUnitary_comm_iff, symplecticPairing_def]
    simp [hdot k l, hkl]

private lemma symplecticPairing_sum_left {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (a b : κ → ι → ZMod 2) (a' b' : ι → ZMod 2) :
    symplecticPairing (∑ k ∈ s, a k) (∑ k ∈ s, b k) a' b' =
      ∑ k ∈ s, symplecticPairing (a k) (b k) a' b' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symplecticPairing_def]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
    simp only [symplecticPairing_def, add_dotProduct]
    ring

private lemma symplecticPairing_smul_left {ι : Type*} [Fintype ι]
    (c : ZMod 2) (a b a' b' : ι → ZMod 2) :
    symplecticPairing (c • a) (c • b) a' b' = c * symplecticPairing a b a' b' := by
  simp only [symplecticPairing_def, smul_dotProduct, smul_eq_mul, mul_add]

private lemma symplecticPairing_mem_stabSpace {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    {w : (ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)}
    (hw : w ∈ chamonStabSpace αx αy αz)
    {U : Matrix.pauliGroup (ChamonData αx αy αz)}
    (hU : U ∈ Subgroup.normalizer
      ((chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) :
        Set (Matrix.pauliGroup (ChamonData αx αy αz)))) :
    symplecticPairing w.1 w.2 (pauliSymplecticRepr U).1 (pauliSymplecticRepr U).2 = 0 := by
  obtain ⟨R, rfl⟩ := mem_chamonStabSpace_iff.mp hw
  rw [symplecticPairing_sum_left]
  exact Finset.sum_eq_zero fun s _ => (mem_normalizer_chamon_iff U).mp hU s

/-- No logical $X$ operator in a logical qubit family lies in `Z(pauliGroup) ⊔ chamonStabilizer`. -/
theorem IsLogicalQubitFamily.not_mem_center_sup_XL {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {κ : Type*}
    {XL ZL : κ → Matrix.pauliGroup (ChamonData αx αy αz)}
    (h : IsLogicalQubitFamily XL ZL) (k : κ) :
    XL k ∉ Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) ⊔
      (chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) := by
  intro hmem
  have hw := (mem_center_sup_chamon_iff (XL k)).mp hmem
  have h0 := symplecticPairing_mem_stabSpace hw (h.2.1 k).2
  have h1 := (pauliGroup_anticomm_iff_symplectic (XL k) (ZL k)).mp (h.2.2.2.1 k)
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- No logical $Z$ operator in a logical qubit family lies in `Z(pauliGroup) ⊔ chamonStabilizer`. -/
theorem IsLogicalQubitFamily.not_mem_center_sup_ZL {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {κ : Type*}
    {XL ZL : κ → Matrix.pauliGroup (ChamonData αx αy αz)}
    (h : IsLogicalQubitFamily XL ZL) (k : κ) :
    ZL k ∉ Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) ⊔
      (chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) := by
  intro hmem
  have hw := (mem_center_sup_chamon_iff (ZL k)).mp hmem
  have h0 := symplecticPairing_mem_stabSpace hw (h.2.1 k).1
  have h1 := (pauliGroup_anticomm_iff_symplectic (XL k) (ZL k)).mp (h.2.2.2.1 k)
  rw [symplecticPairing_comm, h0] at h1
  exact absurd h1 (by decide)

/-- Symplectic linear independence modulo `chamonStabSpace`: any $\mathbb{F}_2$-linear
combination of the symplectic images of `XL` and `ZL` lying in `chamonStabSpace` has all
coefficients equal to zero. -/
theorem IsLogicalQubitFamily.symplectic_linear_indep {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {κ : Type*} [Fintype κ]
    {XL ZL : κ → Matrix.pauliGroup (ChamonData αx αy αz)}
    (h : IsLogicalQubitFamily XL ZL) (cX cZ : κ → ZMod 2)
    (hmem : (∑ k : κ, cX k • pauliSymplecticRepr (XL k) +
      ∑ k : κ, cZ k • pauliSymplecticRepr (ZL k)) ∈ chamonStabSpace αx αy αz) :
    cX = 0 ∧ cZ = 0 := by
  classical
  have hsplit : ∀ (u₁ u₂ v₁ v₂ a b : ChamonData αx αy αz → ZMod 2),
      symplecticPairing (u₁ + u₂) (v₁ + v₂) a b =
        symplecticPairing u₁ v₁ a b + symplecticPairing u₂ v₂ a b := by
    intro u₁ u₂ v₁ v₂ a b; simp only [symplecticPairing_def, add_dotProduct]; ring
  constructor
  · funext l
    have h0 := symplecticPairing_mem_stabSpace hmem (h.2.1 l).2
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
      Prod.smul_fst, Prod.smul_snd] at h0
    rw [hsplit, symplecticPairing_sum_left, symplecticPairing_sum_left] at h0
    simp only [symplecticPairing_smul_left, h.symplecticPairing_XL_ZL,
      h.symplecticPairing_ZL_ZL, mul_zero, Finset.sum_const_zero, add_zero,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  · funext l
    have h0 := symplecticPairing_mem_stabSpace hmem (h.2.1 l).1
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
      Prod.smul_fst, Prod.smul_snd] at h0
    rw [hsplit, symplecticPairing_sum_left, symplecticPairing_sum_left] at h0
    simp only [symplecticPairing_smul_left, h.symplecticPairing_XL_XL,
      mul_zero, Finset.sum_const_zero, zero_add] at h0
    have hcomm : ∀ k : κ,
        symplecticPairing (pauliSymplecticRepr (ZL k)).1 (pauliSymplecticRepr (ZL k)).2
          (pauliSymplecticRepr (XL l)).1 (pauliSymplecticRepr (XL l)).2 =
          if k = l then 1 else 0 := by
      intro k
      rw [symplecticPairing_comm, h.symplecticPairing_XL_ZL l k]
      by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl, Ne.symm hkl]
    simp only [hcomm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h0
    exact h0

/-- The $2|\kappa|$ symplectic images of a logical qubit family are $\mathbb{F}_2$-linearly
independent in the quotient space modulo `chamonStabSpace`. -/
theorem IsLogicalQubitFamily.linearIndependent_quotient {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {κ : Type*} [Finite κ]
    {XL ZL : κ → Matrix.pauliGroup (ChamonData αx αy αz)}
    (h : IsLogicalQubitFamily XL ZL) :
    LinearIndependent (ZMod 2)
      (fun x : κ ⊕ κ =>
        Submodule.Quotient.mk (p := chamonStabSpace αx αy αz)
          (Sum.elim (fun k => pauliSymplecticRepr (XL k))
            (fun k => pauliSymplecticRepr (ZL k)) x)) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmk : (chamonStabSpace αx αy αz).mkQ
      (∑ x : κ ⊕ κ, g x • Sum.elim (fun k => pauliSymplecticRepr (XL k))
        (fun k => pauliSymplecticRepr (ZL k)) x) = 0 := by
    rw [map_sum]
    simpa only [map_smul, Submodule.mkQ_apply] using hg
  have hmem := (Submodule.Quotient.mk_eq_zero (chamonStabSpace αx αy αz)).mp hmk
  rw [Fintype.sum_sum_type] at hmem
  simp only [Sum.elim_inl, Sum.elim_inr] at hmem
  obtain ⟨hX, hZ⟩ :=
    h.symplectic_linear_indep (fun k => g (Sum.inl k)) (fun k => g (Sum.inr k)) hmem
  rintro (k | k)
  · exact congrFun hX k
  · exact congrFun hZ k

/-- Symplectic dimension bound: $2|\kappa| + \dim_{\mathbb{F}_2} \mathrm{chamonStabSpace} \le
2 \cdot (4\alpha_x\alpha_y\alpha_z)$. -/
theorem IsLogicalQubitFamily.two_mul_card_add_finrank_le {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] {κ : Type*} [Fintype κ]
    {XL ZL : κ → Matrix.pauliGroup (ChamonData αx αy αz)}
    (h : IsLogicalQubitFamily XL ZL) :
    2 * Fintype.card κ + Module.finrank (ZMod 2) (chamonStabSpace αx αy αz) ≤
      2 * (4 * αx * αy * αz) := by
  have hli := h.linearIndependent_quotient.fintype_card_le_finrank
  rw [Fintype.card_sum, ← two_mul] at hli
  have htot := Submodule.finrank_quotient_add_finrank (chamonStabSpace αx αy αz)
  have hfull : Module.finrank (ZMod 2)
      ((ChamonData αx αy αz → ZMod 2) × (ChamonData αx αy αz → ZMod 2)) =
      2 * (4 * αx * αy * αz) := by
    rw [Module.finrank_prod, Module.finrank_pi, card_chamonData]; omega
  omega

/-! ### Section 2: Half-plane operators, Theorem 1, and translation invariance -/

/-- Parity projection $\mathbb{Z}_{2n} \to \mathbb{Z}_2$ on a single lattice coordinate. -/
def coordParity {n : ℕ} (x : ZMod (2 * n)) : ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) x

theorem coordParity_def {n : ℕ} (x : ZMod (2 * n)) :
    coordParity x = ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) x := by rfl

@[simp] theorem coordParity_zero {n : ℕ} : coordParity (0 : ZMod (2 * n)) = 0 := by
  simp [coordParity]

@[simp] theorem coordParity_one {n : ℕ} : coordParity (1 : ZMod (2 * n)) = 1 := by
  simp [coordParity]

@[simp] theorem coordParity_add {n : ℕ} (a b : ZMod (2 * n)) :
    coordParity (a + b) = coordParity a + coordParity b := by
  simp [coordParity]

@[simp] theorem coordParity_sub {n : ℕ} (a b : ZMod (2 * n)) :
    coordParity (a - b) = coordParity a - coordParity b := by
  simp [coordParity]

@[simp] theorem coordParity_neg {n : ℕ} (a : ZMod (2 * n)) :
    coordParity (-a) = coordParity a := by
  rw [coordParity_def, map_neg, ← coordParity_def]
  generalize coordParity a = c
  revert c; decide

@[simp] theorem coordParity_two_mul_int {n : ℕ} (k : ℤ) :
    coordParity (2 * (k : ZMod (2 * n))) = 0 := by
  simp only [coordParity, map_mul, map_ofNat]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

@[simp] theorem coordParity_two_mul_nat {n : ℕ} (k : ℕ) :
    coordParity (2 * (k : ZMod (2 * n))) = 0 := by
  simp only [coordParity, map_mul, map_ofNat]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

theorem siteParity_eq_coordParity {αx αy αz : ℕ} (p : ChamonSite αx αy αz) :
    siteParity p = coordParity p.1 + coordParity p.2.1 + coordParity p.2.2 := by
  rcases p with ⟨x, y, z⟩
  simp [siteParity_mk, coordParity]

private lemma nsmul_chamonSite {αx αy αz : ℕ} (k : ℕ) (p : ChamonSite αx αy αz) :
    k • p = ((k : ZMod (2 * αx)) * p.1, (k : ZMod (2 * αy)) * p.2.1,
      (k : ZMod (2 * αz)) * p.2.2) := by
  rcases p with ⟨x, y, z⟩
  ext <;> simp [nsmul_eq_mul]

private lemma zsmul_chamonSite {αx αy αz : ℕ} (k : ℤ) (p : ChamonSite αx αy αz) :
    k • p = ((k : ZMod (2 * αx)) * p.1, (k : ZMod (2 * αy)) * p.2.1,
      (k : ZMod (2 * αz)) * p.2.2) := by
  rcases p with ⟨x, y, z⟩
  ext <;> simp [zsmul_eq_mul]

private lemma zmod_eq_add_two_mul_iff {n : ℕ} [NeZero n] (a b : ZMod (2 * n)) :
    coordParity a = coordParity b ↔ ∃ k : ℤ, a = b + (2 * k : ℤ) := by
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  constructor
  · intro h
    have h0 : coordParity (a - b) = 0 := by rw [coordParity_sub, h, sub_self]
    have hcast : ((a - b).val : ZMod 2) = 0 := by
      rw [coordParity_def, ZMod.castHom_apply, ZMod.cast_eq_val] at h0
      exact h0
    have hdvd : 2 ∣ (a - b).val := (ZMod.natCast_eq_zero_iff _ 2).mp hcast
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(m : ℤ), ?_⟩
    have hab : a - b = ((2 * m : ℕ) : ZMod (2 * n)) := by
      rw [← hm, ZMod.natCast_zmod_val]
    calc a = b + (a - b) := by abel
      _ = b + ((2 * (m : ℤ) : ℤ) : ZMod (2 * n)) := by rw [hab]; push_cast; rfl
  · rintro ⟨k, rfl⟩
    rw [coordParity_add]; push_cast; rw [coordParity_two_mul_int, add_zero]

private lemma zmod_eq_add_two_mul_fin {n : ℕ} [NeZero n] (a b : ZMod (2 * n)) :
    coordParity a = coordParity b ↔ ∃ k : Fin n, a = b + ((2 * k.val : ℕ) : ZMod (2 * n)) := by
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  constructor
  · intro h
    have h0 : coordParity (a - b) = 0 := by rw [coordParity_sub, h, sub_self]
    have hcast : ((a - b).val : ZMod 2) = 0 := by
      rw [coordParity_def, ZMod.castHom_apply, ZMod.cast_eq_val] at h0
      exact h0
    have hdvd : 2 ∣ (a - b).val := (ZMod.natCast_eq_zero_iff _ 2).mp hcast
    obtain ⟨m, hm⟩ := hdvd
    have hlt : m < n := by
      have hv : (a - b).val < 2 * n := ZMod.val_lt (a - b)
      omega
    refine ⟨⟨m, hlt⟩, ?_⟩
    have hab : a - b = ((2 * m : ℕ) : ZMod (2 * n)) := by
      rw [← hm, ZMod.natCast_zmod_val]
    calc a = b + (a - b) := by abel
      _ = b + ((2 * m : ℕ) : ZMod (2 * n)) := by rw [hab]
  · rintro ⟨k, rfl⟩
    rw [coordParity_add]; push_cast; rw [coordParity_two_mul_nat, add_zero]

private lemma zmod_two_mul_fin_inj {n : ℕ} [NeZero n] (b : ZMod (2 * n)) :
    Function.Injective (fun k : Fin n => b + ((2 * k.val : ℕ) : ZMod (2 * n))) := by
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  intro k₁ k₂ h
  have h' : ((2 * k₁.val : ℕ) : ZMod (2 * n)) = ((2 * k₂.val : ℕ) : ZMod (2 * n)) :=
    add_left_cancel h
  have hv := congrArg ZMod.val h'
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hv
  exact Fin.ext (by omega)

/-- The four base generator sites $g_0 = (0,0,0)$, $g_1 = (1,1,0)$, $g_2 = (1,0,1)$,
$g_3 = (0,1,1)$ partitioning $\mathcal{D}$ into vertex and face-centered sublattices. -/
def baseGen (αx αy αz : ℕ) : Fin 4 → ChamonSite αx αy αz
  | 0 => (0, 0, 0)
  | 1 => (1, 1, 0)
  | 2 => (1, 0, 1)
  | 3 => (0, 1, 1)

@[simp]
theorem baseGen_zero (αx αy αz : ℕ) : baseGen αx αy αz 0 = (0, 0, 0) := by rfl

@[simp]
theorem baseGen_one (αx αy αz : ℕ) : baseGen αx αy αz 1 = (1, 1, 0) := by rfl

@[simp]
theorem baseGen_two (αx αy αz : ℕ) : baseGen αx αy αz 2 = (1, 0, 1) := by rfl

@[simp]
theorem baseGen_three (αx αy αz : ℕ) : baseGen αx αy αz 3 = (0, 1, 1) := by rfl

@[simp] theorem siteParity_baseGen (αx αy αz : ℕ) (i : Fin 4) :
    siteParity (baseGen αx αy αz i) = 0 := by
  fin_cases i <;>
    simp only [baseGen, siteParity_eq_coordParity, coordParity_zero, coordParity_one] <;>
    decide

/-- Half-plane $X$-indicator vector at an arbitrary basepoint $g \in \mathcal{A}$. -/
def halfPlaneXVecAt {αx αy αz : ℕ} (g : ChamonSite αx αy αz)
    (d : ChamonData αx αy αz) : ZMod 2 :=
  if d.1.1 = g.1 ∧ coordParity d.1.2.1 = coordParity g.2.1 then 1 else 0

/-- Half-plane $Z$-indicator vector at an arbitrary basepoint $g \in \mathcal{A}$. -/
def halfPlaneZVecAt {αx αy αz : ℕ} (g : ChamonSite αx αy αz)
    (d : ChamonData αx αy αz) : ZMod 2 :=
  if d.1.2.2 = g.2.2 ∧ coordParity d.1.2.1 = coordParity g.2.1 then 1 else 0

@[simp] theorem halfPlaneXVecAt_apply {αx αy αz : ℕ} (g : ChamonSite αx αy αz)
    (d : ChamonData αx αy αz) :
    halfPlaneXVecAt g d =
      if d.1.1 = g.1 ∧ coordParity d.1.2.1 = coordParity g.2.1 then 1 else 0 := by rfl

@[simp] theorem halfPlaneZVecAt_apply {αx αy αz : ℕ} (g : ChamonSite αx αy αz)
    (d : ChamonData αx αy αz) :
    halfPlaneZVecAt g d =
      if d.1.2.2 = g.2.2 ∧ coordParity d.1.2.1 = coordParity g.2.1 then 1 else 0 := by rfl

/-- Half-plane $X$-indicator vector for $\mathcal{D}_x^{g_i}$ ($i \in \mathrm{Fin}\,4$). -/
def halfPlaneXVec {αx αy αz : ℕ} (i : Fin 4) : ChamonData αx αy αz → ZMod 2 :=
  halfPlaneXVecAt (baseGen αx αy αz i)

/-- Half-plane $Z$-indicator vector for $\mathcal{D}_z^{g_i}$ ($i \in \mathrm{Fin}\,4$). -/
def halfPlaneZVec {αx αy αz : ℕ} (i : Fin 4) : ChamonData αx αy αz → ZMod 2 :=
  halfPlaneZVecAt (baseGen αx αy αz i)

theorem halfPlaneXVec_def {αx αy αz : ℕ} (i : Fin 4) :
    halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) i =
      halfPlaneXVecAt (baseGen αx αy αz i) := by rfl

theorem halfPlaneZVec_def {αx αy αz : ℕ} (i : Fin 4) :
    halfPlaneZVec (αx := αx) (αy := αy) (αz := αz) i =
      halfPlaneZVecAt (baseGen αx αy αz i) := by rfl

/-- Half-plane logical $X$ operator $X|_{\mathcal{D}_x^{g_i}}$ in `Matrix.pauliGroup`. -/
noncomputable def halfPlaneXOp {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (i : Fin 4) : Matrix.pauliGroup (ChamonData αx αy αz) :=
  pauliXUnitary (halfPlaneXVec i)

/-- Half-plane logical $Z$ operator $Z|_{\mathcal{D}_z^{g_i}}$ in `Matrix.pauliGroup`. -/
noncomputable def halfPlaneZOp {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (i : Fin 4) : Matrix.pauliGroup (ChamonData αx αy αz) :=
  pauliZUnitary (halfPlaneZVec i)

theorem halfPlaneXOp_def {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] (i : Fin 4) :
    halfPlaneXOp (αx := αx) (αy := αy) (αz := αz) i = pauliXUnitary (halfPlaneXVec i) := by rfl

theorem halfPlaneZOp_def {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] (i : Fin 4) :
    halfPlaneZOp (αx := αx) (αy := αy) (αz := αz) i = pauliZUnitary (halfPlaneZVec i) := by rfl

/-- Equivalence of `halfPlaneXVecAt` with the parametric definition
$\{g + 2 l_z e_z^+ + 2 l_y e_y^+ \mid l_z, l_y \in \mathbb{Z}\}$. -/
theorem halfPlaneXVecAt_eq_one_iff_exists {αx αy αz : ℕ} [NeZero αy] [NeZero αz]
    {g : ChamonSite αx αy αz} (hg : siteParity g = 0) (d : ChamonData αx αy αz) :
    halfPlaneXVecAt g d = 1 ↔
      ∃ lz ly : ℤ, d.1 = g + (2 * lz) • ezPlus + (2 * ly) • eyPlus := by
  have h10 : (0 : ZMod 2) ≠ 1 := by decide
  rw [halfPlaneXVecAt_apply]
  constructor
  · intro h
    split_ifs at h with hc
    · obtain ⟨hx, hy⟩ := hc
      have hz : coordParity d.1.2.2 = coordParity g.2.2 := by
        have hd := d.2
        rw [siteParity_eq_coordParity] at hd hg
        rw [hx, hy] at hd
        have hadd : ∀ a b c : ZMod 2, a + b = a + c → b = c := by decide
        exact hadd (coordParity g.1 + coordParity g.2.1) _ _ (by rw [hd, hg])
      obtain ⟨ly, hly⟩ := (zmod_eq_add_two_mul_iff d.1.2.1 g.2.1).mp hy
      obtain ⟨lz, hlz⟩ := (zmod_eq_add_two_mul_iff d.1.2.2 g.2.2).mp hz
      refine ⟨lz, ly, ?_⟩
      rw [zsmul_chamonSite, zsmul_chamonSite]
      ext <;> simp [ezPlus_def, eyPlus_def, hx, hly, hlz]
    · exact absurd h h10
  · rintro ⟨lz, ly, hd⟩
    rw [zsmul_chamonSite, zsmul_chamonSite] at hd
    have hx : d.1.1 = g.1 := by simp [hd, ezPlus_def, eyPlus_def]
    have hy : coordParity d.1.2.1 = coordParity g.2.1 := by
      have : d.1.2.1 = g.2.1 + (2 * ly : ℤ) := by simp [hd, ezPlus_def, eyPlus_def]
      rw [this, coordParity_add]; push_cast; rw [coordParity_two_mul_int, add_zero]
    simp [hx, hy]

/-- Equivalence of `halfPlaneZVecAt` with the parametric definition
$\{g + 2 l_x e_x^+ + 2 l_y e_y^+ \mid l_x, l_y \in \mathbb{Z}\}$. -/
theorem halfPlaneZVecAt_eq_one_iff_exists {αx αy αz : ℕ} [NeZero αx] [NeZero αy]
    {g : ChamonSite αx αy αz} (hg : siteParity g = 0) (d : ChamonData αx αy αz) :
    halfPlaneZVecAt g d = 1 ↔
      ∃ lx ly : ℤ, d.1 = g + (2 * lx) • exPlus + (2 * ly) • eyPlus := by
  have h10 : (0 : ZMod 2) ≠ 1 := by decide
  rw [halfPlaneZVecAt_apply]
  constructor
  · intro h
    split_ifs at h with hc
    · obtain ⟨hz, hy⟩ := hc
      have hx : coordParity d.1.1 = coordParity g.1 := by
        have hd := d.2
        rw [siteParity_eq_coordParity] at hd hg
        rw [hz, hy] at hd
        have hadd : ∀ a b c : ZMod 2, b + a = c + a → b = c := by decide
        exact hadd (coordParity g.2.1 + coordParity g.2.2) _ _
          (by rw [← add_assoc, hd, ← add_assoc, hg])
      obtain ⟨lx, hlx⟩ := (zmod_eq_add_two_mul_iff d.1.1 g.1).mp hx
      obtain ⟨ly, hly⟩ := (zmod_eq_add_two_mul_iff d.1.2.1 g.2.1).mp hy
      refine ⟨lx, ly, ?_⟩
      rw [zsmul_chamonSite, zsmul_chamonSite]
      ext <;> simp [exPlus_def, eyPlus_def, hlx, hly, hz]
    · exact absurd h h10
  · rintro ⟨lx, ly, hd⟩
    rw [zsmul_chamonSite, zsmul_chamonSite] at hd
    have hz : d.1.2.2 = g.2.2 := by simp [hd, exPlus_def, eyPlus_def]
    have hy : coordParity d.1.2.1 = coordParity g.2.1 := by
      have : d.1.2.1 = g.2.1 + (2 * ly : ℤ) := by simp [hd, exPlus_def, eyPlus_def]
      rw [this, coordParity_add]; push_cast; rw [coordParity_two_mul_int, add_zero]
    simp [hz, hy]

private lemma zmod_zero_ne_one_of_two_mul {n : ℕ} :
    (0 : ZMod (2 * n)) ≠ (1 : ZMod (2 * n)) := by
  intro h
  have h2 := congrArg coordParity h
  simp only [coordParity_zero, coordParity_one] at h2
  exact absurd h2 (by decide)

/-- The four half-planes $\mathcal{D}_x^{g_i}$ are pairwise disjoint. -/
theorem halfPlaneXVec_disjoint {αx αy αz : ℕ}
    {i j : Fin 4} (hij : i ≠ j) (d : ChamonData αx αy αz)
    (hi : halfPlaneXVec i d = 1) : halfPlaneXVec j d = 0 := by
  have h10 : (0 : ZMod 2) ≠ 1 := by decide
  simp only [halfPlaneXVec_def, halfPlaneXVecAt_apply] at hi ⊢
  split_ifs at hi with hci
  · split_ifs with hcj
    · exfalso
      have h01 : (0 : ZMod (2 * αx)) ≠ 1 := zmod_zero_ne_one_of_two_mul
      have h01' : (0 : ZMod 2) ≠ 1 := by decide
      fin_cases i <;> fin_cases j <;> simp_all [baseGen]
    · rfl
  · exact absurd hi h10

/-- The four half-planes $\mathcal{D}_z^{g_i}$ are pairwise disjoint. -/
theorem halfPlaneZVec_disjoint {αx αy αz : ℕ}
    {i j : Fin 4} (hij : i ≠ j) (d : ChamonData αx αy αz)
    (hi : halfPlaneZVec i d = 1) : halfPlaneZVec j d = 0 := by
  have h10 : (0 : ZMod 2) ≠ 1 := by decide
  simp only [halfPlaneZVec_def, halfPlaneZVecAt_apply] at hi ⊢
  split_ifs at hi with hci
  · split_ifs with hcj
    · exfalso
      have h01 : (0 : ZMod (2 * αz)) ≠ 1 := zmod_zero_ne_one_of_two_mul
      have h01' : (0 : ZMod 2) ≠ 1 := by decide
      fin_cases i <;> fin_cases j <;> simp_all [baseGen]
    · rfl
  · exact absurd hi h10

/-- Plane decomposition $\mathcal{D}_x^{g_0} \cup \mathcal{D}_x^{g_3} = \{d \in \mathcal{D} \mid
d_x = 0\}$. -/
theorem halfPlaneXVec_plane_zero {αx αy αz : ℕ} (d : ChamonData αx αy αz) :
    (halfPlaneXVec 0 d = 1 ∨ halfPlaneXVec 3 d = 1) ↔ d.1.1 = 0 := by
  have h10 : (0 : ZMod 2) ≠ 1 := by decide
  simp only [halfPlaneXVec_def, halfPlaneXVecAt_apply, baseGen, coordParity_zero, coordParity_one]
  constructor
  · rintro (h | h) <;> (split_ifs at h with hc; exact hc.1; exact absurd h h10)
  · intro hx
    rcases zmod2_cases (coordParity d.1.2.1) with hcy | hcy
    · left; simp [hx, hcy]
    · right; simp [hx, hcy]

/-- Plane decomposition $\mathcal{D}_x^{g_1} \cup \mathcal{D}_x^{g_2} = \{d \in \mathcal{D} \mid
d_x = 1\}$. -/
theorem halfPlaneXVec_plane_one {αx αy αz : ℕ} (d : ChamonData αx αy αz) :
    (halfPlaneXVec 1 d = 1 ∨ halfPlaneXVec 2 d = 1) ↔ d.1.1 = 1 := by
  have h10 : (0 : ZMod 2) ≠ 1 := by decide
  simp only [halfPlaneXVec_def, halfPlaneXVecAt_apply, baseGen, coordParity_zero, coordParity_one]
  constructor
  · rintro (h | h) <;> (split_ifs at h with hc; exact hc.1; exact absurd h h10)
  · intro hx
    rcases zmod2_cases (coordParity d.1.2.1) with hcy | hcy
    · right; simp [hx, hcy]
    · left; simp [hx, hcy]

/-- Cardinality of each $X$ half-plane: $|\mathcal{D}_x^{g_i}| = \alpha_y \alpha_z$. -/
theorem card_halfPlaneXVec {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] (i : Fin 4) :
    (Finset.univ.filter fun d : ChamonData αx αy αz => halfPlaneXVec i d = 1).card = αy * αz := by
  have hpar : ∀ ky : Fin αy, ∀ kz : Fin αz,
      siteParity (baseGen αx αy αz i + (2 * ky.val) • eyPlus +
        (2 * kz.val) • ezPlus) = 0 := by
    intro ky kz
    rw [nsmul_chamonSite, nsmul_chamonSite, siteParity_eq_coordParity]
    have hg := siteParity_baseGen αx αy αz i
    rw [siteParity_eq_coordParity] at hg
    simp only [eyPlus_def, ezPlus_def, Prod.fst_add, Prod.snd_add, mul_zero, mul_one, add_zero,
      coordParity_add, Nat.cast_mul, Nat.cast_ofNat, coordParity_two_mul_nat]
    exact hg
  symm
  calc αy * αz = (Finset.univ : Finset (Fin αy × Fin αz)).card := by
        simp [Fintype.card_prod]
    _ = (Finset.univ.filter fun d : ChamonData αx αy αz => halfPlaneXVec i d = 1).card := by
        refine Finset.card_bij
          (fun (p : Fin αy × Fin αz) _ =>
            ⟨baseGen αx αy αz i + (2 * p.1.val) • eyPlus + (2 * p.2.val) • ezPlus,
              hpar p.1 p.2⟩)
          ?_ ?_ ?_
        · intro p _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [halfPlaneXVec_def, halfPlaneXVecAt_apply, nsmul_chamonSite, eyPlus_def,
            ezPlus_def, Prod.fst_add, Prod.snd_add, mul_zero, mul_one, add_zero,
            coordParity_add, Nat.cast_mul, Nat.cast_ofNat, coordParity_two_mul_nat,
            and_self, ↓reduceIte]
        · rintro ⟨ky₁, kz₁⟩ _ ⟨ky₂, kz₂⟩ _ h
          have hsite := congrArg Subtype.val h
          simp only [nsmul_chamonSite, eyPlus_def, ezPlus_def] at hsite
          have hy : (baseGen αx αy αz i).2.1 + ((2 * ky₁.val : ℕ) : ZMod (2 * αy)) =
              (baseGen αx αy αz i).2.1 + ((2 * ky₂.val : ℕ) : ZMod (2 * αy)) := by
            simpa using congrArg (fun p => p.2.1) hsite
          have hz : (baseGen αx αy αz i).2.2 + ((2 * kz₁.val : ℕ) : ZMod (2 * αz)) =
              (baseGen αx αy αz i).2.2 + ((2 * kz₂.val : ℕ) : ZMod (2 * αz)) := by
            simpa using congrArg (fun p => p.2.2) hsite
          exact Prod.ext (zmod_two_mul_fin_inj _ hy) (zmod_two_mul_fin_inj _ hz)
        · intro d hd
          have hd' := (Finset.mem_filter.mp hd).2
          have h10 : (0 : ZMod 2) ≠ 1 := by decide
          simp only [halfPlaneXVec_def, halfPlaneXVecAt_apply] at hd'
          split_ifs at hd' with hc
          · obtain ⟨hx, hy⟩ := hc
            have hz : coordParity d.1.2.2 = coordParity (baseGen αx αy αz i).2.2 := by
              have hd2 := d.2; have hg := siteParity_baseGen αx αy αz i
              rw [siteParity_eq_coordParity] at hd2 hg
              rw [hx, hy] at hd2
              have hadd : ∀ a b c : ZMod 2, a + b = a + c → b = c := by decide
              exact hadd (coordParity (baseGen αx αy αz i).1 +
                coordParity (baseGen αx αy αz i).2.1) _ _ (by rw [hd2, hg])
            obtain ⟨ky, hky⟩ := (zmod_eq_add_two_mul_fin d.1.2.1 _).mp hy
            obtain ⟨kz, hkz⟩ := (zmod_eq_add_two_mul_fin d.1.2.2 _).mp hz
            refine ⟨(ky, kz), Finset.mem_univ _, Subtype.ext ?_⟩
            change baseGen αx αy αz i + (2 * ky.val) • eyPlus + (2 * kz.val) • ezPlus = d.1
            rw [nsmul_chamonSite, nsmul_chamonSite]
            ext <;> simp [eyPlus_def, ezPlus_def, hx, hky, hkz]
          · exact absurd hd' h10

/-- Cardinality of each $Z$ half-plane: $|\mathcal{D}_z^{g_i}| = \alpha_x \alpha_y$. -/
theorem card_halfPlaneZVec {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] (i : Fin 4) :
    (Finset.univ.filter fun d : ChamonData αx αy αz => halfPlaneZVec i d = 1).card = αx * αy := by
  have hpar : ∀ kx : Fin αx, ∀ ky : Fin αy,
      siteParity (baseGen αx αy αz i + (2 * kx.val) • exPlus +
        (2 * ky.val) • eyPlus) = 0 := by
    intro kx ky
    rw [nsmul_chamonSite, nsmul_chamonSite, siteParity_eq_coordParity]
    have hg := siteParity_baseGen αx αy αz i
    rw [siteParity_eq_coordParity] at hg
    simp only [exPlus_def, eyPlus_def, Prod.fst_add, Prod.snd_add, mul_zero, mul_one, add_zero,
      coordParity_add, Nat.cast_mul, Nat.cast_ofNat, coordParity_two_mul_nat]
    exact hg
  symm
  calc αx * αy = (Finset.univ : Finset (Fin αx × Fin αy)).card := by
        simp [Fintype.card_prod]
    _ = (Finset.univ.filter fun d : ChamonData αx αy αz => halfPlaneZVec i d = 1).card := by
        refine Finset.card_bij
          (fun (p : Fin αx × Fin αy) _ =>
            ⟨baseGen αx αy αz i + (2 * p.1.val) • exPlus + (2 * p.2.val) • eyPlus,
              hpar p.1 p.2⟩)
          ?_ ?_ ?_
        · intro p _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [halfPlaneZVec_def, halfPlaneZVecAt_apply, nsmul_chamonSite, exPlus_def,
            eyPlus_def, Prod.fst_add, Prod.snd_add, mul_zero, mul_one, add_zero,
            coordParity_add, Nat.cast_mul, Nat.cast_ofNat, coordParity_two_mul_nat,
            and_self, ↓reduceIte]
        · rintro ⟨kx₁, ky₁⟩ _ ⟨kx₂, ky₂⟩ _ h
          have hsite := congrArg Subtype.val h
          simp only [nsmul_chamonSite, exPlus_def, eyPlus_def] at hsite
          have hx : (baseGen αx αy αz i).1 + ((2 * kx₁.val : ℕ) : ZMod (2 * αx)) =
              (baseGen αx αy αz i).1 + ((2 * kx₂.val : ℕ) : ZMod (2 * αx)) := by
            simpa using congrArg (fun p => p.1) hsite
          have hy : (baseGen αx αy αz i).2.1 + ((2 * ky₁.val : ℕ) : ZMod (2 * αy)) =
              (baseGen αx αy αz i).2.1 + ((2 * ky₂.val : ℕ) : ZMod (2 * αy)) := by
            simpa using congrArg (fun p => p.2.1) hsite
          exact Prod.ext (zmod_two_mul_fin_inj _ hx) (zmod_two_mul_fin_inj _ hy)
        · intro d hd
          have hd' := (Finset.mem_filter.mp hd).2
          have h10 : (0 : ZMod 2) ≠ 1 := by decide
          simp only [halfPlaneZVec_def, halfPlaneZVecAt_apply] at hd'
          split_ifs at hd' with hc
          · obtain ⟨hz, hy⟩ := hc
            have hx : coordParity d.1.1 = coordParity (baseGen αx αy αz i).1 := by
              have hd2 := d.2; have hg := siteParity_baseGen αx αy αz i
              rw [siteParity_eq_coordParity] at hd2 hg
              rw [hz, hy] at hd2
              have hadd : ∀ a b c : ZMod 2, b + a = c + a → b = c := by decide
              exact hadd (coordParity (baseGen αx αy αz i).2.1 +
                coordParity (baseGen αx αy αz i).2.2) _ _
                (by rw [← add_assoc, hd2, ← add_assoc, hg])
            obtain ⟨kx, hkx⟩ := (zmod_eq_add_two_mul_fin d.1.1 _).mp hx
            obtain ⟨ky, hky⟩ := (zmod_eq_add_two_mul_fin d.1.2.1 _).mp hy
            refine ⟨(kx, ky), Finset.mem_univ _, Subtype.ext ?_⟩
            change baseGen αx αy αz i + (2 * kx.val) • exPlus + (2 * ky.val) • eyPlus = d.1
            rw [nsmul_chamonSite, nsmul_chamonSite]
            ext <;> simp [exPlus_def, eyPlus_def, hkx, hky, hz]
          · exact absurd hd' h10

/-- Every half-plane $X$ operator commutes with all Chamon stabilizers. -/
theorem symplecticPairing_stab_halfPlaneXAt {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    (g : ChamonSite αx αy αz) (s : ChamonStabSite αx αy αz) :
    symplecticPairing (stabXVec s) (stabZVec s) (halfPlaneXVecAt g) 0 = 0 := by
  rw [symplecticPairing_stab]
  simp only [Pi.zero_apply, add_zero, zero_add]
  have hy : halfPlaneXVecAt g ⟨s.1 + eyPlus, parity_add_step s eyPlus siteParity_eyPlus⟩ =
      halfPlaneXVecAt g ⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩ := by
    simp only [halfPlaneXVecAt_apply, Prod.fst_add, Prod.snd_add, eyPlus_def, eyMinus_def,
      add_zero, coordParity_add, coordParity_neg, coordParity_one]
  have hz : halfPlaneXVecAt g ⟨s.1 + ezPlus, parity_add_step s ezPlus siteParity_ezPlus⟩ =
      halfPlaneXVecAt g ⟨s.1 + ezMinus, parity_add_step s ezMinus siteParity_ezMinus⟩ := by
    simp only [halfPlaneXVecAt_apply, Prod.fst_add, Prod.snd_add, ezPlus_def, ezMinus_def,
      add_zero]
  rw [hy, hz, zmod2_add_self, zmod2_add_self, add_zero]

/-- Every half-plane $Z$ operator commutes with all Chamon stabilizers. -/
theorem symplecticPairing_stab_halfPlaneZAt {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    (g : ChamonSite αx αy αz) (s : ChamonStabSite αx αy αz) :
    symplecticPairing (stabXVec s) (stabZVec s) 0 (halfPlaneZVecAt g) = 0 := by
  rw [symplecticPairing_stab]
  simp only [Pi.zero_apply, add_zero, zero_add]
  have hx : halfPlaneZVecAt g ⟨s.1 + exPlus, parity_add_step s exPlus siteParity_exPlus⟩ =
      halfPlaneZVecAt g ⟨s.1 + exMinus, parity_add_step s exMinus siteParity_exMinus⟩ := by
    simp only [halfPlaneZVecAt_apply, Prod.fst_add, Prod.snd_add, exPlus_def, exMinus_def,
      add_zero]
  have hy : halfPlaneZVecAt g ⟨s.1 + eyPlus, parity_add_step s eyPlus siteParity_eyPlus⟩ =
      halfPlaneZVecAt g ⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩ := by
    simp only [halfPlaneZVecAt_apply, Prod.fst_add, Prod.snd_add, eyPlus_def, eyMinus_def,
      add_zero, coordParity_add, coordParity_neg, coordParity_one]
  rw [hx, hy, zmod2_add_self, zmod2_add_self, add_zero]

/-- Exact overlap parity of half-plane $X$ and $Z$ operators:
$\mathcal{D}_x^{g_i} \cdot \mathcal{D}_z^{g_j} = \delta_{ij} \cdot (\alpha_y \bmod 2)$. -/
theorem halfPlaneXVec_dotProduct_halfPlaneZVec {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (i j : Fin 4) :
    halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) i ⬝ᵥ halfPlaneZVec j =
      if i = j then (αy : ZMod 2) else 0 := by
  have h10 : (0 : ZMod 2) ≠ 1 := by decide
  have hdot : halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) i ⬝ᵥ halfPlaneZVec j =
      ((Finset.univ.filter fun d : ChamonData αx αy αz =>
        halfPlaneXVec i d = 1 ∧ halfPlaneZVec j d = 1).card : ZMod 2) := by
    simp only [dotProduct, halfPlaneXVec_def, halfPlaneZVec_def, halfPlaneXVecAt_apply,
      halfPlaneZVecAt_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp_all
  rw [hdot]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hpar : ∀ ky : Fin αy,
        siteParity (baseGen αx αy αz i + (2 * ky.val) • eyPlus) = 0 := by
      intro ky
      rw [nsmul_chamonSite, siteParity_eq_coordParity]
      have hg := siteParity_baseGen αx αy αz i
      rw [siteParity_eq_coordParity] at hg
      simp only [eyPlus_def, Prod.fst_add, Prod.snd_add, mul_zero, mul_one, add_zero,
        coordParity_add, Nat.cast_mul, Nat.cast_ofNat, coordParity_two_mul_nat]
      exact hg
    have hcard : (Finset.univ.filter fun d : ChamonData αx αy αz =>
        halfPlaneXVec i d = 1 ∧ halfPlaneZVec i d = 1).card = αy := by
      symm
      calc αy = (Finset.univ : Finset (Fin αy)).card := by simp
        _ = (Finset.univ.filter fun d : ChamonData αx αy αz =>
              halfPlaneXVec i d = 1 ∧ halfPlaneZVec i d = 1).card := by
            refine Finset.card_bij
              (fun (ky : Fin αy) _ => ⟨baseGen αx αy αz i + (2 * ky.val) • eyPlus, hpar ky⟩)
              ?_ ?_ ?_
            · intro ky _
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · simp only [halfPlaneXVec_def, halfPlaneXVecAt_apply, nsmul_chamonSite,
                  eyPlus_def, Prod.fst_add, Prod.snd_add, mul_zero, mul_one, add_zero,
                  coordParity_add, Nat.cast_mul, Nat.cast_ofNat, coordParity_two_mul_nat,
                  and_self, ↓reduceIte]
              · simp only [halfPlaneZVec_def, halfPlaneZVecAt_apply, nsmul_chamonSite,
                  eyPlus_def, Prod.fst_add, Prod.snd_add, mul_zero, mul_one, add_zero,
                  coordParity_add, Nat.cast_mul, Nat.cast_ofNat, coordParity_two_mul_nat,
                  and_self, ↓reduceIte]
            · intro ky₁ _ ky₂ _ h
              have hsite := congrArg Subtype.val h
              simp only [nsmul_chamonSite, eyPlus_def] at hsite
              have hy : (baseGen αx αy αz i).2.1 + ((2 * ky₁.val : ℕ) : ZMod (2 * αy)) =
                  (baseGen αx αy αz i).2.1 + ((2 * ky₂.val : ℕ) : ZMod (2 * αy)) := by
                simpa using congrArg (fun p => p.2.1) hsite
              exact zmod_two_mul_fin_inj _ hy
            · intro d hd
              obtain ⟨hdX, hdZ⟩ := (Finset.mem_filter.mp hd).2
              simp only [halfPlaneXVec_def, halfPlaneZVec_def, halfPlaneXVecAt_apply,
                halfPlaneZVecAt_apply] at hdX hdZ
              split_ifs at hdX with hcX
              · split_ifs at hdZ with hcZ
                · obtain ⟨ky, hky⟩ := (zmod_eq_add_two_mul_fin d.1.2.1 _).mp hcX.2
                  refine ⟨ky, Finset.mem_univ _, Subtype.ext ?_⟩
                  change baseGen αx αy αz i + (2 * ky.val) • eyPlus = d.1
                  rw [nsmul_chamonSite]
                  ext <;> simp [eyPlus_def, hcX.1, hky, hcZ.1]
                · exact absurd hdZ h10
              · exact absurd hdX h10
    rw [hcard]
  · simp only [hij, ↓reduceIte]
    have hempty : Finset.univ.filter (fun d : ChamonData αx αy αz =>
        halfPlaneXVec i d = 1 ∧ halfPlaneZVec j d = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro d _ ⟨hdX, hdZ⟩
      simp only [halfPlaneXVec_def, halfPlaneZVec_def, halfPlaneXVecAt_apply,
        halfPlaneZVecAt_apply] at hdX hdZ
      split_ifs at hdX with hcX
      · split_ifs at hdZ with hcZ
        · have hd2 := d.2
          rw [siteParity_eq_coordParity, hcX.1, hcX.2, hcZ.1] at hd2
          have h111 : (1 : ZMod 2) + 1 + 1 ≠ 0 := by decide
          fin_cases i <;> fin_cases j <;> simp_all [baseGen]
        · exact absurd hdZ h10
      · exact absurd hdX h10
    simp [hempty]

/-- **Theorem 1** (repaired with `Odd αy`): when $\alpha_y$ is odd, the four half-plane
operators $X|_{\mathcal{D}_x^{g_i}}$ and $Z|_{\mathcal{D}_z^{g_i}}$ form $4$ logical qubits
of the Chamon model. -/
theorem theorem1_halfPlane_logicalQubits {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (hodd : Odd αy) :
    IsLogicalQubitFamily (halfPlaneXOp (αx := αx) (αy := αy) (αz := αz))
      (halfPlaneZOp (αx := αx) (αy := αy) (αz := αz)) := by
  have hαy : (αy : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hodd
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  refine isLogicalQubitFamily_of_pureXZ halfPlaneXVec halfPlaneZVec
    (fun i s => symplecticPairing_stab_halfPlaneXAt _ s)
    (fun i s => symplecticPairing_stab_halfPlaneZAt _ s) ?_
  intro i j
  rw [halfPlaneXVec_dotProduct_halfPlaneZVec, hαy]

/-- **Counterexample to literal Theorem 1**: at $(\alpha_x, \alpha_y, \alpha_z) = (3, 2, 5)$
(which satisfies $\gcd(\alpha_x, \alpha_y, \alpha_z) = 1$ with $\alpha_y$ even),
$X|_{\mathcal{D}_x^{g_0}}$ and $Z|_{\mathcal{D}_z^{g_0}}$ commute, so the half-plane operators
fail to form logical qubits without the `Odd αy` hypothesis. -/
theorem theorem1_even_alphaY_counterexample :
    Nat.gcd (Nat.gcd 3 2) 5 = 1 ∧ Even 2 ∧
    symplecticPairing (halfPlaneXVec (αx := 3) (αy := 2) (αz := 5) 0) 0
      0 (halfPlaneZVec (αx := 3) (αy := 2) (αz := 5) 0) = 0 ∧
    Commute (halfPlaneXOp (αx := 3) (αy := 2) (αz := 5) 0)
      (halfPlaneZOp (αx := 3) (αy := 2) (αz := 5) 0) ∧
    ¬ IsLogicalQubitFamily (halfPlaneXOp (αx := 3) (αy := 2) (αz := 5))
      (halfPlaneZOp (αx := 3) (αy := 2) (αz := 5)) := by
  have hsp : symplecticPairing (halfPlaneXVec (αx := 3) (αy := 2) (αz := 5) 0) 0
      0 (halfPlaneZVec (αx := 3) (αy := 2) (αz := 5) 0) = 0 := by
    rw [symplecticPairing_def, halfPlaneXVec_dotProduct_halfPlaneZVec]
    simp only [↓reduceIte, zero_dotProduct, add_zero]
    decide
  refine ⟨by decide, ⟨1, by omega⟩, hsp, ?_, ?_⟩
  · rw [halfPlaneXOp_def, halfPlaneZOp_def, pauliXUnitary_def, pauliZUnitary_def,
      pauliHermUnitary_comm_iff]
    exact hsp
  · intro hfam
    have h1 := hfam.symplecticPairing_XL_ZL 0 0
    simp only [halfPlaneXOp_def, halfPlaneZOp_def, pauliXUnitary_def, pauliZUnitary_def,
      pauliSymplecticRepr_pauliHermUnitary, ↓reduceIte] at h1
    rw [hsp] at h1
    exact absurd h1 (by decide)

private lemma sum_siteInd_filter_stab {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (P : ChamonStabSite αx αy αz → Prop) [DecidablePred P]
    (e : ChamonSite αx αy αz) (he : siteParity e = 1) (d : ChamonData αx αy αz) :
    (∑ s ∈ Finset.univ.filter P, siteInd (s.1 + e) d) =
      if P ⟨d.1 - e, by rw [map_sub, d.2, he]; decide⟩ then 1 else 0 := by
  set s₀ : ChamonStabSite αx αy αz := ⟨d.1 - e, by rw [map_sub, d.2, he]; decide⟩
  by_cases hP : P s₀
  · rw [ite_eq_left_iff.mpr (fun hn => (hn hP).elim), Finset.sum_eq_single s₀]
    · simp [siteInd_apply, s₀]
    · intro s _ hne
      have hne' : d.1 ≠ s.1 + e := by
        intro heq; apply hne; apply Subtype.ext
        change s.1 = d.1 - e; rw [heq]; abel
      simp [siteInd_apply, hne']
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩) hnot
  · rw [ite_eq_right_iff.mpr (fun hp => (hP hp).elim)]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hne' : d.1 ≠ s.1 + e := by
      intro heq; apply hP
      have hs0 : s = s₀ := Subtype.ext (by change s.1 = d.1 - e; rw [heq]; abel)
      exact hs0 ▸ (Finset.mem_filter.mp hs).2
    simp [siteInd_apply, hne']

/-- Translation invariance of half-plane $X$ operators along $2 e_x^+$:
translating `halfPlaneXVecAt g` by $2 e_x^+$ differs from `halfPlaneXVecAt g` by an explicit
stabilizer sum in `chamonStabSpace`. -/
theorem halfPlaneXVecAt_translate_mem_stabSpace {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (g : ChamonSite αx αy αz) :
    (halfPlaneXVecAt (g + (2 : ℤ) • exPlus) + halfPlaneXVecAt g, (0 : ChamonData αx αy αz → ZMod 2))
      ∈ chamonStabSpace αx αy αz := by
  rw [mem_chamonStabSpace_iff]
  let P : ChamonStabSite αx αy αz → Prop :=
    fun s => s.1.1 = g.1 + 1 ∧ coordParity s.1.2.1 = coordParity g.2.1
  have hy_eq : ∀ d : ChamonData αx αy αz,
      (if P ⟨d.1 - eyPlus, by rw [map_sub, d.2, siteParity_eyPlus]; decide⟩
        then (1 : ZMod 2) else 0) =
      (if P ⟨d.1 - eyMinus, by rw [map_sub, d.2, siteParity_eyMinus]; decide⟩
        then 1 else 0) := fun d => ite_zmod2_congr (by
    simp [P, eyPlus_def, eyMinus_def, sub_eq_add_neg])
  refine ⟨Finset.univ.filter P, Prod.ext (funext fun d => ?_) (funext fun d => ?_)⟩
  · simp only [Pi.add_apply, Finset.sum_apply, stabXVec_apply, Finset.sum_add_distrib]
    rw [sum_siteInd_filter_stab P exPlus siteParity_exPlus d,
      sum_siteInd_filter_stab P exMinus siteParity_exMinus d,
      sum_siteInd_filter_stab P eyPlus siteParity_eyPlus d,
      sum_siteInd_filter_stab P eyMinus siteParity_eyMinus d,
      hy_eq d, add_assoc _ (if P _ then 1 else 0), zmod2_add_self, add_zero]
    have hx1 : (d.1.1 = (g + (2 : ℤ) • exPlus).1 ∧
          coordParity d.1.2.1 = coordParity (g + (2 : ℤ) • exPlus).2.1) ↔
        P ⟨d.1 - exPlus, by rw [map_sub, d.2, siteParity_exPlus]; decide⟩ := by
      rw [zsmul_chamonSite]
      simp only [P, exPlus_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        mul_one, mul_zero, add_zero, sub_zero, Int.cast_ofNat]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by rw [h1]; ring, h2⟩,
        fun ⟨h1, h2⟩ => ⟨by calc d.1.1 = (d.1.1 - 1) + 1 := by ring
          _ = (g.1 + 1) + 1 := by rw [h1]
          _ = g.1 + 2 := by ring, h2⟩⟩
    have hx2 : (d.1.1 = g.1 ∧ coordParity d.1.2.1 = coordParity g.2.1) ↔
        P ⟨d.1 - exMinus, by rw [map_sub, d.2, siteParity_exMinus]; decide⟩ := by
      simp only [P, exMinus_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩, fun ⟨h1, h2⟩ => ⟨add_right_cancel h1, h2⟩⟩
    simp only [halfPlaneXVecAt_apply, ite_zmod2_congr hx1, ite_zmod2_congr hx2]
  · simp only [Pi.zero_apply, Finset.sum_apply, stabZVec_apply, Finset.sum_add_distrib]
    rw [sum_siteInd_filter_stab P eyPlus siteParity_eyPlus d,
      sum_siteInd_filter_stab P eyMinus siteParity_eyMinus d,
      sum_siteInd_filter_stab P ezPlus siteParity_ezPlus d,
      sum_siteInd_filter_stab P ezMinus siteParity_ezMinus d,
      hy_eq d, zmod2_add_self, zero_add]
    have hz_eq : (if P ⟨d.1 - ezPlus, by rw [map_sub, d.2, siteParity_ezPlus]; decide⟩
        then (1 : ZMod 2) else 0) =
      (if P ⟨d.1 - ezMinus, by rw [map_sub, d.2, siteParity_ezMinus]; decide⟩
        then 1 else 0) := ite_zmod2_congr (by simp [P, ezPlus_def, ezMinus_def])
    rw [hz_eq, zmod2_add_self]

/-- Translation invariance of half-plane $Z$ operators along $2 e_z^+$. -/
theorem halfPlaneZVecAt_translate_mem_stabSpace {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (g : ChamonSite αx αy αz) :
    ((0 : ChamonData αx αy αz → ZMod 2), halfPlaneZVecAt (g + (2 : ℤ) • ezPlus) + halfPlaneZVecAt g)
      ∈ chamonStabSpace αx αy αz := by
  rw [mem_chamonStabSpace_iff]
  let P : ChamonStabSite αx αy αz → Prop :=
    fun s => s.1.2.2 = g.2.2 + 1 ∧ coordParity s.1.2.1 = coordParity g.2.1
  have hy_eq : ∀ d : ChamonData αx αy αz,
      (if P ⟨d.1 - eyPlus, by rw [map_sub, d.2, siteParity_eyPlus]; decide⟩
        then (1 : ZMod 2) else 0) =
      (if P ⟨d.1 - eyMinus, by rw [map_sub, d.2, siteParity_eyMinus]; decide⟩
        then 1 else 0) := fun d => ite_zmod2_congr (by
    simp [P, eyPlus_def, eyMinus_def, sub_eq_add_neg])
  refine ⟨Finset.univ.filter P, Prod.ext (funext fun d => ?_) (funext fun d => ?_)⟩
  · simp only [Pi.zero_apply, Finset.sum_apply, stabXVec_apply, Finset.sum_add_distrib]
    rw [sum_siteInd_filter_stab P exPlus siteParity_exPlus d,
      sum_siteInd_filter_stab P exMinus siteParity_exMinus d,
      sum_siteInd_filter_stab P eyPlus siteParity_eyPlus d,
      sum_siteInd_filter_stab P eyMinus siteParity_eyMinus d,
      hy_eq d, add_assoc _ (if P _ then 1 else 0), zmod2_add_self, add_zero]
    have hx_eq : (if P ⟨d.1 - exPlus, by rw [map_sub, d.2, siteParity_exPlus]; decide⟩
        then (1 : ZMod 2) else 0) =
      (if P ⟨d.1 - exMinus, by rw [map_sub, d.2, siteParity_exMinus]; decide⟩
        then 1 else 0) := ite_zmod2_congr (by simp [P, exPlus_def, exMinus_def])
    rw [hx_eq, zmod2_add_self]
  · simp only [Pi.add_apply, Finset.sum_apply, stabZVec_apply, Finset.sum_add_distrib]
    rw [sum_siteInd_filter_stab P eyPlus siteParity_eyPlus d,
      sum_siteInd_filter_stab P eyMinus siteParity_eyMinus d,
      sum_siteInd_filter_stab P ezPlus siteParity_ezPlus d,
      sum_siteInd_filter_stab P ezMinus siteParity_ezMinus d,
      hy_eq d, zmod2_add_self, zero_add]
    have hz1 : (d.1.2.2 = (g + (2 : ℤ) • ezPlus).2.2 ∧
          coordParity d.1.2.1 = coordParity (g + (2 : ℤ) • ezPlus).2.1) ↔
        P ⟨d.1 - ezPlus, by rw [map_sub, d.2, siteParity_ezPlus]; decide⟩ := by
      rw [zsmul_chamonSite]
      simp only [P, ezPlus_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        mul_one, mul_zero, add_zero, sub_zero, Int.cast_ofNat]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by rw [h1]; ring, h2⟩,
        fun ⟨h1, h2⟩ => ⟨by calc d.1.2.2 = (d.1.2.2 - 1) + 1 := by ring
          _ = (g.2.2 + 1) + 1 := by rw [h1]
          _ = g.2.2 + 2 := by ring, h2⟩⟩
    have hz2 : (d.1.2.2 = g.2.2 ∧ coordParity d.1.2.1 = coordParity g.2.1) ↔
        P ⟨d.1 - ezMinus, by rw [map_sub, d.2, siteParity_ezMinus]; decide⟩ := by
      simp only [P, ezMinus_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩, fun ⟨h1, h2⟩ => ⟨add_right_cancel h1, h2⟩⟩
    simp only [halfPlaneZVecAt_apply, ite_zmod2_congr hz1, ite_zmod2_congr hz2]

/-- Operator-level translation invariance: `halfPlaneXOp i` and its $2 e_x^+$-translate differ
by an element of `Z(pauliGroup) ⊔ chamonStabilizer`. -/
theorem halfPlaneXOp_translate_equiv {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (i : Fin 4) :
    pauliXUnitary (halfPlaneXVecAt (baseGen αx αy αz i + (2 : ℤ) • exPlus)) *
      (halfPlaneXOp i)⁻¹ ∈
      Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) ⊔
        (chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) := by
  have hinv : (halfPlaneXOp (αx := αx) (αy := αy) (αz := αz) i)⁻¹ = halfPlaneXOp i := by
    rw [halfPlaneXOp_def, pauliXUnitary_def]
    exact inv_eq_of_mul_eq_one_right (pauliHermUnitary_mul_self _ _)
  rw [hinv, halfPlaneXOp_def, halfPlaneXVec_def, pauliXUnitary_mul, mem_center_sup_chamon_iff,
    pauliXUnitary_def, pauliSymplecticRepr_pauliHermUnitary]
  exact halfPlaneXVecAt_translate_mem_stabSpace (baseGen αx αy αz i)

/-- Operator-level translation invariance: `halfPlaneZOp i` and its $2 e_z^+$-translate differ
by an element of `Z(pauliGroup) ⊔ chamonStabilizer`. -/
theorem halfPlaneZOp_translate_equiv {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (i : Fin 4) :
    pauliZUnitary (halfPlaneZVecAt (baseGen αx αy αz i + (2 : ℤ) • ezPlus)) *
      (halfPlaneZOp i)⁻¹ ∈
      Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) ⊔
        (chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) := by
  have hinv : (halfPlaneZOp (αx := αx) (αy := αy) (αz := αz) i)⁻¹ = halfPlaneZOp i := by
    rw [halfPlaneZOp_def, pauliZUnitary_def]
    exact inv_eq_of_mul_eq_one_right (pauliHermUnitary_mul_self _ _)
  rw [hinv, halfPlaneZOp_def, halfPlaneZVec_def, pauliZUnitary_mul, mem_center_sup_chamon_iff,
    pauliZUnitary_def, pauliSymplecticRepr_pauliHermUnitary]
  exact halfPlaneZVecAt_translate_mem_stabSpace (baseGen αx αy αz i)

end

end Papers.arxiv_2303_05267
