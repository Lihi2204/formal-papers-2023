module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Papers.arxiv_2312_10734.Lambda2Vertices

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Pauli Projective Measurements, $\langle a \rangle^\perp$, and $T_2$ CNC Vertices

This module formalizes the Section 6 single-Pauli projective measurement framework and the
$240$ $T_2$ closed non-contextual (cnc) vertices of $\Lambda_2$, under standard Lean axioms:

1. **Single-Pauli projective measurement $\Pi_a^r$ and orthogonal complement
   $\langle a \rangle^\perp$**:
   self-adjoint idempotence, completeness, projective measurement bundling
   `QuantumInformation.IsProjectiveMeasurement`, the Pauli sandwich identities, deterministic
   operator representation $D^\xi$, simplification $\Pi_a^r D^\xi \Pi_a^r = \Pi_a^r
   A_{\langle a \rangle^\perp}^\xi \Pi_a^r$, and the decomposition of $\langle a \rangle^\perp$
   into three maximal isotropic subspaces intersecting pairwise in $\{0, a\}$ (together with
   evenness of $\xi|_{\langle a \rangle^\perp}$ when $a \in E^{\mathrm{loc}}$).
2. **All $240$ $T_2$ cnc vertices in $\Lambda_2$**: explicit $\mathrm{Cl}_2$-orbit proof that for
   every nonzero $a \in E \setminus \{0\}$ and every outcome assignment $\gamma$ on
   $\langle a \rangle^\perp$, `expectationVecOfOp (pauliSubsetOp (pauliPerp a) γ)` lies in
   `lambda2Set.extremePoints ℝ`.

## Main declarations

- `pauliMeasProj`, `isProjectiveMeasurement_pauliMeasProj`, `pauliMeasProj_sandwich_comm`,
  `pauliMeasProj_sandwich_anti`:
  projective measurements $\Pi_a^r = \frac{1}{2}(I + (-1)^r T_a)$ and commuting/anticommuting
  Pauli sandwich rules.
- `pauliPerp`, `card_pauliPerp`, `detOp`, `detOp_eq_opOfExpectationVec_detVertex`,
  `pauliMeasProj_mul_pauliSubsetOp_mul`, `pauliMeasProj_mul_detOp_mul`, `pauliPerp_local_decomp`,
  `isEvenOn_and_isOutcomeAssignment_pauliPerp_of_isLocalPauli`, `pauliPerp_nonLocal_decomp`:
  orthogonal complement $\langle a \rangle^\perp$, deterministic operators $D^\xi$, sandwich
  simplification $\Pi_a^r D^\xi \Pi_a^r = \Pi_a^r A_{\langle a \rangle^\perp}^\xi \Pi_a^r$, and
  local/non-local decompositions into three maximal isotropic subspaces.
- `expectationVecOfOp_pauliSubsetOp_pauliPerp_mem_extremePoints`:
  all $240$ $T_2$ cnc operators $A_{\langle a \rangle^\perp}^\gamma$ are extreme points of
  $\Lambda_2$.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 6 (lines 2205–2265), Equations (31)–(32): $T_2$ cnc operators $A_{\langle a
    \rangle^\perp}^\gamma$, deterministic
    operator simplification under $\Pi_a^r$, and local/non-local orthogonal complement
    decompositions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10734

open scoped Matrix

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl
@[simp] private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl
@[simp] private lemma zmod2_val_two : (2 : ZMod 2).val = 0 := rfl

/-! ### 1. Single-Pauli Projective Measurements $\Pi_a^r$ and $\langle a \rangle^\perp$ -/

/-- Projective measurement eigenprojector
$\Pi_a^r = \frac{1}{2}(I + (-1)^r T_a)$ for outcome $r \in \mathbb{Z}_2$ of Pauli $T_a$. -/
noncomputable def pauliMeasProj (a : PauliIdx) (r : ZMod 2) : Qubit2Op :=
  (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ r.val • pauli2Op a)

/-- Unapplied definitional expansion of `pauliMeasProj`. -/
lemma pauliMeasProj_def (a : PauliIdx) (r : ZMod 2) :
    pauliMeasProj a r = (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ r.val • pauli2Op a) := by rfl

/-- `pauliMeasProj a r` is Hermitian. -/
lemma pauliMeasProj_isHermitian (a : PauliIdx) (r : ZMod 2) :
    (pauliMeasProj a r).IsHermitian := by
  rw [Matrix.IsHermitian, pauliMeasProj_def, Matrix.conjTranspose_smul, star_div₀, star_one,
    star_ofNat, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    pauli2Op_conjTranspose]
  congr 2
  rcases zmod2_cases r with rfl | rfl <;> simp

/-- `pauliMeasProj a r` is idempotent: $(\Pi_a^r)^2 = \Pi_a^r$. -/
lemma pauliMeasProj_mul_self (a : PauliIdx) (r : ZMod 2) :
    pauliMeasProj a r * pauliMeasProj a r = pauliMeasProj a r := by
  rw [pauliMeasProj_def, smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, mul_add]
  simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pauli2Op_mul_self]
  have hsq : (-1 : ℂ) ^ r.val * (-1 : ℂ) ^ r.val = 1 := by
    rcases zmod2_cases r with rfl | rfl <;> norm_num
  have hsq' : (-1 : ℂ) ^ r.val • ((-1 : ℂ) ^ r.val • (1 : Qubit2Op)) = 1 := by
    rw [smul_smul, hsq, one_smul]
  rw [hsq']
  have h2 : (1 : Qubit2Op) + (-1 : ℂ) ^ r.val • pauli2Op a +
      ((-1 : ℂ) ^ r.val • pauli2Op a + 1) =
      (2 : ℂ) • (1 + (-1 : ℂ) ^ r.val • pauli2Op a) := by
    rw [two_smul]; abel
  rw [h2, smul_smul]
  norm_num

/-- Completeness of single-Pauli projectors: $\Pi_a^0 + \Pi_a^1 = I$. -/
lemma pauliMeasProj_add (a : PauliIdx) : pauliMeasProj a 0 + pauliMeasProj a 1 = 1 := by
  rw [pauliMeasProj_def, pauliMeasProj_def, ← smul_add]
  simp only [zmod2_val_zero, pow_zero, one_smul, zmod2_val_one, pow_one, neg_smul]
  have h : (1 : Qubit2Op) + pauli2Op a + (1 + -pauli2Op a) = (2 : ℂ) • (1 : Qubit2Op) := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

/-- Orthogonality of distinct outcomes: $\Pi_a^0 \Pi_a^1 = 0$ and $\Pi_a^1 \Pi_a^0 = 0$. -/
lemma pauliMeasProj_mul_of_ne (a : PauliIdx) {r s : ZMod 2} (hrs : r ≠ s) :
    pauliMeasProj a r * pauliMeasProj a s = 0 := by
  have hs : s = r + 1 := by
    rcases zmod2_cases r with rfl | rfl <;> rcases zmod2_cases s with rfl | rfl <;>
      simp_all
  subst hs
  rw [pauliMeasProj_def, pauliMeasProj_def, smul_mul_assoc, mul_smul_comm, smul_smul,
    add_mul, mul_add, mul_add]
  simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pauli2Op_mul_self]
  have hodd : (-1 : ℂ) ^ (r + 1).val * (-1 : ℂ) ^ r.val = -1 := by
    rcases zmod2_cases r with rfl | rfl <;> norm_num
  have hneg : (-1 : ℂ) ^ (r + 1).val = -(-1 : ℂ) ^ r.val := by
    rcases zmod2_cases r with rfl | rfl <;> norm_num
  have hodd' : (-1 : ℂ) ^ (r + 1).val • ((-1 : ℂ) ^ r.val • (1 : Qubit2Op)) = -1 := by
    rw [smul_smul, hodd, neg_one_smul]
  rw [hodd', hneg, neg_smul]
  have h0 : (1 : Qubit2Op) + -((-1 : ℂ) ^ r.val • pauli2Op a) +
      ((-1 : ℂ) ^ r.val • pauli2Op a + -1) = 0 := by abel
  rw [h0, smul_zero]

/-- On `EuclideanSpace ℂ Qubit2Idx`, `Matrix.toEuclideanLin (pauliMeasProj a r)` forms a
`QuantumInformation.IsProjectiveMeasurement`. -/
theorem isProjectiveMeasurement_pauliMeasProj (a : PauliIdx) :
    QuantumInformation.IsProjectiveMeasurement
      (Finsupp.equivFunOnFinite.symm fun r : ZMod 2 =>
        Matrix.toEuclideanLin (pauliMeasProj a r)) := by
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  have hev : ∀ r : ZMod 2,
      Finsupp.equivFunOnFinite.symm
        (fun s : ZMod 2 => Matrix.toEuclideanLin (pauliMeasProj a s)) r =
        Matrix.toEuclideanLin (pauliMeasProj a r) := fun _ => rfl
  let b := EuclideanSpace.basisFun Qubit2Idx ℂ
  have htoLin : ∀ M : Qubit2Op, Matrix.toEuclideanLin M = Matrix.toLin b.toBasis b.toBasis M :=
    fun M => by rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  refine ⟨fun r => ?_, fun r s hrs => ?_, ?_⟩
  · rw [hev r, isStarProjection_iff]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, Module.End.mul_eq_comp, htoLin, ← Matrix.toLin_mul b.toBasis b.toBasis,
        pauliMeasProj_mul_self a r]
    · rw [isSelfAdjoint_iff, LinearMap.star_eq_adjoint, htoLin,
        ← Matrix.toLin_conjTranspose b b (pauliMeasProj a r),
        (pauliMeasProj_isHermitian a r).eq]
  · rw [hev r, hev s, Module.End.mul_eq_comp, htoLin, htoLin,
      ← Matrix.toLin_mul b.toBasis b.toBasis, pauliMeasProj_mul_of_ne a hrs, map_zero]
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [hev, ← map_sum]
    have hsum : (∑ r : ZMod 2, pauliMeasProj a r) = 1 := by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      exact pauliMeasProj_add a
    rw [hsum, htoLin, Matrix.toLin_one]
    rfl

/-- Eigenvalue absorption: $T_a \Pi_a^r = (-1)^r \Pi_a^r$. -/
lemma pauli2Op_mul_pauliMeasProj (a : PauliIdx) (r : ZMod 2) :
    pauli2Op a * pauliMeasProj a r = (-1 : ℂ) ^ r.val • pauliMeasProj a r := by
  rw [pauliMeasProj_def, mul_smul_comm, mul_add, mul_one, mul_smul_comm, pauli2Op_mul_self,
    smul_add, smul_smul, add_comm ((1 / 2 : ℂ) • pauli2Op a)]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have hsq : (-1 : ℂ) ^ r.val * (-1 : ℂ) ^ r.val = 1 := by
    rcases zmod2_cases r with rfl | rfl <;> norm_num
  have hcoef : (-1 : ℂ) ^ r.val * (1 / 2 : ℂ) * (-1 : ℂ) ^ r.val = (1 / 2 : ℂ) := by
    rw [mul_right_comm, hsq, one_mul]
  rw [hcoef, mul_comm (1 / 2 : ℂ) ((-1 : ℂ) ^ r.val)]

/-- Left absorption: $\Pi_a^r T_a = (-1)^r \Pi_a^r$. -/
lemma pauliMeasProj_mul_pauli2Op (a : PauliIdx) (r : ZMod 2) :
    pauliMeasProj a r * pauli2Op a = (-1 : ℂ) ^ r.val • pauliMeasProj a r := by
  rw [pauliMeasProj_def, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, pauli2Op_mul_self,
    smul_add, smul_smul, add_comm ((1 / 2 : ℂ) • pauli2Op a)]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have hsq : (-1 : ℂ) ^ r.val * (-1 : ℂ) ^ r.val = 1 := by
    rcases zmod2_cases r with rfl | rfl <;> norm_num
  have hcoef : (-1 : ℂ) ^ r.val * (1 / 2 : ℂ) * (-1 : ℂ) ^ r.val = (1 / 2 : ℂ) := by
    rw [mul_right_comm, hsq, one_mul]
  rw [hcoef, mul_comm (1 / 2 : ℂ) ((-1 : ℂ) ^ r.val)]

/-- Sandwich identity for commuting Paulis ($\omega(b, a) = 0$):
$\Pi_a^r T_b \Pi_a^r = T_b \Pi_a^r = \frac{1}{2}(T_b + (-1)^{r + \beta(b, a)} T_{a + b})$. -/
lemma pauliMeasProj_sandwich_comm {a b : PauliIdx} (hω : symplecticOmega b a = 0) (r : ZMod 2) :
    pauliMeasProj a r * pauli2Op b * pauliMeasProj a r =
      (1 / 2 : ℂ) • (pauli2Op b + (-1 : ℂ) ^ (r + pauliBeta b a).val • pauli2Op (a + b)) := by
  have hcomm : pauli2Op a * pauli2Op b = pauli2Op b * pauli2Op a := by
    rw [pauli2Op_commutation a b, symplecticOmega_symm a b, hω, zmod2_val_zero, pow_zero, one_smul]
  have hproj_comm : pauliMeasProj a r * pauli2Op b = pauli2Op b * pauliMeasProj a r := by
    rw [pauliMeasProj_def, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, hcomm]
  rw [hproj_comm, mul_assoc, pauliMeasProj_mul_self, pauliMeasProj_def, mul_smul_comm, mul_add,
    mul_one, mul_smul_comm, pauli2Op_mul_of_commutes hω, smul_smul, ← neg_one_pow_zmod2_add,
    add_comm b a]

/-- Sandwich identity for anti-commuting Paulis ($\omega(b, a) = 1$):
$\Pi_a^r T_b \Pi_a^r = 0$. -/
lemma pauliMeasProj_sandwich_anti {a b : PauliIdx} (hω : symplecticOmega b a = 1) (r : ZMod 2) :
    pauliMeasProj a r * pauli2Op b * pauliMeasProj a r = 0 := by
  have hanti : pauli2Op a * pauli2Op b = -(pauli2Op b * pauli2Op a) := by
    rw [pauli2Op_commutation a b, symplecticOmega_symm a b, hω, zmod2_val_one, pow_one,
      neg_one_smul]
  have hswap : pauliMeasProj a r * pauli2Op b = pauli2Op b * pauliMeasProj a (r + 1) := by
    have hneg : (-1 : ℂ) ^ (r + 1).val = -(-1 : ℂ) ^ r.val := by
      rcases zmod2_cases r with rfl | rfl <;> norm_num
    rw [pauliMeasProj_def, pauliMeasProj_def, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hanti, smul_neg, hneg, neg_smul]
  rw [hswap, mul_assoc, pauliMeasProj_mul_of_ne a (by
    rcases zmod2_cases r with rfl | rfl <;> decide), mul_zero]

/-- Symplectic orthogonal complement $\langle a \rangle^\perp = \{b \in E \mid \omega(b, a) = 0\}$.
-/
@[expose] def pauliPerp (a : PauliIdx) : Finset PauliIdx :=
  Finset.univ.filter (fun b => symplecticOmega b a = 0)

/-- Membership criterion for `pauliPerp a`. -/
@[simp, grind =]
lemma mem_pauliPerp_iff (a b : PauliIdx) : b ∈ pauliPerp a ↔ symplecticOmega b a = 0 := by
  simp [pauliPerp]

/-- For every nonzero $a \in E \setminus \{0\}$, $|\langle a \rangle^\perp| = 8$. -/
lemma card_pauliPerp {a : PauliIdx} (ha : a ≠ 0) : (pauliPerp a).card = 8 := by
  have hdec : ∀ x : PauliIdx, x ≠ 0 → (pauliPerp x).card = 8 := by decide
  exact hdec a ha

/-- Deterministic vertex operator
$D^\xi = A_E^\xi = \frac{1}{4}\sum_{a \in E} (-1)^{\xi(a)} T_a$. -/
noncomputable def detOp (ξ : PauliIdx → ZMod 2) : Qubit2Op :=
  pauliSubsetOp Finset.univ ξ

/-- Unapplied definitional expansion of `detOp`. -/
lemma detOp_def (ξ : PauliIdx → ZMod 2) : detOp ξ = pauliSubsetOp Finset.univ ξ := by rfl

/-- When $\xi(0) = 0$, `detOp ξ` equals `opOfExpectationVec (detVertex ξ)`. -/
lemma detOp_eq_opOfExpectationVec_detVertex {ξ : PauliIdx → ZMod 2} (h0 : ξ 0 = 0) :
    detOp ξ = opOfExpectationVec (detVertex ξ) := by
  rw [detOp_def, pauliSubsetOp_def, opOfExpectationVec_def]
  congr 1
  have hsplit :
      (∑ a : PauliIdx, (-1 : ℂ) ^ (ξ a).val • pauli2Op a) =
        (-1 : ℂ) ^ (ξ 0).val • pauli2Op 0 +
          ∑ a ∈ (Finset.univ : Finset PauliIdx).erase 0, (-1 : ℂ) ^ (ξ a).val • pauli2Op a :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  rw [hsplit, h0, zmod2_val_zero, pow_zero, one_smul, pauli2Op_zero]
  congr 1
  refine (Finset.sum_bij (fun (a : NonZeroPauli) _ => a.1)
    (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
    (fun a _ => ?_)).symm
  rw [detVertex_apply]
  rcases zmod2_cases (ξ a.1) with h | h <;> simp [h]

/-- General operator simplification under $\Pi_a^r$:
$\Pi_a^r A_\Gamma^\chi \Pi_a^r = \Pi_a^r A_{\Gamma \cap \langle a \rangle^\perp}^\chi \Pi_a^r$. -/
lemma pauliMeasProj_mul_pauliSubsetOp_mul (a : PauliIdx) (r : ZMod 2) (Γ : Finset PauliIdx)
    (χ : PauliIdx → ZMod 2) :
    pauliMeasProj a r * pauliSubsetOp Γ χ * pauliMeasProj a r =
      pauliMeasProj a r * pauliSubsetOp (Γ ∩ pauliPerp a) χ * pauliMeasProj a r := by
  rw [pauliSubsetOp_def, pauliSubsetOp_def, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  have hfilt : Γ.filter (fun b => b ∈ pauliPerp a) = Γ ∩ pauliPerp a := by
    ext b; simp [Finset.mem_inter]
  rw [← hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ pauliPerp a
  · simp [hb]
  · simp only [hb, ↓reduceIte]
    have hω1 : symplecticOmega b a = 1 := by
      have hne : symplecticOmega b a ≠ 0 := by simpa [mem_pauliPerp_iff] using hb
      rcases zmod2_cases (symplecticOmega b a) with h | h
      · exact absurd h hne
      · exact h
    rw [mul_smul_comm, smul_mul_assoc, pauliMeasProj_sandwich_anti hω1 r, smul_zero]

/-- Simplification of a sandwiched deterministic operator:
$\Pi_a^r D^\xi \Pi_a^r = \Pi_a^r A_{\langle a \rangle^\perp}^\xi \Pi_a^r$. -/
theorem pauliMeasProj_mul_detOp_mul (a : PauliIdx) (r : ZMod 2) (ξ : PauliIdx → ZMod 2) :
    pauliMeasProj a r * detOp ξ * pauliMeasProj a r =
      pauliMeasProj a r * pauliSubsetOp (pauliPerp a) ξ * pauliMeasProj a r := by
  rw [detOp_def, pauliMeasProj_mul_pauliSubsetOp_mul]
  congr 2
  ext b; simp

private def localPerpTriple (a : PauliIdx) : PauliIdx × PauliIdx × PauliIdx :=
  if a.1 = 0 then (((0, 1), (0, 0)), ((1, 0), (0, 0)), ((1, 1), (0, 0)))
  else (((0, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 0), (1, 1)))

/-- When $a \in E^{\mathrm{loc}}$, `pauliPerp a` decomposes into three local maximal isotropic
subspaces intersecting pairwise in $\{0, a\}$, and `pauliBeta` vanishes on all commuting pairs in
`pauliPerp a`. -/
theorem pauliPerp_local_decomp {a : PauliIdx} (ha : IsLocalPauli a) :
    ∃ c c₁ c₂ : PauliIdx,
      c ∈ localPauliFinset ∧ c₁ ∈ localPauliFinset ∧ c₂ ∈ localPauliFinset ∧
      pauliPerp a = {0, a, c, a + c} ∪ {0, a, c₁, a + c₁} ∪ {0, a, c₂, a + c₂} ∧
      (∀ b ∈ pauliPerp a, ∀ d ∈ pauliPerp a, symplecticOmega b d = 0 → pauliBeta b d = 0) := by
  have hmem_loc : ∀ x ∈ localPauliFinset,
      let t := localPerpTriple x
      t.1 ∈ localPauliFinset ∧ t.2.1 ∈ localPauliFinset ∧ t.2.2 ∈ localPauliFinset := by
    decide
  have hcov : ∀ x ∈ localPauliFinset, ∀ y : PauliIdx,
      y ∈ pauliPerp x ↔
        y ∈ ({0, x, (localPerpTriple x).1, x + (localPerpTriple x).1} ∪
          {0, x, (localPerpTriple x).2.1, x + (localPerpTriple x).2.1} ∪
          {0, x, (localPerpTriple x).2.2, x + (localPerpTriple x).2.2} : Finset PauliIdx) := by
    decide
  have hβ : ∀ x ∈ localPauliFinset, ∀ b ∈ pauliPerp x, ∀ d ∈ pauliPerp x,
      symplecticOmega b d = 0 → pauliBeta b d = 0 := by
    decide
  have ha' := mem_localPauliFinset_iff.mpr ha
  obtain ⟨hc, hc₁, hc₂⟩ := hmem_loc a ha'
  exact ⟨(localPerpTriple a).1, (localPerpTriple a).2.1, (localPerpTriple a).2.2,
    hc, hc₁, hc₂, Finset.ext (hcov a ha'), hβ a ha'⟩

/-- When $a \in E^{\mathrm{loc}}$ and `IsDetAssignment ξ`, the restriction of $\xi$ to
$\langle a \rangle^\perp$ is both even and an outcome assignment on $\langle a \rangle^\perp$. -/
lemma isEvenOn_and_isOutcomeAssignment_pauliPerp_of_isLocalPauli
    {a : PauliIdx} (ha : IsLocalPauli a) {ξ : PauliIdx → ZMod 2} (hξ : IsDetAssignment ξ) :
    IsEvenOn (pauliPerp a : Set PauliIdx) ξ ∧
      IsOutcomeAssignment (pauliPerp a : Set PauliIdx) ξ := by
  rw [isDetAssignment_iff] at hξ
  obtain ⟨h0, hloc⟩ := hξ
  obtain ⟨r, s, hrs⟩ :=
    (mem_detVertexFinset_iff _).mp ((detVertex_mem_detVertexFinset_iff_of_map_zero h0).mpr
      ((isDetAssignment_iff _).mpr ⟨h0, hloc⟩))
  have hval : ∀ c : PauliIdx, ξ c = bitAssignOfBits r s c := by
    intro c
    by_cases hc : c = 0
    · subst hc
      rw [h0, bitAssignOfBits_apply]
      change 0 = extSingleBits r 0 + extSingleBits s 0
      rw [extSingleBits_zero, extSingleBits_zero, add_zero]
    · have hc' := congrFun hrs ⟨c, hc⟩
      rw [detVertexOfBits_def, detVertex_apply] at hc'
      have hc'' : (-1 : ℝ) ^ (bitAssignOfBits r s c).val = (-1 : ℝ) ^ (ξ c).val := by
        simpa [detVertex_apply] using hc'
      exact (neg_one_pow_real_eq_iff _ _).mp hc''.symm
  have hsplit_ω : ∀ x ∈ localPauliFinset, ∀ b ∈ pauliPerp x, ∀ d ∈ pauliPerp x,
      symplecticOmega b d = 0 →
      singleSymplecticOmega b.1 d.1 = 0 ∧ singleSymplecticOmega b.2 d.2 = 0 := by
    decide
  have hsame : ∀ u v : SinglePauliIdx, u ≠ 0 → v ≠ 0 → singleSymplecticOmega u v = 0 → u = v := by
    decide
  have hex_add : ∀ (t : Fin 3 → ZMod 2) (u v : SinglePauliIdx),
      singleSymplecticOmega u v = 0 →
      extSingleBits t (u + v) = extSingleBits t u + extSingleBits t v := by
    intro t u v huv
    by_cases hu : u = 0
    · subst hu; simp
    · by_cases hv : v = 0
      · subst hv; simp
      · have huv_eq := hsame u v hu hv huv
        subst huv_eq
        have huu : u + u = 0 := CharTwo.add_self_eq_zero u
        rw [huu, extSingleBits_zero, CharTwo.add_self_eq_zero]
  have hxi_all : ∀ b ∈ pauliPerp a, ∀ d ∈ pauliPerp a, symplecticOmega b d = 0 →
      ξ (b + d) = ξ b + ξ d := by
    intro b hb d hd hω
    obtain ⟨hω1, hω2⟩ := hsplit_ω a (mem_localPauliFinset_iff.mpr ha) b hb d hd hω
    rw [hval (b + d), hval b, hval d]
    simp only [bitAssignOfBits_apply, Prod.fst_add, Prod.snd_add, hex_add r _ _ hω1,
      hex_add s _ _ hω2]
    ring
  obtain ⟨_, _, _, _, _, _, _, hβ⟩ := pauliPerp_local_decomp ha
  refine ⟨?_, ?_⟩
  · rw [isEvenOn_iff]
    exact ⟨fun b _ hb0 => hb0 ▸ h0, fun b hb d hd _ hω => hxi_all b hb d hd hω⟩
  · intro b hb d hd hω
    rw [hβ b hb d hd hω, zero_add]
    exact (hxi_all b hb d hd hω).symm

private def nonLocalPerpTriple (a : PauliIdx) : PauliIdx × PauliIdx × PauliIdx :=
  if a = ((0, 1), (0, 1)) then (((0, 1), (0, 0)), ((1, 1), (1, 1)), ((1, 1), (1, 0)))
  else if a = ((0, 1), (1, 1)) then (((0, 1), (0, 0)), ((1, 1), (1, 0)), ((1, 1), (0, 1)))
  else if a = ((0, 1), (1, 0)) then (((0, 1), (0, 0)), ((1, 1), (0, 1)), ((1, 1), (1, 1)))
  else if a = ((1, 1), (0, 1)) then (((1, 1), (0, 0)), ((1, 0), (1, 1)), ((1, 0), (1, 0)))
  else if a = ((1, 1), (1, 1)) then (((1, 1), (0, 0)), ((1, 0), (1, 0)), ((1, 0), (0, 1)))
  else if a = ((1, 1), (1, 0)) then (((1, 1), (0, 0)), ((1, 0), (0, 1)), ((1, 0), (1, 1)))
  else if a = ((1, 0), (0, 1)) then (((1, 0), (0, 0)), ((0, 1), (1, 1)), ((0, 1), (1, 0)))
  else if a = ((1, 0), (1, 1)) then (((1, 0), (0, 0)), ((0, 1), (1, 0)), ((0, 1), (0, 1)))
  else if a = ((1, 0), (1, 0)) then (((1, 0), (0, 0)), ((0, 1), (0, 1)), ((0, 1), (1, 1)))
  else (0, 0, 0)

/-- When $a \in E^{\mathrm{nl}}$, `pauliPerp a` decomposes into one local maximal isotropic subspace
and two non-local maximal isotropic subspaces intersecting pairwise in $\{0, a\}$, with
$\beta(a, c_1) + \beta(a, c_2) = 1$. -/
theorem pauliPerp_nonLocal_decomp {a : PauliIdx} (ha : IsNonLocalPauli a) :
    ∃ c c₁ c₂ : PauliIdx,
      c ∈ localPauliFinset ∧ c₁ ∈ nonLocalPauliFinset ∧ c₂ ∈ nonLocalPauliFinset ∧
      symplecticOmega a c = 0 ∧ symplecticOmega a c₁ = 0 ∧ symplecticOmega a c₂ = 0 ∧
      pauliBeta a c = 0 ∧ pauliBeta a c₁ + pauliBeta a c₂ = 1 ∧
      pauliPerp a = {0, a, c, a + c} ∪ {0, a, c₁, a + c₁} ∪ {0, a, c₂, a + c₂} ∧
      Disjoint ({c, a + c} : Finset PauliIdx) ({c₁, a + c₁, c₂, a + c₂} : Finset PauliIdx) ∧
      Disjoint ({c₁, a + c₁} : Finset PauliIdx) ({c₂, a + c₂} : Finset PauliIdx) ∧
      (∀ x ∈ ({0, a, c, a + c} : Finset PauliIdx),
        x ∉ ({c₁, a + c₁, c₂, a + c₂} : Finset PauliIdx)) := by
  have hmem : ∀ x ∈ nonLocalPauliFinset,
      let t := nonLocalPerpTriple x
      t.1 ∈ localPauliFinset ∧ t.2.1 ∈ nonLocalPauliFinset ∧ t.2.2 ∈ nonLocalPauliFinset ∧
      symplecticOmega x t.1 = 0 ∧ symplecticOmega x t.2.1 = 0 ∧ symplecticOmega x t.2.2 = 0 ∧
      pauliBeta x t.1 = 0 ∧ pauliBeta x t.2.1 + pauliBeta x t.2.2 = 1 := by
    decide
  have hcov : ∀ x ∈ nonLocalPauliFinset, ∀ y : PauliIdx,
      y ∈ pauliPerp x ↔
        y ∈ ({0, x, (nonLocalPerpTriple x).1, x + (nonLocalPerpTriple x).1} ∪
          {0, x, (nonLocalPerpTriple x).2.1, x + (nonLocalPerpTriple x).2.1} ∪
          {0, x, (nonLocalPerpTriple x).2.2, x + (nonLocalPerpTriple x).2.2} :
          Finset PauliIdx) := by
    decide
  have hdisj : ∀ x ∈ nonLocalPauliFinset,
      let t := nonLocalPerpTriple x
      Disjoint ({t.1, x + t.1} : Finset PauliIdx)
        ({t.2.1, x + t.2.1, t.2.2, x + t.2.2} : Finset PauliIdx) ∧
      Disjoint ({t.2.1, x + t.2.1} : Finset PauliIdx)
        ({t.2.2, x + t.2.2} : Finset PauliIdx) ∧
      (∀ y ∈ ({0, x, t.1, x + t.1} : Finset PauliIdx),
        y ∉ ({t.2.1, x + t.2.1, t.2.2, x + t.2.2} : Finset PauliIdx)) := by
    decide
  have ha' := mem_nonLocalPauliFinset_iff.mpr ha
  obtain ⟨hc, hc₁, hc₂, hωc, hω1, hω2, hβc, hβ12⟩ := hmem a ha'
  obtain ⟨hd1, hd2, hno⟩ := hdisj a ha'
  exact ⟨(nonLocalPerpTriple a).1, (nonLocalPerpTriple a).2.1, (nonLocalPerpTriple a).2.2,
    hc, hc₁, hc₂, hωc, hω1, hω2, hβc, hβ12, Finset.ext (hcov a ha'), hd1, hd2, hno⟩

/-! ### 2. All $240$ $T_2$ cnc Operators Are Vertices of $\Lambda_2$ -/

private noncomputable def uZ1 : Matrix.unitaryGroup Qubit2Idx ℂ := uSI * uSI
private noncomputable def uX1 : Matrix.unitaryGroup Qubit2Idx ℂ := uHI * uZ1 * uHI
private noncomputable def uZ2 : Matrix.unitaryGroup Qubit2Idx ℂ := uIS * uIS
private noncomputable def uX2 : Matrix.unitaryGroup Qubit2Idx ℂ := uIH * uZ2 * uIH

private lemma uHI_mem_fullCliffordGroup : uHI ∈ fullCliffordGroup :=
  localCliffordGroup_le_fullCliffordGroup
    (by rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp))
private lemma uSI_mem_fullCliffordGroup : uSI ∈ fullCliffordGroup :=
  localCliffordGroup_le_fullCliffordGroup
    (by rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp))
private lemma uIH_mem_fullCliffordGroup : uIH ∈ fullCliffordGroup :=
  localCliffordGroup_le_fullCliffordGroup
    (by rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp))
private lemma uIS_mem_fullCliffordGroup : uIS ∈ fullCliffordGroup :=
  localCliffordGroup_le_fullCliffordGroup
    (by rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp))
private lemma uSWAP_mem_fullCliffordGroup : uSWAP ∈ fullCliffordGroup :=
  localCliffordGroup_le_fullCliffordGroup
    (by rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp))

private lemma uZ1_mem_full : uZ1 ∈ fullCliffordGroup :=
  mul_mem uSI_mem_fullCliffordGroup uSI_mem_fullCliffordGroup
private lemma uX1_mem_full : uX1 ∈ fullCliffordGroup :=
  mul_mem (mul_mem uHI_mem_fullCliffordGroup uZ1_mem_full) uHI_mem_fullCliffordGroup
private lemma uZ2_mem_full : uZ2 ∈ fullCliffordGroup :=
  mul_mem uIS_mem_fullCliffordGroup uIS_mem_fullCliffordGroup
private lemma uX2_mem_full : uX2 ∈ fullCliffordGroup :=
  mul_mem (mul_mem uIH_mem_fullCliffordGroup uZ2_mem_full) uIH_mem_fullCliffordGroup

private lemma uSI_conj_pauli2Op (a : PauliIdx) :
    (uSI : Qubit2Op) * pauli2Op a * star (uSI : Qubit2Op) =
      (-1 : ℂ) ^ (phaseSSign a.1).val • pauli2Op (phaseSPerm a.1, a.2) := by
  rw [uSI_def, Matrix.star_eq_conjTranspose]
  change Matrix.kroneckerMap (· * ·) phaseSMat 1 *
      Matrix.kroneckerMap (· * ·) (singlePauliMat a.1) (singlePauliMat a.2) *
      (Matrix.kroneckerMap (· * ·) phaseSMat 1)ᴴ = _
  rw [kronecker_conj, phaseSMat_conj_singlePauliMat, Matrix.conjTranspose_one, one_mul, mul_one,
    Matrix.smul_kronecker, pauli2Op_def]

private lemma uHI_conj_pauli2Op (a : PauliIdx) :
    (uHI : Qubit2Op) * pauli2Op a * star (uHI : Qubit2Op) =
      (-1 : ℂ) ^ (hadamardSign a.1).val • pauli2Op (hadamardPerm a.1, a.2) := by
  rw [uHI_def, Matrix.star_eq_conjTranspose]
  change Matrix.kroneckerMap (· * ·) hadamardMat 1 *
      Matrix.kroneckerMap (· * ·) (singlePauliMat a.1) (singlePauliMat a.2) *
      (Matrix.kroneckerMap (· * ·) hadamardMat 1)ᴴ = _
  rw [kronecker_conj, hadamardMat_conj_singlePauliMat, Matrix.conjTranspose_one, one_mul, mul_one,
    Matrix.smul_kronecker, pauli2Op_def]

private lemma uIS_conj_pauli2Op (a : PauliIdx) :
    (uIS : Qubit2Op) * pauli2Op a * star (uIS : Qubit2Op) =
      (-1 : ℂ) ^ (phaseSSign a.2).val • pauli2Op (a.1, phaseSPerm a.2) := by
  rw [uIS_def, Matrix.star_eq_conjTranspose]
  change Matrix.kroneckerMap (· * ·) 1 phaseSMat *
      Matrix.kroneckerMap (· * ·) (singlePauliMat a.1) (singlePauliMat a.2) *
      (Matrix.kroneckerMap (· * ·) 1 phaseSMat)ᴴ = _
  rw [kronecker_conj, phaseSMat_conj_singlePauliMat, Matrix.conjTranspose_one, one_mul, mul_one,
    Matrix.kronecker_smul, pauli2Op_def]

private lemma uIH_conj_pauli2Op (a : PauliIdx) :
    (uIH : Qubit2Op) * pauli2Op a * star (uIH : Qubit2Op) =
      (-1 : ℂ) ^ (hadamardSign a.2).val • pauli2Op (a.1, hadamardPerm a.2) := by
  rw [uIH_def, Matrix.star_eq_conjTranspose]
  change Matrix.kroneckerMap (· * ·) 1 hadamardMat *
      Matrix.kroneckerMap (· * ·) (singlePauliMat a.1) (singlePauliMat a.2) *
      (Matrix.kroneckerMap (· * ·) 1 hadamardMat)ᴴ = _
  rw [kronecker_conj, hadamardMat_conj_singlePauliMat, Matrix.conjTranspose_one, one_mul, mul_one,
    Matrix.kronecker_smul, pauli2Op_def]

private lemma uSWAP_conj_pauli2Op (a : PauliIdx) :
    (uSWAP : Qubit2Op) * pauli2Op a * star (uSWAP : Qubit2Op) = pauli2Op (a.2, a.1) := by
  rw [coe_uSWAP, Matrix.star_eq_conjTranspose, pauli2Op_def, pauli2Op_def, swapMat_conj_kronecker]

private lemma conj_mul_pauli2Op {U V : Matrix.unitaryGroup Qubit2Idx ℂ}
    {σU σV : PauliIdx ≃+ PauliIdx} {εU εV : PauliIdx → ZMod 2}
    (hU : ∀ a, U.1 * pauli2Op a * star U.1 = (-1 : ℂ) ^ (εU a).val • pauli2Op (σU a))
    (hV : ∀ a, V.1 * pauli2Op a * star V.1 = (-1 : ℂ) ^ (εV a).val • pauli2Op (σV a))
    (a : PauliIdx) :
    (U * V).1 * pauli2Op a * star (U * V).1 =
      (-1 : ℂ) ^ (εV a + εU (σV a)).val • pauli2Op ((σV.trans σU) a) := by
  simp only [Submonoid.coe_mul, star_mul, AddEquiv.trans_apply]
  calc U.1 * V.1 * pauli2Op a * (star V.1 * star U.1)
      = U.1 * (V.1 * pauli2Op a * star V.1) * star U.1 := by simp only [mul_assoc]
    _ = U.1 * ((-1 : ℂ) ^ (εV a).val • pauli2Op (σV a)) * star U.1 := by rw [hV a]
    _ = (-1 : ℂ) ^ (εV a).val • (U.1 * pauli2Op (σV a) * star U.1) := by
      rw [mul_smul_comm, smul_mul_assoc]
    _ = (-1 : ℂ) ^ (εV a + εU (σV a)).val • pauli2Op (σU (σV a)) := by
      rw [hU (σV a), smul_smul, ← neg_one_pow_zmod2_add]

private lemma phaseSPerm_symm_apply (u : SinglePauliIdx) :
    phaseSPerm.symm u = (u.1 + u.2, u.2) := by
  apply phaseSPerm.injective
  rw [AddEquiv.apply_symm_apply, phaseSPerm_apply]
  ext <;> simp [add_assoc, CharTwo.add_self_eq_zero]

private lemma uZ1_conj_pauli2Op (a : PauliIdx) :
    (uZ1 : Qubit2Op) * pauli2Op a * star (uZ1 : Qubit2Op) =
      (-1 : ℂ) ^ (symplecticOmega ((1, 0), 0) a).val • pauli2Op a := by
  let σS : PauliIdx ≃+ PauliIdx := AddEquiv.prodCongr phaseSPerm (AddEquiv.refl _)
  have hSI' : ∀ x, (uSI : Qubit2Op) * pauli2Op x * star (uSI : Qubit2Op) =
      (-1 : ℂ) ^ (phaseSSign x.1).val • pauli2Op (σS x) := uSI_conj_pauli2Op
  rw [uZ1, conj_mul_pauli2Op hSI' hSI']
  have h1 : (σS.trans σS) a = a := by
    rcases a with ⟨⟨z1, x1⟩, a2⟩
    change (phaseSPerm (phaseSPerm (z1, x1)), a2) = _
    simp only [phaseSPerm_apply]
    ext <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  have hs : ∀ z1 x1 : ZMod 2,
      phaseSSign (z1, x1) + phaseSSign (phaseSPerm (z1, x1)) =
        singleSymplecticOmega (1, 0) (z1, x1) := by
    intro z1 x1
    simp only [phaseSSign_apply, phaseSPerm_apply, singleSymplecticOmega_def]
    rcases zmod2_cases z1 with rfl | rfl <;> rcases zmod2_cases x1 with rfl | rfl <;> decide
  have hs' : phaseSSign a.1 + phaseSSign (σS a).1 = symplecticOmega ((1, 0), 0) a := by
    rcases a with ⟨⟨z1, x1⟩, a2⟩
    change phaseSSign (z1, x1) + phaseSSign (phaseSPerm (z1, x1)) = _
    simpa [symplecticOmega_eq_add_single, singleSymplecticOmega_def] using hs z1 x1
  rw [h1, hs']

private lemma uX1_conj_pauli2Op (a : PauliIdx) :
    (uX1 : Qubit2Op) * pauli2Op a * star (uX1 : Qubit2Op) =
      (-1 : ℂ) ^ (symplecticOmega ((0, 1), 0) a).val • pauli2Op a := by
  let σH : PauliIdx ≃+ PauliIdx := AddEquiv.prodCongr hadamardPerm (AddEquiv.refl _)
  have hHI' : ∀ x, (uHI : Qubit2Op) * pauli2Op x * star (uHI : Qubit2Op) =
      (-1 : ℂ) ^ (hadamardSign x.1).val • pauli2Op (σH x) := uHI_conj_pauli2Op
  have h1 := conj_mul_pauli2Op (σU := AddEquiv.refl _) (σV := σH) uZ1_conj_pauli2Op hHI'
  have h2 := conj_mul_pauli2Op (σU := σH) (σV := σH.trans (AddEquiv.refl _)) hHI' h1 a
  have hmul : uHI * (uZ1 * uHI) = uX1 := by simp [uX1, mul_assoc]
  rw [hmul] at h2
  rw [h2]
  have hp : (σH.trans (AddEquiv.refl _)).trans σH a = a := by
    rcases a with ⟨⟨z1, x1⟩, a2⟩
    change (hadamardPerm (hadamardPerm (z1, x1)), a2) = _
    simp only [hadamardPerm_apply]
  have hs_dec : ∀ z1 x1 : ZMod 2,
      hadamardSign (z1, x1) + singleSymplecticOmega (1, 0) (hadamardPerm (z1, x1)) +
        hadamardSign (hadamardPerm (z1, x1)) = singleSymplecticOmega (0, 1) (z1, x1) := by
    intro z1 x1
    simp only [hadamardSign_apply, hadamardPerm_apply, singleSymplecticOmega_def]
    rcases zmod2_cases z1 with rfl | rfl <;> rcases zmod2_cases x1 with rfl | rfl <;> decide
  have hs : hadamardSign a.1 + symplecticOmega ((1, 0), 0) (σH a) +
      hadamardSign ((σH.trans (AddEquiv.refl _)) a).1 =
      symplecticOmega ((0, 1), 0) a := by
    rcases a with ⟨⟨z1, x1⟩, a2⟩
    change hadamardSign (z1, x1) + symplecticOmega ((1, 0), 0) (hadamardPerm (z1, x1), a2) +
      hadamardSign (hadamardPerm (z1, x1)) = _
    simpa [symplecticOmega_eq_add_single, singleSymplecticOmega_def] using hs_dec z1 x1
  rw [hp, hs]

private lemma uZ2_conj_pauli2Op (a : PauliIdx) :
    (uZ2 : Qubit2Op) * pauli2Op a * star (uZ2 : Qubit2Op) =
      (-1 : ℂ) ^ (symplecticOmega (0, (1, 0)) a).val • pauli2Op a := by
  let σS : PauliIdx ≃+ PauliIdx := AddEquiv.prodCongr (AddEquiv.refl _) phaseSPerm
  have hIS' : ∀ x, (uIS : Qubit2Op) * pauli2Op x * star (uIS : Qubit2Op) =
      (-1 : ℂ) ^ (phaseSSign x.2).val • pauli2Op (σS x) := uIS_conj_pauli2Op
  rw [uZ2, conj_mul_pauli2Op hIS' hIS']
  have h2 : (σS.trans σS) a = a := by
    rcases a with ⟨a1, ⟨z2, x2⟩⟩
    change (a1, phaseSPerm (phaseSPerm (z2, x2))) = _
    simp only [phaseSPerm_apply]
    ext <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  have hs_dec : ∀ z2 x2 : ZMod 2,
      phaseSSign (z2, x2) + phaseSSign (phaseSPerm (z2, x2)) =
        singleSymplecticOmega (1, 0) (z2, x2) := by
    intro z2 x2
    simp only [phaseSSign_apply, phaseSPerm_apply, singleSymplecticOmega_def]
    rcases zmod2_cases z2 with rfl | rfl <;> rcases zmod2_cases x2 with rfl | rfl <;> decide
  have hs : phaseSSign a.2 + phaseSSign (σS a).2 = symplecticOmega (0, (1, 0)) a := by
    rcases a with ⟨a1, ⟨z2, x2⟩⟩
    change phaseSSign (z2, x2) + phaseSSign (phaseSPerm (z2, x2)) = _
    simpa [symplecticOmega_eq_add_single, singleSymplecticOmega_def] using hs_dec z2 x2
  rw [h2, hs]

private lemma uX2_conj_pauli2Op (a : PauliIdx) :
    (uX2 : Qubit2Op) * pauli2Op a * star (uX2 : Qubit2Op) =
      (-1 : ℂ) ^ (symplecticOmega (0, (0, 1)) a).val • pauli2Op a := by
  let σH : PauliIdx ≃+ PauliIdx := AddEquiv.prodCongr (AddEquiv.refl _) hadamardPerm
  have hIH' : ∀ x, (uIH : Qubit2Op) * pauli2Op x * star (uIH : Qubit2Op) =
      (-1 : ℂ) ^ (hadamardSign x.2).val • pauli2Op (σH x) := uIH_conj_pauli2Op
  have h1 := conj_mul_pauli2Op (σU := AddEquiv.refl _) (σV := σH) uZ2_conj_pauli2Op hIH'
  have h2 := conj_mul_pauli2Op (σU := σH) (σV := σH.trans (AddEquiv.refl _)) hIH' h1 a
  have hmul : uIH * (uZ2 * uIH) = uX2 := by simp [uX2, mul_assoc]
  rw [hmul] at h2
  rw [h2]
  have hp : (σH.trans (AddEquiv.refl _)).trans σH a = a := by
    rcases a with ⟨a1, ⟨z2, x2⟩⟩
    change (a1, hadamardPerm (hadamardPerm (z2, x2))) = _
    simp only [hadamardPerm_apply]
  have hs_dec : ∀ z2 x2 : ZMod 2,
      hadamardSign (z2, x2) + singleSymplecticOmega (1, 0) (hadamardPerm (z2, x2)) +
        hadamardSign (hadamardPerm (z2, x2)) = singleSymplecticOmega (0, 1) (z2, x2) := by
    intro z2 x2
    simp only [hadamardSign_apply, hadamardPerm_apply, singleSymplecticOmega_def]
    rcases zmod2_cases z2 with rfl | rfl <;> rcases zmod2_cases x2 with rfl | rfl <;> decide
  have hs : hadamardSign a.2 + symplecticOmega (0, (1, 0)) (σH a) +
      hadamardSign ((σH.trans (AddEquiv.refl _)) a).2 =
      symplecticOmega (0, (0, 1)) a := by
    rcases a with ⟨a1, ⟨z2, x2⟩⟩
    change hadamardSign (z2, x2) + symplecticOmega (0, (1, 0)) (a1, hadamardPerm (z2, x2)) +
      hadamardSign (hadamardPerm (z2, x2)) = _
    simpa [symplecticOmega_eq_add_single, singleSymplecticOmega_def] using hs_dec z2 x2
  rw [hp, hs]

private noncomputable def pauliPhaseGate (c : PauliIdx) : Matrix.unitaryGroup Qubit2Idx ℂ :=
  (if c.1.1 = 1 then uZ1 else 1) * (if c.1.2 = 1 then uX1 else 1) *
    (if c.2.1 = 1 then uZ2 else 1) * (if c.2.2 = 1 then uX2 else 1)

private lemma pauliPhaseGate_mem (c : PauliIdx) : pauliPhaseGate c ∈ fullCliffordGroup := by
  refine mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_
  · split_ifs <;> simp [uZ1_mem_full, one_mem]
  · split_ifs <;> simp [uX1_mem_full, one_mem]
  · split_ifs <;> simp [uZ2_mem_full, one_mem]
  · split_ifs <;> simp [uX2_mem_full, one_mem]

private lemma pauliPhaseGate_conj_pauli2Op (c a : PauliIdx) :
    (pauliPhaseGate c : Qubit2Op) * pauli2Op a * star (pauliPhaseGate c : Qubit2Op) =
      (-1 : ℂ) ^ (symplecticOmega c a).val • pauli2Op a := by
  have hstep : ∀ (flag : ZMod 2) (U : Matrix.unitaryGroup Qubit2Idx ℂ) (k : PauliIdx),
      (∀ y, U.1 * pauli2Op y * star U.1 = (-1 : ℂ) ^ (symplecticOmega k y).val • pauli2Op y) →
      ∀ y, (if flag = 1 then U else 1).1 * pauli2Op y * star (if flag = 1 then U else 1).1 =
        (-1 : ℂ) ^ (if flag = 1 then symplecticOmega k y else 0).val • pauli2Op y := by
    intro flag U k hU y
    split_ifs <;> [exact hU y; simp]
  have hz1x1 : ∀ y : PauliIdx,
      ((if c.1.1 = 1 then uZ1 else 1) * (if c.1.2 = 1 then uX1 else 1)).1 * pauli2Op y *
        star ((if c.1.1 = 1 then uZ1 else 1) * (if c.1.2 = 1 then uX1 else 1)).1 =
        (-1 : ℂ) ^ ((if c.1.2 = 1 then symplecticOmega ((0, 1), 0) y else 0) +
          (if c.1.1 = 1 then symplecticOmega ((1, 0), 0) y else 0)).val • pauli2Op y :=
    conj_mul_pauli2Op (σU := AddEquiv.refl _) (σV := AddEquiv.refl _)
      (hstep c.1.1 uZ1 ((1, 0), 0) uZ1_conj_pauli2Op)
      (hstep c.1.2 uX1 ((0, 1), 0) uX1_conj_pauli2Op)
  have hz1x1z2 : ∀ y : PauliIdx,
      ((if c.1.1 = 1 then uZ1 else 1) * (if c.1.2 = 1 then uX1 else 1) *
        (if c.2.1 = 1 then uZ2 else 1)).1 * pauli2Op y *
        star ((if c.1.1 = 1 then uZ1 else 1) * (if c.1.2 = 1 then uX1 else 1) *
          (if c.2.1 = 1 then uZ2 else 1)).1 =
        (-1 : ℂ) ^ ((if c.2.1 = 1 then symplecticOmega (0, (1, 0)) y else 0) +
          ((if c.1.2 = 1 then symplecticOmega ((0, 1), 0) y else 0) +
            (if c.1.1 = 1 then symplecticOmega ((1, 0), 0) y else 0))).val • pauli2Op y :=
    conj_mul_pauli2Op (σU := AddEquiv.refl _) (σV := AddEquiv.refl _)
      hz1x1 (hstep c.2.1 uZ2 (0, (1, 0)) uZ2_conj_pauli2Op)
  have hfull := conj_mul_pauli2Op (σU := AddEquiv.refl _) (σV := AddEquiv.refl _)
    hz1x1z2 (hstep c.2.2 uX2 (0, (0, 1)) uX2_conj_pauli2Op) a
  change (pauliPhaseGate c : Qubit2Op) * pauli2Op a *
      star (pauliPhaseGate c : Qubit2Op) = _ at hfull
  simp only [AddEquiv.refl_apply, AddEquiv.trans_apply] at hfull
  have hω : ∀ p q : PauliIdx,
      (if p.2.2 = 1 then symplecticOmega (0, (0, 1)) q else 0) +
        ((if p.2.1 = 1 then symplecticOmega (0, (1, 0)) q else 0) +
          ((if p.1.2 = 1 then symplecticOmega ((0, 1), 0) q else 0) +
            (if p.1.1 = 1 then symplecticOmega ((1, 0), 0) q else 0))) =
        symplecticOmega p q := by
    decide
  rw [hfull, hω c a]

private def t2RepGamma : PauliIdx → ZMod 2 :=
  fun b => if b = idxYY then 1 else 0

private lemma t2RepOp_eq_lambda2RepT_one :
    expectationVecOfOp (pauliSubsetOp (pauliPerp idxZZ) t2RepGamma) = lambda2RepT 1 := by
  ext p
  rw [expectationVecOfOp_apply, pauliSubsetOp_def, smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
  have hsum :
      (∑ a ∈ pauliPerp idxZZ, Matrix.trace (((-1 : ℂ) ^ (t2RepGamma a).val • pauli2Op a) *
          pauli2Op p.1)) =
        if p.1 ∈ pauliPerp idxZZ then (-1 : ℂ) ^ (t2RepGamma p.1).val * 4 else 0 := by
    by_cases hp : p.1 ∈ pauliPerp idxZZ
    · rw [Finset.sum_eq_single p.1]
      · simp [hp]
      · intro a _ hap
        simp [trace_pauli2Op_mul_pauli2Op, hap]
      · intro h; exact absurd hp h
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hap : a ≠ p.1 := fun h => hp (h ▸ ha)
      simp [trace_pauli2Op_mul_pauli2Op, hap]
  rw [hsum]
  obtain ⟨k, rfl⟩ := nzPauliOfFin15_bijective.2 p
  have hmem : ∀ j : Fin 15,
      ((nzPauliOfFin15 j).1 ∈ pauliPerp idxZZ ↔
        j = 2 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 9 ∨ j = 10 ∨ j = 14) ∧
      t2RepGamma (nzPauliOfFin15 j).1 = if j = 10 then 1 else 0 := by
    decide
  have hrhs : ∀ j : Fin 15, lambda2RepT 1 (nzPauliOfFin15 j) =
      if j = 2 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 9 ∨ j = 14 then 1
      else if j = 10 then -1 else 0 := by
    rw [lambda2RepT_one]
    intro j
    fin_cases j
    · exact (mkExpectationVec_alice _ _ _ 0).trans (by simp)
    · exact (mkExpectationVec_alice _ _ _ 1).trans (by simp)
    · exact (mkExpectationVec_alice _ _ _ 2).trans (by simp)
    · exact (mkExpectationVec_bob _ _ _ 0).trans (by simp)
    · exact (mkExpectationVec_bob _ _ _ 1).trans (by simp)
    · exact (mkExpectationVec_bob _ _ _ 2).trans (by simp)
    · exact (mkExpectationVec_joint _ _ _ 0 0).trans (by simp)
    · exact (mkExpectationVec_joint _ _ _ 0 1).trans (by simp)
    · exact (mkExpectationVec_joint _ _ _ 0 2).trans (by simp)
    · exact (mkExpectationVec_joint _ _ _ 1 0).trans (by simp)
    · exact (mkExpectationVec_joint _ _ _ 1 1).trans (by simp)
    · exact (mkExpectationVec_joint _ _ _ 1 2).trans (by simp)
    · exact (mkExpectationVec_joint _ _ _ 2 0).trans (by simp)
    · exact (mkExpectationVec_joint _ _ _ 2 1).trans (by simp)
    · exact (mkExpectationVec_joint _ _ _ 2 2).trans (by simp)
  simp only [(hmem k).1, (hmem k).2, hrhs k]
  fin_cases k <;> simp [zmod2_val_one]

private noncomputable def targetGateFromZZ (a : PauliIdx) : Matrix.unitaryGroup Qubit2Idx ℂ :=
  if a = ((0, 0), (0, 1)) then uIH * uCNOT
  else if a = ((0, 0), (1, 0)) then uCNOT
  else if a = ((0, 0), (1, 1)) then uCNOT * uIS * uIH
  else if a = ((0, 1), (0, 0)) then uCNOT * uIH * uHI
  else if a = ((0, 1), (0, 1)) then uIH * uHI
  else if a = ((0, 1), (1, 0)) then uHI
  else if a = ((0, 1), (1, 1)) then uCNOT * uSI * uHI
  else if a = ((1, 0), (0, 0)) then uSWAP * uCNOT
  else if a = ((1, 0), (0, 1)) then uIH
  else if a = ((1, 0), (1, 0)) then 1
  else if a = ((1, 0), (1, 1)) then uIS * uIH
  else if a = ((1, 1), (0, 0)) then uCNOT * uIH * uSI * uHI
  else if a = ((1, 1), (0, 1)) then uIH * uSI * uHI
  else if a = ((1, 1), (1, 0)) then uSI * uHI
  else if a = ((1, 1), (1, 1)) then uCNOT * uHI
  else 1

private lemma targetGateFromZZ_mem (a : PauliIdx) : targetGateFromZZ a ∈ fullCliffordGroup := by
  rcases a with ⟨a1, a2⟩
  rcases singlePauliIdx_cases a1 with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases a2 with rfl | rfl | rfl | rfl <;>
    simp only [targetGateFromZZ, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_false, false_and,
      ↓reduceIte, and_self]
  all_goals
    first
    | exact one_mem _
    | exact uHI_mem_fullCliffordGroup
    | exact uIH_mem_fullCliffordGroup
    | exact uCNOT_mem_fullCliffordGroup
    | exact mul_mem uIH_mem_fullCliffordGroup uCNOT_mem_fullCliffordGroup
    | exact mul_mem (mul_mem uCNOT_mem_fullCliffordGroup uIS_mem_fullCliffordGroup)
        uIH_mem_fullCliffordGroup
    | exact mul_mem (mul_mem uCNOT_mem_fullCliffordGroup uIH_mem_fullCliffordGroup)
        uHI_mem_fullCliffordGroup
    | exact mul_mem uIH_mem_fullCliffordGroup uHI_mem_fullCliffordGroup
    | exact mul_mem (mul_mem uCNOT_mem_fullCliffordGroup uSI_mem_fullCliffordGroup)
        uHI_mem_fullCliffordGroup
    | exact mul_mem uSWAP_mem_fullCliffordGroup uCNOT_mem_fullCliffordGroup
    | exact mul_mem uIS_mem_fullCliffordGroup uIH_mem_fullCliffordGroup
    | exact mul_mem (mul_mem (mul_mem uCNOT_mem_fullCliffordGroup uIH_mem_fullCliffordGroup)
        uSI_mem_fullCliffordGroup) uHI_mem_fullCliffordGroup
    | exact mul_mem (mul_mem uIH_mem_fullCliffordGroup uSI_mem_fullCliffordGroup)
        uHI_mem_fullCliffordGroup
    | exact mul_mem uSI_mem_fullCliffordGroup uHI_mem_fullCliffordGroup
    | exact mul_mem uCNOT_mem_fullCliffordGroup uHI_mem_fullCliffordGroup

private lemma symplecticOmega_of_pauli2Op_conj {U : Matrix.unitaryGroup Qubit2Idx ℂ}
    {σ : PauliIdx ≃+ PauliIdx} {ε : PauliIdx → ZMod 2}
    (hconj : ∀ x, U.1 * pauli2Op x * star U.1 = (-1 : ℂ) ^ (ε x).val • pauli2Op (σ x))
    (x y : PauliIdx) :
    symplecticOmega (σ x) (σ y) = symplecticOmega x y := by
  have hunit : star U.1 * U.1 = 1 := by simp
  have h1 : (U.1 * pauli2Op x * star U.1) * (U.1 * pauli2Op y * star U.1) =
      (-1 : ℂ) ^ (ε x + ε y + symplecticOmega (σ x) (σ y)).val •
        (pauli2Op (σ y) * pauli2Op (σ x)) := by
    rw [hconj x, hconj y, smul_mul_assoc, mul_smul_comm, smul_smul,
      pauli2Op_commutation (σ x) (σ y), smul_smul, ← neg_one_pow_zmod2_add,
      ← neg_one_pow_zmod2_add]
  have h2 : (U.1 * pauli2Op x * star U.1) * (U.1 * pauli2Op y * star U.1) =
      (-1 : ℂ) ^ (ε x + ε y + symplecticOmega x y).val •
        (pauli2Op (σ y) * pauli2Op (σ x)) := by
    calc (U.1 * pauli2Op x * star U.1) * (U.1 * pauli2Op y * star U.1)
        = U.1 * (pauli2Op x * ((star U.1 * U.1) * pauli2Op y)) * star U.1 := by
          simp only [mul_assoc]
      _ = (-1 : ℂ) ^ (symplecticOmega x y).val •
            ((U.1 * pauli2Op y * star U.1) * (U.1 * pauli2Op x * star U.1)) := by
          rw [hunit, one_mul, pauli2Op_commutation x y, mul_smul_comm, smul_mul_assoc]
          congr 1
          calc U.1 * (pauli2Op y * pauli2Op x) * star U.1
              = U.1 * (pauli2Op y * ((star U.1 * U.1) * pauli2Op x)) * star U.1 := by
                rw [hunit, one_mul]
            _ = (U.1 * pauli2Op y * star U.1) * (U.1 * pauli2Op x * star U.1) := by
                simp only [mul_assoc]
      _ = (-1 : ℂ) ^ (ε x + ε y + symplecticOmega x y).val •
            (pauli2Op (σ y) * pauli2Op (σ x)) := by
          rw [hconj y, hconj x, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
            ← neg_one_pow_zmod2_add, ← neg_one_pow_zmod2_add,
            show symplecticOmega x y + ε y + ε x = ε x + ε y + symplecticOmega x y by ring]
  have htr := congrArg
    (fun M => Matrix.trace (M * (pauli2Op (σ x) * pauli2Op (σ y)))) (h1.symm.trans h2)
  have hprod_tr :
      Matrix.trace ((pauli2Op (σ y) * pauli2Op (σ x)) * (pauli2Op (σ x) * pauli2Op (σ y))) = 4 := by
    calc Matrix.trace ((pauli2Op (σ y) * pauli2Op (σ x)) * (pauli2Op (σ x) * pauli2Op (σ y)))
        = Matrix.trace
            (pauli2Op (σ y) * ((pauli2Op (σ x) * pauli2Op (σ x)) * pauli2Op (σ y))) := by
          simp only [mul_assoc]
      _ = Matrix.trace (pauli2Op (σ y) * pauli2Op (σ y)) := by
          rw [pauli2Op_mul_self, one_mul]
      _ = 4 := by simp
  rw [smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, hprod_tr] at htr
  have hpow : (-1 : ℂ) ^ (ε x + ε y + symplecticOmega (σ x) (σ y)).val =
      (-1 : ℂ) ^ (ε x + ε y + symplecticOmega x y).val :=
    mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) htr
  have hz : ε x + ε y + symplecticOmega (σ x) (σ y) = ε x + ε y + symplecticOmega x y := by
    rcases zmod2_cases (ε x + ε y + symplecticOmega (σ x) (σ y)) with a | a <;>
      rcases zmod2_cases (ε x + ε y + symplecticOmega x y) with b | b
    · rw [a, b]
    · rw [a, b] at hpow; norm_num at hpow
    · rw [a, b] at hpow; norm_num at hpow
    · rw [a, b]
  exact add_left_cancel hz

private lemma targetGateFromZZ_conj {a : PauliIdx} (ha : a ≠ 0) :
    ∃ (σ : PauliIdx ≃+ PauliIdx) (ε : PauliIdx → ZMod 2),
      σ idxZZ = a ∧
      (∀ x y, symplecticOmega (σ x) (σ y) = symplecticOmega x y) ∧
      (∀ x, (targetGateFromZZ a).1 * pauli2Op x * star (targetGateFromZZ a).1 =
        (-1 : ℂ) ^ (ε x).val • pauli2Op (σ x)) := by
  let σHI : PauliIdx ≃+ PauliIdx := AddEquiv.prodCongr hadamardPerm (AddEquiv.refl _)
  let σSI : PauliIdx ≃+ PauliIdx := AddEquiv.prodCongr phaseSPerm (AddEquiv.refl _)
  let σIH : PauliIdx ≃+ PauliIdx := AddEquiv.prodCongr (AddEquiv.refl _) hadamardPerm
  let σIS : PauliIdx ≃+ PauliIdx := AddEquiv.prodCongr (AddEquiv.refl _) phaseSPerm
  let σSW : PauliIdx ≃+ PauliIdx := @AddEquiv.prodComm SinglePauliIdx SinglePauliIdx _ _
  have hHI : ∀ x, (uHI : Qubit2Op) * pauli2Op x * star (uHI : Qubit2Op) =
      (-1 : ℂ) ^ (hadamardSign x.1).val • pauli2Op (σHI x) := uHI_conj_pauli2Op
  have hSI : ∀ x, (uSI : Qubit2Op) * pauli2Op x * star (uSI : Qubit2Op) =
      (-1 : ℂ) ^ (phaseSSign x.1).val • pauli2Op (σSI x) := uSI_conj_pauli2Op
  have hIH : ∀ x, (uIH : Qubit2Op) * pauli2Op x * star (uIH : Qubit2Op) =
      (-1 : ℂ) ^ (hadamardSign x.2).val • pauli2Op (σIH x) := uIH_conj_pauli2Op
  have hIS : ∀ x, (uIS : Qubit2Op) * pauli2Op x * star (uIS : Qubit2Op) =
      (-1 : ℂ) ^ (phaseSSign x.2).val • pauli2Op (σIS x) := uIS_conj_pauli2Op
  have hSW : ∀ x, (uSWAP : Qubit2Op) * pauli2Op x * star (uSWAP : Qubit2Op) =
      (-1 : ℂ) ^ (0 : ZMod 2).val • pauli2Op (σSW x) := fun x => by
    rw [zmod2_val_zero, pow_zero, one_smul]; exact uSWAP_conj_pauli2Op x
  have hCX := uCNOT_conj_pauli2Op
  have h_one : ∀ x, (1 : Matrix.unitaryGroup Qubit2Idx ℂ).1 * pauli2Op x *
      star (1 : Matrix.unitaryGroup Qubit2Idx ℂ).1 =
      (-1 : ℂ) ^ (0 : ZMod 2).val • pauli2Op x := fun x => by simp
  have hprodCongr : ∀ (f g : SinglePauliIdx ≃+ SinglePauliIdx) (x : PauliIdx),
      AddEquiv.prodCongr f g x = (f x.1, g x.2) := fun _ _ _ => rfl
  have hprodComm : ∀ x : PauliIdx,
      (@AddEquiv.prodComm SinglePauliIdx SinglePauliIdx _ _) x = (x.2, x.1) := fun _ => rfl
  have mk : ∀ {U : Matrix.unitaryGroup Qubit2Idx ℂ}
      {σ : PauliIdx ≃+ PauliIdx} {ε : PauliIdx → ZMod 2},
      targetGateFromZZ a = U → σ ((1, 0), (1, 0)) = a →
      (∀ x, U.1 * pauli2Op x * star U.1 = (-1 : ℂ) ^ (ε x).val • pauli2Op (σ x)) →
      ∃ (σ' : PauliIdx ≃+ PauliIdx) (ε' : PauliIdx → ZMod 2),
        σ' idxZZ = a ∧
        (∀ x y, symplecticOmega (σ' x) (σ' y) = symplecticOmega x y) ∧
        (∀ x, (targetGateFromZZ a).1 * pauli2Op x * star (targetGateFromZZ a).1 =
          (-1 : ℂ) ^ (ε' x).val • pauli2Op (σ' x)) := by
    intro U σ ε hU hσ hconj
    refine ⟨σ, ε, hσ, symplecticOmega_of_pauli2Op_conj hconj, fun x => hU ▸ hconj x⟩
  have htg :
      targetGateFromZZ ((0, 0), (0, 1)) = uIH * uCNOT ∧
      targetGateFromZZ ((0, 0), (1, 0)) = uCNOT ∧
      targetGateFromZZ ((0, 0), (1, 1)) = uCNOT * uIS * uIH ∧
      targetGateFromZZ ((0, 1), (0, 0)) = uCNOT * uIH * uHI ∧
      targetGateFromZZ ((0, 1), (0, 1)) = uIH * uHI ∧
      targetGateFromZZ ((0, 1), (1, 0)) = uHI ∧
      targetGateFromZZ ((0, 1), (1, 1)) = uCNOT * uSI * uHI ∧
      targetGateFromZZ ((1, 0), (0, 0)) = uSWAP * uCNOT ∧
      targetGateFromZZ ((1, 0), (0, 1)) = uIH ∧
      targetGateFromZZ ((1, 0), (1, 0)) = 1 ∧
      targetGateFromZZ ((1, 0), (1, 1)) = uIS * uIH ∧
      targetGateFromZZ ((1, 1), (0, 0)) = uCNOT * uIH * uSI * uHI ∧
      targetGateFromZZ ((1, 1), (0, 1)) = uIH * uSI * uHI ∧
      targetGateFromZZ ((1, 1), (1, 0)) = uSI * uHI ∧
      targetGateFromZZ ((1, 1), (1, 1)) = uCNOT * uHI := by
    dsimp only [targetGateFromZZ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  obtain ⟨ht01, ht02, ht03, ht10, ht11, ht12, ht13, ht20,
      ht21, ht22, ht23, ht30, ht31, ht32, ht33⟩ := htg
  rcases a with ⟨a1, a2⟩
  rcases singlePauliIdx_cases a1 with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases a2 with rfl | rfl | rfl | rfl
  · exact absurd rfl ha
  · exact mk ht01
      (by simp only [σIH, AddEquiv.trans_apply, hprodCongr, AddEquiv.refl_apply,
        hadamardPerm_apply, cnotPerm_apply]; decide)
      (conj_mul_pauli2Op hIH hCX)
  · exact mk ht02
      (by simp only [cnotPerm_apply]; decide)
      hCX
  · exact mk ht03
      (by simp only [σIH, σIS, AddEquiv.trans_apply, hprodCongr, AddEquiv.refl_apply,
        hadamardPerm_apply, phaseSPerm_apply, cnotPerm_apply]; decide)
      (conj_mul_pauli2Op (conj_mul_pauli2Op hCX hIS) hIH)
  · exact mk ht10
      (by simp only [σHI, σIH, AddEquiv.trans_apply, hprodCongr, AddEquiv.refl_apply,
        hadamardPerm_apply, cnotPerm_apply]; decide)
      (conj_mul_pauli2Op (conj_mul_pauli2Op hCX hIH) hHI)
  · exact mk ht11
      (by simp only [σHI, σIH, AddEquiv.trans_apply, hprodCongr, AddEquiv.refl_apply,
        hadamardPerm_apply])
      (conj_mul_pauli2Op hIH hHI)
  · exact mk ht12
      (by simp only [σHI, hprodCongr, AddEquiv.refl_apply, hadamardPerm_apply])
      hHI
  · exact mk ht13
      (by simp only [σHI, σSI, AddEquiv.trans_apply, hprodCongr, AddEquiv.refl_apply,
        hadamardPerm_apply, phaseSPerm_apply, cnotPerm_apply]; decide)
      (conj_mul_pauli2Op (conj_mul_pauli2Op hCX hSI) hHI)
  · exact mk ht20
      (by simp only [σSW, AddEquiv.trans_apply, hprodComm, cnotPerm_apply]; decide)
      (conj_mul_pauli2Op hSW hCX)
  · exact mk ht21
      (by simp only [σIH, hprodCongr, AddEquiv.refl_apply, hadamardPerm_apply])
      hIH
  · exact mk ht22
      (by simp only [AddEquiv.refl_apply])
      (σ := AddEquiv.refl _) h_one
  · exact mk ht23
      (by simp only [σIH, σIS, AddEquiv.trans_apply, hprodCongr, AddEquiv.refl_apply,
        hadamardPerm_apply, phaseSPerm_apply]; decide)
      (conj_mul_pauli2Op hIS hIH)
  · exact mk ht30
      (by simp only [σHI, σSI, σIH, AddEquiv.trans_apply, hprodCongr, AddEquiv.refl_apply,
        hadamardPerm_apply, phaseSPerm_apply, cnotPerm_apply]; decide)
      (conj_mul_pauli2Op (conj_mul_pauli2Op (conj_mul_pauli2Op hCX hIH) hSI) hHI)
  · exact mk ht31
      (by simp only [σHI, σSI, σIH, AddEquiv.trans_apply, hprodCongr, AddEquiv.refl_apply,
        hadamardPerm_apply, phaseSPerm_apply]; decide)
      (conj_mul_pauli2Op (conj_mul_pauli2Op hIH hSI) hHI)
  · exact mk ht32
      (by simp only [σHI, σSI, AddEquiv.trans_apply, hprodCongr, AddEquiv.refl_apply,
        hadamardPerm_apply, phaseSPerm_apply]; decide)
      (conj_mul_pauli2Op hSI hHI)
  · exact mk ht33
      (by simp only [σHI, AddEquiv.trans_apply, hprodCongr, AddEquiv.refl_apply,
        hadamardPerm_apply, cnotPerm_apply]; decide)
      (conj_mul_pauli2Op hCX hHI)

private lemma pauliSubsetOp_pauliPerp_eq_of_eqOn {a : PauliIdx} {γ₁ γ₂ : PauliIdx → ZMod 2}
    (h : ∀ b ∈ pauliPerp a, γ₁ b = γ₂ b) :
    pauliSubsetOp (pauliPerp a) γ₁ = pauliSubsetOp (pauliPerp a) γ₂ := by
  rw [pauliSubsetOp_def, pauliSubsetOp_def]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [h b hb]

private lemma t2Perp_oag_from_t2RepGamma {γ : PauliIdx → ZMod 2}
    (hγ : IsOutcomeAssignment (pauliPerp idxZZ : Set PauliIdx) γ) :
    ∃ b0 : ZMod 2, ∃ c : PauliIdx, ∀ b ∈ pauliPerp idxZZ,
      γ b = (if b0 = 1 then
          t2RepGamma (phaseSPerm.symm b.1, b.2) + phaseSSign (phaseSPerm.symm b.1)
        else t2RepGamma b) + symplecticOmega c b := by
  have hmem_zz : idxZZ ∈ (pauliPerp idxZZ : Set PauliIdx) := by decide
  have hmem_z1 : ((1, 0), (0, 0)) ∈ (pauliPerp idxZZ : Set PauliIdx) := by decide
  have hmem_xx : ((0, 1), (0, 1)) ∈ (pauliPerp idxZZ : Set PauliIdx) := by decide
  have hmem_xy : ((0, 1), (1, 1)) ∈ (pauliPerp idxZZ : Set PauliIdx) := by decide
  have hz2_eq : γ (0, (1, 0)) = γ idxZZ + γ ((1, 0), 0) := by
    have h := hγ idxZZ hmem_zz ((1, 0), 0) hmem_z1 (by decide)
    have hadd : idxZZ + ((1, 0), (0, 0)) = ((0, 0), (1, 0)) := by decide
    have hβ : pauliBeta idxZZ ((1, 0), (0, 0)) = 0 := by decide
    change γ idxZZ + γ ((1, 0), 0) = pauliBeta idxZZ ((1, 0), (0, 0)) +
      γ (idxZZ + ((1, 0), (0, 0))) at h
    rw [hadd, hβ, zero_add] at h
    exact h.symm
  have hyx_eq : γ ((1, 1), (0, 1)) = γ idxZZ + γ ((0, 1), (1, 1)) := by
    have h := hγ idxZZ hmem_zz ((0, 1), (1, 1)) hmem_xy (by decide)
    have hadd : idxZZ + ((0, 1), (1, 1)) = ((1, 1), (0, 1)) := by decide
    have hβ : pauliBeta idxZZ ((0, 1), (1, 1)) = 0 := by decide
    change γ idxZZ + γ ((0, 1), (1, 1)) = pauliBeta idxZZ ((0, 1), (1, 1)) +
      γ (idxZZ + ((0, 1), (1, 1))) at h
    rw [hadd, hβ, zero_add] at h
    exact h.symm
  have hyy_eq : γ ((1, 1), (1, 1)) = γ idxZZ + γ ((0, 1), (0, 1)) + 1 := by
    have h := hγ idxZZ hmem_zz ((0, 1), (0, 1)) hmem_xx (by decide)
    have hadd : idxZZ + ((0, 1), (0, 1)) = ((1, 1), (1, 1)) := by decide
    have hβ : pauliBeta idxZZ ((0, 1), (0, 1)) = 1 := by decide
    rw [hadd, hβ] at h
    have h20 : (2 : ZMod 2) = 0 := rfl
    calc γ ((1, 1), (1, 1)) = (1 + γ ((1, 1), (1, 1))) + 1 := by ring_nf; simp [h20]
      _ = γ idxZZ + γ ((0, 1), (0, 1)) + 1 := by rw [← h]
  let b0 : ZMod 2 := γ idxZZ + γ ((1, 0), 0) + γ ((0, 1), (0, 1)) + γ ((0, 1), (1, 1))
  let g1 : PauliIdx → ZMod 2 := fun b =>
    if b0 = 1 then t2RepGamma (phaseSPerm.symm b.1, b.2) + phaseSSign (phaseSPerm.symm b.1)
    else t2RepGamma b
  let c : PauliIdx :=
    ((γ ((0, 1), (0, 1)) + g1 ((0, 1), (0, 1)), γ ((1, 0), 0) + g1 ((1, 0), 0)),
      (0, γ (0, (1, 0)) + g1 (0, (1, 0))))
  refine ⟨b0, c, fun b hb => ?_⟩
  have hmem : ∀ u ∈ pauliPerp idxZZ,
      u = 0 ∨ u = idxZZ ∨ u = ((1, 0), 0) ∨ u = (0, (1, 0)) ∨
        u = ((0, 1), (0, 1)) ∨ u = ((0, 1), (1, 1)) ∨ u = ((1, 1), (0, 1)) ∨
        u = ((1, 1), (1, 1)) := by
    decide
  have hcheck : ∀ z0 z1 x0 x1 : ZMod 2,
      let b0' := z0 + z1 + x0 + x1
      let g1' : PauliIdx → ZMod 2 := fun u =>
        if b0' = 1 then
          (if (phaseSPerm.symm u.1, u.2) = idxYY then 1 else 0) +
            phaseSSign (phaseSPerm.symm u.1)
        else if u = idxYY then 1 else 0
      let c' : PauliIdx :=
        ((x0 + g1' ((0, 1), (0, 1)), z1 + g1' ((1, 0), 0)), (0, z0 + z1 + g1' (0, (1, 0))))
      g1' 0 + symplecticOmega c' 0 = 0 ∧
      g1' idxZZ + symplecticOmega c' idxZZ = z0 ∧
      g1' ((1, 0), 0) + symplecticOmega c' ((1, 0), 0) = z1 ∧
      g1' (0, (1, 0)) + symplecticOmega c' (0, (1, 0)) = z0 + z1 ∧
      g1' ((0, 1), (0, 1)) + symplecticOmega c' ((0, 1), (0, 1)) = x0 ∧
      g1' ((0, 1), (1, 1)) + symplecticOmega c' ((0, 1), (1, 1)) = x1 ∧
      g1' ((1, 1), (0, 1)) + symplecticOmega c' ((1, 1), (0, 1)) = z0 + x1 ∧
      g1' ((1, 1), (1, 1)) + symplecticOmega c' ((1, 1), (1, 1)) = z0 + x0 + 1 := by
    intro z0 z1 x0 x1
    dsimp only
    simp only [phaseSPerm_symm_apply, phaseSSign_apply]
    rcases zmod2_cases z0 with rfl | rfl <;> rcases zmod2_cases z1 with rfl | rfl <;>
      rcases zmod2_cases x0 with rfl | rfl <;> rcases zmod2_cases x1 with rfl | rfl <;> decide
  obtain ⟨hc0, hczz, hcz1, hcz2, hcxx, hcxy, hcyx, hcyy⟩ :=
    hcheck (γ idxZZ) (γ ((1, 0), 0)) (γ ((0, 1), (0, 1))) (γ ((0, 1), (1, 1)))
  have hc_eq : c = ((γ ((0, 1), (0, 1)) + g1 ((0, 1), (0, 1)), γ ((1, 0), 0) + g1 ((1, 0), 0)),
      (0, γ idxZZ + γ ((1, 0), 0) + g1 (0, (1, 0)))) := by
    dsimp [c]; rw [hz2_eq]
  rcases hmem b hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change γ 0 = g1 0 + symplecticOmega c 0
    rw [hγ.map_zero (by simp), hc_eq]; exact hc0.symm
  · change γ idxZZ = g1 idxZZ + symplecticOmega c idxZZ
    rw [hc_eq]; exact hczz.symm
  · change γ ((1, 0), 0) = g1 ((1, 0), 0) + symplecticOmega c ((1, 0), 0)
    rw [hc_eq]; exact hcz1.symm
  · change γ (0, (1, 0)) = g1 (0, (1, 0)) + symplecticOmega c (0, (1, 0))
    rw [hc_eq, hz2_eq]; exact hcz2.symm
  · change γ ((0, 1), (0, 1)) = g1 ((0, 1), (0, 1)) + symplecticOmega c ((0, 1), (0, 1))
    rw [hc_eq]; exact hcxx.symm
  · change γ ((0, 1), (1, 1)) = g1 ((0, 1), (1, 1)) + symplecticOmega c ((0, 1), (1, 1))
    rw [hc_eq]; exact hcxy.symm
  · change γ ((1, 1), (0, 1)) = g1 ((1, 1), (0, 1)) + symplecticOmega c ((1, 1), (0, 1))
    rw [hc_eq, hyx_eq]; exact hcyx.symm
  · change γ ((1, 1), (1, 1)) = g1 ((1, 1), (1, 1)) + symplecticOmega c ((1, 1), (1, 1))
    rw [hc_eq, hyy_eq]; exact hcyy.symm

/-- Every $T_2$ cnc operator $A_{\langle a \rangle^\perp}^\gamma$ (for $a \ne 0$ and any outcome
assignment $\gamma$ on $\langle a \rangle^\perp$) lies in the $\mathrm{Cl}_2$-orbit of
`lambda2RepT 1` ($T_2$) and hence is an extreme point of $\Lambda_2$. -/
theorem expectationVecOfOp_pauliSubsetOp_pauliPerp_mem_extremePoints
    {a : PauliIdx} (ha : a ≠ 0) {γ : PauliIdx → ZMod 2}
    (hγ : IsOutcomeAssignment (pauliPerp a : Set PauliIdx) γ) :
    expectationVecOfOp (pauliSubsetOp (pauliPerp a) γ) ∈ lambda2Set.extremePoints ℝ := by
  obtain ⟨σ, ε, hσZZ, hωσ, hconj⟩ := targetGateFromZZ_conj ha
  let γ' : PauliIdx → ZMod 2 := fun b => γ (σ b) + ε b
  have hperp_map : (pauliPerp idxZZ).map σ.toEquiv.toEmbedding = pauliPerp a := by
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_pauliPerp_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change symplecticOmega (σ x) a = 0
      rw [← hσZZ, hωσ x idxZZ]; exact hx
    · intro hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      rw [← hωσ (σ.symm y) idxZZ, σ.apply_symm_apply, hσZZ]
      exact hy
  have hβσ : ∀ x y, symplecticOmega x y = 0 →
      pauliBeta (σ x) (σ y) = pauliBeta x y + ε x + ε y + ε (x + y) := by
    intro x y hω
    have h1 : star (targetGateFromZZ a).1 * (targetGateFromZZ a).1 = 1 := by simp
    have hωxy : symplecticOmega (σ x) (σ y) = 0 := (hωσ x y).trans hω
    have hp1 : ((targetGateFromZZ a).1 * pauli2Op x * star (targetGateFromZZ a).1) *
        ((targetGateFromZZ a).1 * pauli2Op y * star (targetGateFromZZ a).1) =
        (-1 : ℂ) ^ (ε x + ε y + pauliBeta (σ x) (σ y)).val • pauli2Op (σ (x + y)) := by
      rw [hconj x, hconj y, smul_mul_assoc, mul_smul_comm, smul_smul,
        pauli2Op_mul_of_commutes hωxy, smul_smul, ← neg_one_pow_zmod2_add,
        ← neg_one_pow_zmod2_add, map_add]
    have hp2 : ((targetGateFromZZ a).1 * pauli2Op x * star (targetGateFromZZ a).1) *
        ((targetGateFromZZ a).1 * pauli2Op y * star (targetGateFromZZ a).1) =
        (-1 : ℂ) ^ (pauliBeta x y + ε (x + y)).val • pauli2Op (σ (x + y)) := by
      calc ((targetGateFromZZ a).1 * pauli2Op x * star (targetGateFromZZ a).1) *
              ((targetGateFromZZ a).1 * pauli2Op y * star (targetGateFromZZ a).1)
          = (targetGateFromZZ a).1 * (pauli2Op x * ((star (targetGateFromZZ a).1 *
              (targetGateFromZZ a).1) * pauli2Op y)) * star (targetGateFromZZ a).1 := by
            simp only [mul_assoc]
        _ = (-1 : ℂ) ^ (pauliBeta x y).val •
              ((targetGateFromZZ a).1 * pauli2Op (x + y) * star (targetGateFromZZ a).1) := by
            rw [h1, one_mul, pauli2Op_mul_of_commutes hω, mul_smul_comm, smul_mul_assoc]
        _ = (-1 : ℂ) ^ (pauliBeta x y + ε (x + y)).val • pauli2Op (σ (x + y)) := by
            rw [hconj (x + y), smul_smul, ← neg_one_pow_zmod2_add]
    have htr := congrArg (fun M => Matrix.trace (M * pauli2Op (σ (x + y)))) (hp1.symm.trans hp2)
    simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, trace_pauli2Op_mul_pauli2Op,
      ↓reduceIte] at htr
    have hpow : (-1 : ℂ) ^ (ε x + ε y + pauliBeta (σ x) (σ y)).val =
        (-1 : ℂ) ^ (pauliBeta x y + ε (x + y)).val :=
      mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) htr
    have hz : ε x + ε y + pauliBeta (σ x) (σ y) = pauliBeta x y + ε (x + y) := by
      rcases zmod2_cases (ε x + ε y + pauliBeta (σ x) (σ y)) with u | u <;>
        rcases zmod2_cases (pauliBeta x y + ε (x + y)) with v | v
      · rw [u, v]
      · rw [u, v] at hpow; norm_num at hpow
      · rw [u, v] at hpow; norm_num at hpow
      · rw [u, v]
    calc pauliBeta (σ x) (σ y)
        = (ε x + ε y + pauliBeta (σ x) (σ y)) + (ε x + ε y) := by
          rw [add_comm (ε x + ε y), add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = pauliBeta x y + ε x + ε y + ε (x + y) := by rw [hz]; ring
  have hγ' : IsOutcomeAssignment (pauliPerp idxZZ : Set PauliIdx) γ' := by
    intro x hx y hy hω
    have hx' : σ x ∈ (pauliPerp a : Set PauliIdx) := by
      rw [Finset.mem_coe, mem_pauliPerp_iff, ← hσZZ, hωσ]
      simpa [mem_pauliPerp_iff] using hx
    have hy' : σ y ∈ (pauliPerp a : Set PauliIdx) := by
      rw [Finset.mem_coe, mem_pauliPerp_iff, ← hσZZ, hωσ]
      simpa [mem_pauliPerp_iff] using hy
    have hω' : symplecticOmega (σ x) (σ y) = 0 := (hωσ x y).trans hω
    have hg := hγ (σ x) hx' (σ y) hy' hω'
    have hβ := hβσ x y hω
    dsimp [γ']
    rw [map_add]
    calc γ (σ x) + ε x + (γ (σ y) + ε y)
        = (γ (σ x) + γ (σ y)) + ε x + ε y := by ring
      _ = (pauliBeta (σ x) (σ y) + γ (σ x + σ y)) + ε x + ε y := by rw [hg]
      _ = (pauliBeta x y + ε x + ε y + ε (x + y) + γ (σ x + σ y)) + ε x + ε y := by rw [hβ]
      _ = pauliBeta x y + (γ (σ x + σ y) + ε (x + y)) + (ε x + ε x) + (ε y + ε y) := by ring
      _ = pauliBeta x y + (γ (σ x + σ y) + ε (x + y)) := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
  obtain ⟨b0, c, hc_eq⟩ := t2Perp_oag_from_t2RepGamma hγ'
  let V1 : Matrix.unitaryGroup Qubit2Idx ℂ := if b0 = 1 then uSI else 1
  let V : Matrix.unitaryGroup Qubit2Idx ℂ := pauliPhaseGate c * V1
  have hV_mem : V ∈ fullCliffordGroup := by
    refine mul_mem (pauliPhaseGate_mem c) ?_
    dsimp [V1]; split_ifs <;> simp [uSI_mem_fullCliffordGroup, one_mem]
  let σV : PauliIdx ≃+ PauliIdx :=
    if b0 = 1 then AddEquiv.prodCongr phaseSPerm (AddEquiv.refl _) else AddEquiv.refl _
  let εV : PauliIdx → ZMod 2 :=
    fun x => (if b0 = 1 then phaseSSign x.1 else 0) + symplecticOmega c (σV x)
  have hconjV : ∀ x, V.1 * pauli2Op x * star V.1 =
      (-1 : ℂ) ^ (εV x).val • pauli2Op (σV x) := by
    intro x
    by_cases hb0 : b0 = 1
    · have hV1 : ∀ y, V1.1 * pauli2Op y * star V1.1 =
          (-1 : ℂ) ^ (phaseSSign y.1).val • pauli2Op (phaseSPerm y.1, y.2) := fun y => by
        simpa [V1, hb0] using uSI_conj_pauli2Op y
      have hc2 := conj_mul_pauli2Op
        (σU := AddEquiv.refl _) (σV := AddEquiv.prodCongr phaseSPerm (AddEquiv.refl _))
        (pauliPhaseGate_conj_pauli2Op c) hV1 x
      simpa [V, σV, εV, hb0] using hc2
    · have hV1 : ∀ y, V1.1 * pauli2Op y * star V1.1 = (-1 : ℂ) ^ (0 : ZMod 2).val • pauli2Op y :=
        fun y => by simp [V1, hb0]
      have hc2 := conj_mul_pauli2Op (σU := AddEquiv.refl _) (σV := AddEquiv.refl _)
        (pauliPhaseGate_conj_pauli2Op c) hV1 x
      simpa [V, σV, εV, hb0] using hc2
  have hσV_perp : (pauliPerp idxZZ).map σV.toEquiv.toEmbedding = pauliPerp idxZZ := by
    by_cases hb0 : b0 = 1
    · have hp_fwd : ∀ u1 u2 : SinglePauliIdx, symplecticOmega (u1, u2) idxZZ = 0 →
          symplecticOmega (phaseSPerm u1, u2) idxZZ = 0 := by
        intro u1 u2
        simp only [phaseSPerm_apply]
        rcases singlePauliIdx_cases u1 with rfl | rfl | rfl | rfl <;>
          rcases singlePauliIdx_cases u2 with rfl | rfl | rfl | rfl <;> decide
      have hp_bwd : ∀ u1 u2 : SinglePauliIdx, symplecticOmega (u1, u2) idxZZ = 0 →
          symplecticOmega (phaseSPerm.symm u1, u2) idxZZ = 0 := by
        intro u1 u2
        simp only [phaseSPerm_symm_apply]
        rcases singlePauliIdx_cases u1 with rfl | rfl | rfl | rfl <;>
          rcases singlePauliIdx_cases u2 with rfl | rfl | rfl | rfl <;> decide
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_pauliPerp_iff, σV, hb0, ↓reduceIte]
      constructor
      · rintro ⟨⟨x1, x2⟩, hx, rfl⟩
        exact hp_fwd x1 x2 hx
      · intro hy
        refine ⟨(phaseSPerm.symm y.1, y.2), hp_bwd y.1 y.2 hy, ?_⟩
        change (phaseSPerm (phaseSPerm.symm y.1), y.2) = y
        rw [AddEquiv.apply_symm_apply]
    · ext y; simp [σV, hb0]
  have hActV : cliffordActOp V (pauliSubsetOp (pauliPerp idxZZ) t2RepGamma) =
      pauliSubsetOp (pauliPerp idxZZ) γ' := by
    rw [cliffordActOp_pauliSubsetOp V hconjV, hσV_perp]
    refine pauliSubsetOp_pauliPerp_eq_of_eqOn fun b hb => ?_
    rw [hc_eq b hb]
    by_cases hb0 : b0 = 1
    · have hσ_symm : σV.symm b = (phaseSPerm.symm b.1, b.2) := by
        simp only [σV, hb0, ↓reduceIte]; rfl
      dsimp only [εV]
      simp only [hb0, ↓reduceIte]
      rw [AddEquiv.apply_symm_apply, hσ_symm, add_assoc]
    · simp [σV, εV, hb0]
  have hActU : cliffordActOp (targetGateFromZZ a) (pauliSubsetOp (pauliPerp idxZZ) γ') =
      pauliSubsetOp (pauliPerp a) γ := by
    rw [cliffordActOp_pauliSubsetOp (targetGateFromZZ a) hconj, hperp_map]
    refine pauliSubsetOp_pauliPerp_eq_of_eqOn fun b _ => ?_
    dsimp [γ']
    rw [AddEquiv.apply_symm_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hexp :
      expectationVecOfOp (pauliSubsetOp (pauliPerp a) γ) =
        cliffordActExpectation (targetGateFromZZ a * V) (lambda2RepT 1) := by
    have ht2_0 : t2RepGamma 0 = 0 := by decide
    have h0_zz : (0 : PauliIdx) ∈ pauliPerp idxZZ := by decide
    have htr_t2 : Matrix.trace (pauliSubsetOp (pauliPerp idxZZ) t2RepGamma) = 1 := by
      rw [trace_pauliSubsetOp, ite_eq_left_iff.mpr (fun h => absurd h0_zz h), ht2_0,
        zmod2_val_zero, pow_zero]
    have htr_g' : Matrix.trace (pauliSubsetOp (pauliPerp idxZZ) γ') = 1 := by
      rw [trace_pauliSubsetOp, ite_eq_left_iff.mpr (fun h => absurd h0_zz h),
        hγ'.map_zero h0_zz, zmod2_val_zero, pow_zero]
    rw [← t2RepOp_eq_lambda2RepT_one, cliffordActExpectation_mul,
      cliffordActExpectation_eq_expectationVecOfOp V,
      opOfExpectationVec_expectationVecOfOp (pauliSubsetOp_isHermitian _ _) htr_t2, hActV,
      cliffordActExpectation_eq_expectationVecOfOp (targetGateFromZZ a),
      opOfExpectationVec_expectationVecOfOp (pauliSubsetOp_isHermitian _ _) htr_g', hActU]
  rw [hexp, cliffordActExpectation_mem_extremePoints_lambda2Set_iff
    (mul_mem (targetGateFromZZ_mem a) hV_mem)]
  exact lambda2RepT_mem_extremePoints 1

end Papers.arxiv_2312_10734
