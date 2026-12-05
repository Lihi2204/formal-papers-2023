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

public import PaperLib.Geometry.Convex.DoubleDescription
public import Papers.arxiv_2312_10734.IsotropicSubspaces

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Expectation Coordinates, Two-Qubit $\Lambda$-Polytopes, and Mermin Projection

This module re-exports `IsotropicSubspaces` and formalizes the $15$-dimensional Pauli
expectation-value space $\mathbb{R}^{15}$, the operator reconstruction bijection with trace-$1$
Hermitian two-qubit operators, the halfspace descriptions of $\Lambda_2$ ($60$ inequalities),
$\Lambda_2^{\mathrm{loc}}$ ($36$ inequalities), and $\Lambda_2^{\mathrm{nl}}$ ($24$ inequalities),
the non-local coordinate projection $\pi : \mathbb{R}^{15} \to \mathbb{R}^9$, and the Mermin
polytope $\mathrm{MP} = \pi(\Lambda_2^{\mathrm{nl}}) = \pi(\Lambda_2)$ together with the box bound
$|y_a| \le 1$ on $\mathrm{MP}$, under standard Lean axioms.

## Main declarations

- `ExpectationVec`, `NonLocalVec`, `expectationVecOfOp`, `opOfExpectationVec`:
  expectation-coordinate space $\mathbb{R}^{15}$, non-local space $\mathbb{R}^9$, and mutually
  inverse transformations with trace-$1$ Hermitian operators on two qubits.
- `stabilizerCoeff`, `stabilizerLin`, `stabilizerHalfspace`, `lambda2Halfspaces`,
  `lambda2LocHalfspaces`, `lambda2NlocHalfspaces`, `lambda2Set`, `lambda2LocSet`,
  `lambda2NlocSet`: stabilizer halfspaces and $\Lambda$-polytopes, proving
  $\Lambda_2 = \Lambda_2^{\mathrm{loc}} \cap \Lambda_2^{\mathrm{nl}}$ (`lambda2Set_eq_inter`) and
  equivalence with operator trace positivity (`lambda2Set_iff_op_trace_nonneg`).
- `piProj`, `embedNonLocal`, `merminHalfspace`, `merminHalfspaces`, `merminPolytopeSet`,
  `piProj_image_lambda2NlocSet`, `abs_apply_le_one_of_mem_merminPolytopeSet`,
  `piProj_image_lambda2Set`: Mermin polytope $\mathrm{MP}$, non-negativity box bounds
  $-1 \le y_a \le 1$, and surjectivity of $\pi : \Lambda_2 \to \mathrm{MP}$.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 1 (line 159) & Section 2.1–2.2 (lines 328–448, 538), Equations (1), (6)–(8), (10)–(11):
    trace-one Hermitian operator formulation of $\Lambda_2$, $H$-descriptions of $\Lambda_2$,
    $\Lambda_2^{\mathrm{loc}}$, $\Lambda_2^{\mathrm{nl}}$, and $\mathrm{MP}$, coordinate bounds
    $-1 \le \langle A \rangle_{BC} \le 1$, and projection identities
    $\pi(\Lambda_2^{\mathrm{nl}}) = \mathrm{MP}$ and $\pi(\Lambda_2) = \mathrm{MP}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10734

open scoped Matrix

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-- Space $\mathbb{R}^{15}$ of non-identity Pauli expectation values $x_a = \langle T_a \rangle$. -/
abbrev ExpectationVec := NonZeroPauli → ℝ

/-- Space $\mathbb{R}^9$ of non-local Pauli expectation values $y_a = \langle T_a \rangle$. -/
abbrev NonLocalVec := NonLocalPauli → ℝ

/-- Extract the $15$ real Pauli expectation coordinates $x_a = \mathrm{Re}\,\mathrm{Tr}(A T_a)$
from a two-qubit operator $A$. -/
noncomputable def expectationVecOfOp (A : Qubit2Op) : ExpectationVec :=
  fun a => (Matrix.trace (A * pauli2Op a.1)).re

@[simp]
lemma expectationVecOfOp_apply (A : Qubit2Op) (a : NonZeroPauli) :
    expectationVecOfOp A a = (Matrix.trace (A * pauli2Op a.1)).re := rfl

/-- Reconstruct a trace-$1$ Hermitian two-qubit operator
$A(x) = \frac{1}{4}\bigl(I + \sum_{a \ne 0} x_a T_a\bigr)$ from expectation coordinates $x$. -/
noncomputable def opOfExpectationVec (x : ExpectationVec) : Qubit2Op :=
  (1 / 4 : ℂ) • (1 + ∑ a : NonZeroPauli, (x a : ℂ) • pauli2Op a.1)

/-- Definitional expansion of `opOfExpectationVec`. -/
lemma opOfExpectationVec_def (x : ExpectationVec) :
    opOfExpectationVec x = (1 / 4 : ℂ) • (1 + ∑ a : NonZeroPauli, (x a : ℂ) • pauli2Op a.1) := rfl

private lemma im_trace_mul_eq_zero_of_isHermitian {A B : Qubit2Op}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (A * B)).im = 0 := by
  have hstar : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hstar

/-- `opOfExpectationVec x` is always Hermitian. -/
lemma opOfExpectationVec_isHermitian (x : ExpectationVec) :
    (opOfExpectationVec x).IsHermitian := by
  rw [Matrix.IsHermitian, opOfExpectationVec, Matrix.conjTranspose_smul, star_div₀, star_one,
    star_ofNat, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, pauli2Op_conjTranspose]

/-- `opOfExpectationVec x` always has trace $1$. -/
lemma trace_opOfExpectationVec (x : ExpectationVec) :
    Matrix.trace (opOfExpectationVec x) = 1 := by
  rw [opOfExpectationVec, Matrix.trace_smul, smul_eq_mul, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_prod, Fintype.card_fin, Matrix.trace_sum]
  have hzero : (∑ a : NonZeroPauli, Matrix.trace ((x a : ℂ) • pauli2Op a.1)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, trace_pauli2Op]
    simp [a.2]
  rw [hzero]
  norm_num

/-- `expectationVecOfOp` is a left inverse to `opOfExpectationVec`. -/
theorem expectationVecOfOp_opOfExpectationVec (x : ExpectationVec) :
    expectationVecOfOp (opOfExpectationVec x) = x := by
  ext b
  rw [expectationVecOfOp_apply, opOfExpectationVec, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
    add_mul, one_mul, Matrix.trace_add, trace_pauli2Op]
  simp only [b.2, ↓reduceIte, zero_add, Finset.sum_mul, Matrix.trace_sum]
  have hsum :
      (∑ a : NonZeroPauli, Matrix.trace (((x a : ℂ) • pauli2Op a.1) * pauli2Op b.1)) =
        (x b : ℂ) * 4 := by
    have h1 :
        (∑ a : NonZeroPauli, Matrix.trace (((x a : ℂ) • pauli2Op a.1) * pauli2Op b.1)) =
          ∑ a : NonZeroPauli, (if a = b then (x a : ℂ) * 4 else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, trace_pauli2Op_mul_pauli2Op]
      by_cases hab : a = b
      · subst hab; simp
      · have hab1 : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        simp [hab, hab1]
    rw [h1, Finset.sum_ite_eq']
    simp
  rw [hsum]
  have h4 : (1 / 4 : ℂ) * ((x b : ℂ) * 4) = (x b : ℂ) := by ring
  rw [h4, Complex.ofReal_re]

/-- `opOfExpectationVec` is a left inverse to `expectationVecOfOp` on trace-$1$ Hermitian
operators. -/
theorem opOfExpectationVec_expectationVecOfOp {A : Qubit2Op}
    (hH : A.IsHermitian) (htr : Matrix.trace A = 1) :
    opOfExpectationVec (expectationVecOfOp A) = A := by
  conv_rhs => rw [eq_sum_trace_mul_pauli2Op A]
  rw [opOfExpectationVec]
  congr 1
  have hsplit :
      (∑ a : PauliIdx, Matrix.trace (A * pauli2Op a) • pauli2Op a) =
        Matrix.trace (A * pauli2Op 0) • pauli2Op 0 +
          ∑ a ∈ (Finset.univ : Finset PauliIdx).erase 0,
            Matrix.trace (A * pauli2Op a) • pauli2Op a :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  rw [hsplit, pauli2Op_zero, mul_one, htr, one_smul]
  congr 1
  refine Finset.sum_bij (fun (a : NonZeroPauli) _ => a.1)
    (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
    (fun a1 _ a2 _ h => Subtype.ext h)
    (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
    (fun a _ => ?_)
  congr 1
  rw [expectationVecOfOp_apply, ← Complex.re_add_im (Matrix.trace (A * pauli2Op a.1)),
    im_trace_mul_eq_zero_of_isHermitian hH (pauli2Op_isHermitian a.1)]
  simp

/-- Real-valued stabilizer coefficient $M_{s, a} = \mathrm{Tr}(\Pi_s T_a) \in \{-1, 0, 1\}$. -/
def stabilizerCoeff (s : StabilizerParam) (a : PauliIdx) : ℝ :=
  if a ∈ s.I then (-1 : ℝ) ^ (s.γ a).val else 0

/-- Definitional expansion of `stabilizerCoeff`. -/
lemma stabilizerCoeff_def (s : StabilizerParam) (a : PauliIdx) :
    stabilizerCoeff s a = if a ∈ s.I then (-1 : ℝ) ^ (s.γ a).val else 0 := rfl

/-- Evaluation of `stabilizerCoeff s a` when $a \in s.I$. -/
lemma stabilizerCoeff_of_mem {s : StabilizerParam} {a : PauliIdx} (ha : a ∈ s.I) :
    stabilizerCoeff s a = (-1 : ℝ) ^ (s.γ a).val := by
  simp [stabilizerCoeff, ha]

/-- Evaluation of `stabilizerCoeff s a` when $a \notin s.I$. -/
lemma stabilizerCoeff_of_notMem {s : StabilizerParam} {a : PauliIdx} (ha : a ∉ s.I) :
    stabilizerCoeff s a = 0 := by
  simp [stabilizerCoeff, ha]

/-- Complex cast of `stabilizerCoeff s a` equals $\mathrm{Tr}(\Pi_s T_a)$. -/
lemma coe_stabilizerCoeff (s : StabilizerParam) (a : PauliIdx) :
    (stabilizerCoeff s a : ℂ) = Matrix.trace (stabilizerProjector s * pauli2Op a) := by
  rw [trace_stabilizerProjector_mul_pauli2Op, stabilizerCoeff]
  split_ifs <;> simp

/-- Linear functional $x \mapsto (M x)_s = \sum_{a \ne 0} \mathrm{Tr}(\Pi_s T_a) x_a$ associated
with a stabilizer state $s$. -/
noncomputable def stabilizerLin (s : StabilizerParam) : ExpectationVec →ₗ[ℝ] ℝ :=
  ∑ a : NonZeroPauli, stabilizerCoeff s a.1 • LinearMap.proj a

@[simp, grind =]
lemma stabilizerLin_apply (s : StabilizerParam) (x : ExpectationVec) :
    stabilizerLin s x = ∑ a : NonZeroPauli, stabilizerCoeff s a.1 * x a := by
  simp [stabilizerLin, LinearMap.sum_apply]

/-- Affine halfspace $(M x)_s \ge -1$ associated with a stabilizer state $s$. -/
noncomputable def stabilizerHalfspace (s : StabilizerParam) :
    Convex.AffineHalfspace ℝ ExpectationVec where
  lin := stabilizerLin s
  rhs := -1

@[simp]
lemma stabilizerHalfspace_lin (s : StabilizerParam) :
    (stabilizerHalfspace s).lin = stabilizerLin s := rfl

@[simp]
lemma stabilizerHalfspace_rhs (s : StabilizerParam) :
    (stabilizerHalfspace s).rhs = -1 := rfl

/-- Distinct stabilizer parameters determine distinct affine halfspaces. -/
lemma stabilizerHalfspace_injective : Function.Injective stabilizerHalfspace := by
  intro s1 s2 h
  have hlin : stabilizerLin s1 = stabilizerLin s2 := congrArg Convex.AffineHalfspace.lin h
  have hcoeff : ∀ a : NonZeroPauli, stabilizerCoeff s1 a.1 = stabilizerCoeff s2 a.1 := by
    intro a
    have hev := DFunLike.congr_fun hlin (Pi.single a 1)
    simp only [stabilizerLin_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    exact hev
  have hI : s1.I = s2.I := by
    ext a
    by_cases ha0 : a = 0
    · subst ha0; simp [s1.hI.1, s2.hI.1]
    · have hc := hcoeff ⟨a, ha0⟩
      simp only [stabilizerCoeff] at hc
      by_cases h1 : a ∈ s1.I <;> by_cases h2 : a ∈ s2.I
      · simp [h1, h2]
      · exfalso
        split_ifs at hc
        rcases zmod2_cases (s1.γ a) with hg | hg <;> rw [hg] at hc <;> norm_num at hc
      · exfalso
        split_ifs at hc
        rcases zmod2_cases (s2.γ a) with hg | hg <;> rw [hg] at hc <;> norm_num at hc
      · simp [h1, h2]
  ext a
  · rw [hI]
  · by_cases haI : a ∈ s1.I
    · by_cases ha0 : a = 0
      · subst ha0
        rw [s1.hγ.map_zero s1.hI.1, s2.hγ.map_zero s2.hI.1]
      · have hc := hcoeff ⟨a, ha0⟩
        have haI2 : a ∈ s2.I := hI ▸ haI
        simp only [stabilizerCoeff, haI, haI2, ↓reduceIte] at hc
        exact (neg_one_pow_real_eq_iff _ _).mp hc
    · have haI2 : a ∉ s2.I := hI ▸ haI
      rw [s1.hsupp a haI, s2.hsupp a haI2]

/-- Distinct stabilizer parameters determine distinct stabilizer projectors. -/
lemma stabilizerProjector_injective : Function.Injective stabilizerProjector := by
  intro s1 s2 h
  apply stabilizerHalfspace_injective
  refine Convex.AffineHalfspace.ext (LinearMap.ext fun x => ?_) rfl
  simp only [stabilizerHalfspace_lin, stabilizerLin_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc1 := coe_stabilizerCoeff s1 a.1
  have hc2 := coe_stabilizerCoeff s2 a.1
  rw [h, ← hc2] at hc1
  rw [Complex.ofReal_inj.mp hc1]

/-- The $60$ stabilizer halfspaces defining $\Lambda_2$. -/
noncomputable def lambda2Halfspaces : Finset (Convex.AffineHalfspace ℝ ExpectationVec) :=
  @Finset.image _ _ (Classical.typeDecidableEq _) stabilizerHalfspace Finset.univ

/-- The $36$ local stabilizer halfspaces defining $\Lambda_2^{\mathrm{loc}}$. -/
noncomputable def lambda2LocHalfspaces : Finset (Convex.AffineHalfspace ℝ ExpectationVec) :=
  @Finset.image _ _ (Classical.typeDecidableEq _) stabilizerHalfspace
    (@Finset.filter _ (fun s : StabilizerParam => IsLocalMaxIsotropic s.I)
      (Classical.decPred _) Finset.univ)

/-- The $24$ non-local stabilizer halfspaces defining $\Lambda_2^{\mathrm{nl}}$. -/
noncomputable def lambda2NlocHalfspaces : Finset (Convex.AffineHalfspace ℝ ExpectationVec) :=
  @Finset.image _ _ (Classical.typeDecidableEq _) stabilizerHalfspace
    (@Finset.filter _ (fun s : StabilizerParam => IsNonLocalMaxIsotropic s.I)
      (Classical.decPred _) Finset.univ)

@[simp]
lemma mem_lambda2Halfspaces_iff (h : Convex.AffineHalfspace ℝ ExpectationVec) :
    h ∈ lambda2Halfspaces ↔ ∃ s : StabilizerParam, stabilizerHalfspace s = h := by
  rw [lambda2Halfspaces, @Finset.mem_image _ _ (Classical.typeDecidableEq _)]
  simp

@[simp]
lemma mem_lambda2LocHalfspaces_iff (h : Convex.AffineHalfspace ℝ ExpectationVec) :
    h ∈ lambda2LocHalfspaces ↔
      ∃ s : StabilizerParam, IsLocalMaxIsotropic s.I ∧ stabilizerHalfspace s = h := by
  rw [lambda2LocHalfspaces, @Finset.mem_image _ _ (Classical.typeDecidableEq _)]
  simp [@Finset.mem_filter _ _ (Classical.decPred _)]

@[simp]
lemma mem_lambda2NlocHalfspaces_iff (h : Convex.AffineHalfspace ℝ ExpectationVec) :
    h ∈ lambda2NlocHalfspaces ↔
      ∃ s : StabilizerParam, IsNonLocalMaxIsotropic s.I ∧ stabilizerHalfspace s = h := by
  rw [lambda2NlocHalfspaces, @Finset.mem_image _ _ (Classical.typeDecidableEq _)]
  simp [@Finset.mem_filter _ _ (Classical.decPred _)]

/-- Cardinality of `lambda2Halfspaces` is $60$. -/
lemma lambda2Halfspaces_card : lambda2Halfspaces.card = 60 := by
  classical
  have heq : lambda2Halfspaces = Finset.univ.image stabilizerHalfspace := by
    ext h; simp [mem_lambda2Halfspaces_iff]
  rw [heq, Finset.card_image_of_injective _ stabilizerHalfspace_injective,
    Finset.card_univ, card_stabilizerParam]

/-- Cardinality of `lambda2LocHalfspaces` is $36$. -/
lemma lambda2LocHalfspaces_card : lambda2LocHalfspaces.card = 36 := by
  classical
  have heq : lambda2LocHalfspaces =
      (Finset.univ.filter (fun s : StabilizerParam => IsLocalMaxIsotropic s.I)).image
        stabilizerHalfspace := by
    ext h; simp [mem_lambda2LocHalfspaces_iff]
  have hsub := Fintype.card_subtype (fun s : StabilizerParam => IsLocalMaxIsotropic s.I)
  rw [heq, Finset.card_image_of_injective _ stabilizerHalfspace_injective,
    ← card_localStabilizerParam]
  convert hsub.symm using 2

/-- Cardinality of `lambda2NlocHalfspaces` is $24$. -/
lemma lambda2NlocHalfspaces_card : lambda2NlocHalfspaces.card = 24 := by
  classical
  have heq : lambda2NlocHalfspaces =
      (Finset.univ.filter (fun s : StabilizerParam => IsNonLocalMaxIsotropic s.I)).image
        stabilizerHalfspace := by
    ext h; simp [mem_lambda2NlocHalfspaces_iff]
  have hsub := Fintype.card_subtype (fun s : StabilizerParam => IsNonLocalMaxIsotropic s.I)
  rw [heq, Finset.card_image_of_injective _ stabilizerHalfspace_injective,
    ← card_nonLocalStabilizerParam]
  convert hsub.symm using 2

/-- The $2$-qubit $\Lambda$-polytope $\Lambda_2 \subset \mathbb{R}^{15}$. -/
noncomputable def lambda2Set : Set ExpectationVec :=
  Convex.polyhedron lambda2Halfspaces

/-- Definitional expansion of `lambda2Set`. -/
lemma lambda2Set_def : lambda2Set = Convex.polyhedron lambda2Halfspaces := rfl

/-- The local $\Lambda_2$-polytope $\Lambda_2^{\mathrm{loc}} \subset \mathbb{R}^{15}$. -/
noncomputable def lambda2LocSet : Set ExpectationVec :=
  Convex.polyhedron lambda2LocHalfspaces

/-- Definitional expansion of `lambda2LocSet`. -/
lemma lambda2LocSet_def : lambda2LocSet = Convex.polyhedron lambda2LocHalfspaces := rfl

/-- The non-local $\Lambda_2$-polytope $\Lambda_2^{\mathrm{nl}} \subset \mathbb{R}^{15}$. -/
noncomputable def lambda2NlocSet : Set ExpectationVec :=
  Convex.polyhedron lambda2NlocHalfspaces

/-- Definitional expansion of `lambda2NlocSet`. -/
lemma lambda2NlocSet_def : lambda2NlocSet = Convex.polyhedron lambda2NlocHalfspaces := rfl

/-- Decomposition $\Lambda_2 = \Lambda_2^{\mathrm{loc}} \cap \Lambda_2^{\mathrm{nl}}$. -/
theorem lambda2Set_eq_inter : lambda2Set = lambda2LocSet ∩ lambda2NlocSet := by
  ext x
  simp only [Set.mem_inter_iff, lambda2Set, lambda2LocSet, lambda2NlocSet,
    Convex.mem_polyhedron_iff, mem_lambda2Halfspaces_iff, mem_lambda2LocHalfspaces_iff,
    mem_lambda2NlocHalfspaces_iff]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · rintro h ⟨s, _, rfl⟩; exact hx _ ⟨s, rfl⟩
    · rintro h ⟨s, _, rfl⟩; exact hx _ ⟨s, rfl⟩
  · rintro ⟨hloc, hnloc⟩ h ⟨s, rfl⟩
    by_cases hnl : ∀ a ∈ s.I, a ≠ 0 → IsNonLocalPauli a
    · exact hnloc _ ⟨s, (isNonLocalMaxIsotropic_iff s.I).mpr ⟨s.hI, hnl⟩, rfl⟩
    · exact hloc _ ⟨s, (isLocalMaxIsotropic_iff s.I).mpr ⟨s.hI, hnl⟩, rfl⟩

/-- `lambda2Set` is contained in `lambda2LocSet`. -/
lemma lambda2Set_subset_lambda2LocSet : lambda2Set ⊆ lambda2LocSet := by
  rw [lambda2Set_eq_inter]
  exact Set.inter_subset_left

/-- `lambda2Set` is contained in `lambda2NlocSet`. -/
lemma lambda2Set_subset_lambda2NlocSet : lambda2Set ⊆ lambda2NlocSet := by
  rw [lambda2Set_eq_inter]
  exact Set.inter_subset_right

/-- Identity $4\,\mathrm{Tr}(A(x)\,\Pi_s) = 1 + (Mx)_s$ relating operator trace and expectation
linear functionals. -/
lemma four_mul_trace_op_mul_stabilizerProjector (x : ExpectationVec)
    (s : StabilizerParam) :
    (4 : ℂ) * Matrix.trace (opOfExpectationVec x * stabilizerProjector s) =
      1 + (stabilizerLin s x : ℂ) := by
  rw [opOfExpectationVec, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  have hcancel : (4 : ℂ) * ((1 / 4 : ℂ) *
      Matrix.trace ((1 + ∑ a : NonZeroPauli, (x a : ℂ) • pauli2Op a.1) *
        stabilizerProjector s)) =
      Matrix.trace ((1 + ∑ a : NonZeroPauli, (x a : ℂ) • pauli2Op a.1) *
        stabilizerProjector s) := by ring
  rw [hcancel, add_mul, one_mul, Matrix.trace_add, trace_stabilizerProjector, Finset.sum_mul,
    Matrix.trace_sum, stabilizerLin_apply, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← coe_stabilizerCoeff,
    Complex.ofReal_mul, mul_comm]

/-- Equivalence between the operator definition of $\Lambda_2$ and the expectation-coordinate
halfspace description. -/
theorem lambda2Set_iff_op_trace_nonneg {A : Qubit2Op}
    (hH : A.IsHermitian) (htr : Matrix.trace A = 1) :
    expectationVecOfOp A ∈ lambda2Set ↔
      ∀ s : StabilizerParam, 0 ≤ (Matrix.trace (A * stabilizerProjector s)).re := by
  have hA : opOfExpectationVec (expectationVecOfOp A) = A :=
    opOfExpectationVec_expectationVecOfOp hH htr
  simp only [lambda2Set, Convex.mem_polyhedron_iff, mem_lambda2Halfspaces_iff,
    forall_exists_index, forall_apply_eq_imp_iff, stabilizerHalfspace]
  refine forall_congr' fun s => ?_
  have h4 := congrArg Complex.re
    (four_mul_trace_op_mul_stabilizerProjector (expectationVecOfOp A) s)
  rw [hA] at h4
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.add_re, Complex.one_re, Complex.ofReal_re] at h4
  constructor <;> intro h <;> linarith

/-- Coordinate projection $\pi : \mathbb{R}^{15} \to \mathbb{R}^9$ onto the $9$ non-local
Pauli expectation coordinates. -/
noncomputable def piProj : ExpectationVec →ₗ[ℝ] NonLocalVec where
  toFun x a := x a.toNonZeroPauli
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
lemma piProj_apply (x : ExpectationVec) (a : NonLocalPauli) :
    piProj x a = x a.toNonZeroPauli :=
  rfl

/-- Zero-padded section $\mathbb{R}^9 \to \mathbb{R}^{15}$ right-inverse to `piProj`. -/
noncomputable def embedNonLocal : NonLocalVec →ₗ[ℝ] ExpectationVec where
  toFun y a := if h : IsNonLocalPauli a.1 then y ⟨a.1, h⟩ else 0
  map_add' y1 y2 := by
    ext a
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r y := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

@[simp]
lemma embedNonLocal_apply (y : NonLocalVec) (a : NonZeroPauli) :
    embedNonLocal y a = if h : IsNonLocalPauli a.1 then y ⟨a.1, h⟩ else 0 := rfl

@[simp]
lemma piProj_embedNonLocal (y : NonLocalVec) : piProj (embedNonLocal y) = y := by
  ext a
  rw [piProj_apply, embedNonLocal_apply]
  have ha : IsNonLocalPauli (a.toNonZeroPauli : PauliIdx) := a.2
  simp only [ha, ↓reduceDIte]
  rfl

/-- Mermin halfspace on $\mathbb{R}^9$ associated with a non-local stabilizer state. -/
noncomputable def merminHalfspace (s : {s : StabilizerParam // IsNonLocalMaxIsotropic s.I}) :
    Convex.AffineHalfspace ℝ NonLocalVec where
  lin := ∑ a : NonLocalPauli, stabilizerCoeff s.1 a.1 • LinearMap.proj a
  rhs := -1

@[simp]
lemma merminHalfspace_lin_apply (s : {s : StabilizerParam // IsNonLocalMaxIsotropic s.I})
    (y : NonLocalVec) :
    (merminHalfspace s).lin y = ∑ a : NonLocalPauli, stabilizerCoeff s.1 a.1 * y a := by
  simp [merminHalfspace, LinearMap.sum_apply]

@[simp]
lemma merminHalfspace_rhs (s : {s : StabilizerParam // IsNonLocalMaxIsotropic s.I}) :
    (merminHalfspace s).rhs = -1 := rfl

/-- Distinct non-local stabilizer parameters determine distinct Mermin halfspaces. -/
lemma merminHalfspace_injective : Function.Injective merminHalfspace := by
  intro s1 s2 h
  have hlin := congrArg Convex.AffineHalfspace.lin h
  have hnl : ∀ a : NonLocalPauli, stabilizerCoeff s1.1 a.1 = stabilizerCoeff s2.1 a.1 := by
    intro a
    have hev := DFunLike.congr_fun hlin (Pi.single a 1)
    simp only [merminHalfspace_lin_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    exact hev
  have hhalf : stabilizerHalfspace s1.1 = stabilizerHalfspace s2.1 := by
    refine Convex.AffineHalfspace.ext (LinearMap.ext fun x => ?_) rfl
    rw [stabilizerHalfspace_lin, stabilizerHalfspace_lin, stabilizerLin_apply,
      stabilizerLin_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : IsNonLocalPauli a.1
    · rw [hnl ⟨a.1, ha⟩]
    · have hnot1 : a.1 ∉ s1.1.I := fun hm => ha (s1.2.2 a.1 hm a.2)
      have hnot2 : a.1 ∉ s2.1.I := fun hm => ha (s2.2.2 a.1 hm a.2)
      simp [stabilizerCoeff, hnot1, hnot2]
  exact Subtype.ext (stabilizerHalfspace_injective hhalf)

/-- The $24$ Mermin halfspaces defining $\mathrm{MP}$. -/
noncomputable def merminHalfspaces : Finset (Convex.AffineHalfspace ℝ NonLocalVec) :=
  @Finset.image _ _ (Classical.typeDecidableEq _) merminHalfspace Finset.univ

@[simp]
lemma mem_merminHalfspaces_iff (h : Convex.AffineHalfspace ℝ NonLocalVec) :
    h ∈ merminHalfspaces ↔
      ∃ s : {s : StabilizerParam // IsNonLocalMaxIsotropic s.I}, merminHalfspace s = h := by
  rw [merminHalfspaces, @Finset.mem_image _ _ (Classical.typeDecidableEq _)]
  simp

/-- Cardinality of `merminHalfspaces` is $24$. -/
lemma merminHalfspaces_card : merminHalfspaces.card = 24 := by
  classical
  have heq : merminHalfspaces = Finset.univ.image merminHalfspace := by
    ext h; simp [mem_merminHalfspaces_iff]
  rw [heq, Finset.card_image_of_injective _ merminHalfspace_injective,
    Finset.card_univ, card_nonLocalStabilizerParam]

/-- The Mermin polytope $\mathrm{MP} \subset \mathbb{R}^9$. -/
noncomputable def merminPolytopeSet : Set NonLocalVec :=
  Convex.polyhedron merminHalfspaces

/-- Definitional expansion of `merminPolytopeSet`. -/
lemma merminPolytopeSet_def : merminPolytopeSet = Convex.polyhedron merminHalfspaces := rfl

/-- Compatibility of `merminHalfspace` linear functionals with `piProj`. -/
lemma merminHalfspace_lin_piProj (s : {s : StabilizerParam // IsNonLocalMaxIsotropic s.I})
    (x : ExpectationVec) :
    (merminHalfspace s).lin (piProj x) = stabilizerLin s.1 x := by
  rw [merminHalfspace_lin_apply, stabilizerLin_apply]
  have himg :
      (∑ a : NonLocalPauli, stabilizerCoeff s.1 a.1 * piProj x a) =
        ∑ b ∈ Finset.univ.image NonLocalPauli.toNonZeroPauli, stabilizerCoeff s.1 b.1 * x b := by
    rw [Finset.sum_image fun _ _ _ _ h => NonLocalPauli.toNonZeroPauli_injective h]
    rfl
  rw [himg]
  refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
  have hbnl : ¬ IsNonLocalPauli b.1 := fun hnl =>
    hb (Finset.mem_image.mpr ⟨⟨b.1, hnl⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
  have hnot : b.1 ∉ s.1.I := fun hm => hbnl (s.2.2 b.1 hm b.2)
  simp [stabilizerCoeff, hnot]

/-- The image of $\Lambda_2^{\mathrm{nl}}$ under $\pi$ equals the Mermin polytope $\mathrm{MP}$. -/
theorem piProj_image_lambda2NlocSet : piProj '' lambda2NlocSet = merminPolytopeSet := by
  ext y
  simp only [Set.mem_image, lambda2NlocSet, merminPolytopeSet, Convex.mem_polyhedron_iff,
    mem_lambda2NlocHalfspaces_iff, mem_merminHalfspaces_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ h ⟨s, rfl⟩
    rw [merminHalfspace_lin_piProj, merminHalfspace_rhs]
    exact hx (stabilizerHalfspace s.1) ⟨s.1, s.2, rfl⟩
  · intro hy
    refine ⟨embedNonLocal y, ?_, piProj_embedNonLocal y⟩
    rintro h ⟨s, hs, rfl⟩
    have hge := hy (merminHalfspace ⟨s, hs⟩) ⟨⟨s, hs⟩, rfl⟩
    rw [stabilizerHalfspace_rhs, stabilizerHalfspace_lin, ← merminHalfspace_lin_piProj ⟨s, hs⟩,
      piProj_embedNonLocal, ← merminHalfspace_rhs ⟨s, hs⟩]
    exact hge

/-- $\pi(\Lambda_2) \subseteq \mathrm{MP}$. -/
theorem piProj_image_lambda2Set_subset : piProj '' lambda2Set ⊆ merminPolytopeSet := by
  rw [← piProj_image_lambda2NlocSet]
  exact Set.image_mono lambda2Set_subset_lambda2NlocSet

private lemma mermin_triple_ineq {y : NonLocalVec} (hy : y ∈ merminPolytopeSet)
    {a1 a2 a3 : NonLocalPauli} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    {k : Fin 6}
    (hgen : nonLocalIsoGen k = (a1.1, a2.1))
    (hsum : a1.1 + a2.1 = a3.1)
    (hβ : pauliBeta a1.1 a2.1 = 0)
    (c1 c2 : ZMod 2) :
    -1 ≤ (-1 : ℝ) ^ c1.val * y a1 + (-1 : ℝ) ^ c2.val * y a2 +
      (-1 : ℝ) ^ (c1 + c2).val * y a3 := by
  have hmax := isMaxIsotropic_nonLocalIsoSubspace k
  have hnl := isNonLocalMaxIsotropic_nonLocalIsoSubspace k
  have hspec := mkStabilizerGamma_spec hmax c1 c2
  let s : StabilizerParam :=
    ⟨nonLocalIsoSubspace k, mkStabilizerGamma (nonLocalIsoSubspace k) c1 c2,
      hmax, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩
  have hs_nl : IsNonLocalMaxIsotropic s.I := hnl
  have hm : merminHalfspace ⟨s, hs_nl⟩ ∈ merminHalfspaces :=
    (mem_merminHalfspaces_iff _).mpr ⟨⟨s, hs_nl⟩, rfl⟩
  have hge := hy (merminHalfspace ⟨s, hs_nl⟩) hm
  rw [merminHalfspace_rhs, merminHalfspace_lin_apply] at hge
  have hg := (isoSubspaceGens_nonLocal k).trans hgen
  have hγ1 : s.γ a1.1 = c1 := by simpa [s, hg] using hspec.2.1
  have hγ2 : s.γ a2.1 = c2 := by simpa [s, hg] using hspec.2.2.1
  have hγ3 : s.γ a3.1 = c1 + c2 := by
    have h := hspec.2.2.2.1
    rw [hg, hsum, hβ, add_zero] at h
    exact h
  have hfilter :
      (Finset.univ.filter (fun p : NonLocalPauli => p.1 ∈ s.I)) = {a1, a2, a3} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, nonLocalIsoSubspace_def,
      hgen, hsum, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hp0 | hp1 | hp2 | hp3)
      · exact absurd hp0 p.2.ne_zero
      · exact Or.inl (Subtype.ext hp1)
      · exact Or.inr (Or.inl (Subtype.ext hp2))
      · exact Or.inr (Or.inr (Subtype.ext hp3))
    · rintro (rfl | rfl | rfl) <;> simp
  have hsum_eq :
      (∑ p : NonLocalPauli, stabilizerCoeff s p.1 * y p) =
        ∑ p ∈ Finset.univ.filter (fun p : NonLocalPauli => p.1 ∈ s.I),
          stabilizerCoeff s p.1 * y p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 ∈ s.I <;> simp [stabilizerCoeff, hp]
  have ha1I : a1.1 ∈ s.I := by simp [s, nonLocalIsoSubspace_def, hgen]
  have ha2I : a2.1 ∈ s.I := by simp [s, nonLocalIsoSubspace_def, hgen]
  have ha3I : a3.1 ∈ s.I := by simp [s, nonLocalIsoSubspace_def, hgen, ← hsum]
  rw [hsum_eq, hfilter, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hge
  · rw [stabilizerCoeff_of_mem ha1I, stabilizerCoeff_of_mem ha2I, stabilizerCoeff_of_mem ha3I,
      hγ1, hγ2, hγ3] at hge
    linarith
  · simp [h23]
  · simp [h12, h13]

private lemma abs_le_one_of_mermin_triple {y : NonLocalVec} (hy : y ∈ merminPolytopeSet)
    {a1 a2 a3 : NonLocalPauli} (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    {k : Fin 6}
    (hgen : nonLocalIsoGen k = (a1.1, a2.1))
    (hsum : a1.1 + a2.1 = a3.1)
    (hβ : pauliBeta a1.1 a2.1 = 0) :
    |y a1| ≤ 1 ∧ |y a2| ≤ 1 ∧ |y a3| ≤ 1 := by
  have h00 := mermin_triple_ineq hy h12 h13 h23 hgen hsum hβ 0 0
  have h01 := mermin_triple_ineq hy h12 h13 h23 hgen hsum hβ 0 1
  have h10 := mermin_triple_ineq hy h12 h13 h23 hgen hsum hβ 1 0
  have h11 := mermin_triple_ineq hy h12 h13 h23 hgen hsum hβ 1 1
  rw [CharTwo.add_self_eq_zero] at h11
  simp only [add_zero, zero_add, zmod2_val_zero, zmod2_val_one, pow_zero, pow_one]
    at h00 h01 h10 h11
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Every point $y \in \mathrm{MP}$ satisfies the non-negativity box bounds $|y_a| \le 1$
for all $a \in E^{\mathrm{nl}}$. -/
theorem abs_apply_le_one_of_mem_merminPolytopeSet {y : NonLocalVec}
    (hy : y ∈ merminPolytopeSet) (a : NonLocalPauli) :
    |y a| ≤ 1 := by
  have ht0 := abs_le_one_of_mermin_triple hy
    (a1 := pXY) (a2 := pYX) (a3 := pZZ) (k := 0)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  have ht1 := abs_le_one_of_mermin_triple hy
    (a1 := pYZ) (a2 := pZY) (a3 := pXX) (k := 1)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  have ht2 := abs_le_one_of_mermin_triple hy
    (a1 := pZX) (a2 := pXZ) (a3 := pYY) (k := 2)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  rcases nonLocalPauli_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ht1.2.2
  · exact ht0.1
  · exact ht2.2.1
  · exact ht0.2.1
  · exact ht2.2.2
  · exact ht1.1
  · exact ht2.1
  · exact ht1.2.1
  · exact ht0.2.2

/-- Zero-padding any $y \in \mathrm{MP}$ on local Pauli coordinates yields a point of
$\Lambda_2$. -/
theorem embedNonLocal_mem_lambda2Set_of_mem_merminPolytopeSet {y : NonLocalVec}
    (hy : y ∈ merminPolytopeSet) :
    embedNonLocal y ∈ lambda2Set := by
  rw [lambda2Set_eq_inter]
  refine ⟨?_, ?_⟩
  · rw [lambda2LocSet, Convex.mem_polyhedron_iff]
    intro h hh
    obtain ⟨s, hs, rfl⟩ := (mem_lambda2LocHalfspaces_iff h).mp hh
    obtain ⟨i, j, hI⟩ := (mem_localMaxIsotropicFinset_iff s.I).mp
      ((isLocalMaxIsotropic_iff_mem s.I).mp hs)
    rw [stabilizerHalfspace_rhs, stabilizerHalfspace_lin, stabilizerLin_apply]
    have hj_coe : ((jointNonLocal i j).toNonZeroPauli : PauliIdx) =
        (aliceLocalPauli i).1 + (bobLocalPauli j).1 := by simp
    have hsingle :
        (∑ a : NonZeroPauli, stabilizerCoeff s a.1 * embedNonLocal y a) =
          stabilizerCoeff s (jointNonLocal i j).1 * y (jointNonLocal i j) := by
      rw [Finset.sum_eq_single (jointNonLocal i j).toNonZeroPauli]
      · rw [embedNonLocal_apply]
        have hnl : IsNonLocalPauli ((jointNonLocal i j).toNonZeroPauli : PauliIdx) :=
          (jointNonLocal i j).2
        simp only [hnl, ↓reduceDIte]
        rfl
      · intro b _ hb
        by_cases hbnl : IsNonLocalPauli b.1
        · by_cases hbI : b.1 ∈ s.I
          · exfalso
            rw [← hI, localIsoSubspace_def] at hbI
            simp only [Finset.mem_insert, Finset.mem_singleton] at hbI
            rcases hbI with hb0 | hbA | hbB | hbAB
            · exact b.2 hb0
            · exact not_isNonLocalPauli_of_isLocalPauli
                (hbA ▸ isLocalPauli_aliceLocalPauli i) hbnl
            · exact not_isNonLocalPauli_of_isLocalPauli
                (hbB ▸ isLocalPauli_bobLocalPauli j) hbnl
            · exact hb (Subtype.ext (hbAB.trans hj_coe.symm))
          · simp [stabilizerCoeff, hbI]
        · simp only [embedNonLocal_apply, hbnl, ↓reduceDIte, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsingle]
    have hmemI : (jointNonLocal i j).1 ∈ s.I := by
      have hj1 : (jointNonLocal i j).1 = (aliceLocalPauli i).1 + (bobLocalPauli j).1 := hj_coe
      rw [← hI, localIsoSubspace_def, hj1]
      simp
    rw [stabilizerCoeff_of_mem hmemI]
    have habs := abs_le.mp (abs_apply_le_one_of_mem_merminPolytopeSet hy (jointNonLocal i j))
    rcases zmod2_cases (s.γ (jointNonLocal i j).1) with hγ | hγ <;>
      rw [hγ] <;> simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one] <;> linarith
  · rw [lambda2NlocSet, Convex.mem_polyhedron_iff]
    intro h hh
    obtain ⟨s, hs, rfl⟩ := (mem_lambda2NlocHalfspaces_iff h).mp hh
    have hm : merminHalfspace ⟨s, hs⟩ ∈ merminHalfspaces :=
      (mem_merminHalfspaces_iff _).mpr ⟨⟨s, hs⟩, rfl⟩
    have hge := hy (merminHalfspace ⟨s, hs⟩) hm
    rw [stabilizerHalfspace_rhs, stabilizerHalfspace_lin, ← merminHalfspace_lin_piProj ⟨s, hs⟩,
      piProj_embedNonLocal, ← merminHalfspace_rhs ⟨s, hs⟩]
    exact hge

/-- The projection of $\Lambda_2$ onto the non-local Pauli coordinates equals the Mermin polytope:
$\pi(\Lambda_2) = \mathrm{MP}$. -/
theorem piProj_image_lambda2Set : piProj '' lambda2Set = merminPolytopeSet := by
  refine Set.Subset.antisymm piProj_image_lambda2Set_subset ?_
  intro y hy
  exact ⟨embedNonLocal y, embedNonLocal_mem_lambda2Set_of_mem_merminPolytopeSet hy,
    piProj_embedNonLocal y⟩

end Papers.arxiv_2312_10734
