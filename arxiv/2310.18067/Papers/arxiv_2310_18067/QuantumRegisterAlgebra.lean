module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Eryganov, Jaroslav Hrdina, Aleš
   Návrat, "Quantization of Two- and Three-player Cooperative Games Based on QRA",
   arXiv:2310.18067, https://arxiv.org/abs/2310.18067. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.CliffordAlgebra.Complexification
public import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Quantum Register Algebra, Witt Basis, and Spinor Isomorphism

This module formalizes the Quantum Register Algebra $\mathrm{QRA}(n)$ and its Jordan–Wigner spinor
and Born-rule representation from `arXiv:2310.18067v1` (`article.tex`, Section 4.1 and Section 6)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_18067.GeomAlg2n`, `Papers.arxiv_2310_18067.GeomAlgExt`,
  `Papers.arxiv_2310_18067.geomIota`, `Papers.arxiv_2310_18067.QRA`,
  `Papers.arxiv_2310_18067.qraGen`, `Papers.arxiv_2310_18067.qraToGeomAlgExt`: Euclidean
  geometric algebras $\mathbb{G}_{2n}$ and $\mathbb{G}_{2n+2}$, the bivector imaginary unit
  $\iota = r_1 r_2$, the complexified Clifford algebra $\mathrm{QRA}(n)$, its generators
  $e_1, \dots, e_{2n}$, and its real-algebra realization inside $\mathbb{G}_{2n+2}$.
* `Papers.arxiv_2310_18067.qraConj`, `Papers.arxiv_2310_18067.qraToGeomAlgExt_qraConj`: QRA
  Hermitian conjugation $(\cdot)^\dagger$ and its intertwining with Clifford reversal.
* `Papers.arxiv_2310_18067.wittF`, `Papers.arxiv_2310_18067.wittFDag`,
  `Papers.arxiv_2310_18067.qraOccZero`, `Papers.arxiv_2310_18067.qraOccOne`: Witt basis
  elements $f_i, f_i^\dagger$, canonical anticommutation relations, and single-qubit occupation
  projectors.
* `Papers.arxiv_2310_18067.qraVac`, `Papers.arxiv_2310_18067.qraKet`,
  `Papers.arxiv_2310_18067.qraBra`: Vacuum projector $I = f_1 f_1^\dagger \cdots f_n f_n^\dagger$
  and computational basis ket/bra elements in $\mathrm{QRA}(n)$, including the 3-qubit dictionary.
* `Papers.arxiv_2310_18067.fermionCreate`, `Papers.arxiv_2310_18067.fermionAnnihilate`,
  `Papers.arxiv_2310_18067.qraEndAlgEquiv`, `Papers.arxiv_2310_18067.qraStateEmbed`:
  Jordan–Wigner fermionic ladder operators, the $*$-algebra isomorphism
  $\mathrm{QRA}(n) \simeq_{\mathbb{C}} \mathrm{End}_{\mathbb{C}}(\mathrm{QubitSpace}\,n)$, and the
  minimal-left-ideal state embedding.
* `Papers.arxiv_2310_18067.qraBladeBasis`, `Papers.arxiv_2310_18067.qraBladeNormSq`,
  `Papers.arxiv_2310_18067.qraBladeNorm`, `Papers.arxiv_2310_18067.qra_born_rule`: Orthonormal
  Clifford blade basis, Euclidean multivector blade norm, and GAALOP Born-rule measurement identity.

## Source correspondence

* `arXiv:2310.18067v1`, `article.tex`, Section 4.1 (Quantum Register Algebra, Witt basis rules,
  Dirac ket/bra identification, and 3-qubit basis dictionary).
* `arXiv:2310.18067v1`, `article.tex`, Section 6 (GAALOP multivector `abs` Born-rule measurement
  identities for 2- and 3-qubit cooperative games).

## Formalization notes

* In `arXiv:2310.18067v1`, `article.tex`, Section 4.1, the illustrative display for
  $\langle 111| = |111\rangle^\dagger$ writes $(f_1^\dagger f_2^\dagger f_3^\dagger)^\dagger I =
  f_3 f_2 f_1 I$ without reversing the outer product with $I$; under the anti-automorphism rule
  $(ab)^\dagger = b^\dagger a^\dagger$ and the general bra convention $I (f_n)^{a_n} \cdots
  (f_1)^{a_1}$ (also used in the Section 6 GAALOP scripts), $|111\rangle^\dagger = I f_3 f_2 f_1
  \ne 0$ whereas $f_3 f_2 f_1 I = 0$ (`qraBra_three_111_reversal_comparison`).
-/

public section

open scoped InnerProductSpace TensorProduct ComplexConjugate

namespace Papers.arxiv_2310_18067

/-! ### Section 4.1.1: Euclidean Geometric Algebras and $\mathrm{QRA}(n)$ -/

private lemma unitSumSquares_apply {m : ℕ} (x : Fin m → ℝ) :
    QuadraticMap.weightedSumSquares ℝ (fun _ : Fin m ↦ (1 : ℝ)) x = ∑ j, x j ^ 2 := by
  simp [QuadraticMap.weightedSumSquares_apply, sq]
private lemma unitSumSquares_single {m : ℕ} (k : Fin m) (r : ℝ) :
    QuadraticMap.weightedSumSquares ℝ (fun _ : Fin m ↦ (1 : ℝ)) (Pi.single k r) = r ^ 2 := by
  rw [unitSumSquares_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · simp
private lemma unitSumSquares_isOrtho {m : ℕ} {j k : Fin m} (h : j ≠ k) (r s : ℝ) :
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin m ↦ (1 : ℝ))).IsOrtho
      (Pi.single j r) (Pi.single k s) := by
  rw [QuadraticMap.isOrtho_def, unitSumSquares_apply, unitSumSquares_apply, unitSumSquares_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlj : l = j
  · subst hlj; simp [Pi.single_eq_of_ne h]
  · by_cases hlk : l = k; · subst hlk; simp [Pi.single_eq_of_ne h.symm]
    · simp [Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hlk]

/-- The standard Euclidean quadratic form $\sum_{j=0}^{2n-1} x_j^2$ on $\mathbb{R}^{2n}$. -/
noncomputable def qraQuadForm (n : ℕ) : QuadraticForm ℝ (Fin (2 * n) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (2 * n) ↦ (1 : ℝ))
/-- Evaluating `qraQuadForm n` on $x \in \mathbb{R}^{2n}$ yields $\sum_j x_j^2$. -/
theorem qraQuadForm_apply (n : ℕ) (x : Fin (2 * n) → ℝ) : qraQuadForm n x = ∑ j, x j ^ 2 :=
  unitSumSquares_apply x
/-- Evaluating `qraQuadForm n` on a scaled coordinate vector `Pi.single k r` gives $r^2$. -/
@[simp] theorem qraQuadForm_single (n : ℕ) (k : Fin (2 * n)) (r : ℝ) :
    qraQuadForm n (Pi.single k r) = r ^ 2 := unitSumSquares_single k r
/-- Distinct standard coordinate vectors in $\mathbb{R}^{2n}$ are orthogonal for `qraQuadForm n`. -/
theorem qraQuadForm_isOrtho {n : ℕ} {j k : Fin (2 * n)} (h : j ≠ k) (r s : ℝ) :
    (qraQuadForm n).IsOrtho (Pi.single j r) (Pi.single k s) := unitSumSquares_isOrtho h r s
/-- The real Euclidean geometric algebra $\mathbb{G}_{2n} = C\ell(\mathbb{R}^{2n}, Q_{2n})$. -/
abbrev GeomAlg2n (n : ℕ) : Type := CliffordAlgebra (qraQuadForm n)

/-- The standard Euclidean quadratic form $\sum_{j=0}^{2n+1} x_j^2$ on $\mathbb{R}^{2n+2}$. -/
noncomputable def geomAlgExtQuadForm (n : ℕ) : QuadraticForm ℝ (Fin (2 * n + 2) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (2 * n + 2) ↦ (1 : ℝ))
/-- Evaluating `geomAlgExtQuadForm n` on $x \in \mathbb{R}^{2n+2}$ yields $\sum_j x_j^2$. -/
theorem geomAlgExtQuadForm_apply (n : ℕ) (x : Fin (2 * n + 2) → ℝ) :
    geomAlgExtQuadForm n x = ∑ j, x j ^ 2 := unitSumSquares_apply x
/-- Evaluating `geomAlgExtQuadForm n` on `Pi.single k r` gives $r^2$. -/
@[simp] theorem geomAlgExtQuadForm_single (n : ℕ) (k : Fin (2 * n + 2)) (r : ℝ) :
    geomAlgExtQuadForm n (Pi.single k r) = r ^ 2 := unitSumSquares_single k r
/-- Distinct coordinate vectors in $\mathbb{R}^{2n+2}$ are orthogonal for `geomAlgExtQuadForm n`. -/
theorem geomAlgExtQuadForm_isOrtho {n : ℕ} {j k : Fin (2 * n + 2)} (h : j ≠ k) (r s : ℝ) :
    (geomAlgExtQuadForm n).IsOrtho (Pi.single j r) (Pi.single k s) := unitSumSquares_isOrtho h r s
/-- The ambient Euclidean geometric algebra
$\mathbb{G}_{2n+2} = C\ell(\mathbb{R}^{2n+2}, Q_{2n+2})$ generated by
$e_1, \dots, e_{2n}, r_1, r_2$. -/
abbrev GeomAlgExt (n : ℕ) : Type := CliffordAlgebra (geomAlgExtQuadForm n)

private lemma geomExt_ι_sq (n : ℕ) (k : Fin (2 * n + 2)) :
    CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single k 1) *
      CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single k 1) = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, geomAlgExtQuadForm_single, one_pow, map_one]
private lemma geomExt_ι_anticomm {n : ℕ} {j k : Fin (2 * n + 2)} (h : j ≠ k) :
    CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single j 1) *
        CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single k 1) =
      -(CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single k 1) *
          CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single j 1)) := by
  have hcomm := CliffordAlgebra.ι_mul_ι_comm (Q := geomAlgExtQuadForm n)
    (Pi.single j (1 : ℝ)) (Pi.single k (1 : ℝ))
  rw [(geomAlgExtQuadForm_isOrtho h 1 1).polar_eq_zero, map_zero, zero_sub] at hcomm
  exact hcomm

/-- The bivector imaginary unit $\iota = r_1 r_2 \in \mathbb{G}_{2n+2}$ formed by the last two
orthonormal Euclidean generators $r_1 = e_{2n+1}$ and $r_2 = e_{2n+2}$. -/
noncomputable def geomIota (n : ℕ) : GeomAlgExt n :=
  CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single ⟨2 * n, by omega⟩ 1) *
    CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single ⟨2 * n + 1, by omega⟩ 1)
/-- The bivector $\iota = r_1 r_2 \in \mathbb{G}_{2n+2}$ squares to $-1$. -/
@[simp] theorem geomIota_sq (n : ℕ) : geomIota n * geomIota n = -1 := by
  have hr : (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)) ≠ ⟨2 * n, by omega⟩ := fun h ↦
    absurd (congrArg Fin.val h) (by dsimp; omega)
  let r1 := CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single ⟨2 * n, by omega⟩ 1)
  let r2 := CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single ⟨2 * n + 1, by omega⟩ 1)
  change (r1 * r2) * (r1 * r2) = -1
  rw [mul_assoc r1 r2, ← mul_assoc r2 r1 r2, geomExt_ι_anticomm hr, neg_mul, mul_neg,
    ← mul_assoc r1 (r1 * r2) r2, ← mul_assoc r1 r1 r2, geomExt_ι_sq, one_mul, geomExt_ι_sq]
/-- Clifford reversal negates the bivector imaginary unit $\iota = r_1 r_2$. -/
@[simp] theorem reverse_geomIota (n : ℕ) : CliffordAlgebra.reverse (geomIota n) = -geomIota n := by
  have hr : (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)) ≠ ⟨2 * n, by omega⟩ := fun h ↦
    absurd (congrArg Fin.val h) (by dsimp; omega)
  dsimp [geomIota]
  rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι]
  exact geomExt_ι_anticomm hr
/-- The bivector $\iota = r_1 r_2$ commutes with each of the first $2n$ Euclidean basis generators
$e_1, \dots, e_{2n}$ of $\mathbb{G}_{2n+2}$. -/
theorem geomIota_comm_basis (n : ℕ) (k : Fin (2 * n)) :
    geomIota n * CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single ⟨k.1, by omega⟩ 1) =
      CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single ⟨k.1, by omega⟩ 1) * geomIota n := by
  have h1 : (⟨2 * n, by omega⟩ : Fin (2 * n + 2)) ≠ ⟨k.1, by omega⟩ := fun h ↦
    absurd (congrArg Fin.val h) (by dsimp; omega)
  have h2 : (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)) ≠ ⟨k.1, by omega⟩ := fun h ↦
    absurd (congrArg Fin.val h) (by dsimp; omega)
  dsimp [geomIota]
  rw [mul_assoc, geomExt_ι_anticomm h2, mul_neg, ← mul_assoc, geomExt_ι_anticomm h1, neg_mul,
    neg_neg, mul_assoc]

/-- The Quantum Register Algebra $\mathrm{QRA}(n) = C\ell_{\mathbb{C}}(\mathbb{C}^{2n}, Q_{2n})$,
the complexified Clifford algebra of $(\mathbb{R}^{2n}, Q_{2n})$. -/
abbrev QRA (n : ℕ) : Type := CliffordAlgebra ((qraQuadForm n).baseChange ℂ)
/-- The $k$-th Euclidean basis generator $e_k \in \mathrm{QRA}(n)$ ($k \in \mathrm{Fin}(2n)$). -/
noncomputable def qraGen (n : ℕ) (k : Fin (2 * n)) : QRA n :=
  CliffordAlgebra.ι ((qraQuadForm n).baseChange ℂ) (1 ⊗ₜ[ℝ] Pi.single k (1 : ℝ))

private lemma qraGen_eq_ofBaseChangeAux (n : ℕ) (k : Fin (2 * n)) :
    qraGen n k = CliffordAlgebra.ofBaseChangeAux ℂ (qraQuadForm n)
      (CliffordAlgebra.ι (qraQuadForm n) (Pi.single k 1)) := by
  rw [qraGen, CliffordAlgebra.ofBaseChangeAux_ι]

/-- Each Euclidean generator $e_k \in \mathrm{QRA}(n)$ squares to $1$. -/
@[simp] theorem qraGen_sq (n : ℕ) (k : Fin (2 * n)) : qraGen n k * qraGen n k = 1 := by
  rw [qraGen_eq_ofBaseChangeAux, ← map_mul, CliffordAlgebra.ι_sq_scalar, qraQuadForm_single,
    one_pow, map_one, map_one]
/-- Distinct Euclidean generators $e_j, e_k \in \mathrm{QRA}(n)$ anticommute. -/
theorem qraGen_mul_anticomm {n : ℕ} {j k : Fin (2 * n)} (h : j ≠ k) :
    qraGen n j * qraGen n k = -(qraGen n k * qraGen n j) := by
  rw [qraGen_eq_ofBaseChangeAux, qraGen_eq_ofBaseChangeAux,
    ← map_mul (CliffordAlgebra.ofBaseChangeAux ℂ (qraQuadForm n)),
    ← map_mul (CliffordAlgebra.ofBaseChangeAux ℂ (qraQuadForm n)),
    ← map_neg (CliffordAlgebra.ofBaseChangeAux ℂ (qraQuadForm n))]
  congr 1
  have hcomm := CliffordAlgebra.ι_mul_ι_comm (Q := qraQuadForm n)
    (Pi.single j (1 : ℝ)) (Pi.single k (1 : ℝ))
  rw [(qraQuadForm_isOrtho h 1 1).polar_eq_zero, map_zero, zero_sub] at hcomm
  exact hcomm

private def embedVec2n (n : ℕ) : (Fin (2 * n) → ℝ) →ₗ[ℝ] (Fin (2 * n + 2) → ℝ) where
  toFun v := ∑ k : Fin (2 * n), v k • Pi.single (Fin.castAdd 2 k) (1 : ℝ)
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, mul_smul]
private lemma embedVec2n_single (n : ℕ) (k : Fin (2 * n)) :
    embedVec2n n (Pi.single k 1) = Pi.single ⟨k.1, by omega⟩ 1 := by
  simp only [embedVec2n, LinearMap.coe_mk, AddHom.coe_mk]; rw [Finset.sum_eq_single k]
  · simp; rfl
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · simp
private lemma embedVec2n_isometry (n : ℕ) (v : Fin (2 * n) → ℝ) :
    geomAlgExtQuadForm n (embedVec2n n v) = qraQuadForm n v := by
  rw [geomAlgExtQuadForm_apply, qraQuadForm_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : embedVec2n n v (Fin.last (2 * n + 1)) = 0 := by
    simp only [embedVec2n, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]; simp
  have h2 : embedVec2n n v (Fin.last (2 * n)).castSucc = 0 := by
    simp only [embedVec2n, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]; simp
  rw [h1, h2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : embedVec2n n v k.castSucc.castSucc = v k := by
    simp only [embedVec2n, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · have heq : (k.castSucc.castSucc : Fin (2 * n + 2)) = Fin.castAdd 2 k := rfl
      rw [heq, Pi.single_eq_same, mul_one]
    · intro j _ hjk
      have hne : (k.castSucc.castSucc : Fin (2 * n + 2)) ≠ Fin.castAdd 2 j := fun h ↦
        hjk (Fin.ext (congrArg Fin.val h).symm)
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · simp
  rw [hk]
private noncomputable def geomAlg2nToExt (n : ℕ) : GeomAlg2n n →ₐ[ℝ] GeomAlgExt n :=
  CliffordAlgebra.map { toLinearMap := embedVec2n n, map_app' := embedVec2n_isometry n }
private noncomputable def complexToGeomAlgExt (n : ℕ) : ℂ →ₐ[ℝ] GeomAlgExt n where
  toFun z := algebraMap ℝ (GeomAlgExt n) z.re + z.im • geomIota n
  map_one' := by simp
  map_mul' z w := by
    simp only [Complex.mul_re, Complex.mul_im, Algebra.algebraMap_eq_smul_one, add_mul, mul_add,
      smul_mul_smul_comm, one_mul, mul_one, geomIota_sq, smul_neg, sub_smul, add_smul]; abel
  map_zero' := by simp
  map_add' z w := by simp only [Complex.add_re, Complex.add_im, map_add, add_smul]; abel
  commutes' r := by simp
private lemma commute_complexToGeomAlgExt_geomAlg2nToExt (n : ℕ) (z : ℂ) (x : GeomAlg2n n) :
    Commute (complexToGeomAlgExt n z) (geomAlg2nToExt n x) := by
  have hiota : Commute (geomIota n) (geomAlg2nToExt n x) := by
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      simpa [geomAlg2nToExt] using Algebra.commute_algebraMap_right r (geomIota n)
    | ι v =>
      rw [geomAlg2nToExt, CliffordAlgebra.map_apply_ι]
      change Commute (geomIota n) (CliffordAlgebra.ι (geomAlgExtQuadForm n) (embedVec2n n v))
      simp only [embedVec2n, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      exact Commute.sum_right _ _ _ fun k _ ↦
        (show Commute (geomIota n)
          (CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single (Fin.castAdd 2 k) 1)) from
          geomIota_comm_basis n k).smul_right (v k)
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
  exact (Algebra.commute_algebraMap_left z.re (geomAlg2nToExt n x)).add_left
    (hiota.smul_left z.im)

/-- The canonical real-algebra homomorphism $\mathrm{QRA}(n) \to_{\mathbb{R}} \mathbb{G}_{2n+2}$
realizing $\tilde{\mathbb{C}} = \{a + b\iota \mid a, b \in \mathbb{R}, \iota = r_1 r_2\}$ and
$e_1, \dots, e_{2n}$ inside $\mathbb{G}_{2n+2}$. -/
noncomputable def qraToGeomAlgExt (n : ℕ) : QRA n →ₐ[ℝ] GeomAlgExt n :=
  (Algebra.TensorProduct.lift (complexToGeomAlgExt n) (geomAlg2nToExt n)
    (commute_complexToGeomAlgExt_geomAlg2nToExt n)).comp
    ((CliffordAlgebra.toBaseChange ℂ (qraQuadForm n)).restrictScalars ℝ)
/-- Under `qraToGeomAlgExt n`, a complex scalar $z = a + bi$ maps to $a \cdot 1 + b \cdot \iota$. -/
theorem qraToGeomAlgExt_algebraMap (n : ℕ) (z : ℂ) :
    qraToGeomAlgExt n (algebraMap ℂ (QRA n) z) =
      algebraMap ℝ (GeomAlgExt n) z.re + z.im • geomIota n := by
  simp [qraToGeomAlgExt, Algebra.TensorProduct.algebraMap_apply, complexToGeomAlgExt]
/-- `qraToGeomAlgExt n` maps $i \in \mathbb{C}$ to $\iota = r_1 r_2 \in \mathbb{G}_{2n+2}$. -/
@[simp] theorem qraToGeomAlgExt_I (n : ℕ) :
    qraToGeomAlgExt n (algebraMap ℂ (QRA n) Complex.I) = geomIota n := by
  simp [qraToGeomAlgExt_algebraMap]
/-- Under `qraToGeomAlgExt n`, $e_k \in \mathrm{QRA}(n)$ maps to the $k$-th generator of
$\mathbb{G}_{2n+2}$. -/
@[simp] theorem qraToGeomAlgExt_qraGen (n : ℕ) (k : Fin (2 * n)) :
    qraToGeomAlgExt n (qraGen n k) =
      CliffordAlgebra.ι (geomAlgExtQuadForm n) (Pi.single ⟨k.1, by omega⟩ 1) := by
  simp only [qraToGeomAlgExt, qraGen, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    CliffordAlgebra.toBaseChange_ι, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    geomAlg2nToExt, CliffordAlgebra.map_apply_ι]
  exact congrArg (CliffordAlgebra.ι (geomAlgExtQuadForm n)) (embedVec2n_single n k)

/-! ### Section 4.1.2: QRA Hermitian Conjugation $(\cdot)^\dagger$ -/

/-- QRA Hermitian conjugation $x^\dagger$ on $\mathrm{QRA}(n)$, defined as the composition of
Clifford reversal with coefficientwise complex conjugation, forming the unique conjugate-linear
anti-automorphism extending the identity on the real Euclidean generators $e_1, \dots, e_{2n}$. -/
noncomputable def qraConj (n : ℕ) (x : QRA n) : QRA n :=
  CliffordAlgebra.complexConj (qraQuadForm n) (CliffordAlgebra.reverse x)
/-- Definitional unfolding of `qraConj`. -/
theorem qraConj_def (n : ℕ) (x : QRA n) :
    qraConj n x = CliffordAlgebra.complexConj (qraQuadForm n) (CliffordAlgebra.reverse x) := by rfl
/-- QRA conjugation maps $0$ to $0$. -/
@[simp] theorem qraConj_zero (n : ℕ) : qraConj n 0 = 0 := by simp [qraConj_def]
/-- QRA conjugation maps $1$ to $1$. -/
@[simp] theorem qraConj_one (n : ℕ) : qraConj n 1 = 1 := by simp [qraConj_def]
/-- QRA conjugation distributes over addition. -/
@[simp] theorem qraConj_add (n : ℕ) (x y : QRA n) :
    qraConj n (x + y) = qraConj n x + qraConj n y := by simp [qraConj_def]
/-- QRA conjugation commutes with negation. -/
@[simp] theorem qraConj_neg (n : ℕ) (x : QRA n) : qraConj n (-x) = -qraConj n x := by
  simp [qraConj_def]
/-- QRA conjugation distributes over subtraction. -/
@[simp] theorem qraConj_sub (n : ℕ) (x y : QRA n) :
    qraConj n (x - y) = qraConj n x - qraConj n y := by simp [qraConj_def]
/-- QRA conjugation is conjugate-linear: $(z \cdot x)^\dagger = \bar{z} \cdot x^\dagger$. -/
@[simp] theorem qraConj_smul (n : ℕ) (z : ℂ) (x : QRA n) :
    qraConj n (z • x) = starRingEnd ℂ z • qraConj n x := by simp [qraConj_def]
/-- QRA conjugation acts on embedded complex scalars by complex conjugation. -/
@[simp] theorem qraConj_algebraMap (n : ℕ) (z : ℂ) :
    qraConj n (algebraMap ℂ (QRA n) z) = algebraMap ℂ (QRA n) (starRingEnd ℂ z) := by
  simp [qraConj_def]
/-- QRA conjugation reverses multiplication: $(xy)^\dagger = y^\dagger x^\dagger$. -/
@[simp] theorem qraConj_mul (n : ℕ) (x y : QRA n) :
    qraConj n (x * y) = qraConj n y * qraConj n x := by simp [qraConj_def]
/-- QRA conjugation is an involution: $(x^\dagger)^\dagger = x$. -/
@[simp] theorem qraConj_qraConj (n : ℕ) (x : QRA n) : qraConj n (qraConj n x) = x := by
  rw [qraConj_def, qraConj_def, CliffordAlgebra.complexConj_reverse,
    CliffordAlgebra.complexConj_complexConj, CliffordAlgebra.reverse_reverse]
/-- QRA conjugation fixes every Euclidean basis generator: $e_k^\dagger = e_k$. -/
@[simp] theorem qraConj_qraGen (n : ℕ) (k : Fin (2 * n)) : qraConj n (qraGen n k) = qraGen n k := by
  simp [qraConj_def, qraGen]

/-- Under the real realization `qraToGeomAlgExt n` into $\mathbb{G}_{2n+2}$, QRA Hermitian
conjugation $x^\dagger$ corresponds to Clifford reversal. -/
theorem qraToGeomAlgExt_qraConj (n : ℕ) (x : QRA n) :
    qraToGeomAlgExt n (qraConj n x) = CliffordAlgebra.reverse (qraToGeomAlgExt n x) := by
  have halg (z : ℂ) :
      qraToGeomAlgExt n (qraConj n (algebraMap ℂ (QRA n) z)) =
        CliffordAlgebra.reverse (qraToGeomAlgExt n (algebraMap ℂ (QRA n) z)) := by
    rw [qraConj_algebraMap, qraToGeomAlgExt_algebraMap, qraToGeomAlgExt_algebraMap]
    simp [CliffordAlgebra.reverse.commutes]
  have hvec (v : Fin (2 * n) → ℝ) :
      qraToGeomAlgExt n (qraConj n (CliffordAlgebra.ofBaseChangeAux ℂ (qraQuadForm n)
          (CliffordAlgebra.ι (qraQuadForm n) v))) =
        CliffordAlgebra.reverse (qraToGeomAlgExt n
          (CliffordAlgebra.ofBaseChangeAux ℂ (qraQuadForm n)
            (CliffordAlgebra.ι (qraQuadForm n) v))) := by
    have hv : qraConj n (CliffordAlgebra.ofBaseChangeAux ℂ (qraQuadForm n)
        (CliffordAlgebra.ι (qraQuadForm n) v)) =
        CliffordAlgebra.ofBaseChangeAux ℂ (qraQuadForm n)
          (CliffordAlgebra.ι (qraQuadForm n) v) := by
      rw [qraConj_def, ← CliffordAlgebra.ofBaseChangeAux_reverse, CliffordAlgebra.reverse_ι,
        CliffordAlgebra.complexConj_ofBaseChangeAux]
    rw [hv]; simp [qraToGeomAlgExt, geomAlg2nToExt]
  induction x using CliffordAlgebra.induction with
  | algebraMap z => exact halg z
  | ι w =>
    induction w using TensorProduct.inductionOn with
    | tmul z v =>
      rw [CliffordAlgebra.ι_baseChange_tmul_eq_smul_ofBaseChangeAux, Algebra.smul_def,
        qraConj_mul, map_mul, map_mul, CliffordAlgebra.reverse.map_mul, halg, hvec]
    | add u v hu hv => simp only [map_add, qraConj_add, hu, hv]
  | mul a b ha hb => rw [qraConj_mul, map_mul, map_mul, CliffordAlgebra.reverse.map_mul, ha, hb]
  | add a b ha hb => rw [qraConj_add, map_add, map_add, map_add, ha, hb]

/-! ### Section 4.1.3: Witt Basis $f_i, f_i^\dagger$ and Canonical Anticommutation Relations -/

/-- The $i$-th Witt basis annihilation element
$f_i = \frac{1}{2}(e_i + \iota e_{i+n}) \in \mathrm{QRA}(n)$ for $i \in \mathrm{Fin}\,n$. -/
noncomputable def wittF (n : ℕ) (i : Fin n) : QRA n :=
  ((1 / 2 : ℂ)) • (qraGen n ⟨i.1, by omega⟩ + Complex.I • qraGen n ⟨i.1 + n, by omega⟩)
/-- The $i$-th Witt basis creation element
$f_i^\dagger = \frac{1}{2}(e_i - \iota e_{i+n}) \in \mathrm{QRA}(n)$ for $i \in \mathrm{Fin}\,n$. -/
noncomputable def wittFDag (n : ℕ) (i : Fin n) : QRA n :=
  ((1 / 2 : ℂ)) • (qraGen n ⟨i.1, by omega⟩ - Complex.I • qraGen n ⟨i.1 + n, by omega⟩)
/-- QRA Hermitian conjugation sends $f_i$ to $f_i^\dagger$. -/
@[simp] theorem qraConj_wittF (n : ℕ) (i : Fin n) : qraConj n (wittF n i) = wittFDag n i := by
  simp [wittF, wittFDag, sub_eq_add_neg, map_ofNat]
/-- QRA Hermitian conjugation sends $f_i^\dagger$ to $f_i$. -/
@[simp] theorem qraConj_wittFDag (n : ℕ) (i : Fin n) : qraConj n (wittFDag n i) = wittF n i := by
  rw [← qraConj_wittF, qraConj_qraConj]

private lemma witt_pair_identities {A : Type*} [Ring A] [Algebra ℂ A] (a b : A)
    (ha : a * a = 1) (hb : b * b = 1) (hab : b * a = -(a * b)) :
    ((1 / 2 : ℂ) • (a + Complex.I • b)) * ((1 / 2 : ℂ) • (a + Complex.I • b)) = 0 ∧
      ((1 / 2 : ℂ) • (a + Complex.I • b)) * ((1 / 2 : ℂ) • (a - Complex.I • b)) +
        ((1 / 2 : ℂ) • (a - Complex.I • b)) * ((1 / 2 : ℂ) • (a + Complex.I • b)) = 1 := by
  have h1 : (a + Complex.I • b) * (a + Complex.I • b) = 0 := by
    rw [add_mul, mul_add, mul_add, ha, mul_smul_comm, smul_mul_assoc, hab, smul_neg,
      smul_mul_smul_comm, Complex.I_mul_I, hb, neg_one_smul]; abel
  have h2 : (a + Complex.I • b) * (a - Complex.I • b) +
      (a - Complex.I • b) * (a + Complex.I • b) = (4 : ℂ) • (1 : A) := by
    rw [sub_eq_add_neg, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
    simp only [neg_mul, mul_neg, neg_neg, ha, mul_smul_comm, smul_mul_assoc, hab, smul_neg,
      smul_smul, Complex.I_mul_I, hb, neg_one_smul]
    trans (1 : A) + 1 + 1 + 1
    · abel
    · rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]; simp [add_smul]
  refine ⟨by rw [smul_mul_smul_comm, h1, smul_zero], ?_⟩
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, h2, smul_smul]; norm_num
private lemma linear_comb_anticomm {A : Type*} [Ring A] [Algebra ℂ A]
    (a1 b1 a2 b2 : A) (c1 d1 c2 d2 : ℂ)
    (h1 : a1 * a2 = -(a2 * a1)) (h2 : a1 * b2 = -(b2 * a1))
    (h3 : b1 * a2 = -(a2 * b1)) (h4 : b1 * b2 = -(b2 * b1)) :
    (c1 • a1 + d1 • b1) * (c2 • a2 + d2 • b2) =
      -((c2 • a2 + d2 • b2) * (c1 • a1 + d1 • b1)) := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, h1, h2, h3, h4, smul_neg]
  rw [mul_comm c1 c2, mul_comm c1 d2, mul_comm d1 c2, mul_comm d1 d2]; abel
private lemma qraGen_pair_anticomm (n : ℕ) (i : Fin n) :
    qraGen n ⟨i.1 + n, by omega⟩ * qraGen n ⟨i.1, by omega⟩ =
      -(qraGen n ⟨i.1, by omega⟩ * qraGen n ⟨i.1 + n, by omega⟩) :=
  qraGen_mul_anticomm (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)

/-- Witt nilpotency identity $f_i^2 = 0$. -/
@[simp] theorem wittF_sq (n : ℕ) (i : Fin n) : wittF n i * wittF n i = 0 :=
  (witt_pair_identities (qraGen n ⟨i.1, by omega⟩) (qraGen n ⟨i.1 + n, by omega⟩)
    (qraGen_sq n _) (qraGen_sq n _) (qraGen_pair_anticomm n i)).1
/-- Conjugate Witt nilpotency identity $(f_i^\dagger)^2 = 0$. -/
@[simp] theorem wittFDag_sq (n : ℕ) (i : Fin n) : wittFDag n i * wittFDag n i = 0 := by
  rw [← qraConj_wittF, ← qraConj_mul, wittF_sq, qraConj_zero]
/-- Distinct Witt annihilation elements anticommute: $f_i f_j = -f_j f_i$ for $i \ne j$. -/
theorem wittF_mul_anticomm {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    wittF n i * wittF n j = -(wittF n j * wittF n i) := by
  have hij : i.1 ≠ j.1 := Fin.val_ne_of_ne h
  have key := linear_comb_anticomm
    (qraGen n ⟨i.1, by omega⟩) (qraGen n ⟨i.1 + n, by omega⟩)
    (qraGen n ⟨j.1, by omega⟩) (qraGen n ⟨j.1 + n, by omega⟩)
    (1 / 2 : ℂ) ((1 / 2 : ℂ) * Complex.I) (1 / 2 : ℂ) ((1 / 2 : ℂ) * Complex.I)
    (qraGen_mul_anticomm fun hc ↦ by have := congrArg Fin.val hc; dsimp at this; exact hij this)
    (qraGen_mul_anticomm fun hc ↦ by have := congrArg Fin.val hc; dsimp at this; omega)
    (qraGen_mul_anticomm fun hc ↦ by have := congrArg Fin.val hc; dsimp at this; omega)
    (qraGen_mul_anticomm fun hc ↦ by have := congrArg Fin.val hc; dsimp at this; omega)
  simpa [wittF, smul_add, smul_smul] using key
/-- Anticommutation $f_i^\dagger f_j^\dagger = -f_j^\dagger f_i^\dagger$ for $i \ne j$. -/
theorem wittFDag_mul_anticomm {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    wittFDag n i * wittFDag n j = -(wittFDag n j * wittFDag n i) := by
  rw [← qraConj_wittF, ← qraConj_wittF, ← qraConj_mul, ← qraConj_mul, ← qraConj_neg,
    wittF_mul_anticomm h.symm]
/-- Mixed Witt anticommutation $f_i^\dagger f_j = -f_j f_i^\dagger$ for $i \ne j$. -/
theorem wittFDag_mul_wittF_anticomm {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    wittFDag n i * wittF n j = -(wittF n j * wittFDag n i) := by
  have hij : i.1 ≠ j.1 := Fin.val_ne_of_ne h
  have key := linear_comb_anticomm
    (qraGen n ⟨i.1, by omega⟩) (qraGen n ⟨i.1 + n, by omega⟩)
    (qraGen n ⟨j.1, by omega⟩) (qraGen n ⟨j.1 + n, by omega⟩)
    (1 / 2 : ℂ) (-((1 / 2 : ℂ) * Complex.I)) (1 / 2 : ℂ) ((1 / 2 : ℂ) * Complex.I)
    (qraGen_mul_anticomm fun hc ↦ by have := congrArg Fin.val hc; dsimp at this; exact hij this)
    (qraGen_mul_anticomm fun hc ↦ by have := congrArg Fin.val hc; dsimp at this; omega)
    (qraGen_mul_anticomm fun hc ↦ by have := congrArg Fin.val hc; dsimp at this; omega)
    (qraGen_mul_anticomm fun hc ↦ by have := congrArg Fin.val hc; dsimp at this; omega)
  simpa [wittF, wittFDag, sub_eq_add_neg, smul_add, smul_smul] using key
/-- Same-site canonical anticommutation relation: $f_i f_i^\dagger + f_i^\dagger f_i = 1$. -/
theorem wittF_mul_wittFDag_add_comm (n : ℕ) (i : Fin n) :
    wittF n i * wittFDag n i + wittFDag n i * wittF n i = 1 :=
  (witt_pair_identities (qraGen n ⟨i.1, by omega⟩) (qraGen n ⟨i.1 + n, by omega⟩)
    (qraGen_sq n _) (qraGen_sq n _) (qraGen_pair_anticomm n i)).2
/-- Witt absorption identity $f_i f_i^\dagger f_i = f_i$. -/
@[simp] theorem wittF_mul_wittFDag_mul_wittF (n : ℕ) (i : Fin n) :
    wittF n i * wittFDag n i * wittF n i = wittF n i := by
  simpa [add_mul, mul_assoc, wittF_sq] using
    congrArg (· * wittF n i) (wittF_mul_wittFDag_add_comm n i)
/-- Conjugate Witt absorption identity $f_i^\dagger f_i f_i^\dagger = f_i^\dagger$. -/
@[simp] theorem wittFDag_mul_wittF_mul_wittFDag (n : ℕ) (i : Fin n) :
    wittFDag n i * wittF n i * wittFDag n i = wittFDag n i := by
  simpa [add_mul, mul_assoc, wittFDag_sq] using
    congrArg (· * wittFDag n i) (wittF_mul_wittFDag_add_comm n i)

/-- Empty-mode occupation projector $f_i f_i^\dagger \in \mathrm{QRA}(n)$ on qubit $i$. -/
noncomputable def qraOccZero (n : ℕ) (i : Fin n) : QRA n := wittF n i * wittFDag n i
/-- Occupied-mode projector $f_i^\dagger f_i \in \mathrm{QRA}(n)$ on qubit $i$. -/
noncomputable def qraOccOne (n : ℕ) (i : Fin n) : QRA n := wittFDag n i * wittF n i
/-- Resolution of the identity $f_i f_i^\dagger + f_i^\dagger f_i = 1$ on qubit $i$. -/
theorem qraOccZero_add_qraOccOne (n : ℕ) (i : Fin n) : qraOccZero n i + qraOccOne n i = 1 :=
  wittF_mul_wittFDag_add_comm n i
/-- `qraOccZero n i` is idempotent. -/
@[simp] theorem qraOccZero_mul_self (n : ℕ) (i : Fin n) :
    qraOccZero n i * qraOccZero n i = qraOccZero n i := by
  rw [qraOccZero, ← mul_assoc, wittF_mul_wittFDag_mul_wittF]
/-- `qraOccOne n i` is idempotent. -/
@[simp] theorem qraOccOne_mul_self (n : ℕ) (i : Fin n) :
    qraOccOne n i * qraOccOne n i = qraOccOne n i := by
  rw [qraOccOne, ← mul_assoc, wittFDag_mul_wittF_mul_wittFDag]
/-- `qraOccZero n i` and `qraOccOne n i` are mutually orthogonal ($P_0 P_1 = 0$). -/
@[simp] theorem qraOccZero_mul_qraOccOne (n : ℕ) (i : Fin n) :
    qraOccZero n i * qraOccOne n i = 0 := by
  rw [qraOccZero, qraOccOne, mul_assoc (wittF n i), ← mul_assoc (wittFDag n i),
    wittFDag_sq, zero_mul, mul_zero]
/-- `qraOccOne n i` and `qraOccZero n i` are mutually orthogonal ($P_1 P_0 = 0$). -/
@[simp] theorem qraOccOne_mul_qraOccZero (n : ℕ) (i : Fin n) :
    qraOccOne n i * qraOccZero n i = 0 := by
  rw [qraOccOne, qraOccZero, mul_assoc (wittFDag n i), ← mul_assoc (wittF n i),
    wittF_sq, zero_mul, mul_zero]
/-- `qraOccZero n i` is self-adjoint under `qraConj`. -/
@[simp] theorem qraConj_qraOccZero (n : ℕ) (i : Fin n) :
    qraConj n (qraOccZero n i) = qraOccZero n i := by simp [qraOccZero]
/-- `qraOccOne n i` is self-adjoint under `qraConj`. -/
@[simp] theorem qraConj_qraOccOne (n : ℕ) (i : Fin n) :
    qraConj n (qraOccOne n i) = qraOccOne n i := by simp [qraOccOne]
/-- `qraOccZero n i` commutes with `wittF n j` for $i \ne j$. -/
theorem qraOccZero_comm_wittF {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    qraOccZero n i * wittF n j = wittF n j * qraOccZero n i := by
  rw [qraOccZero, mul_assoc, wittFDag_mul_wittF_anticomm h, mul_neg, ← mul_assoc,
    wittF_mul_anticomm h, neg_mul, neg_neg, mul_assoc]
/-- `qraOccZero n i` commutes with `wittFDag n j` for $i \ne j$. -/
theorem qraOccZero_comm_wittFDag {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    qraOccZero n i * wittFDag n j = wittFDag n j * qraOccZero n i := by
  simpa only [qraConj_mul, qraConj_qraOccZero, qraConj_wittF] using
    (congrArg (qraConj n) (qraOccZero_comm_wittF h)).symm
/-- `qraOccOne n i` commutes with `wittF n j` for $i \ne j$. -/
theorem qraOccOne_comm_wittF {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    qraOccOne n i * wittF n j = wittF n j * qraOccOne n i := by
  have h1 := congrArg (· * wittF n j) (qraOccZero_add_qraOccOne n i)
  have h2 := congrArg (wittF n j * ·) (qraOccZero_add_qraOccOne n i)
  simp only [add_mul, one_mul] at h1; simp only [mul_add, mul_one] at h2
  rw [qraOccZero_comm_wittF h] at h1; exact add_left_cancel (h1.trans h2.symm)
/-- `qraOccOne n i` commutes with `wittFDag n j` for $i \ne j$. -/
theorem qraOccOne_comm_wittFDag {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    qraOccOne n i * wittFDag n j = wittFDag n j * qraOccOne n i := by
  simpa only [qraConj_mul, qraConj_qraOccOne, qraConj_wittF] using
    (congrArg (qraConj n) (qraOccOne_comm_wittF h)).symm
/-- Any two empty-mode projectors `qraOccZero n i` and `qraOccZero n j` commute. -/
theorem qraOccZero_comm (n : ℕ) (i j : Fin n) :
    qraOccZero n i * qraOccZero n j = qraOccZero n j * qraOccZero n i := by
  by_cases h : i = j
  · subst h; rfl
  · rw [show qraOccZero n j = wittF n j * wittFDag n j from rfl, ← mul_assoc,
      qraOccZero_comm_wittF h, mul_assoc, qraOccZero_comm_wittFDag h, ← mul_assoc]

/-! ### Section 4.1.4: Vacuum Projector and Dirac Ket/Bra Identification in $\mathrm{QRA}(n)$ -/

/-- The QRA vacuum projector $I = f_1 f_1^\dagger \cdots f_n f_n^\dagger \in \mathrm{QRA}(n)$. -/
noncomputable def qraVac (n : ℕ) : QRA n := ((List.finRange n).map (fun i ↦ qraOccZero n i)).prod

private lemma qraConj_list_prod (n : ℕ) (l : List (QRA n)) :
    qraConj n l.prod = (l.reverse.map (qraConj n)).prod := by
  induction l with | nil => simp | cons a l ih => simp [ih]
private lemma list_prod_reverse_of_comm {M : Type*} [Monoid M] (l : List M)
    (hcomm : ∀ x ∈ l, ∀ y ∈ l, x * y = y * x) : l.reverse.prod = l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl : ∀ x ∈ l, ∀ y ∈ l, x * y = y * x :=
      fun x hx y hy ↦ hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have ha : ∀ x ∈ l, x * a = a * x :=
      fun x hx ↦ hcomm x (List.mem_cons_of_mem a hx) a List.mem_cons_self
    have hprod : l.prod * a = a * l.prod := by
      clear ih hl hcomm; induction l with
      | nil => simp
      | cons b l ihl =>
        rw [List.prod_cons, mul_assoc, ihl (fun x hx ↦ ha x (List.mem_cons_of_mem b hx)),
          ← mul_assoc, ha b List.mem_cons_self, mul_assoc]
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, ih hl, hprod, List.prod_cons]
private lemma qraOccZero_comm_list_prod (n : ℕ) (i : Fin n) (l : List (Fin n)) :
    qraOccZero n i * (l.map (qraOccZero n)).prod =
      (l.map (qraOccZero n)).prod * qraOccZero n i := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, qraOccZero_comm n i k, mul_assoc, ih,
      ← mul_assoc]
private lemma qraOccZero_mul_list_prod (n : ℕ) (i : Fin n) (l : List (Fin n)) (hi : i ∈ l) :
    qraOccZero n i * (l.map (qraOccZero n)).prod = (l.map (qraOccZero n)).prod := by
  induction l with
  | nil => cases hi
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | hil
    · rw [← mul_assoc, qraOccZero_mul_self]
    · rw [← mul_assoc, qraOccZero_comm n i k, mul_assoc, ih hil]

/-- The vacuum element $I \in \mathrm{QRA}(n)$ is Hermitian: $I^\dagger = I$. -/
@[simp] theorem qraConj_qraVac (n : ℕ) : qraConj n (qraVac n) = qraVac n := by
  rw [qraVac, qraConj_list_prod, List.map_reverse, List.map_map]
  have hmap : (qraConj n ∘ fun i ↦ qraOccZero n i) = fun i ↦ qraOccZero n i := by ext i; simp
  rw [hmap]
  refine list_prod_reverse_of_comm ((List.finRange n).map (qraOccZero n)) fun x hx y hy ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
  exact qraOccZero_comm n i j
/-- The vacuum element $I \in \mathrm{QRA}(n)$ is idempotent: $I^2 = I$. -/
@[simp] theorem qraVac_mul_self (n : ℕ) : qraVac n * qraVac n = qraVac n := by
  rw [qraVac]; generalize List.finRange n = l; induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc (l.map (qraOccZero n)).prod,
      ← qraOccZero_comm_list_prod, mul_assoc (qraOccZero n i), ih, ← mul_assoc,
      qraOccZero_mul_self]
/-- Every Witt annihilation operator $f_i$ annihilates the vacuum $I$ from the left: $f_i I = 0$. -/
@[simp] theorem wittF_mul_qraVac (n : ℕ) (i : Fin n) : wittF n i * qraVac n = 0 := by
  rw [qraVac, ← qraOccZero_mul_list_prod n i (List.finRange n) (List.mem_finRange i),
    qraOccZero, ← mul_assoc, ← mul_assoc, wittF_sq, zero_mul, zero_mul]
/-- Every Witt creation element $f_i^\dagger$ annihilates $I$ on the right: $I f_i^\dagger = 0$. -/
@[simp] theorem qraVac_mul_wittFDag (n : ℕ) (i : Fin n) : qraVac n * wittFDag n i = 0 := by
  rw [← qraConj_qraVac, ← qraConj_wittF, ← qraConj_mul, wittF_mul_qraVac, qraConj_zero]

/-- The QRA ket element $(f_1^\dagger)^{a_1} \cdots (f_n^\dagger)^{a_n} I \in \mathrm{QRA}(n)$
representing the computational basis state $|a_1 \dots a_n\rangle$. -/
noncomputable def qraKet (n : ℕ) (a : Fin n → Bool) : QRA n :=
  ((List.finRange n).map (fun i ↦ if a i then wittFDag n i else 1)).prod * qraVac n
/-- The QRA bra element $I (f_n)^{a_n} \cdots (f_1)^{a_1} \in \mathrm{QRA}(n)$ representing the
computational basis covector $\langle a_1 \dots a_n|$. -/
noncomputable def qraBra (n : ℕ) (a : Fin n → Bool) : QRA n :=
  qraVac n * ((List.finRange n).reverse.map (fun i ↦ if a i then wittF n i else 1)).prod
/-- QRA Hermitian conjugation maps $|a\rangle$ (`qraKet n a`) to $\langle a|$ (`qraBra n a`). -/
@[simp] theorem qraConj_qraKet (n : ℕ) (a : Fin n → Bool) :
    qraConj n (qraKet n a) = qraBra n a := by
  rw [qraKet, qraBra, qraConj_mul, qraConj_qraVac, qraConj_list_prod, List.map_reverse,
    List.map_map, ← List.map_reverse]
  congr 2; refine List.map_congr_left fun i _ ↦ ?_; dsimp; cases a i <;> simp
/-- QRA Hermitian conjugation maps $\langle a|$ (`qraBra n a`) back to $|a\rangle$. -/
@[simp] theorem qraConj_qraBra (n : ℕ) (a : Fin n → Bool) :
    qraConj n (qraBra n a) = qraKet n a := by
  rw [← qraConj_qraKet, qraConj_qraConj]
/-- The all-zero computational basis ket $|0 \dots 0\rangle$ in $\mathrm{QRA}(n)$ equals $I$. -/
@[simp] theorem qraKet_false (n : ℕ) : qraKet n (fun _ ↦ false) = qraVac n := by simp [qraKet]
/-- The all-zero computational basis bra $\langle 0 \dots 0|$ in $\mathrm{QRA}(n)$ equals $I$. -/
@[simp] theorem qraBra_false (n : ℕ) : qraBra n (fun _ ↦ false) = qraVac n := by simp [qraBra]
/-- Explicit 3-qubit QRA ket identification $|000\rangle \leftrightarrow I$. -/
theorem qraKet_three_000 : qraKet 3 ![false, false, false] = qraVac 3 := by
  simp [qraKet, List.finRange_succ]
/-- Explicit 3-qubit QRA ket identification $|001\rangle \leftrightarrow f_3^\dagger I$. -/
theorem qraKet_three_001 : qraKet 3 ![false, false, true] = wittFDag 3 2 * qraVac 3 := by
  simp [qraKet, List.finRange_succ]
/-- Explicit 3-qubit QRA ket identification $|010\rangle \leftrightarrow f_2^\dagger I$. -/
theorem qraKet_three_010 : qraKet 3 ![false, true, false] = wittFDag 3 1 * qraVac 3 := by
  simp [qraKet, List.finRange_succ]
/-- 3-qubit QRA ket $|011\rangle \leftrightarrow f_2^\dagger f_3^\dagger I$. -/
theorem qraKet_three_011 :
    qraKet 3 ![false, true, true] = wittFDag 3 1 * wittFDag 3 2 * qraVac 3 := by
  simp [qraKet, List.finRange_succ, mul_assoc]
/-- 3-qubit QRA ket $|100\rangle \leftrightarrow f_1^\dagger I$. -/
theorem qraKet_three_100 : qraKet 3 ![true, false, false] = wittFDag 3 0 * qraVac 3 := by
  simp [qraKet, List.finRange_succ]
/-- 3-qubit QRA ket $|101\rangle \leftrightarrow f_1^\dagger f_3^\dagger I$. -/
theorem qraKet_three_101 :
    qraKet 3 ![true, false, true] = wittFDag 3 0 * wittFDag 3 2 * qraVac 3 := by
  simp [qraKet, List.finRange_succ, mul_assoc]
/-- 3-qubit QRA ket $|110\rangle \leftrightarrow f_1^\dagger f_2^\dagger I$. -/
theorem qraKet_three_110 :
    qraKet 3 ![true, true, false] = wittFDag 3 0 * wittFDag 3 1 * qraVac 3 := by
  simp [qraKet, List.finRange_succ, mul_assoc]
/-- 3-qubit QRA ket $|111\rangle \leftrightarrow f_1^\dagger f_2^\dagger f_3^\dagger I$. -/
theorem qraKet_three_111 :
    qraKet 3 ![true, true, true] = wittFDag 3 0 * wittFDag 3 1 * wittFDag 3 2 * qraVac 3 := by
  simp [qraKet, List.finRange_succ, mul_assoc]
/-- Explicit 2-qubit QRA bra expansion $\langle b_0 b_1| = I (f_2)^{b_1} (f_1)^{b_0}$. -/
theorem qraBra_two (b₀ b₁ : Bool) :
    qraBra 2 ![b₀, b₁] =
      qraVac 2 * (if b₁ then wittF 2 1 else 1) * (if b₀ then wittF 2 0 else 1) := by
  cases b₀ <;> cases b₁ <;> simp [qraBra, List.finRange_succ, mul_assoc]
/-- 3-qubit bra expansion $\langle b_0 b_1 b_2| = I (f_3)^{b_2} (f_2)^{b_1} (f_1)^{b_0}$. -/
theorem qraBra_three (b₀ b₁ b₂ : Bool) :
    qraBra 3 ![b₀, b₁, b₂] =
      qraVac 3 * (if b₂ then wittF 3 2 else 1) * (if b₁ then wittF 3 1 else 1) *
        (if b₀ then wittF 3 0 else 1) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [qraBra, List.finRange_succ, mul_assoc]
/-- Explicit 3-qubit QRA bra $\langle 111| = |111\rangle^\dagger = I (f_3 f_2 f_1)$. -/
theorem qraBra_three_111 :
    qraBra 3 ![true, true, true] = qraVac 3 * (wittF 3 2 * wittF 3 1 * wittF 3 0) := by
  simp [qraBra_three, mul_assoc]
/-- Left-multiplying $I \in \mathrm{QRA}(3)$ by $f_3 f_2 f_1$ yields $0$ since $f_1 I = 0$. -/
theorem wittF_three_mul_qraVac_eq_zero : wittF 3 2 * wittF 3 1 * wittF 3 0 * qraVac 3 = 0 := by
  rw [mul_assoc, mul_assoc, wittF_mul_qraVac, mul_zero, mul_zero]

/-! ### Section 4.1.5: Jordan–Wigner Spinor Isomorphism and GAALOP Born-Rule Identity -/

private def jwPrefixSet (n : ℕ) (i : Fin n) (a : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j < i ∧ a j = true
private def jwSign (n : ℕ) (i : Fin n) (a : Fin n → Bool) : ℂ :=
  (-1 : ℂ) ^ (jwPrefixSet n i a).card
private lemma jwSign_mul_self (n : ℕ) (i : Fin n) (a : Fin n → Bool) :
    jwSign n i a * jwSign n i a = 1 := by
  rw [jwSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private lemma conj_jwSign (n : ℕ) (i : Fin n) (a : Fin n → Bool) :
    starRingEnd ℂ (jwSign n i a) = jwSign n i a := by simp [jwSign]
private lemma jwSign_update_of_le {n : ℕ} {i k : Fin n} (hik : i ≤ k) (a : Fin n → Bool)
    (b : Bool) : jwSign n i (Function.update a k b) = jwSign n i a := by
  simp only [jwSign, jwPrefixSet]; congr 2; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hji ↦ by rw [Function.update_of_ne (lt_of_lt_of_le hji hik).ne]
private lemma jwSign_bitFlip_of_le {n : ℕ} {i k : Fin n} (hik : i ≤ k) (a : Fin n → Bool) :
    jwSign n i (QuantumInformation.bitFlip k a) = jwSign n i a :=
  jwSign_update_of_le hik a (!a k)
private lemma jwSign_bitFlip_of_gt {n : ℕ} {i k : Fin n} (hki : k < i) (a : Fin n → Bool) :
    jwSign n i (QuantumInformation.bitFlip k a) = -jwSign n i a := by
  simp only [jwSign]
  by_cases hak : a k = true
  · have hmem : k ∈ jwPrefixSet n i a := by simp [jwPrefixSet, hki, hak]
    have hset : jwPrefixSet n i (QuantumInformation.bitFlip k a) =
        (jwPrefixSet n i a).erase k := by
      ext j; simp only [jwPrefixSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        QuantumInformation.bitFlip_eval]
      by_cases hjk : j = k
      · subst hjk; simp [hak]
      · simp [hjk]
    rw [hset, ← Finset.card_erase_add_one hmem, pow_succ]; ring
  · have hfk : a k = false := Bool.eq_false_iff.mpr hak
    have hnotmem : k ∉ jwPrefixSet n i a := by simp [jwPrefixSet, hfk]
    have hset : jwPrefixSet n i (QuantumInformation.bitFlip k a) =
        insert k (jwPrefixSet n i a) := by
      ext j; simp only [jwPrefixSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and, QuantumInformation.bitFlip_eval]
      by_cases hjk : j = k
      · subst hjk; simp [hfk, hki]
      · simp [hjk]
    rw [hset, Finset.card_insert_of_notMem hnotmem, pow_succ]; ring

/-- The Jordan–Wigner fermionic creation operator $\hat{f}_i^\dagger$ on $\mathrm{QubitSpace}(n)$,
mapping $|a\rangle$ to $0$ when $a_i = \mathrm{true}$ and to
$(-1)^{\#\{j < i \mid a_j = \mathrm{true}\}} |a[i \mapsto \mathrm{true}]\rangle$ when
$a_i = \mathrm{false}$. -/
noncomputable def fermionCreate (n : ℕ) (i : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    if x i then jwSign n i x * ψ.ofLp (Function.update x i false) else 0
  map_add' ψ φ := by ext x; simp only [PiLp.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' c ψ := by ext x; simp only [PiLp.smul_apply]; split_ifs <;> simp [mul_left_comm]
/-- Coordinate evaluation of `fermionCreate n i`. -/
@[simp] theorem fermionCreate_apply (n : ℕ) (i : Fin n) (ψ : QuantumInformation.QubitSpace n)
    (x : Fin n → Bool) :
    (fermionCreate n i ψ).ofLp x =
      if x i then ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = true).card) *
        ψ.ofLp (Function.update x i false) else 0 := by rfl
/-- The Jordan–Wigner fermionic annihilation operator $\hat{f}_i$ on $\mathrm{QubitSpace}(n)$,
mapping $|a\rangle$ to $0$ when $a_i = \mathrm{false}$ and to
$(-1)^{\#\{j < i \mid a_j = \mathrm{true}\}} |a[i \mapsto \mathrm{false}]\rangle$ when
$a_i = \mathrm{true}$. -/
noncomputable def fermionAnnihilate (n : ℕ) (i : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    if x i then 0 else jwSign n i x * ψ.ofLp (Function.update x i true)
  map_add' ψ φ := by ext x; simp only [PiLp.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' c ψ := by ext x; simp only [PiLp.smul_apply]; split_ifs <;> simp [mul_left_comm]
/-- Coordinate evaluation of `fermionAnnihilate n i`. -/
@[simp] theorem fermionAnnihilate_apply (n : ℕ) (i : Fin n) (ψ : QuantumInformation.QubitSpace n)
    (x : Fin n → Bool) :
    (fermionAnnihilate n i ψ).ofLp x =
      if x i then 0 else ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = true).card) *
        ψ.ofLp (Function.update x i true) := by rfl

private lemma update_eq_iff_of_eq {n : ℕ} {a x : Fin n → Bool} {i : Fin n} {b : Bool}
    (hxi : x i = !b) :
    Function.update x i b = a ↔ a i = b ∧ x = Function.update a i (!b) := by
  constructor
  · rintro rfl; refine ⟨Function.update_self i b x, ?_⟩; ext j
    by_cases hji : j = i
    · subst hji; simp [hxi]
    · simp [hji]
  · rintro ⟨hai, rfl⟩; ext j
    by_cases hji : j = i
    · subst hji; simp [hai]
    · simp [hji]

/-- Action of `fermionCreate n i` on a computational basis ket $|a\rangle$. -/
theorem fermionCreate_ket (n : ℕ) (i : Fin n) (a : Fin n → Bool) :
    fermionCreate n i (QuantumInformation.ket a) =
      if a i then 0
      else ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < i ∧ a j = true).card) •
        QuantumInformation.ket (Function.update a i true) := by
  ext x
  change (if x i then jwSign n i x * (QuantumInformation.ket a).ofLp (Function.update x i false)
      else 0) =
    (if a i then 0 else jwSign n i a • QuantumInformation.ket (Function.update a i true)).ofLp x
  cases hai : a i <;> cases hxi : x i
  · simp [QuantumInformation.ket_apply, show x ≠ Function.update a i true from fun hc ↦ by
      simpa [hxi] using congrFun hc i]
  · have hiff : (Function.update x i false = a) ↔ (x = Function.update a i true) := by
      rw [update_eq_iff_of_eq (b := false) (by simp [hxi])]; simp [hai]
    simp only [↓reduceIte, Bool.false_eq_true, QuantumInformation.ket_apply, PiLp.smul_apply,
      smul_eq_mul, hiff]
    split_ifs with hxa
    · subst hxa; simp [jwSign_update_of_le le_rfl]
    · simp
  · simp
  · simp [QuantumInformation.ket_apply, show Function.update x i false ≠ a from fun hc ↦ by
      simpa [hai] using congrFun hc i]
/-- Action of `fermionAnnihilate n i` on a computational basis ket $|a\rangle$. -/
theorem fermionAnnihilate_ket (n : ℕ) (i : Fin n) (a : Fin n → Bool) :
    fermionAnnihilate n i (QuantumInformation.ket a) =
      if a i then ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < i ∧ a j = true).card) •
        QuantumInformation.ket (Function.update a i false)
      else 0 := by
  ext x
  change (if x i then 0
      else jwSign n i x * (QuantumInformation.ket a).ofLp (Function.update x i true)) =
    (if a i then jwSign n i a • QuantumInformation.ket (Function.update a i false) else 0).ofLp x
  cases hai : a i <;> cases hxi : x i
  · simp [QuantumInformation.ket_apply, show Function.update x i true ≠ a from fun hc ↦ by
      simpa [hai] using congrFun hc i]
  · simp
  · have hiff : (Function.update x i true = a) ↔ (x = Function.update a i false) := by
      rw [update_eq_iff_of_eq (b := true) (by simp [hxi])]; simp [hai]
    simp only [↓reduceIte, Bool.false_eq_true, QuantumInformation.ket_apply, PiLp.smul_apply,
      smul_eq_mul, hiff]
    split_ifs with hxa
    · subst hxa; simp [jwSign_update_of_le le_rfl]
    · simp
  · simp [QuantumInformation.ket_apply, show x ≠ Function.update a i false from fun hc ↦ by
      simpa [hxi] using congrFun hc i]
/-- `fermionCreate n i` and `fermionAnnihilate n i` are Hilbert-space adjoints:
$(\hat{f}_i^\dagger)^\dagger = \hat{f}_i$. -/
@[simp] theorem adjoint_fermionCreate (n : ℕ) (i : Fin n) :
    LinearMap.adjoint (fermionCreate n i) = fermionAnnihilate n i := by
  apply LinearMap.ext fun φ ↦ ext_inner_left ℂ fun ψ ↦ ?_
  rw [LinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
  refine Fintype.sum_equiv (QuantumInformation.bitFlipEquiv i) _ _ fun y ↦ ?_
  simp only [QuantumInformation.bitFlipEquiv_apply, Pi.star_apply, RCLike.star_def,
    fermionCreate_apply, fermionAnnihilate_apply]
  change φ.ofLp y *
      starRingEnd ℂ (if y i then jwSign n i y * ψ.ofLp (Function.update y i false) else 0) =
    (if QuantumInformation.bitFlip i y i then 0
      else jwSign n i (QuantumInformation.bitFlip i y) *
        φ.ofLp (Function.update (QuantumInformation.bitFlip i y) i true)) *
      starRingEnd ℂ (ψ.ofLp (QuantumInformation.bitFlip i y))
  cases hyi : y i
  · simp [hyi]
  · have hflip : QuantumInformation.bitFlip i y i = false := by simp [hyi]
    have h1 : Function.update y i false = QuantumInformation.bitFlip i y := by
      ext j; by_cases hji : j = i
      · subst hji; simp [hyi]
      · simp [QuantumInformation.bitFlip_apply, hji]
    have h2 : Function.update (QuantumInformation.bitFlip i y) i true = y := by
      ext j; by_cases hji : j = i
      · subst hji; simp [hyi]
      · simp [QuantumInformation.bitFlip_apply, hji]
    simp only [hflip, Bool.false_eq_true, ↓reduceIte, h1, h2, map_mul, conj_jwSign,
      jwSign_bitFlip_of_le le_rfl]; ring

/-- The Hilbert-space adjoint of `fermionAnnihilate n i` is `fermionCreate n i`. -/
@[simp] theorem adjoint_fermionAnnihilate (n : ℕ) (i : Fin n) :
    LinearMap.adjoint (fermionAnnihilate n i) = fermionCreate n i := by
  rw [← adjoint_fermionCreate, LinearMap.adjoint_adjoint]

private noncomputable def jwMajoranaX (n : ℕ) (i : Fin n) :
    Module.End ℂ (QuantumInformation.QubitSpace n) := fermionAnnihilate n i + fermionCreate n i
private noncomputable def jwMajoranaY (n : ℕ) (i : Fin n) :
    Module.End ℂ (QuantumInformation.QubitSpace n) :=
  (-Complex.I) • (fermionAnnihilate n i - fermionCreate n i)
private lemma jwMajoranaX_apply (n : ℕ) (i : Fin n) (ψ : QuantumInformation.QubitSpace n)
    (x : Fin n → Bool) :
    (jwMajoranaX n i ψ).ofLp x = jwSign n i x * ψ.ofLp (QuantumInformation.bitFlip i x) := by
  change (if x i then 0 else jwSign n i x * ψ.ofLp (Function.update x i true)) +
    (if x i then jwSign n i x * ψ.ofLp (Function.update x i false) else 0) = _
  rw [QuantumInformation.bitFlip_apply]; cases x i <;> simp
private lemma jwMajoranaY_apply (n : ℕ) (i : Fin n) (ψ : QuantumInformation.QubitSpace n)
    (x : Fin n → Bool) :
    (jwMajoranaY n i ψ).ofLp x = -Complex.I * (QuantumInformation.bitSpin (x i) : ℂ) *
      jwSign n i x * ψ.ofLp (QuantumInformation.bitFlip i x) := by
  change -Complex.I * ((if x i then 0 else jwSign n i x * ψ.ofLp (Function.update x i true)) -
    (if x i then jwSign n i x * ψ.ofLp (Function.update x i false) else 0)) = _
  rw [QuantumInformation.bitFlip_apply]; cases x i <;> simp <;> ring
private noncomputable def jwGenOp (n : ℕ) (k : Fin (2 * n)) :
    Module.End ℂ (QuantumInformation.QubitSpace n) :=
  if hk : k.1 < n then jwMajoranaX n ⟨k.1, hk⟩ else jwMajoranaY n ⟨k.1 - n, by omega⟩
private lemma adjoint_jwGenOp (n : ℕ) (k : Fin (2 * n)) :
    LinearMap.adjoint (jwGenOp n k) = jwGenOp n k := by
  dsimp [jwGenOp]; split_ifs with hk
  · simp [jwMajoranaX, add_comm]
  · simp only [jwMajoranaY, LinearMap.adjoint.map_smulₛₗ, map_sub, adjoint_fermionAnnihilate,
      adjoint_fermionCreate, map_neg, Complex.conj_I, neg_neg]
    ext ψ x; simp; ring
private lemma jwGenOp_sq (n : ℕ) (k : Fin (2 * n)) : jwGenOp n k * jwGenOp n k = 1 := by
  ext ψ x; dsimp [jwGenOp]; split_ifs with hk
  · simp only [mul_apply_eq_comp, one_apply_eq_self, jwMajoranaX_apply,
      jwSign_bitFlip_of_le le_rfl, QuantumInformation.bitFlip_bitFlip, ← mul_assoc,
      jwSign_mul_self, one_mul]
  · let i : Fin n := ⟨k.1 - n, by omega⟩
    simp only [mul_apply_eq_comp, one_apply_eq_self, jwMajoranaY_apply,
      jwSign_bitFlip_of_le le_rfl, QuantumInformation.bitFlip_bitFlip,
      QuantumInformation.bitFlip_same]
    have hspin : (QuantumInformation.bitSpin (x i) : ℂ) *
        (QuantumInformation.bitSpin (!x i) : ℂ) = -1 := by cases x i <;> simp
    calc
      -Complex.I * (QuantumInformation.bitSpin (x i) : ℂ) * jwSign n i x *
            (-Complex.I * (QuantumInformation.bitSpin (!x i) : ℂ) * jwSign n i x * ψ.ofLp x)
          = (Complex.I * Complex.I) *
              ((QuantumInformation.bitSpin (x i) : ℂ) *
                (QuantumInformation.bitSpin (!x i) : ℂ)) *
              (jwSign n i x * jwSign n i x) * ψ.ofLp x := by ring
      _ = ψ.ofLp x := by rw [Complex.I_mul_I, hspin, jwSign_mul_self]; ring
private lemma bitFlip_comm {n : ℕ} {i j : Fin n} (h : i ≠ j) (x : Fin n → Bool) :
    QuantumInformation.bitFlip i (QuantumInformation.bitFlip j x) =
      QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x) := by
  ext m; simp only [QuantumInformation.bitFlip_eval]
  by_cases hmi : m = i
  · subst hmi; simp [h]
  · by_cases hmj : m = j
    · subst hmj; simp [h.symm]
    · simp [hmi, hmj]
private lemma jwMajorana_anticomm_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    (jwMajoranaX n i * jwMajoranaX n j + jwMajoranaX n j * jwMajoranaX n i = 0) ∧
      (jwMajoranaX n i * jwMajoranaY n j + jwMajoranaY n j * jwMajoranaX n i = 0) ∧
      (jwMajoranaY n i * jwMajoranaX n j + jwMajoranaX n j * jwMajoranaY n i = 0) ∧
      (jwMajoranaY n i * jwMajoranaY n j + jwMajoranaY n j * jwMajoranaY n i = 0) := by
  have hne : i ≠ j := hij.ne
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext ψ x; simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply,
       PiLp.add_apply, WithLp.ofLp_zero, Pi.zero_apply, jwMajoranaX_apply, jwMajoranaY_apply,
       jwSign_bitFlip_of_gt hij, jwSign_bitFlip_of_le hij.le,
       QuantumInformation.bitFlip_ne _ hne.symm, QuantumInformation.bitFlip_ne _ hne,
       bitFlip_comm hne]; ring)
private lemma jwMajoranaX_mul_Y_same_add (n : ℕ) (i : Fin n) :
    jwMajoranaX n i * jwMajoranaY n i + jwMajoranaY n i * jwMajoranaX n i = 0 := by
  ext ψ x
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply, PiLp.add_apply,
    WithLp.ofLp_zero, Pi.zero_apply, jwMajoranaX_apply, jwMajoranaY_apply,
    jwSign_bitFlip_of_le le_rfl, QuantumInformation.bitFlip_bitFlip,
    QuantumInformation.bitFlip_same]
  cases x i <;> simp <;> ring
private lemma jwGenOp_anticomm_add {n : ℕ} {j k : Fin (2 * n)} (h : j ≠ k) :
    jwGenOp n j * jwGenOp n k + jwGenOp n k * jwGenOp n j = 0 := by
  wlog hjk : j < k generalizing j k
  · rw [add_comm]; exact this h.symm (lt_of_le_of_ne (not_lt.mp hjk) h.symm)
  dsimp [jwGenOp]; split_ifs with hj hk
  · exact (jwMajorana_anticomm_lt (show (⟨j.1, hj⟩ : Fin n) < ⟨k.1, hk⟩ from hjk)).1
  · rcases lt_trichotomy (⟨j.1, hj⟩ : Fin n) ⟨k.1 - n, by omega⟩ with hlt | heq | hgt
    · exact (jwMajorana_anticomm_lt hlt).2.1
    · rw [heq]; exact jwMajoranaX_mul_Y_same_add n _
    · rw [add_comm]; exact (jwMajorana_anticomm_lt hgt).2.2.1
  · omega
  · exact (jwMajorana_anticomm_lt (show (⟨j.1 - n, by omega⟩ : Fin n) < ⟨k.1 - n, by omega⟩ by
      change j.1 - n < k.1 - n; omega)).2.2.2
private noncomputable def jwRealVecMap (n : ℕ) :
    (Fin (2 * n) → ℝ) →ₗ[ℝ] Module.End ℂ (QuantumInformation.QubitSpace n) where
  toFun v := ∑ k : Fin (2 * n), v k • jwGenOp n k
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, mul_smul]
private noncomputable def geomAlg2nToEnd (n : ℕ) :
    GeomAlg2n n →ₐ[ℝ] Module.End ℂ (QuantumInformation.QubitSpace n) :=
  CliffordAlgebra.lift (qraQuadForm n) ⟨jwRealVecMap n, fun v ↦ by
    simp only [jwRealVecMap, LinearMap.coe_mk, AddHom.coe_mk, qraQuadForm_apply,
      Algebra.algebraMap_eq_smul_one, Finset.sum_smul]
    generalize (Finset.univ : Finset (Fin (2 * n))) = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul, mul_add, mul_add, ih,
        smul_mul_smul_comm, jwGenOp_sq, ← sq]
      have hcross : (v a • jwGenOp n a) * (∑ k ∈ s, v k • jwGenOp n k) +
          (∑ k ∈ s, v k • jwGenOp n k) * (v a • jwGenOp n a) = 0 := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v k) (v a), ← smul_add,
          jwGenOp_anticomm_add (fun hc : a = k ↦ ha (hc.symm ▸ hk)), smul_zero]
      calc
        v a ^ 2 • (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) +
              (v a • jwGenOp n a) * (∑ k ∈ s, v k • jwGenOp n k) +
            ((∑ k ∈ s, v k • jwGenOp n k) * (v a • jwGenOp n a) + ∑ k ∈ s, v k ^ 2 • 1)
            = v a ^ 2 • 1 + ∑ k ∈ s, v k ^ 2 • 1 +
                ((v a • jwGenOp n a) * (∑ k ∈ s, v k • jwGenOp n k) +
                  (∑ k ∈ s, v k • jwGenOp n k) * (v a • jwGenOp n a)) := by abel
        _ = v a ^ 2 • 1 + ∑ k ∈ s, v k ^ 2 • 1 := by rw [hcross, add_zero]⟩
private noncomputable def qraEndAlgHom (n : ℕ) :
    QRA n →ₐ[ℂ] Module.End ℂ (QuantumInformation.QubitSpace n) :=
  (Algebra.TensorProduct.lift (Algebra.ofId ℂ (Module.End ℂ (QuantumInformation.QubitSpace n)))
    (geomAlg2nToEnd n) (fun z x ↦ Algebra.commutes z (geomAlg2nToEnd n x))).comp
    (CliffordAlgebra.toBaseChange ℂ (qraQuadForm n))
private lemma qraEndAlgHom_qraGen (n : ℕ) (k : Fin (2 * n)) :
    qraEndAlgHom n (qraGen n k) = jwGenOp n k := by
  simp [qraEndAlgHom, qraGen, geomAlg2nToEnd, jwRealVecMap]
private lemma qraEndAlgHom_wittF (n : ℕ) (i : Fin n) :
    qraEndAlgHom n (wittF n i) = fermionAnnihilate n i := by
  have hk1 : (⟨i.1, by omega⟩ : Fin (2 * n)).1 < n := i.2
  have hk2 : ¬ (⟨i.1 + n, by omega⟩ : Fin (2 * n)).1 < n := by dsimp; omega
  have hsub : (⟨(⟨i.1 + n, by omega⟩ : Fin (2 * n)).1 - n, by omega⟩ : Fin n) = i := by
    ext; dsimp; omega
  rw [wittF, map_smul, map_add, map_smul, qraEndAlgHom_qraGen, qraEndAlgHom_qraGen]
  simp only [jwGenOp, dite_eq_left hk1, dite_eq_right hk2, hsub, jwMajoranaX, jwMajoranaY]
  ext ψ x
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, PiLp.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  calc
    (1 / 2 : ℂ) * ((fermionAnnihilate n i ψ).ofLp x + (fermionCreate n i ψ).ofLp x +
        Complex.I * (-Complex.I *
          ((fermionAnnihilate n i ψ).ofLp x - (fermionCreate n i ψ).ofLp x)))
        = (1 / 2 : ℂ) * ((1 - Complex.I * Complex.I) * (fermionAnnihilate n i ψ).ofLp x +
            (1 + Complex.I * Complex.I) * (fermionCreate n i ψ).ofLp x) := by ring
    _ = (fermionAnnihilate n i ψ).ofLp x := by rw [Complex.I_mul_I]; ring
private lemma qraEndAlgHom_qraConj (n : ℕ) (x : QRA n) :
    qraEndAlgHom n (qraConj n x) = LinearMap.adjoint (qraEndAlgHom n x) := by
  have hcsum (s : Finset (Fin (2 * n))) (f : Fin (2 * n) → QRA n) :
      qraConj n (∑ k ∈ s, f k) = ∑ k ∈ s, qraConj n (f k) := by simp only [qraConj_def, map_sum]
  induction x using CliffordAlgebra.induction with
  | algebraMap z =>
    rw [qraConj_algebraMap, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul, map_smul, map_one, LinearMap.adjoint.map_smulₛₗ, LinearMap.adjoint_one]
  | ι w =>
    induction w using TensorProduct.inductionOn with
    | tmul z v =>
      rw [CliffordAlgebra.ι_baseChange_tmul_eq_smul_ofBaseChangeAux, qraConj_smul, map_smul,
        map_smul, LinearMap.adjoint.map_smulₛₗ]
      congr 1
      have hv : v = ∑ k : Fin (2 * n), v k • Pi.single k (1 : ℝ) := by
        simpa [Pi.basisFun_repr, Pi.basisFun_apply] using
          ((Pi.basisFun ℝ (Fin (2 * n))).sum_repr v).symm
      have hterm (k : Fin (2 * n)) :
          CliffordAlgebra.ofBaseChangeAux ℂ (qraQuadForm n)
              (CliffordAlgebra.ι (qraQuadForm n) (v k • Pi.single k 1)) =
            (v k : ℂ) • qraGen n k := by
        rw [map_smul, map_smul, ← qraGen_eq_ofBaseChangeAux,
          ← IsScalarTower.algebraMap_smul ℂ (v k) (qraGen n k)]; rfl
      rw [hv, map_sum, map_sum, hcsum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hterm, qraConj_smul, Complex.conj_ofReal, qraConj_qraGen, map_smul,
        qraEndAlgHom_qraGen, LinearMap.adjoint.map_smulₛₗ, Complex.conj_ofReal, adjoint_jwGenOp]
    | add u v hu hv => simp only [map_add, qraConj_add, hu, hv]
  | mul a b ha hb =>
    rw [qraConj_mul, map_mul, map_mul, ha, hb]
    exact (LinearMap.adjoint_comp (qraEndAlgHom n a) (qraEndAlgHom n b)).symm
  | add a b ha hb => simp only [qraConj_add, map_add, ha, hb]
private lemma qraEndAlgHom_wittFDag (n : ℕ) (i : Fin n) :
    qraEndAlgHom n (wittFDag n i) = fermionCreate n i := by
  rw [← qraConj_wittF, qraEndAlgHom_qraConj, qraEndAlgHom_wittF, adjoint_fermionAnnihilate]
private lemma qraEndAlgHom_qraOccZero_ket (n : ℕ) (i : Fin n) (b : Fin n → Bool) :
    qraEndAlgHom n (qraOccZero n i) (QuantumInformation.ket b) =
      if b i = false then QuantumInformation.ket b else 0 := by
  rw [qraOccZero, map_mul, mul_apply_eq_comp, qraEndAlgHom_wittF, qraEndAlgHom_wittFDag,
    fermionCreate_ket]
  cases hbi : b i
  · simp only [Bool.false_eq_true, ↓reduceIte, map_smul, fermionAnnihilate_ket,
      Function.update_self, smul_smul]
    have hupd : Function.update (Function.update b i true) i false = b := by
      ext j; by_cases hji : j = i
      · subst hji; simp [hbi]
      · simp [hji]
    have hset : (Finset.univ.filter fun j : Fin n ↦ j < i ∧ Function.update b i true j = true) =
        (Finset.univ.filter fun j : Fin n ↦ j < i ∧ b j = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hji ↦ by rw [Function.update_of_ne hji.ne]
    rw [hupd, hset, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  · simp
private lemma qraEndAlgHom_qraVac_ket (n : ℕ) (b : Fin n → Bool) :
    qraEndAlgHom n (qraVac n) (QuantumInformation.ket b) =
      if b = (fun _ ↦ false) then QuantumInformation.ket (fun _ ↦ false) else 0 := by
  have hlist : ∀ l : List (Fin n),
      qraEndAlgHom n ((l.map (qraOccZero n)).prod) (QuantumInformation.ket b) =
        if ∀ i ∈ l, b i = false then QuantumInformation.ket b else 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih]
      by_cases hl : ∀ j ∈ l, b j = false
      · rw [ite_eq_left hl, qraEndAlgHom_qraOccZero_ket]
        by_cases hbi : b i = false
        · have hall : ∀ j ∈ i :: l, b j = false := fun j hj ↦
            (List.mem_cons.mp hj).elim (fun h ↦ h ▸ hbi) (hl j)
          rw [ite_eq_left hbi, ite_eq_left hall]
        · rw [ite_eq_right hbi, ite_eq_right fun hall ↦ hbi (hall i List.mem_cons_self)]
      · rw [ite_eq_right hl, map_zero,
          ite_eq_right fun hall ↦ hl fun j hj ↦ hall j (List.mem_cons_of_mem i hj)]
  rw [qraVac, hlist]
  by_cases hb : b = fun _ ↦ false
  · subst hb; simp
  · rw [ite_eq_right fun hall ↦ hb (funext fun i ↦ hall i (List.mem_finRange i)), ite_eq_right hb]
private lemma finRange_pairwise_lt : ∀ n : ℕ, (List.finRange n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.finRange_succ, List.pairwise_cons]
    refine ⟨fun j hj ↦ ?_, List.Pairwise.map _ (fun a b hab ↦ Fin.succ_lt_succ_iff.mpr hab)
      (finRange_pairwise_lt n)⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj; exact Fin.succ_pos k
private lemma qraEndAlgHom_qraKet_ket (n : ℕ) (a c : Fin n → Bool) :
    qraEndAlgHom n (qraKet n a) (QuantumInformation.ket c) =
      if c = (fun _ ↦ false) then QuantumInformation.ket a else 0 := by
  rw [qraKet, map_mul, mul_apply_eq_comp, qraEndAlgHom_qraVac_ket]
  split_ifs with hc
  · let mask (l : List (Fin n)) : Fin n → Bool := fun j ↦ decide (j ∈ l) && a j
    have hlist : ∀ l : List (Fin n), l.Pairwise (· < ·) →
        qraEndAlgHom n ((l.map (fun i ↦ if a i then wittFDag n i else 1)).prod)
          (QuantumInformation.ket (fun _ ↦ false)) = QuantumInformation.ket (mask l) := by
      intro l hl; induction l with
      | nil =>
        have hm : mask [] = fun _ ↦ false := by ext j; simp [mask]
        simp [hm]
      | cons i l ih =>
        obtain ⟨hi_lt, hl'⟩ := List.pairwise_cons.mp hl
        rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih hl']
        have hmi : mask l i = false := by
          simp only [mask, Bool.and_eq_false_imp, decide_eq_true_eq]
          exact fun hil ↦ absurd (hi_lt i hil) (lt_irrefl i)
        cases hai : a i
        · simp only [Bool.false_eq_true, ↓reduceIte, map_one, one_apply_eq_self]
          congr 1; ext j; simp only [mask, List.mem_cons]
          by_cases hji : j = i
          · subst hji; simp [hai]
          · simp [hji]
        · simp only [↓reduceIte, qraEndAlgHom_wittFDag, fermionCreate_ket, hmi, Bool.false_eq_true]
          have hempty : (Finset.univ.filter fun j : Fin n ↦ j < i ∧ mask l j = true) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, mask, Bool.and_eq_true, decide_eq_true_eq]
            exact fun ⟨hji, hjl, _⟩ ↦ absurd (lt_trans hji (hi_lt j hjl)) (lt_irrefl j)
          rw [hempty, Finset.card_empty, pow_zero, one_smul]
          congr 1; ext j
          by_cases hji : j = i
          · subst hji; simp [mask, hai]
          · simp [mask, hji]
    have hfull : mask (List.finRange n) = a := by ext j; simp [mask, List.mem_finRange]
    simpa [hfull] using hlist (List.finRange n) (finRange_pairwise_lt n)
  · simp
private lemma qraEndAlgHom_qraBra_ket (n : ℕ) (b c : Fin n → Bool) :
    qraEndAlgHom n (qraBra n b) (QuantumInformation.ket c) =
      if c = b then QuantumInformation.ket (fun _ ↦ false) else 0 := by
  ext d
  rw [← QuantumInformation.inner_ket_left, ← QuantumInformation.inner_ket_left,
    ← qraConj_qraKet, qraEndAlgHom_qraConj, LinearMap.adjoint_inner_right, qraEndAlgHom_qraKet_ket]
  by_cases hd : d = fun _ ↦ false
  · subst hd; rw [ite_eq_left rfl, QuantumInformation.inner_ket_left, QuantumInformation.ket_apply]
    by_cases hcb : c = b
    · subst hcb; rw [ite_eq_left rfl, ite_eq_left rfl, QuantumInformation.inner_ket_left,
        QuantumInformation.ket_apply, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hcb), ite_eq_right hcb, inner_zero_right]
  · rw [ite_eq_right hd, inner_zero_left]
    by_cases hcb : c = b
    · rw [ite_eq_left hcb, QuantumInformation.inner_ket_left, QuantumInformation.ket_apply,
        ite_eq_right hd]
    · rw [ite_eq_right hcb, inner_zero_right]
private lemma qubitSpace_eq_sum_ket {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    ψ = ∑ c : Fin n → Bool, ψ.ofLp c • QuantumInformation.ket c := by
  ext x; simp [QuantumInformation.ket_apply]
private lemma qubitEnd_ext_ket {n : ℕ} {A B : Module.End ℂ (QuantumInformation.QubitSpace n)}
    (h : ∀ c : Fin n → Bool, A (QuantumInformation.ket c) = B (QuantumInformation.ket c)) :
    A = B := by
  ext ψ x; rw [qubitSpace_eq_sum_ket ψ, map_sum, map_sum]; simp only [map_smul, h]
private lemma qraEndAlgHom_surjective (n : ℕ) : Function.Surjective (qraEndAlgHom n) := by
  intro T
  refine ⟨∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
    (T (QuantumInformation.ket b)).ofLp a • (qraKet n a * qraBra n b), qubitEnd_ext_ket fun c ↦ ?_⟩
  simp only [map_sum, map_smul, map_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, qraEndAlgHom_qraBra_ket]
  have hsum (a : Fin n → Bool) :
      (∑ b : Fin n → Bool, (T (QuantumInformation.ket b)).ofLp a •
          qraEndAlgHom n (qraKet n a)
            (if c = b then QuantumInformation.ket (fun _ ↦ false) else 0)) =
        (T (QuantumInformation.ket c)).ofLp a • QuantumInformation.ket a := by
    rw [Finset.sum_eq_single c]
    · rw [ite_eq_left rfl, qraEndAlgHom_qraKet_ket, ite_eq_left rfl]
    · intro b _ hbc; rw [ite_eq_right hbc.symm, map_zero, smul_zero]
    · simp
  simp only [hsum]; exact (qubitSpace_eq_sum_ket (T (QuantumInformation.ket c))).symm
private lemma qraEndAlgHom_bijective (n : ℕ) : Function.Bijective (qraEndAlgHom n) := by
  let bC := (Pi.basisFun ℝ (Fin (2 * n))).baseChange ℂ
  have : Module.Free ℂ (ℂ ⊗[ℝ] (Fin (2 * n) → ℝ)) := Module.Free.of_basis bC
  have : Module.Finite ℂ (ℂ ⊗[ℝ] (Fin (2 * n) → ℝ)) := Module.Finite.of_basis bC
  have hdim1 : Module.finrank ℂ (QRA n) = 2 ^ (2 * n) := by
    rw [CliffordAlgebra.finrank_eq_two_pow, Module.finrank_eq_card_basis bC, Fintype.card_fin]
  have hdimS : Module.finrank ℂ (QuantumInformation.QubitSpace n) = 2 ^ n := by
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hdim2 : Module.finrank ℂ (Module.End ℂ (QuantumInformation.QubitSpace n)) = 2 ^ (2 * n) := by
    rw [Module.finrank_linearMap, hdimS, ← pow_add, two_mul]
  have hsurj : Function.Surjective (qraEndAlgHom n).toLinearMap := qraEndAlgHom_surjective n
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdim1.trans hdim2.symm)).mpr
    hsurj, hsurj⟩

/-- The canonical $\mathbb{C}$-algebra isomorphism
$\mathrm{QRA}(n) \simeq_{\mathbb{C}} \mathrm{End}_{\mathbb{C}}(\mathrm{QubitSpace}\,n)$ induced by
the Jordan–Wigner fermionic ladder representation. -/
noncomputable def qraEndAlgEquiv (n : ℕ) :
    QRA n ≃ₐ[ℂ] Module.End ℂ (QuantumInformation.QubitSpace n) :=
  AlgEquiv.ofBijective (qraEndAlgHom n) (qraEndAlgHom_bijective n)
/-- Under `qraEndAlgEquiv n`, $f_i$ maps to `fermionAnnihilate n i`. -/
@[simp] theorem qraEndAlgEquiv_wittF (n : ℕ) (i : Fin n) :
    qraEndAlgEquiv n (wittF n i) = fermionAnnihilate n i := qraEndAlgHom_wittF n i
/-- Under `qraEndAlgEquiv n`, $f_i^\dagger$ maps to `fermionCreate n i`. -/
@[simp] theorem qraEndAlgEquiv_wittFDag (n : ℕ) (i : Fin n) :
    qraEndAlgEquiv n (wittFDag n i) = fermionCreate n i := qraEndAlgHom_wittFDag n i
/-- `qraEndAlgEquiv n` intertwines `qraConj n` with `LinearMap.adjoint`. -/
theorem qraEndAlgEquiv_qraConj (n : ℕ) (x : QRA n) :
    qraEndAlgEquiv n (qraConj n x) = LinearMap.adjoint (qraEndAlgEquiv n x) :=
  qraEndAlgHom_qraConj n x
/-- Action of `qraOccZero n i` under `qraEndAlgEquiv n` on $|b\rangle$. -/
@[simp] theorem qraEndAlgEquiv_qraOccZero_ket (n : ℕ) (i : Fin n) (b : Fin n → Bool) :
    qraEndAlgEquiv n (qraOccZero n i) (QuantumInformation.ket b) =
      if b i = false then QuantumInformation.ket b else 0 := qraEndAlgHom_qraOccZero_ket n i b
/-- Action of `qraOccOne n i` under `qraEndAlgEquiv n` on $|b\rangle$. -/
@[simp] theorem qraEndAlgEquiv_qraOccOne_ket (n : ℕ) (i : Fin n) (b : Fin n → Bool) :
    qraEndAlgEquiv n (qraOccOne n i) (QuantumInformation.ket b) =
      if b i = true then QuantumInformation.ket b else 0 := by
  have h := congrArg (fun g : QRA n ↦ qraEndAlgEquiv n g (QuantumInformation.ket b))
    (qraOccZero_add_qraOccOne n i)
  simp only [map_add, map_one, LinearMap.add_apply, one_apply_eq_self,
    qraEndAlgEquiv_qraOccZero_ket] at h
  cases hbi : b i <;> simpa [hbi] using h
/-- Action of `qraVac n` under `qraEndAlgEquiv n` on $|b\rangle$. -/
@[simp] theorem qraEndAlgEquiv_qraVac_ket (n : ℕ) (b : Fin n → Bool) :
    qraEndAlgEquiv n (qraVac n) (QuantumInformation.ket b) =
      if b = (fun _ ↦ false) then QuantumInformation.ket (fun _ ↦ false) else 0 :=
  qraEndAlgHom_qraVac_ket n b
/-- Action of `qraKet n a` under `qraEndAlgEquiv n` on $|c\rangle$. -/
theorem qraEndAlgEquiv_qraKet_ket (n : ℕ) (a c : Fin n → Bool) :
    qraEndAlgEquiv n (qraKet n a) (QuantumInformation.ket c) =
      if c = (fun _ ↦ false) then QuantumInformation.ket a else 0 := qraEndAlgHom_qraKet_ket n a c
/-- Evaluating `qraEndAlgEquiv n (qraKet n a)` on $|0 \dots 0\rangle$ yields $|a\rangle$. -/
@[simp] theorem qraEndAlgEquiv_qraKet_apply_zero (n : ℕ) (a : Fin n → Bool) :
    qraEndAlgEquiv n (qraKet n a) (QuantumInformation.ket (fun _ ↦ false)) =
      QuantumInformation.ket a := by simp [qraEndAlgEquiv_qraKet_ket]
/-- Action of `qraBra n b` under `qraEndAlgEquiv n` on $|c\rangle$. -/
theorem qraEndAlgEquiv_qraBra_ket (n : ℕ) (b c : Fin n → Bool) :
    qraEndAlgEquiv n (qraBra n b) (QuantumInformation.ket c) =
      if c = b then QuantumInformation.ket (fun _ ↦ false) else 0 := qraEndAlgHom_qraBra_ket n b c

/-- Minimal-left-ideal state embedding $\mathrm{QubitSpace}(n) \to_{\mathbb{C}} \mathrm{QRA}(n)$
sending $\psi = \sum_a \psi_a |a\rangle$ to $\sum_a \psi_a \,\mathrm{qraKet}(n, a)$. -/
noncomputable def qraStateEmbed (n : ℕ) : QuantumInformation.QubitSpace n →ₗ[ℂ] QRA n where
  toFun ψ := ∑ a : Fin n → Bool, ψ.ofLp a • qraKet n a
  map_add' ψ φ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by simp [Finset.smul_sum, mul_smul]
/-- Definitional expansion of `qraStateEmbed n ψ`. -/
theorem qraStateEmbed_def (n : ℕ) (ψ : QuantumInformation.QubitSpace n) :
    qraStateEmbed n ψ = ∑ a : Fin n → Bool, ψ.ofLp a • qraKet n a := by rfl

private lemma qraEndAlgEquiv_qraStateEmbed_ket (n : ℕ) (ψ : QuantumInformation.QubitSpace n)
    (c : Fin n → Bool) :
    qraEndAlgEquiv n (qraStateEmbed n ψ) (QuantumInformation.ket c) =
      if c = (fun _ ↦ false) then ψ else 0 := by
  rw [qraStateEmbed_def, map_sum, LinearMap.sum_apply]
  by_cases hc : c = fun _ ↦ false
  · subst hc; rw [ite_eq_left rfl]
    simp only [map_smul, LinearMap.smul_apply, qraEndAlgEquiv_qraKet_apply_zero]
    exact (qubitSpace_eq_sum_ket ψ).symm
  · rw [ite_eq_right hc]; exact Finset.sum_eq_zero fun a _ ↦ by simp [qraEndAlgEquiv_qraKet_ket, hc]

/-- The minimal-left-ideal state embedding `qraStateEmbed n` is injective. -/
theorem qraStateEmbed_injective (n : ℕ) : Function.Injective (qraStateEmbed n) := fun ψ φ h ↦ by
  simpa [qraEndAlgEquiv_qraStateEmbed_ket] using congrArg
    (fun x : QRA n ↦ qraEndAlgEquiv n x (QuantumInformation.ket (fun _ ↦ false))) h
/-- `qraStateEmbed n` maps each computational basis ket $|a\rangle$ to `qraKet n a`. -/
@[simp] theorem qraStateEmbed_ket (n : ℕ) (a : Fin n → Bool) :
    qraStateEmbed n (QuantumInformation.ket a) = qraKet n a := by
  rw [qraStateEmbed_def, Finset.sum_eq_single a]
  · simp [QuantumInformation.ket_apply]
  · intro b _ hba; simp [QuantumInformation.ket_apply, hba]
  · simp
/-- Left Clifford multiplication in $\mathrm{QRA}(n)$ on `qraStateEmbed n ψ` intertwines with the
linear operator action `qraEndAlgEquiv n g` on $\mathrm{QubitSpace}(n)$. -/
@[simp] theorem mul_qraStateEmbed (n : ℕ) (g : QRA n) (ψ : QuantumInformation.QubitSpace n) :
    g * qraStateEmbed n ψ = qraStateEmbed n (qraEndAlgEquiv n g ψ) := by
  apply (qraEndAlgEquiv n).injective; refine qubitEnd_ext_ket fun c ↦ ?_
  rw [map_mul, mul_apply_eq_comp, qraEndAlgEquiv_qraStateEmbed_ket,
    qraEndAlgEquiv_qraStateEmbed_ket]
  split_ifs <;> simp
/-- Orthonormality of QRA bras and kets: $\langle a | b \rangle = \delta_{a,b} I$. -/
@[simp] theorem qraBra_mul_qraKet (n : ℕ) (a b : Fin n → Bool) :
    qraBra n a * qraKet n b = if a = b then qraVac n else 0 := by
  apply (qraEndAlgEquiv n).injective; refine qubitEnd_ext_ket fun c ↦ ?_
  rw [map_mul, mul_apply_eq_comp, qraEndAlgEquiv_qraKet_ket]
  by_cases hc : c = fun _ ↦ false
  · subst hc; rw [ite_eq_left rfl, qraEndAlgEquiv_qraBra_ket]
    by_cases hab : a = b
    · subst hab; simp
    · rw [ite_eq_right (Ne.symm hab), ite_eq_right hab, map_zero, LinearMap.zero_apply]
  · rw [ite_eq_right hc, map_zero]
    by_cases hab : a = b
    · rw [ite_eq_left hab, qraEndAlgEquiv_qraVac_ket, ite_eq_right hc]
    · rw [ite_eq_right hab, map_zero, LinearMap.zero_apply]
/-- Left multiplication of `qraStateEmbed n ψ` by `qraBra n a` gives
$\langle a, \psi\rangle_{\mathbb{C}} \cdot I$. -/
theorem qraBra_mul_qraStateEmbed (n : ℕ) (a : Fin n → Bool)
    (ψ : QuantumInformation.QubitSpace n) :
    qraBra n a * qraStateEmbed n ψ = ⟪QuantumInformation.ket a, ψ⟫_ℂ • qraVac n := by
  rw [qraStateEmbed_def, Finset.mul_sum]; simp only [mul_smul_comm, qraBra_mul_qraKet]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl, QuantumInformation.inner_ket_left]
  · intro b _ hba; rw [ite_eq_right hba.symm, smul_zero]
  · simp
/-- The QRA vacuum projector $I \in \mathrm{QRA}(n)$ is nonzero. -/
theorem qraVac_ne_zero (n : ℕ) : qraVac n ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : QRA n ↦
    (qraEndAlgEquiv n x (QuantumInformation.ket (fun _ ↦ false))).ofLp (fun _ ↦ false)) h
  simp [QuantumInformation.ket_apply] at h0
/-- The 3-qubit bra $\langle 111| = I (f_3 f_2 f_1) \in \mathrm{QRA}(3)$ is nonzero. -/
theorem qraBra_three_111_ne_zero : qraBra 3 ![true, true, true] ≠ 0 := fun h ↦ by
  have hmul := congrArg (· * qraKet 3 ![true, true, true]) h
  simp only [zero_mul, qraBra_mul_qraKet, ↓reduceIte] at hmul
  exact qraVac_ne_zero 3 hmul
/-- Complete reversal comparison for $\langle 111|$ in $\mathrm{QRA}(3)$: the unreversed product
$f_3 f_2 f_1 I$ vanishes whereas $|111\rangle^\dagger = \langle 111| = I (f_3 f_2 f_1) \ne 0$. -/
theorem qraBra_three_111_reversal_comparison :
    wittF 3 2 * wittF 3 1 * wittF 3 0 * qraVac 3 = 0 ∧
      qraBra 3 ![true, true, true] = qraVac 3 * (wittF 3 2 * wittF 3 1 * wittF 3 0) ∧
      qraBra 3 ![true, true, true] ≠ 0 :=
  ⟨wittF_three_mul_qraVac_eq_zero, qraBra_three_111, qraBra_three_111_ne_zero⟩

/-! ### Section 6 Bridge: GAALOP Multivector Blade Norm and Born-Rule Identity -/

/-- The canonical $\mathbb{C}$-basis of $\mathrm{QRA}(n)$ indexed by subsets
$S \subseteq \mathrm{Fin}(2n)$, obtained by transporting the standard Euclidean basis via
`CliffordAlgebra.basis`. -/
noncomputable def qraBladeBasis (n : ℕ) : Module.Basis (Finset (Fin (2 * n))) ℂ (QRA n) :=
  CliffordAlgebra.basis ((qraQuadForm n).baseChange ℂ) ((Pi.basisFun ℝ (Fin (2 * n))).baseChange ℂ)

private lemma qraBaseChange_isOrtho (n : ℕ) :
    (QuadraticMap.associated ((qraQuadForm n).baseChange ℂ)).IsOrthoᵢ
      ((Pi.basisFun ℝ (Fin (2 * n))).baseChange ℂ) := by
  intro j k hjk; dsimp [Function.onFun]
  rw [QuadraticMap.associated_isOrtho, Module.Basis.baseChange_apply,
    Module.Basis.baseChange_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    QuadraticMap.isOrtho_def, ← TensorProduct.tmul_add]
  simp only [QuadraticForm.baseChange_tmul]
  rw [QuadraticMap.isOrtho_def.mp (qraQuadForm_isOrtho hjk 1 1), add_smul]
private lemma qraBaseChange_apply_basis (n : ℕ) (k : Fin (2 * n)) :
    ((qraQuadForm n).baseChange ℂ) (((Pi.basisFun ℝ (Fin (2 * n))).baseChange ℂ) k) = 1 := by
  rw [Module.Basis.baseChange_apply, Pi.basisFun_apply, QuadraticForm.baseChange_tmul,
    qraQuadForm_single, one_pow, one_smul, one_mul]

/-- Each element `qraBladeBasis n S` equals the ordered Clifford product of the Euclidean
generators `qraGen n k` for $k \in S$. -/
theorem qraBladeBasis_apply_eq_prod (n : ℕ) (S : Finset (Fin (2 * n))) :
    qraBladeBasis n S = ((S.sort (· ≤ ·)).map (qraGen n)).prod := by
  rw [qraBladeBasis, CliffordAlgebra.basis_eq_prod_map_sort (qraBaseChange_isOrtho n) S,
    List.map_map]
  congr 2; ext k; simp [qraGen]

/-- Squared Euclidean multivector blade norm $\|x\|_{\mathrm{QRA}}^2 = \sum_S |x_S|^2$ of
$x \in \mathrm{QRA}(n)$ in the orthonormal Clifford blade basis `qraBladeBasis n`. -/
noncomputable def qraBladeNormSq (n : ℕ) (x : QRA n) : ℝ :=
  ∑ S : Finset (Fin (2 * n)), ‖(qraBladeBasis n).repr x S‖ ^ 2
/-- Euclidean multivector blade norm $\|x\|_{\mathrm{QRA}} = \sqrt{\sum_S |x_S|^2}$ (`abs(x)`). -/
noncomputable def qraBladeNorm (n : ℕ) (x : QRA n) : ℝ := √(qraBladeNormSq n x)
/-- `qraBladeNormSq n x` is nonnegative. -/
theorem qraBladeNormSq_nonneg (n : ℕ) (x : QRA n) : 0 ≤ qraBladeNormSq n x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Squaring `qraBladeNorm n x` (`abs(x) * abs(x)` in GAALOP) recovers `qraBladeNormSq n x`. -/
@[simp] theorem qraBladeNorm_mul_self (n : ℕ) (x : QRA n) :
    qraBladeNorm n x * qraBladeNorm n x = qraBladeNormSq n x :=
  Real.mul_self_sqrt (qraBladeNormSq_nonneg n x)
/-- `qraBladeNormSq n 0` equals $0$. -/
@[simp] theorem qraBladeNormSq_zero (n : ℕ) : qraBladeNormSq n 0 = 0 := by simp [qraBladeNormSq]
/-- `qraBladeNormSq n x` vanishes if and only if $x = 0$. -/
@[simp] theorem qraBladeNormSq_eq_zero_iff (n : ℕ) (x : QRA n) :
    qraBladeNormSq n x = 0 ↔ x = 0 := by
  rw [qraBladeNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [← Module.Basis.coord_apply, Module.Basis.forall_coord_eq_zero_iff]
/-- `qraBladeNormSq n` scales quadratically under complex scalar multiplication. -/
@[simp] theorem qraBladeNormSq_smul (n : ℕ) (c : ℂ) (x : QRA n) :
    qraBladeNormSq n (c • x) = ‖c‖ ^ 2 * qraBladeNormSq n x := by
  rw [qraBladeNormSq, qraBladeNormSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by simp [mul_pow]

private lemma complexConj_qraBladeBasis (n : ℕ) (S : Finset (Fin (2 * n))) :
    CliffordAlgebra.complexConj (qraQuadForm n) (qraBladeBasis n S) = qraBladeBasis n S := by
  rw [qraBladeBasis_apply_eq_prod]
  induction (S.sort (· ≤ ·)) with
  | nil => simp
  | cons k l ih => simp [ih, qraGen]
private lemma qraBladeBasis_repr_complexConj (n : ℕ) (x : QRA n) (S : Finset (Fin (2 * n))) :
    (qraBladeBasis n).repr (CliffordAlgebra.complexConj (qraQuadForm n) x) S =
      starRingEnd ℂ ((qraBladeBasis n).repr x S) := by
  rw [← Module.Basis.coord_apply]; conv_lhs => rw [← (qraBladeBasis n).sum_repr x]
  simp only [map_sum, CliffordAlgebra.complexConj_smul, complexConj_qraBladeBasis, map_smul,
    smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; rw [Finsupp.single_eq_of_ne hTS.symm, mul_zero]
  · simp

/-- `qraBladeNormSq n x` equals the Clifford scalar part of $x^\dagger x$. -/
theorem qraBladeNormSq_eq_scalarTrace (n : ℕ) (x : QRA n) :
    (qraBladeNormSq n x : ℂ) =
      CliffordAlgebra.scalarTrace ((qraQuadForm n).baseChange ℂ) (qraConj n x * x) := by
  rw [qraConj_def, CliffordAlgebra.complexConj_reverse,
    CliffordAlgebra.scalarTrace_reverse_mul (qraBaseChange_isOrtho n),
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), qraBladeNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hprod : ∏ k ∈ S, ((qraQuadForm n).baseChange ℂ)
      (((Pi.basisFun ℝ (Fin (2 * n))).baseChange ℂ) k) = 1 :=
    Finset.prod_eq_one fun k _ ↦ qraBaseChange_apply_basis n k
  rw [hprod, one_mul,
    show CliffordAlgebra.basis ((qraQuadForm n).baseChange ℂ)
        ((Pi.basisFun ℝ (Fin (2 * n))).baseChange ℂ) = qraBladeBasis n from rfl,
    qraBladeBasis_repr_complexConj, Complex.conj_mul', Complex.ofReal_pow]

private lemma trace_qraEndAlgEquiv_qraBladeBasis (n : ℕ) (S : Finset (Fin (2 * n))) :
    LinearMap.trace ℂ (QuantumInformation.QubitSpace n) (qraEndAlgEquiv n (qraBladeBasis n S)) =
      if S = ∅ then (2 : ℂ) ^ n else 0 := by
  by_cases hS : S = ∅
  · subst hS; rw [ite_eq_left rfl, qraBladeBasis, CliffordAlgebra.basis_empty, map_one,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n → Bool) ℂ)]
    simp [Fintype.card_bool]
  · rw [ite_eq_right hS]
    have hex : ∃ k : Fin (2 * n),
        qraBladeBasis n S * qraGen n k = -(qraGen n k * qraBladeBasis n S) := by
      rcases Nat.even_or_odd S.card with heven | hodd
      · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hodd' : Odd (S.card - 1) := by
          obtain ⟨m, hm⟩ := heven; exact ⟨m - 1, by have := Finset.card_pos.mpr ⟨k, hk⟩; omega⟩
        have hcross := CliffordAlgebra.basis_mul_ι_of_mem (qraBaseChange_isOrtho n) hk
        rw [Module.Basis.baseChange_apply, Pi.basisFun_apply] at hcross
        change qraBladeBasis n S * qraGen n k =
          ((-1 : ℂ) ^ (S.card - 1)) • (qraGen n k * qraBladeBasis n S) at hcross
        exact ⟨k, by rw [hcross, hodd'.neg_one_pow, neg_one_smul]⟩
      · have hne_univ : S ≠ Finset.univ := fun huniv ↦
          (Nat.not_odd_iff_even.mpr ⟨n, two_mul n⟩) (by simpa [huniv, Fintype.card_fin] using hodd)
        have hnotall : ∃ k : Fin (2 * n), k ∉ S := by
          by_contra! hall; exact hne_univ (Finset.eq_univ_of_forall hall)
        obtain ⟨k, hk⟩ := hnotall
        have hcross := CliffordAlgebra.basis_mul_ι_of_notMem (qraBaseChange_isOrtho n) hk
        rw [Module.Basis.baseChange_apply, Pi.basisFun_apply] at hcross
        change qraBladeBasis n S * qraGen n k =
          ((-1 : ℂ) ^ S.card) • (qraGen n k * qraBladeBasis n S) at hcross
        exact ⟨k, by rw [hcross, hodd.neg_one_pow, neg_one_smul]⟩
    obtain ⟨k, hk⟩ := hex
    have hconj : qraBladeBasis n S = -(qraGen n k * (qraBladeBasis n S * qraGen n k)) := by
      simpa [mul_assoc, qraGen_sq] using congrArg (· * qraGen n k) hk
    set T := LinearMap.trace ℂ (QuantumInformation.QubitSpace n)
      (qraEndAlgEquiv n (qraBladeBasis n S))
    have hT : T = -T := by
      dsimp [T]; conv_lhs => rw [hconj]
      rw [map_neg, map_mul, map_mul, map_neg, LinearMap.trace_mul_comm, mul_assoc, ← map_mul,
        qraGen_sq, map_one, mul_one]
    exact CharZero.eq_neg_self_iff.mp hT
private lemma trace_qraEndAlgEquiv_eq_scalarTrace (n : ℕ) (x : QRA n) :
    LinearMap.trace ℂ (QuantumInformation.QubitSpace n) (qraEndAlgEquiv n x) =
      (2 : ℂ) ^ n * CliffordAlgebra.scalarTrace ((qraQuadForm n).baseChange ℂ) x := by
  conv_lhs => rw [← (qraBladeBasis n).sum_repr x]
  simp only [map_sum, map_smul, trace_qraEndAlgEquiv_qraBladeBasis, smul_eq_mul]
  rw [Finset.sum_eq_single ∅]
  · rw [ite_eq_left rfl, mul_comm, qraBladeBasis, CliffordAlgebra.basis_repr_empty]
  · intro S _ hS; rw [ite_eq_right hS, mul_zero]
  · simp

/-- Normalized Hilbert–Schmidt identity: the Euclidean blade norm squared `qraBladeNormSq n x`
equals $2^{-n} \sum_a \|\rho_n(x)|a\rangle\|^2$. -/
theorem qraBladeNormSq_eq_hilbertSchmidt (n : ℕ) (x : QRA n) :
    qraBladeNormSq n x =
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ a : Fin n → Bool, ‖qraEndAlgEquiv n x (QuantumInformation.ket a)‖ ^ 2 := by
  have htr : ((2 : ℂ) ^ n) * (qraBladeNormSq n x : ℂ) =
      ∑ a : Fin n → Bool, (‖qraEndAlgEquiv n x (QuantumInformation.ket a)‖ ^ 2 : ℂ) := by
    rw [qraBladeNormSq_eq_scalarTrace, ← trace_qraEndAlgEquiv_eq_scalarTrace, map_mul,
      qraEndAlgEquiv_qraConj,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n → Bool) ℂ)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, ← QuantumInformation.ket_def, mul_apply_eq_comp,
      LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  have hre := congrArg Complex.re htr
  simp only [Complex.re_sum] at hre; norm_cast at hre; push_cast at hre
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2ne]; linarith

/-- The squared Euclidean blade norm of the vacuum projector $I \in \mathrm{QRA}(n)$ is $2^{-n}$. -/
@[simp] theorem qraBladeNormSq_qraVac (n : ℕ) : qraBladeNormSq n (qraVac n) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [qraBladeNormSq_eq_hilbertSchmidt, Finset.sum_eq_single (fun _ ↦ false)]
  · rw [qraEndAlgEquiv_qraVac_ket, ite_eq_left rfl, QuantumInformation.ket_def]; simp
  · intro b _ hb; rw [qraEndAlgEquiv_qraVac_ket, ite_eq_right hb, norm_zero, sq, zero_mul]
  · simp
/-- GAALOP Born-rule measurement identity in $\mathrm{QRA}(n)$: for every outcome
$a : \mathrm{Fin}\,n \to \mathrm{Bool}$ and state $\psi \in \mathrm{QubitSpace}(n)$,
$2^n \|\mathrm{qraBra}(n, a) \cdot \mathrm{qraStateEmbed}(n, \psi)\|_{\mathrm{QRA}}^2 =
|\langle a, \psi\rangle_{\mathbb{C}}|^2$. -/
theorem qra_born_rule (n : ℕ) (a : Fin n → Bool) (ψ : QuantumInformation.QubitSpace n) :
    (2 : ℝ) ^ n * qraBladeNormSq n (qraBra n a * qraStateEmbed n ψ) =
      ‖⟪QuantumInformation.ket a, ψ⟫_ℂ‖ ^ 2 := by
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [qraBra_mul_qraStateEmbed, qraBladeNormSq_smul, qraBladeNormSq_qraVac]; field_simp [h2ne]
/-- GAALOP `abs(x) * abs(x)` form of the Born-rule measurement identity in $\mathrm{QRA}(n)$. -/
theorem qra_born_rule_bladeNorm (n : ℕ) (a : Fin n → Bool) (ψ : QuantumInformation.QubitSpace n) :
    (2 : ℝ) ^ n * (qraBladeNorm n (qraBra n a * qraStateEmbed n ψ) *
        qraBladeNorm n (qraBra n a * qraStateEmbed n ψ)) =
      ‖⟪QuantumInformation.ket a, ψ⟫_ℂ‖ ^ 2 := by
  rw [qraBladeNorm_mul_self, qra_born_rule]

end Papers.arxiv_2310_18067
