module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruiwen Dong, "Termination of linear loops under commutative updates", arXiv:2302.01003 (v2),
https://arxiv.org/abs/2302.01003v2. Original paper copyright (c) 2023 Ruiwen Dong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2302_01003.PolySemiring

/-!
# Duality and Positivity Characterizations for Linear Loops Under Commutative Updates

This module formalizes the duality reduction and positive-polynomial salience characterization from
Sections 3 and 4 of Ruiwen Dong, *Termination of linear loops under commutative updates*
(`arXiv:2302.01003v2`):

1. **Dual polynomial tuple evaluation** (`evalDualPolyVec`) evaluating an $n$-tuple of multivariate
   polynomials $(f_1, \dots, f_n) \in \mathbb{A}^n$ to the vector
   $\sum_{i=1}^n f_i(A_1^\top, \dots, A_k^\top) c_i \in \mathbb{R}^d$, together with its
   $\mathbb{R}$-linear, $\mathbb{A}$-module, and rational-cast compatibility lemmas.
2. **Transpose identity and dual orbit halfspace reduction**
   (`AreCommuting.dotProduct_matrixProd_mulVec_eq`,
   `exists_nonzero_vectorOrbit_subset_polyhedralCone_iff`, and
   `AreCommuting.vectorOrbit_subset_polyhedralCone_iff_setOrbit_dualCone_subset_closedHalfspace`),
   proving that the existence of a non-zero vector $v \in \mathbb{R}^d \setminus \{0\}$ with
   $\langle A_1, \dots, A_k \rangle \cdot v \subseteq \mathcal{C}$ is equivalent to the dual orbit
   $\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*$ being contained in a closed
   halfspace.
3. **Conic hull of the dual orbit as the image of $(\mathbb{A}^+)^n$**
   (`evalMatrix_transpose_mulVec_mem_coneHull_setOrbit_dualCone`,
   `evalDualPolyVec_mem_coneHull_setOrbit_dualCone`, `mem_coneHull_setOrbit_dualCone_iff`).
4. **Salience characterization** (`not_isSalientSet_setOrbit_dualCone_iff`,
   `isSalientSet_setOrbit_dualCone_iff`), proving that
   $\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*$ fails to be salient if and only
   if there exists a non-trivial non-negative polynomial tuple
   $f \in (\mathbb{A}^+)^n \setminus \{0^n\}$ with
   $\sum_{i=1}^n f_i(A_1^\top, \dots, A_k^\top) c_i = 0$.
5. **Computable rational witness line extraction** (`evalMonomialRatVec`,
   `evalMonomialRatVec_line_in_coneHull`, `exists_rat_line_in_coneHull_of_evalDualPolyVec_eq_zero`,
   `coeffOfMonomialList`, `findPosMonomialInList`, `findPosMonomialInTuple`,
   `extractRatLineWitness`, `extractRatLineWitness_spec`), extracting an explicit non-zero rational
   vector $w \in \mathbb{Q}^d \setminus \{0\}$ with
   $\pm w \in \mathbf{cone}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*)$
   computably from any list-encoded rational kernel tuple.

## Main declarations

* `Papers.arxiv_2302_01003.evalDualPolyVec`: dual polynomial tuple evaluation map
  $(f_1, \dots, f_n) \mapsto \sum_{i=1}^n f_i(A_1^\top, \dots, A_k^\top) c_i$.
* `Papers.arxiv_2302_01003.AreCommuting.evalDualPolyVec_smul_poly`: $\mathbb{A}$-module
  equivariance of `evalDualPolyVec`.
* `Papers.arxiv_2302_01003.AreCommuting.dotProduct_matrixProd_mulVec_eq`: transpose identity
  $c^\top (A_1^{m_1} \cdots A_k^{m_k} v) = v^\top ((A_1^\top)^{m_1} \cdots (A_k^\top)^{m_k} c)$.
* `Papers.arxiv_2302_01003.exists_nonzero_vectorOrbit_subset_polyhedralCone_iff`: equivalence
  between existence of a non-zero initial vector whose orbit stays in $\mathcal{C}$ and containment
  of the dual orbit $\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*$ in a closed
  halfspace.
* `Papers.arxiv_2302_01003.mem_coneHull_setOrbit_dualCone_iff`: representation of
  $\mathbf{cone}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*)$ as the image of
  $(\mathbb{A}^+)^n$ under `evalDualPolyVec`.
* `Papers.arxiv_2302_01003.not_isSalientSet_setOrbit_dualCone_iff`,
  `Papers.arxiv_2302_01003.isSalientSet_setOrbit_dualCone_iff`: equivalence between non-salience
  of the dual orbit and existence of $f \in (\mathbb{A}^+)^n \setminus \{0^n\}$ in the kernel of
  `evalDualPolyVec`.
* `Papers.arxiv_2302_01003.evalMonomialRatVec`,
  `Papers.arxiv_2302_01003.evalMonomialRatVec_line_in_coneHull`,
  `Papers.arxiv_2302_01003.exists_rat_line_in_coneHull_of_evalDualPolyVec_eq_zero`,
  `Papers.arxiv_2302_01003.extractRatLineWitness`,
  `Papers.arxiv_2302_01003.extractRatLineWitness_spec`: computable rational line witness
  extraction from a positive monomial or a list-encoded rational kernel tuple.

## Source correspondence

Read against `main.tex` (`arXiv:2302.01003v2`):
* Section 3 (, lines 285–291) and Section 4 (,
  , lines 411–429): `AreCommuting.dotProduct_matrixProd_mulVec_eq`,
  `exists_nonzero_vectorOrbit_subset_polyhedralCone_iff`,
  `AreCommuting.vectorOrbit_subset_polyhedralCone_iff_setOrbit_dualCone_subset_closedHalfspace`.
* Section 3 (, lines 301–308) and Section 4 (,
  lines 431–456): `evalDualPolyVec`, `evalMatrix_transpose_mulVec_mem_coneHull_setOrbit_dualCone`,
  `evalDualPolyVec_mem_coneHull_setOrbit_dualCone`, `mem_coneHull_setOrbit_dualCone_iff`,
  `not_isSalientSet_setOrbit_dualCone_iff`, `isSalientSet_setOrbit_dualCone_iff`.
* Section 3 (, line 353) and Section 4 (lines 446–455):
  `evalMonomialRatVec`, `evalMonomialRatVec_line_in_coneHull`,
  `exists_rat_line_in_coneHull_of_evalDualPolyVec_eq_zero`, `extractRatLineWitness`,
  `extractRatLineWitness_spec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_01003

open Matrix BigOperators PointedCone

/-! ### Section 1: Dual Polynomial Tuple Evaluation -/

/-- Evaluate an $n$-tuple of multivariate polynomials $f = (f_1, \dots, f_n) \in \mathbb{A}^n$
against the transposed matrix tuple $(A_1^\top, \dots, A_k^\top)$ and constraint vectors
$c_1, \dots, c_n \in \mathbb{R}^d$:
$\sum_{i=1}^n f_i(A_1^\top, \dots, A_k^\top) c_i$. -/
noncomputable def evalDualPolyVec {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin n → Fin d → ℝ)
    (f : Fin n → MvPolynomial (Fin k) ℝ) : Fin d → ℝ :=
  ∑ i : Fin n, (evalMatrix (fun j ↦ (A j).transpose) (f i)).mulVec (c i)

theorem evalDualPolyVec_def {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin n → Fin d → ℝ)
    (f : Fin n → MvPolynomial (Fin k) ℝ) :
    evalDualPolyVec A c f =
      ∑ i : Fin n, (evalMatrix (fun j ↦ (A j).transpose) (f i)).mulVec (c i) := by rfl

@[simp]
theorem evalDualPolyVec_zero {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin n → Fin d → ℝ) :
    evalDualPolyVec A c 0 = 0 := by
  simp [evalDualPolyVec_def]

@[simp]
theorem evalDualPolyVec_add {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin n → Fin d → ℝ)
    (f g : Fin n → MvPolynomial (Fin k) ℝ) :
    evalDualPolyVec A c (f + g) = evalDualPolyVec A c f + evalDualPolyVec A c g := by
  simp only [evalDualPolyVec_def, Pi.add_apply, evalMatrix_add, Matrix.add_mulVec,
    Finset.sum_add_distrib]

@[simp]
theorem evalDualPolyVec_neg {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin n → Fin d → ℝ)
    (f : Fin n → MvPolynomial (Fin k) ℝ) :
    evalDualPolyVec A c (-f) = -evalDualPolyVec A c f := by
  simp only [evalDualPolyVec_def, Pi.neg_apply, evalMatrix_neg, Matrix.neg_mulVec,
    Finset.sum_neg_distrib]

@[simp]
theorem evalDualPolyVec_sub {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin n → Fin d → ℝ)
    (f g : Fin n → MvPolynomial (Fin k) ℝ) :
    evalDualPolyVec A c (f - g) = evalDualPolyVec A c f - evalDualPolyVec A c g := by
  rw [sub_eq_add_neg, evalDualPolyVec_add, evalDualPolyVec_neg, ← sub_eq_add_neg]

@[simp]
theorem evalDualPolyVec_smul_real {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin n → Fin d → ℝ)
    (r : ℝ) (f : Fin n → MvPolynomial (Fin k) ℝ) :
    evalDualPolyVec A c (r • f) = r • evalDualPolyVec A c f := by
  simp only [evalDualPolyVec_def, Pi.smul_apply, evalMatrix_smul, Matrix.smul_mulVec,
    Finset.smul_sum]

@[simp]
theorem evalDualPolyVec_single {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin n → Fin d → ℝ)
    (i : Fin n) (p : MvPolynomial (Fin k) ℝ) :
    evalDualPolyVec A c (Pi.single i p) =
      (evalMatrix (fun j ↦ (A j).transpose) p).mulVec (c i) := by
  rw [evalDualPolyVec_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Under mutual commutativity of $A_1, \dots, A_k$, `evalDualPolyVec A c` is equivariant with
respect to polynomial multiplication $p \cdot f$ on $\mathbb{A}^n$ and matrix evaluation
$p(A_1^\top, \dots, A_k^\top)$ on $\mathbb{R}^d$. -/
theorem AreCommuting.evalDualPolyVec_smul_poly {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A)
    (c : Fin n → Fin d → ℝ) (p : MvPolynomial (Fin k) ℝ)
    (f : Fin n → MvPolynomial (Fin k) ℝ) :
    evalDualPolyVec A c (p • f) =
      (evalMatrix (fun j ↦ (A j).transpose) p).mulVec (evalDualPolyVec A c f) := by
  rw [evalDualPolyVec_def, evalDualPolyVec_def, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, hA.transpose.evalMatrix_mul, Matrix.mulVec_mulVec]

/-- Evaluating `evalDualPolyVec` on rational matrices, rational constraint vectors, and a rational
polynomial tuple cast to $\mathbb{R}$ coincides with casting the rational evaluation vector to
$\mathbb{R}^d$. -/
theorem evalDualPolyVec_ratToReal {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ)
    (f : Fin n → MvPolynomial (Fin k) ℚ) :
    evalDualPolyVec (fun j ↦ ratToRealMat (A j)) (fun i ↦ ratToRealVec (c i))
      (ratToRealPolyTuple f) =
      ratToRealVec (∑ i : Fin n, (evalMatrix (fun j ↦ (A j).transpose) (f i)).mulVec (c i)) := by
  rw [evalDualPolyVec_def]
  have hterm : ∀ i : Fin n,
      (evalMatrix (fun j ↦ (ratToRealMat (A j)).transpose) (ratToRealPolyTuple f i)).mulVec
        (ratToRealVec (c i)) =
      ratToRealVec ((evalMatrix (fun j ↦ (A j).transpose) (f i)).mulVec (c i)) := by
    intro i
    have htr : (fun j ↦ (ratToRealMat (A j)).transpose) =
        fun j ↦ ratToRealMat (A j).transpose := by
      funext j
      exact (ratToRealMat_transpose (A j)).symm
    rw [htr, ratToRealPolyTuple_apply, evalMatrix_ratToRealPoly, ratToRealMat_mulVec]
  simp only [hterm]
  ext l
  simp [Finset.sum_apply]

/-! ### Section 2: Transpose Identity and Dual Orbit Halfspace Characterization -/

/-- Under mutual commutativity of $A_1, \dots, A_k$, the inner product
$c^\top (A_1^{m_1} \cdots A_k^{m_k} v)$ equals
$v^\top ((A_1^\top)^{m_1} \cdots (A_k^\top)^{m_k} c)$. -/
theorem AreCommuting.dotProduct_matrixProd_mulVec_eq {d k : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A)
    (c v : Fin d → ℝ) (m : Fin k → ℕ) :
    c ⬝ᵥ (matrixProd A m).mulVec v =
      v ⬝ᵥ (matrixProd (fun j ↦ (A j).transpose) m).mulVec c := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hA.matrixProd_transpose]

/-- Under mutual commutativity of $A_1, \dots, A_k$, the orbit
$\langle A_1, \dots, A_k \rangle \cdot v$ is contained in the polyhedral cone $\mathcal{C}$ if and
only if the dual orbit $\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*$ is contained
in the closed halfspace $\mathcal{H}_v = \{x \in \mathbb{R}^d \mid v^\top x \ge 0\}$. -/
theorem AreCommuting.vectorOrbit_subset_polyhedralCone_iff_setOrbit_dualCone_subset_closedHalfspace
    {d k n : ℕ} {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A)
    (c : Fin n → Fin d → ℝ) (v : Fin d → ℝ) :
    vectorOrbit A v ⊆ (polyhedralCone c : Set (Fin d → ℝ)) ↔
      setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ)) ⊆ closedHalfspace v := by
  constructor
  · intro hv w hw
    rw [mem_setOrbit] at hw
    obtain ⟨m, x, hx, rfl⟩ := hw
    rw [mem_closedHalfspace, ← hA.dotProduct_matrixProd_mulVec_eq, dotProduct_comm]
    exact dualCone_nonneg_dotProduct_of_mem_polyhedralCone
      (hv (matrixProd_mulVec_mem_vectorOrbit A v m)) hx
  · intro hdual w hw
    rw [mem_vectorOrbit] at hw
    obtain ⟨m, rfl⟩ := hw
    rw [SetLike.mem_coe, mem_polyhedralCone]
    intro i
    rw [hA.dotProduct_matrixProd_mulVec_eq]
    exact mem_closedHalfspace.mp (hdual (matrixProd_mulVec_mem_setOrbit (fun j ↦ (A j).transpose)
      (generator_mem_dualCone c i) m))

/-- Under mutual commutativity of $A_1, \dots, A_k$, there exists a non-zero vector
$v \in \mathbb{R}^d \setminus \{0\}$ whose orbit $\langle A_1, \dots, A_k \rangle \cdot v$ is
contained in the polyhedral cone $\mathcal{C}$ if and only if the dual orbit
$\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*$ is contained in some closed
halfspace. -/
theorem exists_nonzero_vectorOrbit_subset_polyhedralCone_iff {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A)
    (c : Fin n → Fin d → ℝ) :
    (∃ v : Fin d → ℝ, v ≠ 0 ∧ vectorOrbit A v ⊆ (polyhedralCone c : Set (Fin d → ℝ))) ↔
      ContainedInClosedHalfspace
        (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) := by
  rw [containedInClosedHalfspace_def]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦
    hA.vectorOrbit_subset_polyhedralCone_iff_setOrbit_dualCone_subset_closedHalfspace c v

/-! ### Section 3: Conic Hull of the Dual Orbit via Non-Negative Polynomials -/

/-- For any polynomial $g \in \mathbb{A}^+$ with non-negative coefficients and any generator $c_i$,
the vector $g(A_1^\top, \dots, A_k^\top) c_i$ belongs to the conical hull
$\mathbf{cone}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*)$. -/
theorem evalMatrix_transpose_mulVec_mem_coneHull_setOrbit_dualCone {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin n → Fin d → ℝ) (i : Fin n)
    {g : MvPolynomial (Fin k) ℝ} (hg : IsNonnegPoly g) :
    (evalMatrix (fun j ↦ (A j).transpose) g).mulVec (c i) ∈
      coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) := by
  let B : Fin k → Matrix (Fin d) (Fin d) ℝ := fun j ↦ (A j).transpose
  let K : PointedCone ℝ (Fin d → ℝ) := coneHull (setOrbit B (dualCone c : Set (Fin d → ℝ)))
  rw [evalMatrix_def, Finsupp.sum]
  have hsum :
      (∑ m ∈ g.coeff.support, g.coeff m • matrixProd B (fun j ↦ m j)).mulVec (c i) =
        ∑ m ∈ g.coeff.support, g.coeff m • (matrixProd B (fun j ↦ m j)).mulVec (c i) := by
    induction g.coeff.support using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm, Matrix.add_mulVec, Matrix.smul_mulVec, ih, Finset.sum_insert hm]
  rw [hsum]
  refine Submodule.sum_mem K fun m _ ↦ ?_
  refine PointedCone.smul_mem K (hg m) ?_
  exact subset_coneHull _ (matrixProd_mulVec_mem_setOrbit B (generator_mem_dualCone c i) _)

/-- For any tuple of non-negative polynomials $g = (g_1, \dots, g_n) \in (\mathbb{A}^+)^n$, the
vector $\sum_{i=1}^n g_i(A_1^\top, \dots, A_k^\top) c_i$ belongs to the conical hull
$\mathbf{cone}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*)$. -/
theorem evalDualPolyVec_mem_coneHull_setOrbit_dualCone {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin n → Fin d → ℝ)
    {g : Fin n → MvPolynomial (Fin k) ℝ} (hg : IsNonnegPolyTuple g) :
    evalDualPolyVec A c g ∈
      coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) := by
  rw [evalDualPolyVec_def]
  exact Submodule.sum_mem _ fun i _ ↦
    evalMatrix_transpose_mulVec_mem_coneHull_setOrbit_dualCone A c i (hg.apply i)

/-- A vector $v \in \mathbb{R}^d$ belongs to the conical hull
$\mathbf{cone}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*)$ if and only if there
exists a non-negative polynomial tuple $g \in (\mathbb{A}^+)^n$ such that
$\sum_{i=1}^n g_i(A_1^\top, \dots, A_k^\top) c_i = v$. -/
theorem mem_coneHull_setOrbit_dualCone_iff {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (c : Fin n → Fin d → ℝ) (v : Fin d → ℝ) :
    v ∈ coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) ↔
      ∃ g : Fin n → MvPolynomial (Fin k) ℝ, IsNonnegPolyTuple g ∧ evalDualPolyVec A c g = v := by
  constructor
  · intro hv
    let K : PointedCone ℝ (Fin d → ℝ) :=
      { carrier := {w : Fin d → ℝ |
          ∃ g : Fin n → MvPolynomial (Fin k) ℝ, IsNonnegPolyTuple g ∧ evalDualPolyVec A c g = w}
        add_mem' := by
          rintro w₁ w₂ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
          exact ⟨g₁ + g₂, hg₁.add hg₂, evalDualPolyVec_add A c g₁ g₂⟩
        zero_mem' := ⟨0, IsNonnegPolyTuple.zero, evalDualPolyVec_zero A c⟩
        smul_mem' := by
          rintro a w ⟨g, hg, rfl⟩
          refine ⟨(a : ℝ) • g, (isNonnegPolyTuple_def _).mpr fun i ↦ ?_,
            evalDualPolyVec_smul_real A c (a : ℝ) g⟩
          exact IsNonnegPoly.smul a.2 (hg.apply i) }
    have hle :
        coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) ≤ K := by
      rw [coneHull_def, Submodule.span_le]
      rintro w hw
      rw [mem_setOrbit] at hw
      obtain ⟨m, x, hx, rfl⟩ := hw
      rw [SetLike.mem_coe, mem_dualCone_iff] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      let m₀ : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm m
      have hm₀ : (fun j ↦ m₀ j) = m := Finsupp.equivFunOnFinite.apply_symm_apply m
      refine ⟨fun i ↦ MvPolynomial.monomial m₀ (r i),
        (isNonnegPolyTuple_def _).mpr fun i ↦ IsNonnegPoly.monomial m₀ (hr i), ?_⟩
      rw [evalDualPolyVec_def, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [evalMatrix_monomial, hm₀, Matrix.smul_mulVec, Matrix.mulVec_smul]
    exact hle hv
  · rintro ⟨g, hg, rfl⟩
    exact evalDualPolyVec_mem_coneHull_setOrbit_dualCone A c hg

/-! ### Section 4: Salience Characterization -/

private theorem isNonnegPoly_sub_monomial_coeff {k : ℕ}
    {p : MvPolynomial (Fin k) ℝ} (hp : IsNonnegPoly p) (m : Fin k →₀ ℕ) :
    IsNonnegPoly (p - MvPolynomial.monomial m (p.coeff m)) := by
  intro n
  have hadd :
      (p - MvPolynomial.monomial m (p.coeff m)).coeff n +
        (MvPolynomial.monomial m (p.coeff m)).coeff n = p.coeff n := by
    have h1 :
        (p - MvPolynomial.monomial m (p.coeff m) +
          MvPolynomial.monomial m (p.coeff m)).coeff n = p.coeff n := by
      rw [sub_add_cancel]
    simpa only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using h1
  rw [MvPolynomial.coeff_monomial] at hadd
  split_ifs at hadd with hnm
  · subst hnm
    linarith
  · linarith [hp n]

private theorem isNonnegPolyTuple_single {k n : ℕ} (i : Fin n)
    {p : MvPolynomial (Fin k) ℝ} (hp : IsNonnegPoly p) :
    IsNonnegPolyTuple (Pi.single i p) := by
  rw [isNonnegPolyTuple_def]
  intro j
  by_cases hji : j = i
  · subst hji
    simpa using hp
  · simp [hji]

private theorem isNonnegPolyTuple_sub_single_monomial {k n : ℕ}
    {f : Fin n → MvPolynomial (Fin k) ℝ} (hf : IsNonnegPolyTuple f)
    (i : Fin n) (m : Fin k →₀ ℕ) :
    IsNonnegPolyTuple (f - Pi.single i (MvPolynomial.monomial m ((f i).coeff m))) := by
  rw [isNonnegPolyTuple_def]
  intro j
  rw [Pi.sub_apply]
  by_cases hji : j = i
  · subst hji
    rw [Pi.single_eq_same]
    exact isNonnegPoly_sub_monomial_coeff (hf.apply j) m
  · rw [Pi.single_eq_of_ne hji, sub_zero]
    exact hf.apply j

/-- Under mutual commutativity and invertibility of $A_1, \dots, A_k$ and non-zero constraint
vectors $c_1, \dots, c_n \in \mathbb{R}^d \setminus \{0\}$, the dual orbit
$\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*$ is not salient if and only if there
exists a non-trivial non-negative polynomial tuple
$f = (f_1, \dots, f_n) \in (\mathbb{A}^+)^n \setminus \{0^n\}$ such that
$\sum_{i=1}^n f_i(A_1^\top, \dots, A_k^\top) c_i = 0$. -/
theorem not_isSalientSet_setOrbit_dualCone_iff {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A) (hInv : AreInvertible A)
    {c : Fin n → Fin d → ℝ} (hc : ∀ i, c i ≠ 0) :
    ¬ IsSalientSet (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) ↔
      ∃ f : Fin n → MvPolynomial (Fin k) ℝ,
        IsNontrivialNonnegPolyTuple f ∧ evalDualPolyVec A c f = 0 := by
  rw [not_isSalientSet_iff]
  constructor
  · rintro ⟨w, hw_ne, hw_pos, hw_neg⟩
    rw [mem_coneHull_setOrbit_dualCone_iff] at hw_pos hw_neg
    obtain ⟨g, hg, hg_eq⟩ := hw_pos
    obtain ⟨h, hh, hh_eq⟩ := hw_neg
    refine ⟨g + h, (isNontrivialNonnegPolyTuple_def _).mpr ⟨hg.add hh, ?_⟩, ?_⟩
    · intro hgh_zero
      apply hw_ne
      rw [← hg_eq]
      have hg_zero : g = 0 := by
        ext i m
        have hsum_coeff : (g i).coeff m + (h i).coeff m = 0 := by
          have h1 : ((g + h) i).coeff m = 0 := by
            rw [hgh_zero]
            rfl
          simpa only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using h1
        change (g i).coeff m = 0
        exact le_antisymm (by linarith [hh.apply i m]) (hg.apply i m)
      simp [hg_zero]
    · rw [evalDualPolyVec_add, hg_eq, hh_eq, add_neg_cancel]
  · rintro ⟨f, hf, hf_zero⟩
    rw [isNontrivialNonnegPolyTuple_iff_exists_isPosPoly] at hf
    obtain ⟨hf_nn, i₀, hi₀⟩ := hf
    rw [isPosPoly_iff_exists_pos_coeff] at hi₀
    obtain ⟨_, m, hm_pos⟩ := hi₀
    let g₀ : MvPolynomial (Fin k) ℝ := MvPolynomial.monomial m ((f i₀).coeff m)
    let e₀ : Fin n → MvPolynomial (Fin k) ℝ := Pi.single i₀ 1
    have hsingle : Pi.single i₀ g₀ = g₀ • e₀ := by
      ext j
      by_cases hji : j = i₀
      · subst hji; simp [e₀]
      · simp [e₀, hji]
    let w : Fin d → ℝ := evalDualPolyVec A c (g₀ • e₀)
    have hw_eval :
        w = (f i₀).coeff m •
          (matrixProd (fun j ↦ (A j).transpose) (fun j ↦ m j)).mulVec (c i₀) := by
      change evalDualPolyVec A c (g₀ • e₀) = _
      rw [hA.evalDualPolyVec_smul_poly, evalDualPolyVec_single, evalMatrix_one, Matrix.one_mulVec,
        evalMatrix_monomial, Matrix.smul_mulVec]
    have hw_ne : w ≠ 0 := by
      rw [hw_eval]
      exact smul_ne_zero (ne_of_gt hm_pos)
        (hInv.transpose.matrixProd_mulVec_ne_zero (fun j ↦ m j) (hc i₀))
    have hw_mem :
        w ∈ coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) := by
      refine evalDualPolyVec_mem_coneHull_setOrbit_dualCone A c ?_
      rw [← hsingle]
      exact isNonnegPolyTuple_single i₀ (IsNonnegPoly.monomial m (le_of_lt hm_pos))
    have hnw_mem :
        -w ∈ coneHull (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) := by
      have hnw_eq : -w = evalDualPolyVec A c (f - Pi.single i₀ g₀) := by
        rw [evalDualPolyVec_sub, hf_zero, zero_sub, hsingle]
      rw [hnw_eq]
      exact evalDualPolyVec_mem_coneHull_setOrbit_dualCone A c
        (isNonnegPolyTuple_sub_single_monomial hf_nn i₀ m)
    exact ⟨w, hw_ne, hw_mem, hnw_mem⟩

/-- Under mutual commutativity and invertibility of $A_1, \dots, A_k$ and non-zero constraint
vectors $c_1, \dots, c_n \in \mathbb{R}^d \setminus \{0\}$, the dual orbit
$\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*$ is salient if and only if every
non-trivial non-negative polynomial tuple $f \in (\mathbb{A}^+)^n \setminus \{0^n\}$ satisfies
$\sum_{i=1}^n f_i(A_1^\top, \dots, A_k^\top) c_i \ne 0$. -/
theorem isSalientSet_setOrbit_dualCone_iff {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℝ} (hA : AreCommuting A) (hInv : AreInvertible A)
    {c : Fin n → Fin d → ℝ} (hc : ∀ i, c i ≠ 0) :
    IsSalientSet (setOrbit (fun j ↦ (A j).transpose) (dualCone c : Set (Fin d → ℝ))) ↔
      ∀ f : Fin n → MvPolynomial (Fin k) ℝ,
        IsNontrivialNonnegPolyTuple f → evalDualPolyVec A c f ≠ 0 := by
  rw [← not_iff_not, not_isSalientSet_setOrbit_dualCone_iff hA hInv hc]
  push Not
  rfl

/-! ### Section 5: Computable Rational Witness Line Extraction -/

/-- Computably evaluate a single rational monomial term
$q \cdot ((A_1^\top)^{m_1} \cdots (A_k^\top)^{m_k}) c_{i_0} \in \mathbb{Q}^d$. -/
def evalMonomialRatVec {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ)
    (i₀ : Fin n) (m : Fin k → ℕ) (q : ℚ) : Fin d → ℚ :=
  q • (matrixProd (fun j ↦ (A j).transpose) m).mulVec (c i₀)

theorem evalMonomialRatVec_def {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ)
    (i₀ : Fin n) (m : Fin k → ℕ) (q : ℚ) :
    evalMonomialRatVec A c i₀ m q =
      q • (matrixProd (fun j ↦ (A j).transpose) m).mulVec (c i₀) := by rfl

/-- Given invertible rational matrices $A_1, \dots, A_k$, non-zero rational constraint vectors
$c_1, \dots, c_n$, a non-negative rational kernel polynomial tuple $f$, and any coordinate $i_0$
and exponent $m$ with strictly positive coefficient $q = (f_{i_0})_m > 0$, the computable rational
vector `evalMonomialRatVec A c i₀ (fun j ↦ m j) ((f i₀).coeff m)` is non-zero and both it and its
negation lie in $\mathbf{cone}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*)$. -/
theorem evalMonomialRatVec_line_in_coneHull {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hInv : AreInvertible A)
    {c : Fin n → Fin d → ℚ} (hc : ∀ i, c i ≠ 0)
    {f : Fin n → MvPolynomial (Fin k) ℚ}
    (hf_nn : IsNonnegPolyTuple (ratToRealPolyTuple f))
    (hf_zero :
      evalDualPolyVec (fun j ↦ ratToRealMat (A j)) (fun i ↦ ratToRealVec (c i))
        (ratToRealPolyTuple f) = 0)
    {i₀ : Fin n} {m : Fin k →₀ ℕ} (hm_pos : 0 < (f i₀).coeff m) :
    let w := evalMonomialRatVec A c i₀ (fun j ↦ m j) ((f i₀).coeff m)
    w ≠ 0 ∧
      ratToRealVec w ∈ coneHull
        (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
          (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∧
      -ratToRealVec w ∈ coneHull
        (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
          (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) := by
  let A_R : Fin k → Matrix (Fin d) (Fin d) ℝ := fun j ↦ ratToRealMat (A j)
  let c_R : Fin n → Fin d → ℝ := fun i ↦ ratToRealVec (c i)
  let f_R : Fin n → MvPolynomial (Fin k) ℝ := ratToRealPolyTuple f
  let w : Fin d → ℚ := evalMonomialRatVec A c i₀ (fun j ↦ m j) ((f i₀).coeff m)
  have hm_pos_real : 0 < (f_R i₀).coeff m := by
    simp only [f_R, ratToRealPolyTuple_apply, coeff_ratToRealPoly]
    exact Rat.cast_pos.mpr hm_pos
  have hw_ne : w ≠ 0 := by
    rw [show w = (f i₀).coeff m •
      (matrixProd (fun j ↦ (A j).transpose) (fun j ↦ m j)).mulVec (c i₀) from
        evalMonomialRatVec_def A c i₀ (fun j ↦ m j) ((f i₀).coeff m)]
    exact smul_ne_zero (ne_of_gt hm_pos)
      (hInv.transpose.matrixProd_mulVec_ne_zero (fun j ↦ m j) (hc i₀))
  let g₀ : MvPolynomial (Fin k) ℝ := MvPolynomial.monomial m ((f_R i₀).coeff m)
  have hw_cast : ratToRealVec w = evalDualPolyVec A_R c_R (Pi.single i₀ g₀) := by
    rw [evalDualPolyVec_single, evalMatrix_monomial, Matrix.smul_mulVec]
    have htr : (fun j ↦ (A_R j).transpose) = fun j ↦ ratToRealMat (A j).transpose := by
      funext j
      exact (ratToRealMat_transpose (A j)).symm
    have hcoeff : (f_R i₀).coeff m = ((f i₀).coeff m : ℝ) := by
      simp [f_R]
    simp only [w, evalMonomialRatVec_def, c_R, htr, hcoeff, ratToRealVec_smul,
      ← ratToRealMat_matrixProd, ratToRealMat_mulVec]
  have hw_mem :
      ratToRealVec w ∈
        coneHull (setOrbit (fun j ↦ (A_R j).transpose) (dualCone c_R : Set (Fin d → ℝ))) := by
    rw [hw_cast]
    exact evalDualPolyVec_mem_coneHull_setOrbit_dualCone A_R c_R
      (isNonnegPolyTuple_single i₀ (IsNonnegPoly.monomial m (le_of_lt hm_pos_real)))
  have hnw_mem :
      -ratToRealVec w ∈
        coneHull (setOrbit (fun j ↦ (A_R j).transpose) (dualCone c_R : Set (Fin d → ℝ))) := by
    have hnw_eq : -ratToRealVec w = evalDualPolyVec A_R c_R (f_R - Pi.single i₀ g₀) := by
      rw [hw_cast, evalDualPolyVec_sub, hf_zero, zero_sub]
    rw [hnw_eq]
    exact evalDualPolyVec_mem_coneHull_setOrbit_dualCone A_R c_R
      (isNonnegPolyTuple_sub_single_monomial hf_nn i₀ m)
  exact ⟨hw_ne, hw_mem, hnw_mem⟩

/-- Given invertible rational matrices $A_1, \dots, A_k \in \mathbb{Q}^{d \times d}$, non-zero
rational constraint vectors $c_1, \dots, c_n \in \mathbb{Q}^d \setminus \{0\}$, and a rational
polynomial tuple $f \in (\mathbb{Q}[X_1, \dots, X_k])^n$ whose cast to $\mathbb{R}$ lies in
$(\mathbb{A}^+)^n \setminus \{0^n\}$ and satisfies
$\sum_{i=1}^n f_i(A_1^\top, \dots, A_k^\top) c_i = 0$, there exists a non-zero rational vector
$w \in \mathbb{Q}^d \setminus \{0\}$ such that both $w$ and $-w$ (cast to $\mathbb{R}^d$) lie in
$\mathbf{cone}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*)$. -/
theorem exists_rat_line_in_coneHull_of_evalDualPolyVec_eq_zero {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hInv : AreInvertible A)
    {c : Fin n → Fin d → ℚ} (hc : ∀ i, c i ≠ 0)
    {f : Fin n → MvPolynomial (Fin k) ℚ}
    (hf_pos : IsNontrivialNonnegPolyTuple (ratToRealPolyTuple f))
    (hf_zero :
      evalDualPolyVec (fun j ↦ ratToRealMat (A j)) (fun i ↦ ratToRealVec (c i))
        (ratToRealPolyTuple f) = 0) :
    ∃ w : Fin d → ℚ, w ≠ 0 ∧
      ratToRealVec w ∈ coneHull
        (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
          (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∧
      -ratToRealVec w ∈ coneHull
        (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
          (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) := by
  have hf_nn : IsNonnegPolyTuple (ratToRealPolyTuple f) :=
    ((isNontrivialNonnegPolyTuple_def _).mp hf_pos).1
  rw [isNontrivialNonnegPolyTuple_ratToRealPolyTuple_iff,
    isNontrivialNonnegPolyTupleRat_iff_exists_pos_coeff] at hf_pos
  obtain ⟨_, i₀, m, hm_pos⟩ := hf_pos
  exact ⟨evalMonomialRatVec A c i₀ (fun j ↦ m j) ((f i₀).coeff m),
    evalMonomialRatVec_line_in_coneHull hInv hc hf_nn hf_zero hm_pos⟩

/-- Computably aggregate the coefficient of exponent tuple `m : Fin k → ℕ` in a monomial list
`l : List (List ℕ × ℚ)`. -/
def coeffOfMonomialList {k : ℕ} (l : List (List ℕ × ℚ)) (m : Fin k → ℕ) : ℚ :=
  l.foldr (fun p acc ↦ if ∀ j : Fin k, p.1.getD j.val 0 = m j then p.2 + acc else acc) 0

theorem coeffOfMonomialList_def {k : ℕ} (l : List (List ℕ × ℚ)) (m : Fin k → ℕ) :
    coeffOfMonomialList l m =
      l.foldr (fun p acc ↦ if ∀ j : Fin k, p.1.getD j.val 0 = m j then p.2 + acc else acc) 0 := by
  rfl

@[simp]
theorem coeffOfMonomialList_nil {k : ℕ} (m : Fin k → ℕ) :
    coeffOfMonomialList ([] : List (List ℕ × ℚ)) m = 0 := by rfl

@[simp]
theorem coeffOfMonomialList_cons {k : ℕ} (p : List ℕ × ℚ) (l : List (List ℕ × ℚ))
    (m : Fin k → ℕ) :
    coeffOfMonomialList (p :: l) m =
      if ∀ j : Fin k, p.1.getD j.val 0 = m j then p.2 + coeffOfMonomialList l m
      else coeffOfMonomialList l m := by rfl

/-- The computable coefficient aggregator `coeffOfMonomialList` equals the exact polynomial
coefficient of `MvPolynomial.ofMonomialList k l`. -/
theorem coeffOfMonomialList_eq {k : ℕ} (l : List (List ℕ × ℚ)) (m : Fin k → ℕ) :
    coeffOfMonomialList l m =
      (MvPolynomial.ofMonomialList k l).coeff (Finsupp.equivFunOnFinite.symm m) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [coeffOfMonomialList_cons, MvPolynomial.ofMonomialList_cons, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_monomial, ih]
    have hiff :
        (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ p.1.getD j.val 0) =
          Finsupp.equivFunOnFinite.symm m ↔ ∀ j : Fin k, p.1.getD j.val 0 = m j := by
      rw [Equiv.apply_eq_iff_eq, funext_iff]
    by_cases h1 : ∀ j : Fin k, p.1.getD j.val 0 = m j
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (hiff.mpr h1)).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h1 (hiff.mp h)).elim), zero_add]

private theorem exists_mem_of_coeff_ofMonomialList_ne_zero {k : ℕ}
    (l : List (List ℕ × ℚ)) (m₀ : Fin k →₀ ℕ)
    (h : (MvPolynomial.ofMonomialList k l).coeff m₀ ≠ 0) :
    ∃ p ∈ l, (fun j : Fin k ↦ p.1.getD j.val 0) = fun j ↦ m₀ j := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rw [MvPolynomial.ofMonomialList_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial] at h
    by_cases hp : (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ p.1.getD j.val 0) = m₀
    · refine ⟨p, List.mem_cons_self, ?_⟩
      funext j
      have hj := DFunLike.congr_fun hp j
      simpa using hj
    · have h' : (MvPolynomial.ofMonomialList k l).coeff m₀ ≠ 0 := by
        simpa only [hp, ite_false, zero_add] using h
      obtain ⟨q, hql, hq⟩ := ih h'
      exact ⟨q, List.mem_cons_of_mem p hql, hq⟩

/-- Computably locate the first exponent tuple `m : Fin k → ℕ` in a monomial list `l` whose
aggregated coefficient is strictly positive, returning `(m, coeff)`. -/
def findPosMonomialInList (k : ℕ) (l : List (List ℕ × ℚ)) : Option ((Fin k → ℕ) × ℚ) :=
  l.findSome? fun p ↦
    let m : Fin k → ℕ := fun j ↦ p.1.getD j.val 0
    let q : ℚ := coeffOfMonomialList l m
    if 0 < q then some (m, q) else none

theorem findPosMonomialInList_def (k : ℕ) (l : List (List ℕ × ℚ)) :
    findPosMonomialInList k l =
      l.findSome? fun p ↦
        let m : Fin k → ℕ := fun j ↦ p.1.getD j.val 0
        let q : ℚ := coeffOfMonomialList l m
        if 0 < q then some (m, q) else none := by rfl

/-- Any `(m, q)` returned by `findPosMonomialInList k l` has `0 < q` and matches the exact
coefficient of `MvPolynomial.ofMonomialList k l` at `m`. -/
theorem findPosMonomialInList_eq_some {k : ℕ} {l : List (List ℕ × ℚ)}
    {m : Fin k → ℕ} {q : ℚ} (h : findPosMonomialInList k l = some (m, q)) :
    0 < q ∧ (MvPolynomial.ofMonomialList k l).coeff (Finsupp.equivFunOnFinite.symm m) = q := by
  rw [findPosMonomialInList_def, List.findSome?_eq_some_iff] at h
  obtain ⟨_, p, _, _, hp, _⟩ := h
  dsimp only at hp
  split_ifs at hp with hpos
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact ⟨hpos, (coeffOfMonomialList_eq l _).symm⟩

/-- Whenever `MvPolynomial.ofMonomialList k l` is coefficientwise positive,
`findPosMonomialInList k l` succeeds. -/
theorem exists_findPosMonomialInList_eq_some {k : ℕ} {l : List (List ℕ × ℚ)}
    (hl : MvPolynomial.IsPosCoeff (MvPolynomial.ofMonomialList k l)) :
    ∃ (m : Fin k → ℕ) (q : ℚ), findPosMonomialInList k l = some (m, q) := by
  obtain ⟨m₀, hm₀⟩ := hl.1.exists_coeff_pos_of_ne_zero hl.2
  obtain ⟨p, hpl, hp_eq⟩ := exists_mem_of_coeff_ofMonomialList_ne_zero l m₀ (ne_of_gt hm₀)
  have hne_none : findPosMonomialInList k l ≠ none := by
    rw [findPosMonomialInList_def, ne_eq, List.findSome?_eq_none_iff]
    intro hall
    have hnone := hall p hpl
    dsimp only at hnone
    have hq_pos : 0 < coeffOfMonomialList l (fun j : Fin k ↦ p.1.getD j.val 0) := by
      rw [coeffOfMonomialList_eq, hp_eq]
      have hsymm : Finsupp.equivFunOnFinite.symm (fun j : Fin k ↦ m₀ j) = m₀ :=
        Finsupp.equivFunOnFinite.symm_apply_apply m₀
      rwa [hsymm]
    simp only [hq_pos, ite_true, reduceCtorEq] at hnone
  cases hres : findPosMonomialInList k l with
  | none => exact (hne_none hres).elim
  | some mq => exact ⟨mq.1, mq.2, rfl⟩

/-- Computably locate a coordinate `i : Fin n`, exponent tuple `m : Fin k → ℕ`, and positive
coefficient `q : ℚ` from a list-encoded rational polynomial tuple `t`. -/
def findPosMonomialInTuple (k n : ℕ) (t : List (List (List ℕ × ℚ))) :
    Option (Fin n × (Fin k → ℕ) × ℚ) :=
  (List.finRange n).findSome? fun i ↦
    (findPosMonomialInList k (t.getD i.val [])).map fun mq ↦ (i, mq.1, mq.2)

theorem findPosMonomialInTuple_def (k n : ℕ) (t : List (List (List ℕ × ℚ))) :
    findPosMonomialInTuple k n t =
      (List.finRange n).findSome? fun i ↦
        (findPosMonomialInList k (t.getD i.val [])).map fun mq ↦ (i, mq.1, mq.2) := by rfl

/-- Any `(i₀, m, q)` returned by `findPosMonomialInTuple k n t` satisfies `0 < q` and matches the
exact coefficient of `MvPolynomial.tupleOfMonomialLists k n t i₀` at `m`. -/
theorem findPosMonomialInTuple_eq_some {k n : ℕ} {t : List (List (List ℕ × ℚ))}
    {i₀ : Fin n} {m : Fin k → ℕ} {q : ℚ}
    (h : findPosMonomialInTuple k n t = some (i₀, m, q)) :
    0 < q ∧
      (MvPolynomial.tupleOfMonomialLists k n t i₀).coeff (Finsupp.equivFunOnFinite.symm m) = q := by
  rw [findPosMonomialInTuple_def, List.findSome?_eq_some_iff] at h
  obtain ⟨_, i, _, _, hi, _⟩ := h
  cases hlist : findPosMonomialInList k (t.getD i.val []) with
  | none =>
    rw [hlist] at hi
    cases hi
  | some mq =>
    rw [hlist] at hi
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    rw [MvPolynomial.tupleOfMonomialLists_apply]
    exact findPosMonomialInList_eq_some hlist

/-- Whenever `MvPolynomial.tupleOfMonomialLists k n t` is a non-trivial non-negative rational
polynomial tuple, `findPosMonomialInTuple k n t` succeeds. -/
theorem exists_findPosMonomialInTuple_eq_some {k n : ℕ} {t : List (List (List ℕ × ℚ))}
    (ht : IsNontrivialNonnegPolyTupleRat (MvPolynomial.tupleOfMonomialLists k n t)) :
    ∃ (i₀ : Fin n) (m : Fin k → ℕ) (q : ℚ), findPosMonomialInTuple k n t = some (i₀, m, q) := by
  rw [isNontrivialNonnegPolyTupleRat_iff_exists_isPosCoeff] at ht
  obtain ⟨_, i, hi⟩ := ht
  rw [MvPolynomial.tupleOfMonomialLists_apply] at hi
  obtain ⟨m, q, hmq⟩ := exists_findPosMonomialInList_eq_some hi
  have hne_none : findPosMonomialInTuple k n t ≠ none := by
    rw [findPosMonomialInTuple_def, ne_eq, List.findSome?_eq_none_iff]
    intro hall
    have hnone := hall i (List.mem_finRange i)
    rw [hmq] at hnone
    cases hnone
  cases hres : findPosMonomialInTuple k n t with
  | none => exact (hne_none hres).elim
  | some imq => exact ⟨imq.1, imq.2.1, imq.2.2, rfl⟩

/-- Computably extract a rational witness vector $w \in \mathbb{Q}^d$ from a list-encoded rational
polynomial tuple `t` by evaluating the first strictly positive monomial term against
$(A_1^\top, \dots, A_k^\top)$ and $c$, returning `0` if `t` has no positive monomial. -/
def extractRatLineWitness {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ)
    (t : List (List (List ℕ × ℚ))) : Fin d → ℚ :=
  match findPosMonomialInTuple k n t with
  | some (i₀, m, q) => evalMonomialRatVec A c i₀ m q
  | none => 0

theorem extractRatLineWitness_def {d k n : ℕ}
    (A : Fin k → Matrix (Fin d) (Fin d) ℚ) (c : Fin n → Fin d → ℚ)
    (t : List (List (List ℕ × ℚ))) :
    extractRatLineWitness A c t =
      match findPosMonomialInTuple k n t with
      | some (i₀, m, q) => evalMonomialRatVec A c i₀ m q
      | none => 0 := by rfl

/-- Soundness of `extractRatLineWitness`: given invertible rational matrices $A$, non-zero rational
constraint vectors $c$, and a list-encoded rational polynomial tuple `t` whose polynomial tuple
lies in $(\mathbb{A}^+)^n \setminus \{0^n\} \cap \ker(\varphi)$, the computable rational vector
`w = extractRatLineWitness A c t` is non-zero and satisfies
$\pm w \in \mathbf{cone}(\langle A_1^\top, \dots, A_k^\top \rangle \cdot \mathcal{C}^*)$. -/
theorem extractRatLineWitness_spec {d k n : ℕ}
    {A : Fin k → Matrix (Fin d) (Fin d) ℚ} (hInv : AreInvertible A)
    {c : Fin n → Fin d → ℚ} (hc : ∀ i, c i ≠ 0)
    (t : List (List (List ℕ × ℚ)))
    (ht_pos : IsNontrivialNonnegPolyTuple
      (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n t)))
    (ht_zero :
      evalDualPolyVec (fun j ↦ ratToRealMat (A j)) (fun i ↦ ratToRealVec (c i))
        (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n t)) = 0) :
    let w := extractRatLineWitness A c t
    w ≠ 0 ∧
      ratToRealVec w ∈ coneHull
        (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
          (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) ∧
      -ratToRealVec w ∈ coneHull
        (setOrbit (fun j ↦ (ratToRealMat (A j)).transpose)
          (dualCone (fun i ↦ ratToRealVec (c i)) : Set (Fin d → ℝ))) := by
  have ht_nn : IsNonnegPolyTuple
      (ratToRealPolyTuple (MvPolynomial.tupleOfMonomialLists k n t)) :=
    ((isNontrivialNonnegPolyTuple_def _).mp ht_pos).1
  have ht_rat : IsNontrivialNonnegPolyTupleRat (MvPolynomial.tupleOfMonomialLists k n t) :=
    isNontrivialNonnegPolyTuple_ratToRealPolyTuple_iff.mp ht_pos
  obtain ⟨i₀, m, q, hfind⟩ := exists_findPosMonomialInTuple_eq_some ht_rat
  obtain ⟨hq_pos, hq_eq⟩ := findPosMonomialInTuple_eq_some hfind
  let m₀ : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm m
  have hm₀_fun : (fun j : Fin k ↦ m₀ j) = m := Finsupp.equivFunOnFinite.apply_symm_apply m
  have hm₀_pos : 0 < (MvPolynomial.tupleOfMonomialLists k n t i₀).coeff m₀ := hq_eq.symm ▸ hq_pos
  have hw_eq : extractRatLineWitness A c t =
      evalMonomialRatVec A c i₀ (fun j ↦ m₀ j)
        ((MvPolynomial.tupleOfMonomialLists k n t i₀).coeff m₀) := by
    rw [extractRatLineWitness_def, hfind, hm₀_fun, hq_eq]
  change extractRatLineWitness A c t ≠ 0 ∧ _
  rw [hw_eq]
  exact evalMonomialRatVec_line_in_coneHull hInv hc ht_nn ht_zero hm₀_pos

end Papers.arxiv_2302_01003
