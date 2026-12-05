module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Homero G. Díaz-Marín, Elifalet
   López-González, Osvaldo Osuna, "Potentials for solenoidal fields using the three-dimensional
   ${\varphi}$-harmonic cyclic algebra", arXiv:2312.05093, https://arxiv.org/abs/2312.05093.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Title: "Potentials for solenoidal fields using the three-dimensional φ-harmonic cyclic algebra",
arXiv:2312.05093 (v1), https://arxiv.org/abs/2312.05093.
Copyright © 2023 Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5, Disclaimer of Warranties, of CC BY 4.0).
Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation of the
source preprint; changes were made to express definitions, statements, and proofs in Lean 4.
Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
original authors or licensors.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Three-Dimensional Commutative Unital Real Algebras (Six-Parameter Family)

Formalization of the general 6-parameter family $\mathbb{A}^3_r(p_1, \dots, p_6)$ from
Section 1.1 of *Potentials for solenoidal fields using the three-dimensional
$\varphi$-harmonic cyclic algebra* (`arXiv:2312.05093v1`) by Homero G. Díaz-Marín, Elifalet
López-González, and Osvaldo Osuna.

## Main declarations

- `Papers.arxiv_2312_05093.assocParam7`, `Papers.arxiv_2312_05093.assocParam8`,
  `Papers.arxiv_2312_05093.assocParam9`: derived associativity constants $p_7, p_8, p_9$
  (`\eqref{ceq}`).
- `Papers.arxiv_2312_05093.ThreeDimCommAlg`, `Papers.arxiv_2312_05093.ThreeDimCommAlg1`: 3D real
  commutative unital normed algebras $\mathbb{A}^3_r(p_1, \dots, p_6)$ and
  $\mathbb{A}^3_1(p_1, \dots, p_6)$.
- `Papers.arxiv_2312_05093.equivEuclid`, `Papers.arxiv_2312_05093.cleEuclid`,
  `Papers.arxiv_2312_05093.coord`, `Papers.arxiv_2312_05093.basisElem`,
  `Papers.arxiv_2312_05093.canonicalBasis`.
- `Papers.arxiv_2312_05093.structConst`, `Papers.arxiv_2312_05093.firstFundRep`,
  `Papers.arxiv_2312_05093.firstFundRep_injective`,
  `Papers.arxiv_2312_05093.IsConjugateMatrixSubalgebra`,
  `Papers.arxiv_2312_05093.IsRegularElem`,
  `Papers.arxiv_2312_05093.IsSingularElem`, `Papers.arxiv_2312_05093.algQuot`.
- `Papers.arxiv_2312_05093.exists_algEquiv_threeDimCommAlg1`,
  `Papers.arxiv_2312_05093.threeDimCommAlgPermEquiv`,
  `Papers.arxiv_2312_05093.exists_algEquiv_threeDimCommAlg`,
  `Papers.arxiv_2312_05093.exists_ne_algEquiv_threeDimCommAlg1`: classification of 3D commutative
  unital real algebras into the six-parameter family and nontriviality of parameter isomorphism
  classes.
-/

@[expose] public section

noncomputable section

open Matrix Module Submodule
open scoped RealInnerProductSpace

namespace Papers.arxiv_2312_05093

/-! ### 1. Six-Parameter Family of 3D Commutative Unital Real Algebras -/

/-- Derived associativity parameter $p_7 = -p_1 p_4 + p_2 p_3 - p_2 p_6 + p_4^2$ for a
six-parameter tuple `p : Fin 6 → ℝ` (`p 0 = p₁, …, p 5 = p₆`). -/
def assocParam7 (p : Fin 6 → ℝ) : ℝ :=
  -(p 0) * (p 3) + (p 1) * (p 2) - (p 1) * (p 5) + (p 3) ^ 2

theorem assocParam7_def (p : Fin 6 → ℝ) :
    assocParam7 p = -(p 0) * (p 3) + (p 1) * (p 2) - (p 1) * (p 5) + (p 3) ^ 2 := rfl

/-- Derived associativity parameter $p_8 = p_2 p_5 - p_3 p_4$ for `p : Fin 6 → ℝ`. -/
def assocParam8 (p : Fin 6 → ℝ) : ℝ :=
  (p 1) * (p 4) - (p 2) * (p 3)

theorem assocParam8_def (p : Fin 6 → ℝ) :
    assocParam8 p = (p 1) * (p 4) - (p 2) * (p 3) := rfl

/-- Derived associativity parameter $p_9 = -p_1 p_5 + p_3^2 - p_3 p_6 + p_4 p_5$ for
`p : Fin 6 → ℝ`. -/
def assocParam9 (p : Fin 6 → ℝ) : ℝ :=
  -(p 0) * (p 4) + (p 2) ^ 2 - (p 2) * (p 5) + (p 3) * (p 4)

theorem assocParam9_def (p : Fin 6 → ℝ) :
    assocParam9 p = -(p 0) * (p 4) + (p 2) ^ 2 - (p 2) * (p 5) + (p 3) * (p 4) := rfl

/-- Coordinate multiplication rule in the ordered frame $(e_r, e_s, e_t)$ for parameters `p`. -/
def rawMul (p : Fin 6 → ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ := fun k ↦
  match k with
  | 0 => x 0 * y 0 + assocParam7 p * (x 1 * y 1) +
      assocParam8 p * (x 1 * y 2 + x 2 * y 1) + assocParam9 p * (x 2 * y 2)
  | 1 => x 0 * y 1 + x 1 * y 0 + p 0 * (x 1 * y 1) +
      p 2 * (x 1 * y 2 + x 2 * y 1) + p 4 * (x 2 * y 2)
  | 2 => x 0 * y 2 + x 2 * y 0 + p 1 * (x 1 * y 1) +
      p 3 * (x 1 * y 2 + x 2 * y 1) + p 5 * (x 2 * y 2)

private lemma rawMul_assoc (p : Fin 6 → ℝ) (x y z : Fin 3 → ℝ) (k : Fin 3) :
    rawMul p (rawMul p x y) z k = rawMul p x (rawMul p y z) k := by
  fin_cases k <;> simp only [rawMul, assocParam7, assocParam8, assocParam9] <;> ring

private lemma rawMul_comm (p : Fin 6 → ℝ) (x y : Fin 3 → ℝ) (k : Fin 3) :
    rawMul p x y k = rawMul p y x k := by
  fin_cases k <;> simp only [rawMul] <;> ring

private lemma rawMul_left_distrib (p : Fin 6 → ℝ) (x y z : Fin 3 → ℝ) (k : Fin 3) :
    rawMul p x (fun i ↦ y i + z i) k = rawMul p x y k + rawMul p x z k := by
  fin_cases k <;> simp only [rawMul] <;> ring

private lemma rawMul_zero_right (p : Fin 6 → ℝ) (x : Fin 3 → ℝ) (k : Fin 3) :
    rawMul p x (fun _ ↦ 0) k = 0 := by
  fin_cases k <;> simp only [rawMul] <;> ring

private lemma rawMul_one_left (p : Fin 6 → ℝ) (x : Fin 3 → ℝ) (k : Fin 3) :
    rawMul p (fun i ↦ if i = 0 then 1 else 0) x k = x k := by
  fin_cases k <;> simp [rawMul]

private lemma rawMul_smul_left (p : Fin 6 → ℝ) (c : ℝ) (x y : Fin 3 → ℝ) (k : Fin 3) :
    rawMul p (fun i ↦ c * x i) y k = c * rawMul p x y k := by
  fin_cases k <;> simp only [rawMul] <;> ring

/-- The six-parameter family of three-dimensional commutative unital real algebras
$\mathbb{A}^3_r(p_1, \dots, p_6)$ on Euclidean 3-space $\mathbb{R}^3$, indexed by a frame
permutation `perm : Equiv.Perm (Fin 3)` setting $(r, s, t) = (\text{perm } 0, \text{perm } 1,
\text{perm } 2)$ with multiplicative identity $e_r$. -/
@[ext]
structure ThreeDimCommAlg (perm : Equiv.Perm (Fin 3)) (p : Fin 6 → ℝ) where
  /-- Wrap a vector in Euclidean 3-space as an element of `ThreeDimCommAlg perm p`. -/
  ofEuclid ::
  /-- Underlying vector in Euclidean 3-space $\mathbb{R}^3$. -/
  toEuclid : EuclideanSpace ℝ (Fin 3)

/-- The canonical specialization $\mathbb{A}^3_1(p_1, \dots, p_6)$ with identity $e_1$
(`perm = 1`, so $(r, s, t) = (0, 1, 2)$). -/
abbrev ThreeDimCommAlg1 (p : Fin 6 → ℝ) : Type := ThreeDimCommAlg 1 p

section ThreeDimCommAlgAPI

open ThreeDimCommAlg

variable {perm : Equiv.Perm (Fin 3)} {p : Fin 6 → ℝ}

@[simp, grind =]
theorem ofEuclid_toEuclid (u : ThreeDimCommAlg perm p) : ofEuclid u.toEuclid = u := rfl

theorem toEuclid_ofEuclid (v : EuclideanSpace ℝ (Fin 3)) :
    (ofEuclid v : ThreeDimCommAlg perm p).toEuclid = v := rfl

theorem toEuclid_injective :
    Function.Injective (ThreeDimCommAlg.toEuclid (perm := perm) (p := p)) :=
  fun _ _ h ↦ ThreeDimCommAlg.ext h

/-- Coordinate $u^i$ (`i : Fin 3`) of $u \in \mathbb{A}^3_r(p_1, \dots, p_6)$ in the canonical
basis $\{e_1, e_2, e_3\}$ of $\mathbb{R}^3$. -/
def coord (i : Fin 3) (u : ThreeDimCommAlg perm p) : ℝ := u.toEuclid i

theorem coord_def (i : Fin 3) (u : ThreeDimCommAlg perm p) : coord i u = u.toEuclid i := rfl

@[simp, grind =]
theorem coord_ofEuclid (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coord i (ofEuclid v : ThreeDimCommAlg perm p) = v i := rfl

theorem ext_coord {u v : ThreeDimCommAlg perm p} (h : ∀ i : Fin 3, coord i u = coord i v) :
    u = v := by
  ext i
  exact h i

/-- Canonical basis vector $e_i \in \mathbb{A}^3_r(p_1, \dots, p_6)$ for `i : Fin 3`. -/
def basisElem (i : Fin 3) : ThreeDimCommAlg perm p :=
  ofEuclid (EuclideanSpace.single i 1)

theorem basisElem_def (i : Fin 3) :
    (basisElem i : ThreeDimCommAlg perm p) = ofEuclid (EuclideanSpace.single i 1) := rfl

@[simp, grind =]
theorem coord_basisElem (i j : Fin 3) :
    coord i (basisElem j : ThreeDimCommAlg perm p) = if i = j then 1 else 0 := by
  simp [coord, basisElem, PiLp.single_apply]

/-- Normed additive commutative group structure on `ThreeDimCommAlg perm p` transported from
`EuclideanSpace ℝ (Fin 3)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ThreeDimCommAlg perm p) where
  zero := ofEuclid 0
  add u v := ofEuclid (u.toEuclid + v.toEuclid)
  neg u := ofEuclid (-u.toEuclid)
  sub u v := ofEuclid (u.toEuclid - v.toEuclid)
  nsmul n u := ofEuclid (n • u.toEuclid)
  zsmul n u := ofEuclid (n • u.toEuclid)
  add_assoc u v w := ThreeDimCommAlg.ext (add_assoc u.toEuclid v.toEuclid w.toEuclid)
  zero_add u := ThreeDimCommAlg.ext (zero_add u.toEuclid)
  add_zero u := ThreeDimCommAlg.ext (add_zero u.toEuclid)
  nsmul_zero u := ThreeDimCommAlg.ext (zero_smul ℕ u.toEuclid)
  nsmul_succ n u := ThreeDimCommAlg.ext (succ_nsmul u.toEuclid n)
  zsmul_zero' u := ThreeDimCommAlg.ext (zero_smul ℤ u.toEuclid)
  zsmul_succ' n u := ThreeDimCommAlg.ext (SubNegMonoid.zsmul_succ' n u.toEuclid)
  zsmul_neg' n u := ThreeDimCommAlg.ext (SubNegMonoid.zsmul_neg' n u.toEuclid)
  sub_eq_add_neg u v := ThreeDimCommAlg.ext (sub_eq_add_neg u.toEuclid v.toEuclid)
  neg_add_cancel u := ThreeDimCommAlg.ext (neg_add_cancel u.toEuclid)
  add_comm u v := ThreeDimCommAlg.ext (add_comm u.toEuclid v.toEuclid)
  norm u := ‖u.toEuclid‖
  dist u v := dist u.toEuclid v.toEuclid
  dist_self u := dist_self u.toEuclid
  dist_comm u v := dist_comm u.toEuclid v.toEuclid
  dist_triangle u v w := dist_triangle u.toEuclid v.toEuclid w.toEuclid
  eq_of_dist_eq_zero h := ThreeDimCommAlg.ext (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.toEuclid v.toEuclid = ‖-u.toEuclid + v.toEuclid‖
    rw [neg_add_eq_sub, dist_eq_norm']

@[simp, grind =]
theorem toEuclid_zero : (0 : ThreeDimCommAlg perm p).toEuclid = 0 := rfl

@[simp, grind =]
theorem toEuclid_add (u v : ThreeDimCommAlg perm p) :
    (u + v).toEuclid = u.toEuclid + v.toEuclid := rfl

@[simp, grind =]
theorem toEuclid_neg (u : ThreeDimCommAlg perm p) : (-u).toEuclid = -u.toEuclid := rfl

@[simp, grind =]
theorem toEuclid_sub (u v : ThreeDimCommAlg perm p) :
    (u - v).toEuclid = u.toEuclid - v.toEuclid := rfl

@[simp, grind =]
theorem coord_zero (i : Fin 3) : coord i (0 : ThreeDimCommAlg perm p) = 0 := rfl

@[simp, grind =]
theorem coord_add (i : Fin 3) (u v : ThreeDimCommAlg perm p) :
    coord i (u + v) = coord i u + coord i v := rfl

@[simp, grind =]
theorem coord_neg (i : Fin 3) (u : ThreeDimCommAlg perm p) :
    coord i (-u) = -coord i u := rfl

@[simp, grind =]
theorem coord_sub (i : Fin 3) (u v : ThreeDimCommAlg perm p) :
    coord i (u - v) = coord i u - coord i v := rfl

@[simp, grind =]
theorem norm_toEuclid (u : ThreeDimCommAlg perm p) : ‖u.toEuclid‖ = ‖u‖ := rfl

@[simp, grind =]
theorem norm_ofEuclid (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(ofEuclid v : ThreeDimCommAlg perm p)‖ = ‖v‖ := rfl

theorem norm_sq_eq_sum_coord (u : ThreeDimCommAlg perm p) :
    ‖u‖ ^ 2 = (coord 0 u) ^ 2 + (coord 1 u) ^ 2 + (coord 2 u) ^ 2 := by
  rw [← norm_toEuclid, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [coord]

/-- Normed real vector space structure on `ThreeDimCommAlg perm p`. -/
instance instNormedSpaceReal : NormedSpace ℝ (ThreeDimCommAlg perm p) where
  smul c u := ofEuclid (c • u.toEuclid)
  one_smul u := ThreeDimCommAlg.ext (one_smul ℝ u.toEuclid)
  mul_smul a b u := ThreeDimCommAlg.ext (mul_smul a b u.toEuclid)
  smul_zero a := ThreeDimCommAlg.ext (smul_zero a)
  smul_add a u v := ThreeDimCommAlg.ext (smul_add a u.toEuclid v.toEuclid)
  add_smul a b u := ThreeDimCommAlg.ext (add_smul a b u.toEuclid)
  zero_smul u := ThreeDimCommAlg.ext (zero_smul ℝ u.toEuclid)
  norm_smul_le c u := norm_smul_le c u.toEuclid

@[simp, grind =]
theorem toEuclid_smul (c : ℝ) (u : ThreeDimCommAlg perm p) :
    (c • u).toEuclid = c • u.toEuclid := rfl

@[simp, grind =]
theorem coord_smul (i : Fin 3) (c : ℝ) (u : ThreeDimCommAlg perm p) :
    coord i (c • u) = c * coord i u := rfl

@[simp]
theorem coord_sum (i : Fin 3) {ι : Type*} (s : Finset ι) (f : ι → ThreeDimCommAlg perm p) :
    coord i (∑ a ∈ s, f a) = ∑ a ∈ s, coord i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Expansion of any element in the canonical basis $\{e_1, e_2, e_3\}$. -/
theorem eq_coord_smul_basisElem (u : ThreeDimCommAlg perm p) :
    u = coord 0 u • basisElem 0 + coord 1 u • basisElem 1 + coord 2 u • basisElem 2 := by
  apply ext_coord
  intro i
  fin_cases i <;> simp

theorem sum_coord_smul_basisElem (u : ThreeDimCommAlg perm p) :
    ∑ i : Fin 3, coord i u • (basisElem i : ThreeDimCommAlg perm p) = u := by
  rw [Fin.sum_univ_three]
  exact (eq_coord_smul_basisElem u).symm

/-- Real inner product space structure on `ThreeDimCommAlg perm p` induced from
`EuclideanSpace ℝ (Fin 3)`. -/
instance instInnerProductSpaceReal : InnerProductSpace ℝ (ThreeDimCommAlg perm p) where
  inner u v := inner ℝ u.toEuclid v.toEuclid
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner u.toEuclid
  conj_inner_symm u v := InnerProductSpace.conj_inner_symm u.toEuclid v.toEuclid
  add_left u v w := InnerProductSpace.add_left u.toEuclid v.toEuclid w.toEuclid
  smul_left u v c := InnerProductSpace.smul_left u.toEuclid v.toEuclid c

@[simp, grind =]
theorem inner_toEuclid (u v : ThreeDimCommAlg perm p) :
    inner ℝ u.toEuclid v.toEuclid = inner ℝ u v := rfl

theorem inner_eq_sum_coord (u v : ThreeDimCommAlg perm p) :
    inner ℝ u v = coord 0 u * coord 0 v + coord 1 u * coord 1 v + coord 2 u * coord 2 v := by
  rw [← inner_toEuclid, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [coord, RCLike.inner_apply, conj_trivial]
  ring

@[simp]
theorem inner_basisElem (i j : Fin 3) :
    inner ℝ (basisElem i : ThreeDimCommAlg perm p) (basisElem j) = if i = j then 1 else 0 := by
  rw [inner_eq_sum_coord]
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem norm_basisElem (i : Fin 3) : ‖(basisElem i : ThreeDimCommAlg perm p)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_eq_sum_coord]
  fin_cases i <;> simp

/-- Bundled linear isometry equivalence identifying `ThreeDimCommAlg perm p` with
`EuclideanSpace ℝ (Fin 3)`. -/
def equivEuclid : ThreeDimCommAlg perm p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := ThreeDimCommAlg.toEuclid
  invFun := ThreeDimCommAlg.ofEuclid
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem equivEuclid_apply (u : ThreeDimCommAlg perm p) : equivEuclid u = u.toEuclid := rfl

@[simp, grind =]
theorem equivEuclid_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    (equivEuclid (perm := perm) (p := p)).symm v = ofEuclid v := rfl

/-- Bundled continuous $\mathbb{R}$-linear equivalence identifying `ThreeDimCommAlg perm p` with
`EuclideanSpace ℝ (Fin 3)`. -/
def cleEuclid : ThreeDimCommAlg perm p ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (equivEuclid (perm := perm) (p := p)).toContinuousLinearEquiv

@[simp, grind =]
theorem cleEuclid_apply (u : ThreeDimCommAlg perm p) : cleEuclid u = u.toEuclid := rfl

@[simp, grind =]
theorem cleEuclid_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    (cleEuclid (perm := perm) (p := p)).symm v = ofEuclid v := rfl

/-- `ThreeDimCommAlg perm p` is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalReal : FiniteDimensional ℝ (ThreeDimCommAlg perm p) :=
  Module.Finite.equiv (equivEuclid (perm := perm) (p := p)).symm.toLinearEquiv

/-- `ThreeDimCommAlg perm p` has real dimension $3$. -/
@[simp]
theorem finrank_threeDimCommAlg : Module.finrank ℝ (ThreeDimCommAlg perm p) = 3 := by
  rw [(equivEuclid (perm := perm) (p := p)).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- `ThreeDimCommAlg perm p` is complete in its Euclidean metric. -/
instance instCompleteSpace : CompleteSpace (ThreeDimCommAlg perm p) :=
  ⟨fun {f} hf ↦ by
    obtain ⟨v, hv⟩ := CompleteSpace.complete
      (hf.map (equivEuclid (perm := perm) (p := p)).isometry.uniformContinuous)
    refine ⟨ofEuclid v, ?_⟩
    exact (equivEuclid (perm := perm) (p := p)).toHomeomorph.isInducing.tendsto_nhds_iff.2 hv⟩

/-- Bundled canonical basis $\{e_1, e_2, e_3\}$ of `ThreeDimCommAlg perm p`. -/
def canonicalBasis : Module.Basis (Fin 3) ℝ (ThreeDimCommAlg perm p) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    (equivEuclid (perm := perm) (p := p)).symm.toLinearEquiv

@[simp, grind =]
theorem canonicalBasis_apply (i : Fin 3) :
    (canonicalBasis (perm := perm) (p := p)) i = basisElem i := by
  simp [canonicalBasis, basisElem]

@[simp, grind =]
theorem canonicalBasis_repr_apply (u : ThreeDimCommAlg perm p) (i : Fin 3) :
    (canonicalBasis (perm := perm) (p := p)).repr u i = coord i u := rfl

/-- Auxiliary multiplication operation on `ThreeDimCommAlg perm p`. -/
def mulRaw (u v : ThreeDimCommAlg perm p) : ThreeDimCommAlg perm p :=
  ofEuclid <| WithLp.toLp 2 fun k ↦
    rawMul p (fun i ↦ u.toEuclid (perm i)) (fun i ↦ v.toEuclid (perm i)) (perm.symm k)

private lemma coord_mulRaw (u v : ThreeDimCommAlg perm p) (k : Fin 3) :
    coord k (mulRaw u v) =
      rawMul p (fun i ↦ u.toEuclid (perm i)) (fun i ↦ v.toEuclid (perm i)) (perm.symm k) := rfl

private lemma toEuclid_mulRaw_perm (u v : ThreeDimCommAlg perm p) (j : Fin 3) :
    (mulRaw u v).toEuclid (perm j) =
      rawMul p (fun i ↦ u.toEuclid (perm i)) (fun i ↦ v.toEuclid (perm i)) j := by
  have h := coord_mulRaw u v (perm j)
  simpa [coord] using h

/-- Commutative unital ring structure on `ThreeDimCommAlg perm p` with bilinear multiplication
given by `\eqref{algebra:3D:general}` and `\eqref{ceq}` and multiplicative identity
$e_r = \text{basisElem}(\text{perm } 0)$. -/
instance instCommRing : CommRing (ThreeDimCommAlg perm p) where
  __ := instNormedAddCommGroup.toAddCommGroup
  one := basisElem (perm 0)
  mul := mulRaw
  mul_assoc u v w := by
    apply ext_coord
    intro k
    change coord k (mulRaw (mulRaw u v) w) = coord k (mulRaw u (mulRaw v w))
    simp_rw [coord_mulRaw, toEuclid_mulRaw_perm]
    exact rawMul_assoc p (fun i ↦ u.toEuclid (perm i))
      (fun i ↦ v.toEuclid (perm i)) (fun i ↦ w.toEuclid (perm i)) (perm.symm k)
  one_mul u := by
    apply ext_coord
    intro k
    change coord k (mulRaw (basisElem (perm 0)) u) = coord k u
    rw [coord_mulRaw]
    have h1 : (fun i : Fin 3 ↦ (basisElem (perm 0) : ThreeDimCommAlg perm p).toEuclid (perm i)) =
        fun i ↦ if i = 0 then 1 else 0 := by
      funext i
      simp [basisElem, PiLp.single_apply]
    rw [h1, rawMul_one_left]
    simp [coord]
  mul_comm u v := by
    apply ext_coord
    intro k
    change coord k (mulRaw u v) = coord k (mulRaw v u)
    simp_rw [coord_mulRaw]
    exact rawMul_comm p (fun i ↦ u.toEuclid (perm i)) (fun i ↦ v.toEuclid (perm i)) (perm.symm k)
  mul_one u := by
    apply ext_coord
    intro k
    change coord k (mulRaw u (basisElem (perm 0))) = coord k u
    rw [coord_mulRaw, rawMul_comm]
    have h1 : (fun i : Fin 3 ↦ (basisElem (perm 0) : ThreeDimCommAlg perm p).toEuclid (perm i)) =
        fun i ↦ if i = 0 then 1 else 0 := by
      funext i
      simp [basisElem, PiLp.single_apply]
    rw [h1, rawMul_one_left]
    simp [coord]
  left_distrib u v w := by
    apply ext_coord
    intro k
    change coord k (mulRaw u (v + w)) = coord k (mulRaw u v + mulRaw u w)
    rw [coord_add, coord_mulRaw, coord_mulRaw, coord_mulRaw]
    exact rawMul_left_distrib p (fun i ↦ u.toEuclid (perm i))
      (fun i ↦ v.toEuclid (perm i)) (fun i ↦ w.toEuclid (perm i)) (perm.symm k)
  right_distrib u v w := by
    apply ext_coord
    intro k
    change coord k (mulRaw (u + v) w) = coord k (mulRaw u w + mulRaw v w)
    rw [coord_add, coord_mulRaw, coord_mulRaw, coord_mulRaw, rawMul_comm]
    change rawMul p (fun i ↦ w.toEuclid (perm i))
        (fun i ↦ u.toEuclid (perm i) + v.toEuclid (perm i)) (perm.symm k) =
      rawMul p (fun i ↦ u.toEuclid (perm i)) (fun i ↦ w.toEuclid (perm i)) (perm.symm k) +
      rawMul p (fun i ↦ v.toEuclid (perm i)) (fun i ↦ w.toEuclid (perm i)) (perm.symm k)
    rw [rawMul_left_distrib, rawMul_comm p _ (fun i ↦ u.toEuclid (perm i)),
      rawMul_comm p _ (fun i ↦ v.toEuclid (perm i))]
  zero_mul u := by
    apply ext_coord
    intro k
    change coord k (mulRaw 0 u) = coord k 0
    rw [coord_zero, coord_mulRaw, rawMul_comm]
    exact rawMul_zero_right p (fun i ↦ u.toEuclid (perm i)) (perm.symm k)
  mul_zero u := by
    apply ext_coord
    intro k
    change coord k (mulRaw u 0) = coord k 0
    rw [coord_zero, coord_mulRaw]
    exact rawMul_zero_right p (fun i ↦ u.toEuclid (perm i)) (perm.symm k)

theorem one_eq_basisElem_perm_zero :
    (1 : ThreeDimCommAlg perm p) = basisElem (perm 0) := rfl

theorem coord_perm_mul_zero (u v : ThreeDimCommAlg perm p) :
    coord (perm 0) (u * v) =
      coord (perm 0) u * coord (perm 0) v +
      assocParam7 p * (coord (perm 1) u * coord (perm 1) v) +
      assocParam8 p * (coord (perm 1) u * coord (perm 2) v + coord (perm 2) u * coord (perm 1) v) +
      assocParam9 p * (coord (perm 2) u * coord (perm 2) v) := by
  change rawMul p (fun i ↦ u.toEuclid (perm i)) (fun i ↦ v.toEuclid (perm i))
    (perm.symm (perm 0)) = _
  simp [rawMul, coord]

theorem coord_perm_mul_one (u v : ThreeDimCommAlg perm p) :
    coord (perm 1) (u * v) =
      coord (perm 0) u * coord (perm 1) v + coord (perm 1) u * coord (perm 0) v +
      p 0 * (coord (perm 1) u * coord (perm 1) v) +
      p 2 * (coord (perm 1) u * coord (perm 2) v + coord (perm 2) u * coord (perm 1) v) +
      p 4 * (coord (perm 2) u * coord (perm 2) v) := by
  change rawMul p (fun i ↦ u.toEuclid (perm i)) (fun i ↦ v.toEuclid (perm i))
    (perm.symm (perm 1)) = _
  simp [rawMul, coord]

theorem coord_perm_mul_two (u v : ThreeDimCommAlg perm p) :
    coord (perm 2) (u * v) =
      coord (perm 0) u * coord (perm 2) v + coord (perm 2) u * coord (perm 0) v +
      p 1 * (coord (perm 1) u * coord (perm 1) v) +
      p 3 * (coord (perm 1) u * coord (perm 2) v + coord (perm 2) u * coord (perm 1) v) +
      p 5 * (coord (perm 2) u * coord (perm 2) v) := by
  change rawMul p (fun i ↦ u.toEuclid (perm i)) (fun i ↦ v.toEuclid (perm i))
    (perm.symm (perm 2)) = _
  simp [rawMul, coord]

@[simp, grind =]
theorem coord_zero_mul_threeDimCommAlg1 (u v : ThreeDimCommAlg1 p) :
    coord 0 (u * v) =
      coord 0 u * coord 0 v + assocParam7 p * (coord 1 u * coord 1 v) +
      assocParam8 p * (coord 1 u * coord 2 v + coord 2 u * coord 1 v) +
      assocParam9 p * (coord 2 u * coord 2 v) :=
  coord_perm_mul_zero (perm := 1) u v

@[simp, grind =]
theorem coord_one_mul_threeDimCommAlg1 (u v : ThreeDimCommAlg1 p) :
    coord 1 (u * v) =
      coord 0 u * coord 1 v + coord 1 u * coord 0 v + p 0 * (coord 1 u * coord 1 v) +
      p 2 * (coord 1 u * coord 2 v + coord 2 u * coord 1 v) + p 4 * (coord 2 u * coord 2 v) :=
  coord_perm_mul_one (perm := 1) u v

@[simp, grind =]
theorem coord_two_mul_threeDimCommAlg1 (u v : ThreeDimCommAlg1 p) :
    coord 2 (u * v) =
      coord 0 u * coord 2 v + coord 2 u * coord 0 v + p 1 * (coord 1 u * coord 1 v) +
      p 3 * (coord 1 u * coord 2 v + coord 2 u * coord 1 v) + p 5 * (coord 2 u * coord 2 v) :=
  coord_perm_mul_two (perm := 1) u v

/-- Commutative $\mathbb{R}$-algebra structure on `ThreeDimCommAlg perm p`. -/
instance instAlgebraReal : Algebra ℝ (ThreeDimCommAlg perm p) where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : ThreeDimCommAlg perm p)
      map_one' := one_smul ℝ 1
      map_mul' := fun a b ↦ by
        have hmul : ((a • (1 : ThreeDimCommAlg perm p)) * (b • (1 : ThreeDimCommAlg perm p))) =
            (a * b) • ((1 : ThreeDimCommAlg perm p) * 1) := by
          apply ext_coord
          intro j
          change coord j (mulRaw (a • (1 : ThreeDimCommAlg perm p))
            (b • (1 : ThreeDimCommAlg perm p))) = (a * b) * coord j (mulRaw 1 1)
          rw [coord_mulRaw, coord_mulRaw]
          change rawMul p (fun i ↦ a * (1 : ThreeDimCommAlg perm p).toEuclid (perm i))
              (fun i ↦ b * (1 : ThreeDimCommAlg perm p).toEuclid (perm i)) (perm.symm j) =
            (a * b) * rawMul p (fun i ↦ (1 : ThreeDimCommAlg perm p).toEuclid (perm i))
              (fun i ↦ (1 : ThreeDimCommAlg perm p).toEuclid (perm i)) (perm.symm j)
          rw [rawMul_smul_left, rawMul_comm, rawMul_smul_left, rawMul_comm]
          ring
        rw [hmul, mul_one]
      map_zero' := zero_smul ℝ 1
      map_add' := fun a b ↦ add_smul a b 1 }
  commutes' _ _ := mul_comm _ _
  smul_def' c u := by
    apply ext_coord
    intro k
    change c * u.toEuclid k =
      rawMul p (fun i ↦ c * (1 : ThreeDimCommAlg perm p).toEuclid (perm i))
        (fun i ↦ u.toEuclid (perm i)) (perm.symm k)
    rw [rawMul_smul_left]
    have h1 : (fun i : Fin 3 ↦ (1 : ThreeDimCommAlg perm p).toEuclid (perm i)) =
        fun i ↦ if i = 0 then 1 else 0 := by
      funext i
      simp [one_eq_basisElem_perm_zero, basisElem, PiLp.single_apply]
    rw [h1, rawMul_one_left]
    simp

theorem algebraMap_apply (c : ℝ) :
    algebraMap ℝ (ThreeDimCommAlg perm p) c = c • basisElem (perm 0) := rfl

/-- Multiplication table entry $e_r \cdot u = u$ for $e_r = \text{basisElem}(\text{perm } 0)$. -/
theorem basisElem_perm_zero_mul (u : ThreeDimCommAlg perm p) :
    (basisElem (perm 0) : ThreeDimCommAlg perm p) * u = u := one_mul u

/-- Multiplication table entry $u \cdot e_r = u$ for $e_r = \text{basisElem}(\text{perm } 0)$. -/
theorem mul_basisElem_perm_zero (u : ThreeDimCommAlg perm p) :
    u * (basisElem (perm 0) : ThreeDimCommAlg perm p) = u := mul_one u

/-- Multiplication table entry $e_s \cdot e_s = p_7 e_r + p_1 e_s + p_2 e_t$ in
`\eqref{algebra:3D:general}`. -/
theorem basisElem_perm_one_mul_self :
    (basisElem (perm 1) : ThreeDimCommAlg perm p) * basisElem (perm 1) =
      assocParam7 p • basisElem (perm 0) + p 0 • basisElem (perm 1) +
        p 1 • basisElem (perm 2) := by
  apply ext_coord
  intro k
  obtain ⟨j, rfl⟩ := perm.surjective k
  fin_cases j
  · simp [coord_perm_mul_zero]
  · simp [coord_perm_mul_one]
  · simp [coord_perm_mul_two]

/-- Multiplication table entry $e_s \cdot e_t = p_8 e_r + p_3 e_s + p_4 e_t$ in
`\eqref{algebra:3D:general}`. -/
theorem basisElem_perm_one_mul_two :
    (basisElem (perm 1) : ThreeDimCommAlg perm p) * basisElem (perm 2) =
      assocParam8 p • basisElem (perm 0) + p 2 • basisElem (perm 1) +
        p 3 • basisElem (perm 2) := by
  apply ext_coord
  intro k
  obtain ⟨j, rfl⟩ := perm.surjective k
  fin_cases j
  · simp [coord_perm_mul_zero]
  · simp [coord_perm_mul_one]
  · simp [coord_perm_mul_two]

/-- Multiplication table entry $e_t \cdot e_s = p_8 e_r + p_3 e_s + p_4 e_t$ in
`\eqref{algebra:3D:general}`. -/
theorem basisElem_perm_two_mul_one :
    (basisElem (perm 2) : ThreeDimCommAlg perm p) * basisElem (perm 1) =
      assocParam8 p • basisElem (perm 0) + p 2 • basisElem (perm 1) +
        p 3 • basisElem (perm 2) := by
  rw [mul_comm, basisElem_perm_one_mul_two]

/-- Multiplication table entry $e_t \cdot e_t = p_9 e_r + p_5 e_s + p_6 e_t$ in
`\eqref{algebra:3D:general}`. -/
theorem basisElem_perm_two_mul_self :
    (basisElem (perm 2) : ThreeDimCommAlg perm p) * basisElem (perm 2) =
      assocParam9 p • basisElem (perm 0) + p 4 • basisElem (perm 1) +
        p 5 • basisElem (perm 2) := by
  apply ext_coord
  intro k
  obtain ⟨j, rfl⟩ := perm.surjective k
  fin_cases j
  · simp [coord_perm_mul_zero]
  · simp [coord_perm_mul_one]
  · simp [coord_perm_mul_two]

@[simp]
theorem basisElem_zero_mul_threeDimCommAlg1 (u : ThreeDimCommAlg1 p) :
    (basisElem 0 : ThreeDimCommAlg1 p) * u = u :=
  basisElem_perm_zero_mul (perm := 1) u

@[simp]
theorem mul_basisElem_zero_threeDimCommAlg1 (u : ThreeDimCommAlg1 p) :
    u * (basisElem 0 : ThreeDimCommAlg1 p) = u :=
  mul_basisElem_perm_zero (perm := 1) u

@[simp]
theorem basisElem_one_mul_self_threeDimCommAlg1 :
    (basisElem 1 : ThreeDimCommAlg1 p) * basisElem 1 =
      assocParam7 p • basisElem 0 + p 0 • basisElem 1 + p 1 • basisElem 2 :=
  basisElem_perm_one_mul_self (perm := 1)

@[simp]
theorem basisElem_one_mul_two_threeDimCommAlg1 :
    (basisElem 1 : ThreeDimCommAlg1 p) * basisElem 2 =
      assocParam8 p • basisElem 0 + p 2 • basisElem 1 + p 3 • basisElem 2 :=
  basisElem_perm_one_mul_two (perm := 1)

@[simp]
theorem basisElem_two_mul_one_threeDimCommAlg1 :
    (basisElem 2 : ThreeDimCommAlg1 p) * basisElem 1 =
      assocParam8 p • basisElem 0 + p 2 • basisElem 1 + p 3 • basisElem 2 :=
  basisElem_perm_two_mul_one (perm := 1)

@[simp]
theorem basisElem_two_mul_self_threeDimCommAlg1 :
    (basisElem 2 : ThreeDimCommAlg1 p) * basisElem 2 =
      assocParam9 p • basisElem 0 + p 4 • basisElem 1 + p 5 • basisElem 2 :=
  basisElem_perm_two_mul_self (perm := 1)

/-- Joint continuity of algebra multiplication on `ThreeDimCommAlg perm p`. -/
instance instContinuousMul : ContinuousMul (ThreeDimCommAlg perm p) where
  continuous_mul := by
    rw [(equivEuclid (perm := perm) (p := p)).toHomeomorph.isInducing.continuous_iff]
    have hm : (⇑(equivEuclid (perm := perm) (p := p)).toHomeomorph ∘
        fun q : ThreeDimCommAlg perm p × ThreeDimCommAlg perm p ↦ q.1 * q.2) =
        fun q ↦ WithLp.toLp 2 fun k ↦
          rawMul p (fun i ↦ q.1.toEuclid (perm i)) (fun i ↦ q.2.toEuclid (perm i))
            (perm.symm k) := rfl
    rw [hm]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro k
    have hc : ∀ i : Fin 3, Continuous fun u : ThreeDimCommAlg perm p ↦ u.toEuclid i := fun i ↦
      (PiLp.continuous_apply 2 _ i).comp
        (equivEuclid (perm := perm) (p := p)).continuous
    have hc1 : ∀ i : Fin 3,
        Continuous fun q : ThreeDimCommAlg perm p × ThreeDimCommAlg perm p ↦
          q.1.toEuclid (perm i) := fun i ↦ (hc (perm i)).comp continuous_fst
    have hc2 : ∀ i : Fin 3,
        Continuous fun q : ThreeDimCommAlg perm p × ThreeDimCommAlg perm p ↦
          q.2.toEuclid (perm i) := fun i ↦ (hc (perm i)).comp continuous_snd
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, perm.symm k = j := ⟨perm.symm k, rfl⟩
    simp_rw [hj]
    fin_cases j
    · refine (((((hc1 0).mul (hc2 0)).add
          (continuous_const.mul ((hc1 1).mul (hc2 1)))).add
          (continuous_const.mul
            (((hc1 1).mul (hc2 2)).add ((hc1 2).mul (hc2 1))))).add
          (continuous_const.mul ((hc1 2).mul (hc2 2))))
    · refine ((((((hc1 0).mul (hc2 1)).add ((hc1 1).mul (hc2 0))).add
          (continuous_const.mul ((hc1 1).mul (hc2 1)))).add
          (continuous_const.mul
            (((hc1 1).mul (hc2 2)).add ((hc1 2).mul (hc2 1))))).add
          (continuous_const.mul ((hc1 2).mul (hc2 2))))
    · refine ((((((hc1 0).mul (hc2 2)).add ((hc1 2).mul (hc2 0))).add
          (continuous_const.mul ((hc1 1).mul (hc2 1)))).add
          (continuous_const.mul
            (((hc1 1).mul (hc2 2)).add ((hc1 2).mul (hc2 1))))).add
          (continuous_const.mul ((hc1 2).mul (hc2 2))))

/-! #### Structure constants, first fundamental representation, conjugacy, and regular elements -/

/-- Structure constants $c_{ijk} \in \mathbb{R}$ of `ThreeDimCommAlg perm p` defined by
$e_i \cdot e_j = \sum_{k=1}^3 c_{ijk} e_k$. -/
def structConst (perm : Equiv.Perm (Fin 3)) (p : Fin 6 → ℝ) (i j k : Fin 3) : ℝ :=
  coord k ((basisElem i : ThreeDimCommAlg perm p) * basisElem j)

theorem structConst_def (perm : Equiv.Perm (Fin 3)) (p : Fin 6 → ℝ) (i j k : Fin 3) :
    structConst perm p i j k = coord k ((basisElem i : ThreeDimCommAlg perm p) * basisElem j) := rfl

/-- Expansion $e_i \cdot e_j = \sum_{k=1}^3 c_{ijk} e_k$ in terms of `structConst`. -/
theorem basisElem_mul_eq_sum_structConst (i j : Fin 3) :
    (basisElem i : ThreeDimCommAlg perm p) * basisElem j =
      ∑ k : Fin 3, structConst perm p i j k • basisElem k :=
  (sum_coord_smul_basisElem _).symm

/-- Structure constants are symmetric in the first two indices by commutativity. -/
theorem structConst_symm (perm : Equiv.Perm (Fin 3)) (p : Fin 6 → ℝ) (i j k : Fin 3) :
    structConst perm p i j k = structConst perm p j i k := by
  rw [structConst_def, structConst_def, mul_comm]

/-- The first fundamental representation $R : \mathbb{A}^3_r(p_1, \dots, p_6) \toₐ[\mathbb{R}]
M_3(\mathbb{R})$, sending each element to its left-multiplication matrix in the canonical basis
$\{e_1, e_2, e_3\}$, so that $[R(e_i)]_{jk} = c_{ikj}$. -/
def firstFundRep : ThreeDimCommAlg perm p →ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  Algebra.leftMulMatrix (canonicalBasis (perm := perm) (p := p))

/-- Entry formula $[R(e_i)]_{jk} = c_{ikj}$ matching lines 315–318 of the source paper. -/
@[simp, grind =]
theorem firstFundRep_basisElem_apply (i j k : Fin 3) :
    firstFundRep (basisElem i : ThreeDimCommAlg perm p) j k = structConst perm p i k j := by
  simp [firstFundRep, Algebra.leftMulMatrix_eq_repr_mul, structConst]

/-- Matrix-vector action of `firstFundRep u` computes algebra multiplication $u \cdot v$ in
canonical coordinates. -/
theorem mulVec_firstFundRep (u v : ThreeDimCommAlg perm p) :
    (firstFundRep u).mulVec (fun k ↦ coord k v) = fun j ↦ coord j (u * v) := by
  have h := Algebra.leftMulMatrix_mulVec_repr (canonicalBasis (perm := perm) (p := p)) u v
  exact h

/-- The first fundamental representation $R$ is injective on every unital algebra
`ThreeDimCommAlg perm p`. -/
theorem firstFundRep_injective :
    Function.Injective (firstFundRep (perm := perm) (p := p)) := by
  intro u v huv
  apply ext_coord
  intro j
  have h1 := congrFun (mulVec_firstFundRep u 1) j
  have h2 := congrFun (mulVec_firstFundRep v 1) j
  rw [mul_one] at h1 h2
  rw [← h1, ← h2, huv]

/-- Explicit matrix $R(e_1) = I_3$ for $\mathbb{A}^3_1(p_1, \dots, p_6)$. -/
theorem firstFundRep_threeDimCommAlg1_basisElem_zero (p : Fin 6 → ℝ) :
    firstFundRep (basisElem 0 : ThreeDimCommAlg1 p) = 1 := by
  change firstFundRep (1 : ThreeDimCommAlg1 p) = 1
  exact map_one _

/-- Explicit matrix $R(e_2)$ for $\mathbb{A}^3_1(p_1, \dots, p_6)$ matching lines 358–363. -/
theorem firstFundRep_threeDimCommAlg1_basisElem_one (p : Fin 6 → ℝ) :
    firstFundRep (basisElem 1 : ThreeDimCommAlg1 p) =
      Matrix.of ![![0, assocParam7 p, assocParam8 p],
                  ![1, p 0, p 2],
                  ![0, p 1, p 3]] := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [structConst]

/-- Explicit matrix $R(e_3)$ for $\mathbb{A}^3_1(p_1, \dots, p_6)$ matching lines 364–370. -/
theorem firstFundRep_threeDimCommAlg1_basisElem_two (p : Fin 6 → ℝ) :
    firstFundRep (basisElem 2 : ThreeDimCommAlg1 p) =
      Matrix.of ![![0, assocParam8 p, assocParam9 p],
                  ![0, p 2, p 4],
                  ![1, p 3, p 5]] := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [structConst]

/-- Inner $\mathbb{R}$-algebra automorphism $B \mapsto T B T^{-1}$ of $M_3(\mathbb{R})$ associated
with an invertible matrix `T : (Matrix (Fin 3) (Fin 3) ℝ)ˣ`. -/
def conjMatrixAlgEquiv (T : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) :
    Matrix (Fin 3) (Fin 3) ℝ ≃ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun B := (T : Matrix (Fin 3) (Fin 3) ℝ) * B * (↑T⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)
  invFun A := (↑T⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * A * (T : Matrix (Fin 3) (Fin 3) ℝ)
  left_inv B := by simp [mul_assoc]
  right_inv A := by simp [mul_assoc]
  map_mul' B₁ B₂ := by simp [mul_assoc]
  map_add' B₁ B₂ := by simp [mul_add, add_mul]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
theorem conjMatrixAlgEquiv_apply (T : (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) :
    conjMatrixAlgEquiv T B =
      (T : Matrix (Fin 3) (Fin 3) ℝ) * B * (↑T⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) := rfl

@[simp, grind =]
theorem conjMatrixAlgEquiv_symm_apply (T : (Matrix (Fin 3) (Fin 3) ℝ)ˣ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (conjMatrixAlgEquiv T).symm A =
      (↑T⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * A * (T : Matrix (Fin 3) (Fin 3) ℝ) := rfl

/-- Two matrix subalgebras $\mathbb{M}_1, \mathbb{M}_2 \subseteq M_3(\mathbb{R})$ are conjugated if
there exists an invertible matrix $T \in \mathrm{GL}_3(\mathbb{R})$ such that
$\mathbb{M}_1 = T \mathbb{M}_2 T^{-1}$. -/
def IsConjugateMatrixSubalgebra
    (M₁ M₂ : Subalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ)) : Prop :=
  ∃ T : (Matrix (Fin 3) (Fin 3) ℝ)ˣ, M₂.map (conjMatrixAlgEquiv T).toAlgHom = M₁

theorem isConjugateMatrixSubalgebra_def
    (M₁ M₂ : Subalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ)) :
    IsConjugateMatrixSubalgebra M₁ M₂ ↔
      ∃ T : (Matrix (Fin 3) (Fin 3) ℝ)ˣ, M₂.map (conjMatrixAlgEquiv T).toAlgHom = M₁ := Iff.rfl

/-- Characterization of `IsConjugateMatrixSubalgebra M₁ M₂` via elementwise conjugation
$A \in \mathbb{M}_1 \iff T^{-1} A T \in \mathbb{M}_2$. -/
theorem isConjugateMatrixSubalgebra_iff_mem
    (M₁ M₂ : Subalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ)) :
    IsConjugateMatrixSubalgebra M₁ M₂ ↔
      ∃ T : (Matrix (Fin 3) (Fin 3) ℝ)ˣ, ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
        A ∈ M₁ ↔ (↑T⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * A * (T : Matrix (Fin 3) (Fin 3) ℝ) ∈ M₂ := by
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨T, fun A ↦ ?_⟩
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨B, hB, rfl⟩
      simpa [mul_assoc] using hB
    · intro hA
      refine ⟨(↑T⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * A * (T : Matrix (Fin 3) (Fin 3) ℝ), hA, ?_⟩
      simp [mul_assoc]
  · rintro ⟨T, hT⟩
    refine ⟨T, Subalgebra.ext fun A ↦ ?_⟩
    rw [Subalgebra.mem_map, hT]
    constructor
    · rintro ⟨B, hB, rfl⟩
      simpa [mul_assoc] using hB
    · intro hA
      refine ⟨(↑T⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * A * (T : Matrix (Fin 3) (Fin 3) ℝ), hA, ?_⟩
      simp [mul_assoc]

theorem IsConjugateMatrixSubalgebra.symm
    {M₁ M₂ : Subalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ)}
    (h : IsConjugateMatrixSubalgebra M₁ M₂) : IsConjugateMatrixSubalgebra M₂ M₁ := by
  rw [isConjugateMatrixSubalgebra_iff_mem] at h ⊢
  obtain ⟨T, hT⟩ := h
  refine ⟨T⁻¹, fun B ↦ ?_⟩
  have hTB := hT ((T : Matrix (Fin 3) (Fin 3) ℝ) * B * (↑T⁻¹ : Matrix (Fin 3) (Fin 3) ℝ))
  simpa [mul_assoc] using hTB.symm

/-- An element $u$ of a commutative unital algebra is *regular* ($u \in \mathbb{L}^*$) if it admits
a multiplicative inverse $u^{-1}$ with $u^{-1} \cdot u = 1$. -/
def IsRegularElem {L : Type*} [CommRing L] (u : L) : Prop := IsUnit u

@[simp, grind =]
theorem isRegularElem_iff_isUnit {L : Type*} [CommRing L] (u : L) :
    IsRegularElem u ↔ IsUnit u := Iff.rfl

/-- An element $u$ of a commutative unital algebra is *singular* if it is not regular. -/
def IsSingularElem {L : Type*} [CommRing L] (u : L) : Prop := ¬IsUnit u

@[simp, grind =]
theorem isSingularElem_iff_not_isUnit {L : Type*} [CommRing L] (u : L) :
    IsSingularElem u ↔ ¬IsUnit u := Iff.rfl

theorem not_isRegularElem_iff_isSingularElem {L : Type*} [CommRing L] (u : L) :
    ¬IsRegularElem u ↔ IsSingularElem u := Iff.rfl

/-- Algebra quotient $u / v = u \cdot v^{-1}$ for a regular element `v` (`hv : IsUnit v`). -/
def algQuot {L : Type*} [CommRing L] (u v : L) (hv : IsUnit v) : L :=
  u * (↑hv.unit⁻¹ : L)

theorem algQuot_def {L : Type*} [CommRing L] (u v : L) (hv : IsUnit v) :
    algQuot u v hv = u * (↑hv.unit⁻¹ : L) := rfl

@[simp]
theorem algQuot_mul_cancel {L : Type*} [CommRing L] (u v : L) (hv : IsUnit v) :
    algQuot u v hv * v = u := by
  rw [algQuot_def, mul_assoc]
  simp

end ThreeDimCommAlgAPI

/-! ### 2. Classification of Three-Dimensional Commutative Unital Real Algebras -/

private lemma exists_basis_zero_eq_one (L : Type*) [CommRing L] [Algebra ℝ L]
    [FiniteDimensional ℝ L] (hdim : Module.finrank ℝ L = 3) :
    ∃ b : Module.Basis (Fin 3) ℝ L, b 0 = 1 := by
  let b₀ : Module.Basis (Fin 3) ℝ L := Module.finBasisOfFinrankEq ℝ L hdim
  have hone : (1 : L) ≠ 0 := fun h10 ↦ by
    have hb0 : b₀ 0 = 0 := by rw [← one_mul (b₀ 0), h10, zero_mul]
    have hrepr : b₀.repr (b₀ 0) 0 = b₀.repr 0 0 := congrArg (fun x ↦ b₀.repr x 0) hb0
    simp at hrepr
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, b₀.repr 1 i₀ ≠ 0 := by
    by_contra! hall
    exact hone (by conv_lhs => rw [← b₀.sum_repr 1]; simp [hall])
  let b₁ : Module.Basis (Fin 3) ℝ L := b₀.reindex (Equiv.swap 0 i₀)
  let r : Fin 3 → ℝ := b₁.repr 1
  have hc₀ : r 0 ≠ 0 := by simpa [r, b₁] using hi₀
  have h1_exp : (1 : L) = r 0 • b₁ 0 + r 1 • b₁ 1 + r 2 • b₁ 2 :=
    (b₁.sum_repr 1).symm.trans (Fin.sum_univ_three _)
  let v : Fin 3 → L := ![1, b₁ 1, b₁ 2]
  have hv_eq : v 0 = 1 ∧ v 1 = b₁ 1 ∧ v 2 = b₁ 2 := ⟨rfl, rfl, rfl⟩
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_three, hv_eq.1, hv_eq.2.1, hv_eq.2.2] at hc
    have h0 : b₁.repr (c 0 • (1 : L) + c 1 • b₁ 1 + c 2 • b₁ 2) 0 = 0 := by rw [hc]; simp
    have h1 : b₁.repr (c 0 • (1 : L) + c 1 • b₁ 1 + c 2 • b₁ 2) 1 = 0 := by rw [hc]; simp
    have h2 : b₁.repr (c 0 • (1 : L) + c 1 • b₁ 1 + c 2 • b₁ 2) 2 = 0 := by rw [hc]; simp
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, b₁.repr_self, Finsupp.single_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, mul_one, mul_zero, add_zero] at h0 h1 h2
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hc₀
    rw [hc0, zero_mul, zero_add] at h1 h2
    fin_cases i <;> assumption
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← b₁.span_eq, Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    interval_cases i
    · have hb10 : b₁ 0 = (r 0)⁻¹ • ((1 : L) - r 2 • b₁ 2 - r 1 • b₁ 1) := by
        rw [h1_exp, add_sub_cancel_right, add_sub_cancel_right, smul_smul,
          inv_mul_cancel₀ hc₀, one_smul]
      change b₁ 0 ∈ Submodule.span ℝ (Set.range v)
      rw [hb10]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
  exact ⟨Module.Basis.mk hli hspan, by simp [v]⟩

/-- Every three-dimensional commutative unital $\mathbb{R}$-algebra is isomorphic as an
$\mathbb{R}$-algebra to $\mathbb{A}^3_1(p_1, \dots, p_6)$ (`ThreeDimCommAlg1 p`) for some
six-parameter tuple `p : Fin 6 → ℝ`. -/
theorem exists_algEquiv_threeDimCommAlg1 (L : Type*) [CommRing L] [Algebra ℝ L]
    [FiniteDimensional ℝ L] (hdim : Module.finrank ℝ L = 3) :
    ∃ p : Fin 6 → ℝ, Nonempty (L ≃ₐ[ℝ] ThreeDimCommAlg1 p) := by
  obtain ⟨b, hb0⟩ := exists_basis_zero_eq_one L hdim
  let p : Fin 6 → ℝ :=
    ![b.repr (b 1 * b 1) 1, b.repr (b 1 * b 1) 2, b.repr (b 1 * b 2) 1,
      b.repr (b 1 * b 2) 2, b.repr (b 2 * b 2) 1, b.repr (b 2 * b 2) 2]
  set q7 : ℝ := b.repr (b 1 * b 1) 0
  set q8 : ℝ := b.repr (b 1 * b 2) 0
  set q9 : ℝ := b.repr (b 2 * b 2) 0
  have hb0_mul : ∀ x : L, b 0 * x = x := fun x ↦ by rw [hb0, one_mul]
  have hmul_b0 : ∀ x : L, x * b 0 = x := fun x ↦ by rw [hb0, mul_one]
  have hb11 : b 1 * b 1 = q7 • b 0 + p 0 • b 1 + p 1 • b 2 :=
    (b.sum_repr (b 1 * b 1)).symm.trans (Fin.sum_univ_three _)
  have hb12 : b 1 * b 2 = q8 • b 0 + p 2 • b 1 + p 3 • b 2 :=
    (b.sum_repr (b 1 * b 2)).symm.trans (Fin.sum_univ_three _)
  have hb21 : b 2 * b 1 = q8 • b 0 + p 2 • b 1 + p 3 • b 2 := by rw [mul_comm, hb12]
  have hb22 : b 2 * b 2 = q9 • b 0 + p 4 • b 1 + p 5 • b 2 :=
    (b.sum_repr (b 2 * b 2)).symm.trans (Fin.sum_univ_three _)
  have hassoc1 : (b 1 * b 1) * b 2 = b 1 * (b 1 * b 2) := mul_assoc _ _ _
  rw [hb11, hb12, add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, hb0_mul, hmul_b0,
    hb11, hb12, hb22] at hassoc1
  have hq8 : q8 = assocParam8 p := by
    have h : p 0 * p 2 + p 1 * p 4 = q8 + p 2 * p 0 + p 3 * p 2 := by
      simpa using congrArg (fun x ↦ b.repr x 1) hassoc1
    rw [assocParam8_def]; linarith
  have hq7 : q7 = assocParam7 p := by
    have h : q7 + p 0 * p 3 + p 1 * p 5 = p 2 * p 1 + p 3 * p 3 := by
      simpa using congrArg (fun x ↦ b.repr x 2) hassoc1
    rw [assocParam7_def]; linarith
  have hassoc2 : (b 1 * b 2) * b 2 = b 1 * (b 2 * b 2) := mul_assoc _ _ _
  rw [hb12, hb22, add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, hb0_mul, hmul_b0,
    hb11, hb12, hb22] at hassoc2
  have hq9 : q9 = assocParam9 p := by
    have h : p 2 * p 2 + p 3 * p 4 = q9 + p 4 * p 0 + p 5 * p 2 := by
      simpa using congrArg (fun x ↦ b.repr x 1) hassoc2
    rw [assocParam9_def]; linarith
  let e : L ≃ₗ[ℝ] ThreeDimCommAlg1 p :=
    b.equiv (canonicalBasis (perm := 1) (p := p)) (Equiv.refl (Fin 3))
  have he : ∀ i : Fin 3, e (b i) = basisElem i := fun i ↦ by simp [e]
  have he_one : e 1 = 1 := by rw [← hb0, he 0]; rfl
  have he_basis : ∀ i j : Fin 3, e (b i * b j) = e (b i) * e (b j) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · change e (b 0 * b 0) = e (b 0) * e (b 0); simp [hb0_mul, he]
    · change e (b 0 * b 1) = e (b 0) * e (b 1); simp [hb0_mul, he]
    · change e (b 0 * b 2) = e (b 0) * e (b 2); simp [hb0_mul, he]
    · change e (b 1 * b 0) = e (b 1) * e (b 0); simp [hmul_b0, he]
    · change e (b 1 * b 1) = e (b 1) * e (b 1); simp [hb11, hq7, he]
    · change e (b 1 * b 2) = e (b 1) * e (b 2); simp [hb12, hq8, he]
    · change e (b 2 * b 0) = e (b 2) * e (b 0); simp [hmul_b0, he]
    · change e (b 2 * b 1) = e (b 2) * e (b 1); simp [hb21, hq8, he]
    · change e (b 2 * b 2) = e (b 2) * e (b 2); simp [hb22, hq9, he]
  have he_mul : ∀ x y : L, e (x * y) = e x * e y := fun x y ↦ by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Fin.sum_univ_three, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      map_add, map_smul, he_basis, add_assoc]
  exact ⟨p, ⟨AlgEquiv.ofLinearEquiv e he_one he_mul⟩⟩

/-- Frame-permutation $\mathbb{R}$-algebra isomorphism between $\mathbb{A}^3_1(p_1, \dots, p_6)$
and $\mathbb{A}^3_r(p_1, \dots, p_6)$ sending $e_i \mapsto e_{\mathrm{perm}(i)}$. -/
def threeDimCommAlgPermEquiv (perm : Equiv.Perm (Fin 3)) (p : Fin 6 → ℝ) :
    ThreeDimCommAlg1 p ≃ₐ[ℝ] ThreeDimCommAlg perm p where
  toFun u := ThreeDimCommAlg.ofEuclid <| WithLp.toLp 2 fun k ↦ u.toEuclid (perm.symm k)
  invFun w := ThreeDimCommAlg.ofEuclid <| WithLp.toLp 2 fun i ↦ w.toEuclid (perm i)
  left_inv u := by ext i; simp
  right_inv w := by ext k; simp
  map_mul' u v := ext_coord fun k ↦ by
    change rawMul p (fun i ↦ u.toEuclid i) (fun i ↦ v.toEuclid i) (perm.symm k) =
      rawMul p (fun i ↦ u.toEuclid (perm.symm (perm i)))
        (fun i ↦ v.toEuclid (perm.symm (perm i))) (perm.symm k)
    simp
  map_add' u v := by ext k; simp
  commutes' c := ext_coord fun k ↦ by
    change coord (perm.symm k) (algebraMap ℝ (ThreeDimCommAlg1 p) c) =
      coord k (algebraMap ℝ (ThreeDimCommAlg perm p) c)
    rw [algebraMap_apply, algebraMap_apply]
    simp [Equiv.symm_apply_eq]

@[simp, grind =]
theorem coord_threeDimCommAlgPermEquiv (perm : Equiv.Perm (Fin 3)) (p : Fin 6 → ℝ)
    (u : ThreeDimCommAlg1 p) (k : Fin 3) :
    coord k (threeDimCommAlgPermEquiv perm p u) = coord (perm.symm k) u := rfl

@[simp, grind =]
theorem coord_threeDimCommAlgPermEquiv_symm (perm : Equiv.Perm (Fin 3)) (p : Fin 6 → ℝ)
    (w : ThreeDimCommAlg perm p) (i : Fin 3) :
    coord i ((threeDimCommAlgPermEquiv perm p).symm w) = coord (perm i) w := rfl

/-- Every three-dimensional commutative unital $\mathbb{R}$-algebra is isomorphic as an
$\mathbb{R}$-algebra to $\mathbb{A}^3_r(p_1, \dots, p_6)$ (`ThreeDimCommAlg perm p`) for any frame
permutation `perm : Equiv.Perm (Fin 3)`. -/
theorem exists_algEquiv_threeDimCommAlg (L : Type*) [CommRing L] [Algebra ℝ L]
    [FiniteDimensional ℝ L] (perm : Equiv.Perm (Fin 3)) (hdim : Module.finrank ℝ L = 3) :
    ∃ p : Fin 6 → ℝ, Nonempty (L ≃ₐ[ℝ] ThreeDimCommAlg perm p) := by
  obtain ⟨p, ⟨e⟩⟩ := exists_algEquiv_threeDimCommAlg1 L hdim
  exact ⟨p, ⟨e.trans (threeDimCommAlgPermEquiv perm p)⟩⟩

/-- Distinct parameter tuples in $\mathbb{R}^6$ can yield isomorphic algebras in the family
$\mathbb{A}^3_1(p_1, \dots, p_6)$, so isomorphism classes in parameter space are nontrivial. -/
theorem exists_ne_algEquiv_threeDimCommAlg1 :
    ∃ p q : Fin 6 → ℝ, p ≠ q ∧ Nonempty (ThreeDimCommAlg1 p ≃ₐ[ℝ] ThreeDimCommAlg1 q) := by
  let p : Fin 6 → ℝ := ![0, 1, 0, 0, 1, 0]
  let q : Fin 6 → ℝ := ![0, 8, 0, 0, 1 / 8, 0]
  have hpq : p ≠ q := fun h ↦ by have h1 := congrFun h 1; norm_num [p, q] at h1
  let φ : ThreeDimCommAlg1 p ≃ₐ[ℝ] ThreeDimCommAlg1 q :=
    { toFun := fun u ↦ ThreeDimCommAlg.ofEuclid <|
        WithLp.toLp 2 ![coord 0 u, (1 / 2 : ℝ) * coord 1 u, 2 * coord 2 u]
      invFun := fun v ↦ ThreeDimCommAlg.ofEuclid <|
        WithLp.toLp 2 ![coord 0 v, 2 * coord 1 v, (1 / 2 : ℝ) * coord 2 v]
      left_inv := fun u ↦ ext_coord fun i ↦ by fin_cases i <;> simp
      right_inv := fun v ↦ ext_coord fun i ↦ by fin_cases i <;> simp
      map_mul' := fun u v ↦ ext_coord fun i ↦ by
        fin_cases i <;> simp [p, q, assocParam7, assocParam8, assocParam9] <;> ring
      map_add' := fun u v ↦ ext_coord fun i ↦ by fin_cases i <;> simp <;> ring
      commutes' := fun c ↦ ext_coord fun i ↦ by fin_cases i <;> simp [algebraMap_apply] }
  exact ⟨p, q, hpq, ⟨φ⟩⟩

end Papers.arxiv_2312_05093
