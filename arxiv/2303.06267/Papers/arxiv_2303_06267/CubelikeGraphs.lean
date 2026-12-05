module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cervantes, Mike Krebs, "An
   alternate proof of Payan's theorem on cubelike graphs", arXiv:2303.06267,
   https://arxiv.org/abs/2303.06267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HeubergerMatrix
public import Mathlib.Algebra.Ring.BooleanRing
public import Papers.arxiv_2303_06267.CubeWithDiagonals

import Mathlib.Tactic.FinCases

/-!
# Cubelike Graphs and Heuberger Realization of $Q_{z-1}^d$

This module formalizes Section 1's power-set symmetric-difference and $(\mathbb{Z}/2\mathbb{Z})^n$
definitions of cubelike graphs and Section 2's Heuberger-matrix realization
$(w_z^t \mid 2 I_z)^{\mathrm{SACG}} \cong Q_{z-1}^d$ and $z = 1$ loop obstruction from Jonathan
Cervantes and Mike Krebs, *"An alternate proof of Payan's theorem on cubelike graphs"*
(`arXiv:2303.06267v1`, `2023-03-10`).

## Main declarations

* `Papers.arxiv_2303_06267.ofBoolRing_add_eq_diff_union_diff`,
  `Papers.arxiv_2303_06267.powersetSymmDiffAddEquiv`,
  `Papers.arxiv_2303_06267.powersetAddCayleyIsoZModTwo`,
  `Papers.arxiv_2303_06267.IsCubelike`,
  `Papers.arxiv_2303_06267.isCubelike_addCayley_zmod_two`,
  `Papers.arxiv_2303_06267.IsCubelike.of_iso`,
  `Papers.arxiv_2303_06267.isCubelike_congr`,
  `Papers.arxiv_2303_06267.isCubelike_addCayley_powerset`,
  `Papers.arxiv_2303_06267.isCubelike_hypercubeCayleyGraph`,
  `Papers.arxiv_2303_06267.isCubelike_hypercubeGraph`,
  `Papers.arxiv_2303_06267.isCubelike_cubeWithDiagonals`,
  `Papers.arxiv_2303_06267.isCubelike_iff_exists_powerset`: power-set symmetric-difference
  group isomorphism $\mathcal{P}(A) \simeq_+ (\mathbb{Z}/2\mathbb{Z})^n$, cubelike graphs, and
  equivalence of the two definitions.
* `Papers.arxiv_2303_06267.cubeWithDiagonalsGenFamily`,
  `Papers.arxiv_2303_06267.range_cubeWithDiagonalsGenFamily`,
  `Papers.arxiv_2303_06267.closure_cubeWithDiagonalsGenSet`,
  `Papers.arxiv_2303_06267.allOnesCol`,
  `Papers.arxiv_2303_06267.heubergerAllOnesMatrix`,
  `Papers.arxiv_2303_06267.heubergerColSubgroup_heubergerAllOnesMatrix_eq_ker`,
  `Papers.arxiv_2303_06267.not_hasHeubergerLoop_heubergerAllOnesMatrix`,
  `Papers.arxiv_2303_06267.hasHeubergerLoop_heubergerAllOnesMatrix_one`,
  `Papers.arxiv_2303_06267.hasHeubergerLoop_of_col_support_card_eq_one`,
  `Papers.arxiv_2303_06267.sacgHeubergerAllOnesIsoCubeWithDiagonals`: the Heuberger
  presentation $(w_z^t \mid 2 I_z)^{\mathrm{SACG}} \cong Q_{z-1}^d$ and the $z = 1$ loop step.

## Source correspondence

* Section 1, power-set symmetric difference and cubelike graphs (`lines 268–277` of
  `chromatic-numbers-Cayley-graphs-Payan.tex`): `ofBoolRing_add_eq_diff_union_diff`,
  `powersetSymmDiffAddEquiv`, `powersetAddCayleyIsoZModTwo`, `IsCubelike`,
  `isCubelike_addCayley_powerset`, `isCubelike_iff_exists_powerset`.
* Section 2, Heuberger realization $Y \cong Q_{z-1}^d$ and $z = 1$ loop step (`line 303`):
  `cubeWithDiagonalsGenFamily`, `range_cubeWithDiagonalsGenFamily`,
  `closure_cubeWithDiagonalsGenSet`, `allOnesCol`, `heubergerAllOnesMatrix`,
  `heubergerColSubgroup_heubergerAllOnesMatrix_eq_ker`,
  `not_hasHeubergerLoop_heubergerAllOnesMatrix`, `hasHeubergerLoop_heubergerAllOnesMatrix_one`,
  `hasHeubergerLoop_of_col_support_card_eq_one`, `sacgHeubergerAllOnesIsoCubeWithDiagonals`.
-/

public section

namespace Papers.arxiv_2303_06267

open SimpleGraph Matrix

private lemma zmod_two_eq_zero_or_one_aux (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-! ### 1. Power-Set Symmetric Difference and Cubelike Graphs -/

/-- Addition in the Boolean ring `AsBoolRing (Set A)` unpacks to the symmetric difference
`(X \ Y) ∪ (Y \ X)` of subsets of `A`. -/
theorem ofBoolRing_add_eq_diff_union_diff {A : Type*} (X Y : Set A) :
    ofBoolRing (toBoolRing X + toBoolRing Y) = (X \ Y) ∪ (Y \ X) := by
  rw [ofBoolRing_add, ofBoolRing_toBoolRing, ofBoolRing_toBoolRing]
  rfl

/-- Given an enumeration `e : Fin n ≃ A`, the additive group isomorphism between the power set
`AsBoolRing (Set A)` under symmetric difference and `Fin n → ZMod 2` sending a subset `X` to its
characteristic tuple `i ↦ if e i ∈ X then 1 else 0`. -/
noncomputable def powersetSymmDiffAddEquiv {A : Type*} {n : ℕ} (e : Fin n ≃ A) :
    AsBoolRing (Set A) ≃+ (Fin n → ZMod 2) where
  toFun X := by classical exact fun i ↦ if e i ∈ ofBoolRing X then 1 else 0
  invFun v := toBoolRing {x : A | v (e.symm x) = 1}
  left_inv X := by classical apply ofBoolRing.injective; ext x; simp
  right_inv v := by
    classical
    ext i
    rcases zmod_two_eq_zero_or_one_aux (v i) with hv | hv <;> simp [hv]
  map_add' X Y := by
    classical
    ext i
    rw [ofBoolRing_add]
    by_cases hx : e i ∈ ofBoolRing X <;> by_cases hy : e i ∈ ofBoolRing Y
    · simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, hx, hy, not_true_eq_false,
        and_false, or_self, ↓reduceIte, Pi.add_apply]
      decide
    · simp [symmDiff_def, hx, hy]
    · simp [symmDiff_def, hx, hy]
    · simp [symmDiff_def, hx, hy]

/-- Definitional unfolding of `powersetSymmDiffAddEquiv`. -/
theorem powersetSymmDiffAddEquiv_def {A : Type*} {n : ℕ} (e : Fin n ≃ A) :
    ⇑(powersetSymmDiffAddEquiv e) =
      fun X ↦ by classical exact fun i ↦ if e i ∈ ofBoolRing X then 1 else 0 := by
  rfl

@[simp, grind =]
theorem powersetSymmDiffAddEquiv_apply {A : Type*} {n : ℕ} (e : Fin n ≃ A)
    (X : AsBoolRing (Set A)) (i : Fin n) [Decidable (e i ∈ ofBoolRing X)] :
    powersetSymmDiffAddEquiv e X i = if e i ∈ ofBoolRing X then 1 else 0 := by
  rw [powersetSymmDiffAddEquiv_def]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Coordinate `i` of `powersetSymmDiffAddEquiv e X` equals `1` if and only if `e i` belongs to
`ofBoolRing X`. -/
theorem powersetSymmDiffAddEquiv_apply_eq_one_iff {A : Type*} {n : ℕ} (e : Fin n ≃ A)
    (X : AsBoolRing (Set A)) (i : Fin n) :
    powersetSymmDiffAddEquiv e X i = 1 ↔ e i ∈ ofBoolRing X := by
  classical simp

/-- Coordinate `i` of `powersetSymmDiffAddEquiv e X` equals `0` if and only if `e i` does not
belong to `ofBoolRing X`. -/
theorem powersetSymmDiffAddEquiv_apply_eq_zero_iff {A : Type*} {n : ℕ} (e : Fin n ≃ A)
    (X : AsBoolRing (Set A)) (i : Fin n) :
    powersetSymmDiffAddEquiv e X i = 0 ↔ e i ∉ ofBoolRing X := by
  classical simp

@[simp, grind =]
theorem powersetSymmDiffAddEquiv_symm_apply {A : Type*} {n : ℕ} (e : Fin n ≃ A)
    (v : Fin n → ZMod 2) :
    (powersetSymmDiffAddEquiv e).symm v = toBoolRing {x : A | v (e.symm x) = 1} := by
  rfl

/-- Given an enumeration `e : Fin n ≃ A`, the Cayley graph isomorphism between
`SimpleGraph.addCayley S` on the power set `AsBoolRing (Set A)` and the Cayley graph on
`Fin n → ZMod 2` generated by `powersetSymmDiffAddEquiv e '' S`. -/
noncomputable def powersetAddCayleyIsoZModTwo {A : Type*} {n : ℕ} (e : Fin n ≃ A)
    (S : Set (AsBoolRing (Set A))) :
    addCayley S ≃g addCayley (powersetSymmDiffAddEquiv e '' S) :=
  addCayleyIsoOfAddEquivImage (powersetSymmDiffAddEquiv e) rfl

/-- Definitional unfolding of `powersetAddCayleyIsoZModTwo`. -/
theorem powersetAddCayleyIsoZModTwo_def {A : Type*} {n : ℕ} (e : Fin n ≃ A)
    (S : Set (AsBoolRing (Set A))) :
    (powersetAddCayleyIsoZModTwo e S).toEquiv = (powersetSymmDiffAddEquiv e).toEquiv :=
  addCayleyIsoOfAddEquivImage_def (powersetSymmDiffAddEquiv e) rfl

@[simp, grind =]
theorem powersetAddCayleyIsoZModTwo_apply {A : Type*} {n : ℕ} (e : Fin n ≃ A)
    (S : Set (AsBoolRing (Set A))) (X : AsBoolRing (Set A)) :
    powersetAddCayleyIsoZModTwo e S X = powersetSymmDiffAddEquiv e X :=
  addCayleyIsoOfAddEquivImage_apply (powersetSymmDiffAddEquiv e) rfl X

@[simp, grind =]
theorem powersetAddCayleyIsoZModTwo_symm_apply {A : Type*} {n : ℕ} (e : Fin n ≃ A)
    (S : Set (AsBoolRing (Set A))) (v : Fin n → ZMod 2) :
    (powersetAddCayleyIsoZModTwo e S).symm v = (powersetSymmDiffAddEquiv e).symm v :=
  addCayleyIsoOfAddEquivImage_symm_apply (powersetSymmDiffAddEquiv e) rfl v

/-- A simple graph `G` is cubelike if it is isomorphic to an additive Cayley graph on
`Fin n → ZMod 2` for some natural number `n` and generating set `S`. -/
def IsCubelike {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (S : Set (Fin n → ZMod 2)), Nonempty (G ≃g addCayley S)

/-- Definitional unfolding of `IsCubelike`. -/
theorem isCubelike_def {V : Type*} (G : SimpleGraph V) :
    IsCubelike G ↔ ∃ (n : ℕ) (S : Set (Fin n → ZMod 2)), Nonempty (G ≃g addCayley S) := by
  rfl

/-- Every additive Cayley graph on `Fin n → ZMod 2` is cubelike. -/
theorem isCubelike_addCayley_zmod_two (n : ℕ) (S : Set (Fin n → ZMod 2)) :
    IsCubelike (addCayley S) := ⟨n, S, ⟨Iso.refl⟩⟩

/-- Being cubelike transfers along a graph isomorphism `f : H ≃g G` from `G` to `H`. -/
theorem IsCubelike.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsCubelike G) (f : H ≃g G) : IsCubelike H := by
  obtain ⟨n, S, ⟨g⟩⟩ := hG
  exact ⟨n, S, ⟨g.comp f⟩⟩

/-- Graph-isomorphic simple graphs are simultaneously cubelike or non-cubelike. -/
theorem isCubelike_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    IsCubelike G ↔ IsCubelike H :=
  ⟨fun hG ↦ hG.of_iso f.symm, fun hH ↦ hH.of_iso f⟩

/-- Every additive Cayley graph on the power set `AsBoolRing (Set A)` of a finite type `A` under
symmetric difference is cubelike. -/
theorem isCubelike_addCayley_powerset {A : Type*} [Finite A] (S : Set (AsBoolRing (Set A))) :
    IsCubelike (addCayley S) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  exact (isCubelike_addCayley_zmod_two n (powersetSymmDiffAddEquiv e.symm '' S)).of_iso
    (powersetAddCayleyIsoZModTwo e.symm S)

/-- The `n`-dimensional hypercube Cayley graph `hypercubeCayleyGraph n` is cubelike. -/
theorem isCubelike_hypercubeCayleyGraph (n : ℕ) : IsCubelike (hypercubeCayleyGraph n) := by
  rw [hypercubeCayleyGraph_def]
  exact isCubelike_addCayley_zmod_two n (hypercubeGenSet n)

/-- The canonical `n`-dimensional Boolean hypercube graph `SimpleGraph.hypercubeGraph n` is
cubelike. -/
theorem isCubelike_hypercubeGraph (n : ℕ) : IsCubelike (SimpleGraph.hypercubeGraph n) :=
  (isCubelike_hypercubeCayleyGraph n).of_iso (hypercubeCayleyIsoHypercube n).symm

/-- The `n`-dimensional cube-with-diagonals graph `cubeWithDiagonals n` is cubelike. -/
theorem isCubelike_cubeWithDiagonals (n : ℕ) : IsCubelike (cubeWithDiagonals n) := by
  rw [cubeWithDiagonals_def]
  exact isCubelike_addCayley_zmod_two n (cubeWithDiagonalsGenSet n)

/-- A graph `G` is cubelike if and only if it is isomorphic to an additive Cayley graph on the
symmetric-difference Boolean ring `AsBoolRing (Set (Fin n))` for some `n : ℕ`. -/
theorem isCubelike_iff_exists_powerset {V : Type*} (G : SimpleGraph V) :
    IsCubelike G ↔
      ∃ (n : ℕ) (S : Set (AsBoolRing (Set (Fin n)))), Nonempty (G ≃g addCayley S) := by
  constructor
  · rintro ⟨n, S, ⟨f⟩⟩
    let φ := (powersetSymmDiffAddEquiv (Equiv.refl (Fin n))).symm
    exact ⟨n, φ '' S, ⟨(addCayleyIsoOfAddEquivImage φ rfl).comp f⟩⟩
  · rintro ⟨n, S, ⟨f⟩⟩
    exact (isCubelike_addCayley_powerset S).of_iso f

/-! ### 2. Heuberger Realization of $Q_{z-1}^d$ and the $z = 1$ Loop Obstruction -/

/-- Canonical `z`-element generator family `Fin z → (Fin (z - 1) → ZMod 2)` for
`cubeWithDiagonals (z - 1)`, sending `0, …, z - 2` to the standard basis vectors and `z - 1` to
the antipodal all-ones vector. -/
def cubeWithDiagonalsGenFamily (z : ℕ) (i : Fin z) : Fin (z - 1) → ZMod 2 :=
  if h : i.1 < z - 1 then cubeBasisVec (z - 1) ⟨i.1, h⟩ else cubeAntipode (z - 1)

/-- Definitional unfolding of `cubeWithDiagonalsGenFamily`. -/
theorem cubeWithDiagonalsGenFamily_def (z : ℕ) (i : Fin z) :
    cubeWithDiagonalsGenFamily z i =
      if h : i.1 < z - 1 then cubeBasisVec (z - 1) ⟨i.1, h⟩ else cubeAntipode (z - 1) := by
  rfl

/-- For `1 ≤ z`, the range of `cubeWithDiagonalsGenFamily z` equals
`cubeWithDiagonalsGenSet (z - 1)`. -/
theorem range_cubeWithDiagonalsGenFamily {z : ℕ} (hz : 1 ≤ z) :
    Set.range (cubeWithDiagonalsGenFamily z) = cubeWithDiagonalsGenSet (z - 1) := by
  ext x
  rw [Set.mem_range, mem_cubeWithDiagonalsGenSet]
  constructor
  · rintro ⟨i, rfl⟩
    rw [cubeWithDiagonalsGenFamily_def]
    split_ifs with h
    · exact Or.inr ⟨⟨i.1, h⟩, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨j, rfl⟩)
    · refine ⟨⟨z - 1, by omega⟩, ?_⟩
      simp [cubeWithDiagonalsGenFamily_def]
    · refine ⟨⟨j.1, by omega⟩, ?_⟩
      simp [cubeWithDiagonalsGenFamily_def, j.2]

/-- The `ι × 1` column matrix whose entries are all `1`. -/
def allOnesCol (ι : Type*) : Matrix ι Unit ℤ := fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesCol`. -/
theorem allOnesCol_def (ι : Type*) : allOnesCol ι = fun _ _ ↦ 1 := by
  rfl

@[simp, grind =]
theorem allOnesCol_apply (ι : Type*) (i : ι) (u : Unit) : allOnesCol ι i u = 1 := by
  rfl

/-- The Heuberger matrix `(1_ι | 2 I_ι)` obtained by concatenating the all-ones column with twice
the `ι × ι` identity matrix. -/
def heubergerAllOnesMatrix (ι : Type*) [DecidableEq ι] : Matrix ι (Unit ⊕ ι) ℤ :=
  fromCols (allOnesCol ι) (2 • (1 : Matrix ι ι ℤ))

/-- Definitional unfolding of `heubergerAllOnesMatrix`. -/
theorem heubergerAllOnesMatrix_def (ι : Type*) [DecidableEq ι] :
    heubergerAllOnesMatrix ι = fromCols (allOnesCol ι) (2 • (1 : Matrix ι ι ℤ)) := by
  rfl

@[simp, grind =]
theorem heubergerAllOnesMatrix_apply_inl {ι : Type*} [DecidableEq ι] (i : ι) (u : Unit) :
    heubergerAllOnesMatrix ι i (Sum.inl u) = 1 := by
  rfl

@[simp, grind =]
theorem heubergerAllOnesMatrix_apply_inr {ι : Type*} [DecidableEq ι] (i j : ι) :
    heubergerAllOnesMatrix ι i (Sum.inr j) = if i = j then 2 else 0 := by
  rw [heubergerAllOnesMatrix_def, fromCols_apply_inr, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma heubergerAllOnesMatrix_inr_col {ι : Type*} [DecidableEq ι] (j : ι) :
    (fun i : ι ↦ heubergerAllOnesMatrix ι i (Sum.inr j)) = Pi.single j 2 := by
  ext i
  rw [heubergerAllOnesMatrix_apply_inr, Pi.single_apply, eq_comm]

private lemma zsmulEvalHom_cubeWithDiagonalsGenFamily_apply {z : ℕ} (v : Fin z → ℤ)
    (j : Fin (z - 1)) :
    zsmulEvalHom (cubeWithDiagonalsGenFamily z) v j =
      (v ⟨j.1, by have := j.2; omega⟩ : ZMod 2) +
        (v ⟨z - 1, by have := j.2; omega⟩ : ZMod 2) := by
  have hj : j.1 < z - 1 := j.2
  let i₁ : Fin z := ⟨j.1, by omega⟩
  let i₂ : Fin z := ⟨z - 1, by omega⟩
  have hne : i₁ ≠ i₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i₁, i₂] at hv
    omega
  rw [zsmulEvalHom_apply, Finset.sum_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
      (v i • cubeWithDiagonalsGenFamily z i) j = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hi₂, hi₁⟩ := Finset.mem_erase.mp hi
    obtain ⟨hi₁, _⟩ := Finset.mem_erase.mp hi₁
    have hlt : i.1 < z - 1 := by
      have hv : i.1 ≠ z - 1 := fun h ↦ hi₂ (Fin.ext h)
      omega
    have hnej : j ≠ ⟨i.1, hlt⟩ := fun h ↦ hi₁ (Fin.ext (congrArg Fin.val h).symm)
    simp [cubeWithDiagonalsGenFamily_def, hlt, hnej]
  have h₁ : (v i₁ • cubeWithDiagonalsGenFamily z i₁) j = (v i₁ : ZMod 2) := by
    simp [cubeWithDiagonalsGenFamily_def, i₁, j.2, zsmul_eq_mul]
  have h₂ : (v i₂ • cubeWithDiagonalsGenFamily z i₂) j = (v i₂ : ZMod 2) := by
    simp [cubeWithDiagonalsGenFamily_def, i₂, zsmul_eq_mul]
  rw [hrest, add_zero, h₁, h₂]

private lemma zmod_two_intCast_add_eq_zero_imp_emod_eq {a b : ℤ}
    (h : (a : ZMod 2) + (b : ZMod 2) = 0) : a % 2 = b % 2 := by
  have hsum : ((a + b : ℤ) : ZMod 2) = 0 := by rwa [Int.cast_add]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) 2).mp hsum
  omega

/-- For `1 ≤ z`, the Heuberger column subgroup of `heubergerAllOnesMatrix (Fin z)` equals the
relation kernel of `cubeWithDiagonalsGenFamily z`. -/
theorem heubergerColSubgroup_heubergerAllOnesMatrix_eq_ker {z : ℕ} (hz : 1 ≤ z) :
    (heubergerAllOnesMatrix (Fin z)).heubergerColSubgroup =
      (zsmulEvalHom (cubeWithDiagonalsGenFamily z)).ker := by
  refine le_antisymm ?_ ?_
  · rw [heubergerColSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨u | i, rfl⟩
    · change zsmulEvalHom (cubeWithDiagonalsGenFamily z)
        (fun k : Fin z ↦ heubergerAllOnesMatrix (Fin z) k (Sum.inl u)) = 0
      ext j
      rw [zsmulEvalHom_cubeWithDiagonalsGenFamily_apply]
      simp only [heubergerAllOnesMatrix_apply_inl, Int.cast_one, Pi.zero_apply]
      exact (by decide : (1 : ZMod 2) + 1 = 0)
    · change zsmulEvalHom (cubeWithDiagonalsGenFamily z)
        (fun k : Fin z ↦ heubergerAllOnesMatrix (Fin z) k (Sum.inr i)) = 0
      rw [heubergerAllOnesMatrix_inr_col, zsmulEvalHom_single]
      ext j
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_ofNat, Pi.zero_apply]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
  · intro v hv
    rw [AddMonoidHom.mem_ker] at hv
    let i_last : Fin z := ⟨z - 1, by omega⟩
    let r : ℤ := v i_last % 2
    have hmod : ∀ i : Fin z, v i % 2 = r := fun i ↦ by
      by_cases hlt : i.1 < z - 1
      · have hj := congrFun hv ⟨i.1, hlt⟩
        rw [zsmulEvalHom_cubeWithDiagonalsGenFamily_apply] at hj
        exact zmod_two_intCast_add_eq_zero_imp_emod_eq hj
      · have hi : i = i_last := Fin.ext (by dsimp [i_last]; omega)
        rw [hi]
    let M := heubergerAllOnesMatrix (Fin z)
    have hdecomp : v = r • (fun i : Fin z ↦ M i (Sum.inl ())) +
        ∑ i : Fin z, (v i / 2) • (fun k : Fin z ↦ M k (Sum.inr i)) := by
      ext k
      rw [Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_eq_single k (fun i _ hik ↦ by simp [M, hik.symm])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp only [M, smul_eq_mul, heubergerAllOnesMatrix_apply_inl,
        heubergerAllOnesMatrix_apply_inr, ↓reduceIte, mul_one, Pi.smul_apply]
      have hdiv := Int.emod_add_mul_ediv (v k) 2
      have hk := hmod k
      omega
    rw [hdecomp]
    exact M.heubergerColSubgroup.add_mem
      (M.heubergerColSubgroup.zsmul_mem (M.col_mem_heubergerColSubgroup (Sum.inl ())) r)
      (M.heubergerColSubgroup.sum_mem fun i _ ↦
        M.heubergerColSubgroup.zsmul_mem (M.col_mem_heubergerColSubgroup (Sum.inr i)) (v i / 2))

/-- For every integer `z ≥ 2`, the Heuberger matrix `heubergerAllOnesMatrix (Fin z)` has no
Heuberger loop. -/
theorem not_hasHeubergerLoop_heubergerAllOnesMatrix {z : ℕ} (hz : 2 ≤ z) :
    ¬ (heubergerAllOnesMatrix (Fin z)).HasHeubergerLoop := by
  have hker := heubergerColSubgroup_heubergerAllOnesMatrix_eq_ker (z := z) (by omega)
  rw [hasHeubergerLoop_iff_of_ker_eq hker]
  rintro ⟨i, hi⟩
  rw [cubeWithDiagonalsGenFamily_def] at hi
  split_ifs at hi with h
  · exact cubeBasisVec_ne_zero ⟨i.1, h⟩ hi
  · exact cubeAntipode_ne_zero (by omega) hi

/-- At `z = 1`, the Heuberger matrix `heubergerAllOnesMatrix (Fin 1)` has a Heuberger loop. -/
theorem hasHeubergerLoop_heubergerAllOnesMatrix_one :
    (heubergerAllOnesMatrix (Fin 1)).HasHeubergerLoop := by
  have hker := heubergerColSubgroup_heubergerAllOnesMatrix_eq_ker (z := 1) (le_refl 1)
  rw [hasHeubergerLoop_iff_of_ker_eq hker]
  exact ⟨0, funext fun j ↦ Fin.elim0 j⟩

/-- If column `j` of a `{0, 1}`-valued matrix `A'` has support of cardinality `1`, then the
augmented Heuberger matrix `fromCols A' (2 • 1)` has a Heuberger loop. -/
theorem hasHeubergerLoop_of_col_support_card_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {A' : Matrix ι κ ℤ} {j : κ} (h01 : ∀ i : ι, A' i j = 0 ∨ A' i j = 1)
    (hcard : (Finset.univ.filter fun i : ι ↦ A' i j ≠ 0).card = 1) :
    (fromCols A' (2 • (1 : Matrix ι ι ℤ))).HasHeubergerLoop := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  have hcol_eq : (fun i : ι ↦ fromCols A' (2 • (1 : Matrix ι ι ℤ)) i (Sum.inl j)) =
      Pi.single i₀ 1 := by
    ext i
    rw [fromCols_apply_inl, Pi.single_apply]
    by_cases h : i = i₀
    · subst h
      have hmem : i ∈ Finset.univ.filter (fun k : ι ↦ A' k j ≠ 0) := by simp [hi₀]
      have hne : A' i j ≠ 0 := (Finset.mem_filter.mp hmem).2
      rcases h01 i with h0 | h1
      · exact (hne h0).elim
      · simp [h1]
    · have hnot : i ∉ Finset.univ.filter (fun k : ι ↦ A' k j ≠ 0) := by simp [hi₀, h]
      have hz : A' i j = 0 :=
        not_ne_iff.mp fun hne ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [h, hz]
  rw [hasHeubergerLoop_def]
  refine ⟨i₀, ?_⟩
  rw [heubergerGen_def, ← hcol_eq, heubergerQuotHom_col]

private def isoOfGraphEq {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) : G₁ ≃g G₂ where
  toEquiv := Equiv.refl V
  map_rel_iff' := by simp [h]

private lemma zmod_two_pi_eq_sum_cubeBasisVec {d : ℕ} (x : Fin d → ZMod 2) :
    x = ∑ j : Fin d, (if x j = 1 then (1 : ℤ) else 0) • cubeBasisVec d j := by
  ext k
  rw [Finset.sum_apply,
    Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  rcases zmod_two_eq_zero_or_one_aux (x k) with hxk | hxk <;> simp [hxk]

/-- The generating set `cubeWithDiagonalsGenSet d` generates the full additive group
`Fin d → ZMod 2`. -/
theorem closure_cubeWithDiagonalsGenSet (d : ℕ) :
    AddSubgroup.closure (cubeWithDiagonalsGenSet d) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [zmod_two_pi_eq_sum_cubeBasisVec x]
  exact (AddSubgroup.closure (cubeWithDiagonalsGenSet d)).sum_mem fun j _ ↦
    (AddSubgroup.closure (cubeWithDiagonalsGenSet d)).zsmul_mem
      (AddSubgroup.subset_closure (mem_cubeWithDiagonalsGenSet.mpr (Or.inr ⟨j, rfl⟩))) _

private lemma closure_range_cubeWithDiagonalsGenFamily {z : ℕ} (hz1 : 1 ≤ z) :
    AddSubgroup.closure (Set.range (cubeWithDiagonalsGenFamily z)) = ⊤ := by
  rw [range_cubeWithDiagonalsGenFamily hz1]
  exact closure_cubeWithDiagonalsGenSet (z - 1)

/-- For every integer `z ≥ 2`, the standardized abelian Cayley graph of
`heubergerAllOnesMatrix (Fin z)` is isomorphic to the `(z - 1)`-dimensional cube-with-diagonals
graph `cubeWithDiagonals (z - 1)`. -/
noncomputable def sacgHeubergerAllOnesIsoCubeWithDiagonals {z : ℕ} (hz : 2 ≤ z) :
    (heubergerAllOnesMatrix (Fin z)).sacg ≃g cubeWithDiagonals (z - 1) :=
  (isoOfGraphEq (cubeWithDiagonals_def (z - 1)).symm).comp <|
    (addCayleyIsoOfAddEquivImage (AddEquiv.refl _)
      (by simp [range_cubeWithDiagonalsGenFamily (by omega : 1 ≤ z)])).comp <|
      sacgIsoAddCayleyOfKerEq
        (closure_range_cubeWithDiagonalsGenFamily (by omega : 1 ≤ z))
        (heubergerColSubgroup_heubergerAllOnesMatrix_eq_ker (by omega : 1 ≤ z))

@[simp, grind =]
theorem sacgHeubergerAllOnesIsoCubeWithDiagonals_apply_heubergerQuotHom {z : ℕ} (hz : 2 ≤ z)
    (v : Fin z → ℤ) :
    sacgHeubergerAllOnesIsoCubeWithDiagonals hz
        ((heubergerAllOnesMatrix (Fin z)).heubergerQuotHom v) =
      zsmulEvalHom (cubeWithDiagonalsGenFamily z) v := by
  change (addCayleyIsoOfAddEquivImage (AddEquiv.refl _) _)
      (sacgIsoAddCayleyOfKerEq _ _ ((heubergerAllOnesMatrix (Fin z)).heubergerQuotHom v)) = _
  rw [sacgIsoAddCayleyOfKerEq_apply_heubergerQuotHom, addCayleyIsoOfAddEquivImage_apply]
  rfl

@[simp, grind =]
theorem sacgHeubergerAllOnesIsoCubeWithDiagonals_apply_heubergerGen {z : ℕ} (hz : 2 ≤ z)
    (i : Fin z) :
    sacgHeubergerAllOnesIsoCubeWithDiagonals hz
        ((heubergerAllOnesMatrix (Fin z)).heubergerGen i) =
      cubeWithDiagonalsGenFamily z i := by
  rw [heubergerGen_def, sacgHeubergerAllOnesIsoCubeWithDiagonals_apply_heubergerQuotHom,
    zsmulEvalHom_single, one_smul]

/-- The inverse of `sacgHeubergerAllOnesIsoCubeWithDiagonals` maps
`zsmulEvalHom (cubeWithDiagonalsGenFamily z) v` back to the quotient coset of `v`. -/
@[grind =]
theorem sacgHeubergerAllOnesIsoCubeWithDiagonals_symm_apply_zsmulEvalHom {z : ℕ} (hz : 2 ≤ z)
    (v : Fin z → ℤ) :
    (sacgHeubergerAllOnesIsoCubeWithDiagonals hz).symm
        (zsmulEvalHom (cubeWithDiagonalsGenFamily z) v) =
      (heubergerAllOnesMatrix (Fin z)).heubergerQuotHom v := by
  apply (sacgHeubergerAllOnesIsoCubeWithDiagonals hz).toEquiv.injective
  simp

/-- The inverse of `sacgHeubergerAllOnesIsoCubeWithDiagonals` maps each generator
`cubeWithDiagonalsGenFamily z i` back to the `i`-th Heuberger generator. -/
theorem sacgHeubergerAllOnesIsoCubeWithDiagonals_symm_apply_gen {z : ℕ} (hz : 2 ≤ z)
    (i : Fin z) :
    (sacgHeubergerAllOnesIsoCubeWithDiagonals hz).symm (cubeWithDiagonalsGenFamily z i) =
      (heubergerAllOnesMatrix (Fin z)).heubergerGen i := by
  apply (sacgHeubergerAllOnesIsoCubeWithDiagonals hz).toEquiv.injective
  simp

end Papers.arxiv_2303_06267
