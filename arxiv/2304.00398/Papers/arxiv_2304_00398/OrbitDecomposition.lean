module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Mouloua, Mustapha Najmeddine,
   Maria Isabel Garcia-Planas, Hassan Ouazzou, "Monomial codes under linear algebra point of
   view", arXiv:2304.00398 (v1), https://arxiv.org/abs/2304.00398. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Papers.arxiv_2304_00398.CycleBlocks
public import Papers.arxiv_2304_00398.GeneralizedMonomial

import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Permutation Minimal Polynomials and Orbit Subspace Decomposition

Formalizes Proposition `\label{PP.1}` and Theorem `\label{TT.2}` in Section 4 of
E. M. Mouloua, M. Najmeddine, M. I. Garcia-Planas, and H. Ouazzou, "Monomial codes under linear
algebra point of view" (`arXiv:2304.00398v1`):

1. Minimal polynomial `permMinpoly` of a permutation matrix `permMat F σ`: `X ^ n - 1` for an
   `n`-cycle or transitive permutation, and the repaired general LCM characterization
   (`permMinpoly_dvd_iff`, `permMinpoly_eq_lcm`, `permMinpoly_dvd_X_pow_lcm_sub_one`).
2. Orbit subspaces `orbitSubspace` and slices `orbitCodeSlice`, direct-sum decomposition of
   `Fin n → R` (`iSupIndep_orbitSubspace`, `biSup_orbitSubspace_eq_top`), and the repaired
   cycle-block decomposition of generalized monomial codes under pairwise coprime orbit
   characteristic polynomials (`monomialCodeFor_biSup_orbitSubspace_eq`).

## Main declarations

* `Papers.arxiv_2304_00398.permMinpoly`,
  `Papers.arxiv_2304_00398.permMinpoly_of_transitive`,
  `Papers.arxiv_2304_00398.permMinpoly_of_isCycle`,
  `Papers.arxiv_2304_00398.permMinpoly_dvd_iff`,
  `Papers.arxiv_2304_00398.permMinpoly_eq_lcm`,
  `Papers.arxiv_2304_00398.permMinpoly_dvd_X_pow_lcm_sub_one`.
* `Papers.arxiv_2304_00398.orbitSubspace`, `Papers.arxiv_2304_00398.orbitLift`,
  `Papers.arxiv_2304_00398.orbitCodeSlice`,
  `Papers.arxiv_2304_00398.isMonomialCode_orbitCodeSlice`,
  `Papers.arxiv_2304_00398.orbitCharpoly`,
  `Papers.arxiv_2304_00398.ker_aeval_orbitCharpoly_eq_orbitSubspace`,
  `Papers.arxiv_2304_00398.monomialCodeFor_biSup_orbitSubspace_eq`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2304.00398v1`), Section 4:
  * Minimal polynomial definition & Proposition `\label{PP.1}` (L601-625): `permMinpoly`,
    `permMinpoly_of_isCycle`, `permMinpoly_dvd_iff`, `permMinpoly_eq_lcm` (repaired item 2).
  * Theorem `\label{TT.2}` (L628-637): repaired `monomialCodeFor_biSup_orbitSubspace_eq`.

## Formalization Notes

* Proposition `\label{PP.1}` item 2 (`Manuscript.tex:611, 622-623`) equates `m_σ(x)` with
  `x^{lcm(n_1,...,n_r)} - 1`; the repaired identity `permMinpoly_eq_lcm` is the polynomial LCM
  `Finset.univ.lcm fun o ↦ X ^ orbitLen σ o - 1`, which always divides `X ^ lcm(n_i) - 1`.
* Theorem `\label{TT.2}` (`Manuscript.tex:628-637`) omits pairwise coprimality of the cycle-block
  characteristic polynomials; `monomialCodeFor_biSup_orbitSubspace_eq` restores the theorem under
  that hypothesis. Both counterexamples are verified in `Errata.lean`.
-/

public section

open Matrix Polynomial Finset

namespace Papers.arxiv_2304_00398

/-! ### Minimal polynomial of a permutation and Proposition PP.1 -/

section PermMinpoly

/-- The minimal polynomial `m_σ(x)` of a permutation `σ : Equiv.Perm (Fin n)` over a field `F`,
defined as `minpoly F (permMat F σ)`. -/
noncomputable def permMinpoly (F : Type*) [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n)) : F[X] :=
  minpoly F (permMat F σ)

/-- Defining equation for `permMinpoly`. -/
theorem permMinpoly_def (F : Type*) [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMinpoly F σ = minpoly F (permMat F σ) := by
  rfl

/-- `permMinpoly F σ` equals `minpoly F (Matrix.toLin' (permMat F σ))`. -/
theorem permMinpoly_eq_minpoly_toLin' (F : Type*) [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMinpoly F σ = minpoly F (Matrix.toLin' (permMat F σ)) := by
  rw [permMinpoly_def]
  exact (minpoly.algEquiv_eq (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) F ≃ₐ[F] _)
    (permMat F σ)).symm

private lemma reindex_permMat_eq_blockDiagonal' {F : Type*} [Field F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    Matrix.reindex (orbitEquiv σ).symm (orbitEquiv σ).symm (permMat F σ) =
      Matrix.blockDiagonal' fun o : CycleOrbit σ ↦
        simpleMonomialMatrix (fun _ : Fin (orbitLen σ o) ↦ (1 : F)) := by
  have h := reindex_permMat_mul_diagonal_eq_blockDiagonal' (R := F) σ (fun _ ↦ 1)
  rw [Matrix.diagonal_one, Matrix.mul_one] at h
  rw [h]
  congr 1
  funext o
  congr 1
  funext k
  exact orbitWeights_def σ (fun _ ↦ (1 : F)) o k

/-- For a transitive permutation on `Fin n` (`n ≥ 1`), `permMinpoly F σ = X ^ n - 1`. -/
theorem permMinpoly_of_transitive (F : Type*) [Field F] {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin n)) (htrans : ∀ x y : Fin n, σ.SameCycle x y) :
    permMinpoly F σ = (X : F[X]) ^ n - 1 := by
  let x₀ : Fin n := ⟨0, NeZero.pos n⟩
  let o₀ : CycleOrbit σ := orbitOf σ x₀
  have huniv : ∀ o : CycleOrbit σ, o = o₀ := fun o ↦ by
    dsimp only [o₀]
    rw [← orbitOf_orbitRep σ o, orbitOf_eq_iff]
    exact htrans _ _
  have hcard : (orbitFinset σ o₀).card = n := by
    have hset : orbitFinset σ o₀ = Finset.univ := by
      ext x
      simp only [mem_orbitFinset_iff, Finset.mem_univ, iff_true, o₀, orbitOf_eq_iff]
      exact htrans x x₀
    rw [hset, Finset.card_univ, Fintype.card_fin]
  have hlen : orbitLen σ o₀ = n := (orbitLen_def σ o₀).trans hcard
  let f : (Σ o : CycleOrbit σ, Fin (orbitLen σ o)) ≃ Fin n :=
    { toFun := fun p ↦ Fin.cast ((congrArg (orbitLen σ) (huniv p.1)).trans hlen) p.2
      invFun := fun i ↦ ⟨o₀, Fin.cast hlen.symm i⟩
      left_inv := fun ⟨o, k⟩ ↦ by
        obtain rfl := huniv o
        rfl
      right_inv := fun i ↦ Fin.ext rfl }
  let e : Fin n ≃ Fin n := (orbitEquiv σ).symm.trans f
  have hconj : Matrix.reindex e e (permMat F σ) =
      simpleMonomialMatrix (fun _ : Fin n ↦ (1 : F)) := by
    have hsub : Matrix.reindex e e (permMat F σ) =
        Matrix.reindex f f
          (Matrix.reindex (orbitEquiv σ).symm (orbitEquiv σ).symm (permMat F σ)) := by
      ext i j
      rfl
    have hf_symm : ∀ x : Fin n, f.symm x = ⟨o₀, Fin.cast hlen.symm x⟩ := fun _ ↦ rfl
    rw [hsub, reindex_permMat_eq_blockDiagonal']
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hf_symm i, hf_symm j,
      Matrix.blockDiagonal'_apply_eq, simpleMonomialMatrix_apply, simpleMonomialMatrix_apply]
    have hiff : Fin.cast hlen.symm i =
        TauCeti.cyclicShiftPerm (orbitLen σ o₀) (Fin.cast hlen.symm j) ↔
          i = TauCeti.cyclicShiftPerm n j := by
      rw [Fin.ext_iff, Fin.ext_iff, Fin.val_cast, TauCeti.cyclicShiftPerm_apply_val,
        TauCeti.cyclicShiftPerm_apply_val, Fin.val_cast, hlen]
    by_cases hi : i = TauCeti.cyclicShiftPerm n j
    · rw [ite_eq_left (hiff.mpr hi), ite_eq_left hi]
    · rw [ite_eq_right (mt hiff.mp hi), ite_eq_right hi]
  have hlin : (Matrix.toLinAlgEquiv' : Matrix _ _ F ≃ₐ[F] _)
      (simpleMonomialMatrix fun _ : Fin n ↦ (1 : F)) =
      simpleMonomialLin (fun _ : Fin n ↦ (1 : F)) := by
    rw [simpleMonomialLin_def]
    rfl
  rw [permMinpoly_def, ← minpoly.algEquiv_eq (Matrix.reindexAlgEquiv F F e) (permMat F σ),
    Matrix.coe_reindexAlgEquiv, hconj,
    ← minpoly.algEquiv_eq (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) F ≃ₐ[F] _) _,
    hlin, minpoly_simpleMonomialLin _ (fun _ ↦ one_ne_zero), Finset.prod_const_one, map_one]

/-- If `σ : Equiv.Perm (Fin n)` is an `n`-cycle (`σ.IsCycle` and `#σ.support = n`), then
`permMinpoly F σ = X ^ n - 1`. -/
theorem permMinpoly_of_isCycle (F : Type*) [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hcyc : σ.IsCycle) (hsupp : #σ.support = n) :
    permMinpoly F σ = (X : F[X]) ^ n - 1 := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (hsupp ▸ hcyc.two_le_card_support)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hmem_supp : ∀ x : Fin n, x ∈ σ.support := by
    intro x
    have hsub : σ.support = Finset.univ :=
      Finset.eq_univ_of_card σ.support (hsupp.trans (Fintype.card_fin n).symm)
    rw [hsub]
    exact Finset.mem_univ x
  refine permMinpoly_of_transitive F σ fun x y ↦ ?_
  exact hcyc.sameCycle (Equiv.Perm.mem_support.mp (hmem_supp x))
    (Equiv.Perm.mem_support.mp (hmem_supp y))

private lemma aeval_blockDiagonal' {F o : Type*} [Field F] [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (B : ∀ i, Matrix (m i) (m i) F) (p : F[X]) :
    aeval (Matrix.blockDiagonal' B) p = Matrix.blockDiagonal' fun i ↦ aeval (B i) p := by
  induction p using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, hq, hr, ← Matrix.blockDiagonal'_add]
    congr 1
    funext i
    exact (map_add (aeval (B i)) q r).symm
  | monomial k c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [← Matrix.blockDiagonal'_pow, ← Matrix.blockDiagonal'_smul]
    rfl

/-- `permMinpoly F σ` is monic. -/
theorem permMinpoly_monic (F : Type*) [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMinpoly F σ).Monic := by
  rw [permMinpoly_def]
  exact minpoly.monic (IsIntegral.of_finite F _)

/-- Universal LCM characterization of `permMinpoly F σ`: a polynomial `q` is a multiple of
`permMinpoly F σ` iff `X ^ orbitLen σ o - 1 ∣ q` for every orbit `o : CycleOrbit σ`. -/
theorem permMinpoly_dvd_iff (F : Type*) [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : F[X]) :
    permMinpoly F σ ∣ q ↔ ∀ o : CycleOrbit σ, (X : F[X]) ^ orbitLen σ o - 1 ∣ q := by
  let B : ∀ o : CycleOrbit σ, Matrix (Fin (orbitLen σ o)) (Fin (orbitLen σ o)) F :=
    fun o ↦ simpleMonomialMatrix fun _ ↦ (1 : F)
  have hmin_eq : permMinpoly F σ = minpoly F (Matrix.blockDiagonal' B) := by
    rw [permMinpoly_def,
      ← minpoly.algEquiv_eq (Matrix.reindexAlgEquiv F F (orbitEquiv σ).symm) (permMat F σ),
      Matrix.coe_reindexAlgEquiv, reindex_permMat_eq_blockDiagonal']
  have hblock_min : ∀ o : CycleOrbit σ, minpoly F (B o) = (X : F[X]) ^ orbitLen σ o - 1 := by
    intro o
    have hlin : (Matrix.toLinAlgEquiv' : Matrix _ _ F ≃ₐ[F] _) (B o) =
        simpleMonomialLin (fun _ : Fin (orbitLen σ o) ↦ (1 : F)) := by
      rw [simpleMonomialLin_def]
      rfl
    rw [← minpoly.algEquiv_eq (Matrix.toLinAlgEquiv' : Matrix _ _ F ≃ₐ[F] _) (B o), hlin,
      minpoly_simpleMonomialLin _ (fun _ ↦ one_ne_zero), Finset.prod_const_one, map_one]
  rw [hmin_eq, minpoly.dvd_iff, aeval_blockDiagonal']
  constructor
  · intro h o
    rw [← hblock_min o, minpoly.dvd_iff]
    have hb := congrArg (fun M ↦ Matrix.blockDiag' M o) h
    simpa only [Matrix.blockDiag'_blockDiagonal', Matrix.blockDiag'_zero, Pi.zero_apply] using hb
  · intro h
    have hzero : ∀ o : CycleOrbit σ, aeval (B o) q = 0 := fun o ↦ by
      rw [← minpoly.dvd_iff, hblock_min o]
      exact h o
    simp_rw [hzero]
    exact Matrix.blockDiagonal'_zero

/-- Repaired minimal polynomial formula for an arbitrary permutation `σ : Equiv.Perm (Fin n)`:
`permMinpoly F σ = Finset.univ.lcm fun o : CycleOrbit σ ↦ X ^ orbitLen σ o - 1`. -/
theorem permMinpoly_eq_lcm (F : Type*) [Field F] [DecidableEq F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    permMinpoly F σ =
      Finset.univ.lcm (fun o : CycleOrbit σ ↦ (X : F[X]) ^ orbitLen σ o - 1) := by
  let L : F[X] := Finset.univ.lcm (fun o : CycleOrbit σ ↦ (X : F[X]) ^ orbitLen σ o - 1)
  have hL_ne : L ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro o _
    exact (monic_X_pow_sub_C (1 : F) (orbitLen_pos σ o).ne').ne_zero
  have hL_mon : L.Monic := by
    rw [← Polynomial.normalize_eq_self_iff_monic hL_ne]
    exact Finset.normalize_lcm
  have hdvd₁ : permMinpoly F σ ∣ L := by
    rw [permMinpoly_dvd_iff]
    intro o
    exact Finset.dvd_lcm (Finset.mem_univ o)
  have hdvd₂ : L ∣ permMinpoly F σ := by
    refine Finset.lcm_dvd fun o _ ↦ ?_
    exact (permMinpoly_dvd_iff F σ (permMinpoly F σ)).mp dvd_rfl o
  exact Polynomial.eq_of_monic_of_associated (permMinpoly_monic F σ) hL_mon
    (associated_of_dvd_dvd hdvd₁ hdvd₂)

/-- The permutation minimal polynomial always divides `X ^ (lcm_{o} orbitLen σ o) - 1`. -/
theorem permMinpoly_dvd_X_pow_lcm_sub_one (F : Type*) [Field F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    permMinpoly F σ ∣
      (X : F[X]) ^ (Finset.univ.lcm fun o : CycleOrbit σ ↦ orbitLen σ o) - 1 := by
  rw [permMinpoly_dvd_iff]
  intro o
  have hdvd_exp : orbitLen σ o ∣ Finset.univ.lcm fun q : CycleOrbit σ ↦ orbitLen σ q :=
    Finset.dvd_lcm (Finset.mem_univ o)
  obtain ⟨k, hk⟩ := hdvd_exp
  rw [hk]
  simpa only [pow_mul, one_pow] using sub_dvd_pow_sub_pow ((X : F[X]) ^ orbitLen σ o) 1 k

end PermMinpoly

/-! ### Orbit subspaces and repaired Theorem TT.2 -/

section OrbitSubspaceDecomposition

/-- The coordinate subspace `V_o ⊆ Fin n → R` supported on `orbitFinset σ o`. -/
def orbitSubspace {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) :
    Submodule R (Fin n → R) where
  carrier := {v | ∀ x : Fin n, x ∉ orbitFinset σ o → v x = 0}
  zero_mem' _ _ := rfl
  add_mem' {a b} ha hb x hx := by simp [ha x hx, hb x hx]
  smul_mem' r {a} ha x hx := by simp [ha x hx]

/-- Membership characterization for `orbitSubspace σ o`. -/
@[simp, grind =]
theorem mem_orbitSubspace_iff {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (o : CycleOrbit σ) (v : Fin n → R) :
    v ∈ orbitSubspace σ o ↔ ∀ x : Fin n, x ∉ orbitFinset σ o → v x = 0 := by
  exact Iff.rfl

/-- Every `orbitSubspace σ o` is invariant under `permMat R σ * Matrix.diagonal b`. -/
theorem orbitSubspace_mem_invtSubmodule {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Fin n → R) (o : CycleOrbit σ) :
    orbitSubspace σ o ∈
      Module.End.invtSubmodule (Matrix.toLin' (permMat R σ * Matrix.diagonal b)) := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro v hv x hx
  rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, permMat_mulVec]
  dsimp only
  rw [Matrix.mulVec_diagonal]
  have hns : σ⁻¹ x ∉ orbitFinset σ o := by
    intro hmem
    apply hx
    rw [mem_orbitFinset_iff] at hmem ⊢
    rw [← hmem, orbitOf_symm_apply]
  rw [hv (σ⁻¹ x) hns, mul_zero]

/-- Linear embedding of `Fin (orbitLen σ o) → R` onto `orbitSubspace σ o` via `orbitEquiv σ`. -/
noncomputable def orbitLift (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (o : CycleOrbit σ) :
    (Fin (orbitLen σ o) → R) →ₗ[R] (Fin n → R) where
  toFun v x :=
    if h : ((orbitEquiv σ).symm x).1 = o then
      v (h ▸ ((orbitEquiv σ).symm x).2)
    else 0
  map_add' u v := by
    ext x
    by_cases h : ((orbitEquiv σ).symm x).1 = o
    · simp only [Pi.add_apply, dite_eq_left h]
    · simp only [Pi.add_apply, dite_eq_right h, add_zero]
  map_smul' r v := by
    ext x
    by_cases h : ((orbitEquiv σ).symm x).1 = o
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dite_eq_left h]
    · simp only [Pi.smul_apply, RingHom.id_apply, dite_eq_right h, smul_zero]

/-- `orbitLift R σ o` evaluated at `orbitEquiv σ ⟨o, k⟩` equals `v k`. -/
theorem orbitLift_apply_orbitEquiv {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (o : CycleOrbit σ) (v : Fin (orbitLen σ o) → R) (k : Fin (orbitLen σ o)) :
    orbitLift R σ o v (orbitEquiv σ ⟨o, k⟩) = v k := by
  dsimp only [orbitLift, LinearMap.coe_mk, AddHom.coe_mk]
  have hsym : (orbitEquiv σ).symm (orbitEquiv σ ⟨o, k⟩) = ⟨o, k⟩ :=
    (orbitEquiv σ).symm_apply_apply ⟨o, k⟩
  have hfst : ((orbitEquiv σ).symm (orbitEquiv σ ⟨o, k⟩)).1 = o := congrArg Sigma.fst hsym
  rw [dite_eq_left hfst]
  have hpair : ∀ (p : Σ q : CycleOrbit σ, Fin (orbitLen σ q)) (hp : p.1 = o),
      p = ⟨o, k⟩ → (hp ▸ p.2) = k := by
    rintro ⟨q, m⟩ rfl h
    cases h
    rfl
  exact congrArg v (hpair _ hfst hsym)

/-- Outside `orbitFinset σ o`, `orbitLift R σ o v x = 0`. -/
theorem orbitLift_apply_of_not_mem {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (o : CycleOrbit σ) (v : Fin (orbitLen σ o) → R) {x : Fin n} (hx : x ∉ orbitFinset σ o) :
    orbitLift R σ o v x = 0 := by
  dsimp only [orbitLift, LinearMap.coe_mk, AddHom.coe_mk]
  have hne : ((orbitEquiv σ).symm x).1 ≠ o := by
    rw [orbitEquiv_symm_fst_eq, ne_eq, ← mem_orbitFinset_iff]
    exact hx
  exact dite_eq_right hne

/-- `orbitLift R σ o` is injective. -/
theorem orbitLift_injective {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (o : CycleOrbit σ) :
    Function.Injective (orbitLift R σ o) := by
  intro u v huv
  ext k
  have h := congrFun huv (orbitEquiv σ ⟨o, k⟩)
  simpa only [orbitLift_apply_orbitEquiv] using h

/-- Range of `orbitLift R σ o` equals `orbitSubspace σ o`. -/
theorem range_orbitLift {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (o : CycleOrbit σ) :
    LinearMap.range (orbitLift R σ o) = orbitSubspace σ o := by
  ext w
  rw [LinearMap.mem_range, mem_orbitSubspace_iff]
  constructor
  · rintro ⟨v, rfl⟩ x hx
    exact orbitLift_apply_of_not_mem σ o v hx
  · intro hw
    refine ⟨fun k ↦ w (orbitEquiv σ ⟨o, k⟩), ?_⟩
    ext x
    by_cases hx : x ∈ orbitFinset σ o
    · have hfst : ((orbitEquiv σ).symm x).1 = o :=
        (orbitEquiv_symm_fst_eq σ x).trans ((mem_orbitFinset_iff σ o x).mp hx)
      rcases p : (orbitEquiv σ).symm x with ⟨q, k⟩
      have hq : q = o := by rw [← hfst, p]
      subst hq
      have hx_eq : x = orbitEquiv σ ⟨q, k⟩ := by
        rw [← p, Equiv.apply_symm_apply]
      conv_lhs => rw [hx_eq, orbitLift_apply_orbitEquiv]
      rw [← hx_eq]
    · rw [orbitLift_apply_of_not_mem σ o _ hx, (hw x hx).symm]

/-- `orbitLift` intertwines `simpleMonomialLin (orbitWeights σ b o)` with
`Matrix.toLin' (permMat R σ * diagonal b)`. -/
theorem toLin'_mul_orbitLift {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Fin n → R) (o : CycleOrbit σ) :
    Matrix.toLin' (permMat R σ * Matrix.diagonal b) ∘ₗ orbitLift R σ o =
      orbitLift R σ o ∘ₗ simpleMonomialLin (orbitWeights σ b o) := by
  refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
    permMat_mulVec]
  dsimp only
  rw [Matrix.mulVec_diagonal]
  by_cases hx : x ∈ orbitFinset σ o
  · obtain ⟨k, hk⟩ : ∃ k : Fin (orbitLen σ o), orbitEquiv σ ⟨o, k⟩ = x := by
      have hfst : ((orbitEquiv σ).symm x).1 = o :=
        (orbitEquiv_symm_fst_eq σ x).trans ((mem_orbitFinset_iff σ o x).mp hx)
      rcases p : (orbitEquiv σ).symm x with ⟨q, m⟩
      have hq : q = o := by rw [← hfst, p]
      subst hq
      refine ⟨m, ?_⟩
      rw [← p, Equiv.apply_symm_apply]
    subst hk
    rw [orbitLift_apply_orbitEquiv, simpleMonomialLin_apply, orbitWeights_def]
    have hshift :
        σ⁻¹ (orbitEquiv σ ⟨o, k⟩) =
          orbitEquiv σ ⟨o, (TauCeti.cyclicShiftPerm (orbitLen σ o)).symm k⟩ := by
      apply σ.injective
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, apply_orbitEquiv,
        Equiv.apply_symm_apply]
    rw [hshift, orbitLift_apply_orbitEquiv]
  · have hns : σ⁻¹ x ∉ orbitFinset σ o := by
      intro hmem
      apply hx
      rw [mem_orbitFinset_iff] at hmem ⊢
      rw [← hmem, orbitOf_symm_apply]
    rw [orbitLift_apply_of_not_mem σ o _ hns, mul_zero, orbitLift_apply_of_not_mem σ o _ hx]

/-- Slice of a linear code `C : TauCeti.LinearCode R (Fin n)` onto orbit `o`. -/
noncomputable def orbitCodeSlice {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (o : CycleOrbit σ) (C : TauCeti.LinearCode R (Fin n)) :
    TauCeti.LinearCode R (Fin (orbitLen σ o)) :=
  C.comap (orbitLift R σ o)

/-- Membership in `orbitCodeSlice σ o C`. -/
@[simp, grind =]
theorem mem_orbitCodeSlice_iff {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (o : CycleOrbit σ) (C : TauCeti.LinearCode R (Fin n)) (v : Fin (orbitLen σ o) → R) :
    v ∈ orbitCodeSlice σ o C ↔ orbitLift R σ o v ∈ C := by
  exact Iff.rfl

/-- Mapping `orbitCodeSlice σ o C` back under `orbitLift R σ o` recovers `C ⊓ orbitSubspace σ o`. -/
theorem map_orbitCodeSlice_eq_inf_orbitSubspace {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (o : CycleOrbit σ) (C : TauCeti.LinearCode R (Fin n)) :
    (orbitCodeSlice σ o C).map (orbitLift R σ o) = C ⊓ orbitSubspace σ o := by
  rw [orbitCodeSlice, Submodule.map_comap_eq, range_orbitLift, inf_comm]

/-- If `C` is invariant under `permMat R σ * diagonal b`, then `orbitCodeSlice σ o C` is a simple
monomial code wrt `orbitWeights σ b o`. -/
theorem isMonomialCode_orbitCodeSlice {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Fin n → R) (o : CycleOrbit σ) {C : TauCeti.LinearCode R (Fin n)}
    (hC : C ∈ Module.End.invtSubmodule (Matrix.toLin' (permMat R σ * Matrix.diagonal b))) :
    IsMonomialCode (orbitWeights σ b o) (orbitCodeSlice σ o C) := by
  rw [isMonomialCode_iff]
  intro v hv
  rw [mem_orbitCodeSlice_iff] at hv ⊢
  have hcomm := congrArg (fun f : (Fin (orbitLen σ o) → R) →ₗ[R] (Fin n → R) ↦ f v)
    (toLin'_mul_orbitLift σ b o).symm
  dsimp only [LinearMap.comp_apply] at hcomm
  rw [hcomm]
  exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hC _ hv

/-- Direct-sum independence of `{orbitSubspace σ o | o : CycleOrbit σ}`. -/
theorem iSupIndep_orbitSubspace {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    iSupIndep (orbitSubspace (R := R) σ) := by
  rw [iSupIndep_def]
  intro o
  rw [disjoint_iff]
  ext v
  simp only [Submodule.mem_inf, mem_orbitSubspace_iff, Submodule.mem_bot]
  constructor
  · intro ⟨hvo, hvrest⟩
    ext x
    by_cases hx : x ∈ orbitFinset σ o
    · have hsupp : (⨆ (o' : CycleOrbit σ) (_ : o' ≠ o), orbitSubspace (R := R) σ o') ≤
          { carrier := {w | w x = 0}, zero_mem' := rfl,
            add_mem' := fun {a b} ha hb ↦ by simp_all,
            smul_mem' := fun r {a} ha ↦ by simp_all } := by
        refine iSup₂_le fun o' ho' w hw ↦ ?_
        apply hw x
        intro hmem
        exact ho' ((mem_orbitFinset_iff σ o' x).mp hmem ▸ (mem_orbitFinset_iff σ o x).mp hx)
      exact hsupp hvrest
    · exact hvo x hx
  · intro hv0
    subst hv0
    exact ⟨fun _ _ ↦ rfl, zero_mem _⟩

/-- Full-space decomposition `⊤ = ⨆ o : CycleOrbit σ, orbitSubspace σ o`. -/
theorem biSup_orbitSubspace_eq_top {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (⨆ o : CycleOrbit σ, orbitSubspace (R := R) σ o) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv_sum : v = ∑ o : CycleOrbit σ, orbitLift R σ o (fun k ↦ v (orbitEquiv σ ⟨o, k⟩)) := by
    ext x
    rw [Finset.sum_apply]
    let o₀ : CycleOrbit σ := orbitOf σ x
    rw [Finset.sum_eq_single o₀]
    · rcases p : (orbitEquiv σ).symm x with ⟨q, k⟩
      have hfst : q = o₀ := by
        dsimp only [o₀]
        rw [← orbitEquiv_symm_fst_eq σ x, p]
      subst hfst
      have hx : orbitEquiv σ ⟨o₀, k⟩ = x := by
        rw [← p, Equiv.apply_symm_apply]
      conv_rhs => rw [← hx, orbitLift_apply_orbitEquiv, hx]
    · intro o _ ho
      exact orbitLift_apply_of_not_mem σ o _ (by rw [mem_orbitFinset_iff]; exact Ne.symm ho)
    · intro hmem
      exact absurd (Finset.mem_univ o₀) hmem
  rw [hv_sum]
  refine Submodule.sum_mem _ fun o _ ↦ Submodule.mem_iSup_of_mem o ?_
  rw [← range_orbitLift]
  exact ⟨_, rfl⟩

/-- Characteristic polynomial of the cycle block `o` of `permMat R σ * diagonal b`. -/
noncomputable def orbitCharpoly {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Fin n → R) (o : CycleOrbit σ) : R[X] :=
  (X : R[X]) ^ orbitLen σ o - C (∏ x ∈ orbitFinset σ o, b x)

/-- Defining equation for `orbitCharpoly`. -/
theorem orbitCharpoly_def {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : Fin n → R) (o : CycleOrbit σ) :
    orbitCharpoly σ b o = (X : R[X]) ^ orbitLen σ o - C (∏ x ∈ orbitFinset σ o, b x) := by
  rfl

private lemma aeval_permMat_mul_diagonal_apply {F : Type*} [Field F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (b : Fin n → F) (p : F[X]) (v : Fin n → F) (q : CycleOrbit σ)
    (k : Fin (orbitLen σ q)) :
    aeval (Matrix.toLin' (permMat F σ * Matrix.diagonal b)) p v (orbitEquiv σ ⟨q, k⟩) =
      (aeval (simpleMonomialMatrix (orbitWeights σ b q)) p *ᵥ
        fun j ↦ v (orbitEquiv σ ⟨q, j⟩)) k := by
  let A : Matrix (Fin n) (Fin n) F := permMat F σ * Matrix.diagonal b
  let M : ∀ r : CycleOrbit σ, Matrix (Fin (orbitLen σ r)) (Fin (orbitLen σ r)) F :=
    fun r ↦ simpleMonomialMatrix (orbitWeights σ b r)
  have hreindex : Matrix.reindex (orbitEquiv σ).symm (orbitEquiv σ).symm A =
      Matrix.blockDiagonal' M :=
    reindex_permMat_mul_diagonal_eq_blockDiagonal' σ b
  have h1 : aeval (Matrix.toLin' A) p v = aeval A p *ᵥ v := by
    have hmap := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' :
      Matrix (Fin n) (Fin n) F ≃ₐ[F] Module.End F (Fin n → F)) A p
    exact congrArg (fun f : Module.End F (Fin n → F) ↦ f v) hmap
  have hmat : aeval (Matrix.blockDiagonal' M) p =
      Matrix.reindex (orbitEquiv σ).symm (orbitEquiv σ).symm (aeval A p) := by
    rw [← hreindex, ← Matrix.coe_reindexAlgEquiv (R := F), Polynomial.aeval_algHom_apply]
  have hmat' : Matrix.reindex (orbitEquiv σ) (orbitEquiv σ) (aeval (Matrix.blockDiagonal' M) p) =
      aeval A p := by
    rw [hmat]
    ext i j
    simp
  rw [h1, ← hmat', aeval_blockDiagonal', Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have hbij : ∑ j : Fin n,
      Matrix.reindex (orbitEquiv σ) (orbitEquiv σ)
        (Matrix.blockDiagonal' fun r ↦ aeval (M r) p) (orbitEquiv σ ⟨q, k⟩) j * v j =
      ∑ y : Σ r : CycleOrbit σ, Fin (orbitLen σ r),
        Matrix.blockDiagonal' (fun r ↦ aeval (M r) p) ⟨q, k⟩ y * v (orbitEquiv σ y) := by
    refine Fintype.sum_equiv (orbitEquiv σ).symm _ _ fun j ↦ ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, (orbitEquiv σ).symm_apply_apply,
      Equiv.apply_symm_apply]
  rw [hbij, Fintype.sum_sigma, Finset.sum_eq_single q]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro r _ hr
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hr), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ q) hmem

/-- Kernel of `aeval (toLin' A) (orbitCharpoly σ b o)` equals `orbitSubspace σ o` whenever
`orbitCharpoly σ b o` is pairwise coprime to the other orbit characteristic polynomials. -/
theorem ker_aeval_orbitCharpoly_eq_orbitSubspace {F : Type*} [Field F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (b : Fin n → F)
    (hcop : (Set.univ : Set (CycleOrbit σ)).Pairwise
      fun o₁ o₂ ↦ IsCoprime (orbitCharpoly σ b o₁) (orbitCharpoly σ b o₂))
    (o : CycleOrbit σ) :
    LinearMap.ker (aeval (Matrix.toLin' (permMat F σ * Matrix.diagonal b))
        (orbitCharpoly σ b o)) =
      orbitSubspace σ o := by
  let M : ∀ q : CycleOrbit σ, Matrix (Fin (orbitLen σ q)) (Fin (orbitLen σ q)) F :=
    fun q ↦ simpleMonomialMatrix (orbitWeights σ b q)
  have hM_ann : ∀ q : CycleOrbit σ, aeval (M q) (orbitCharpoly σ b q) = 0 := fun q ↦ by
    rw [orbitCharpoly_def, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      ← prod_orbitWeights σ b q, simpleMonomialMatrix_pow_self, sub_self]
  ext v
  rw [LinearMap.mem_ker, mem_orbitSubspace_iff]
  constructor
  · intro hv x hx
    rcases p : (orbitEquiv σ).symm x with ⟨q, k⟩
    have hq_ne : q ≠ o := by
      have hfst : q = orbitOf σ x := by rw [← orbitEquiv_symm_fst_eq σ x, p]
      subst hfst
      rw [ne_eq, ← mem_orbitFinset_iff σ o x]
      exact hx
    let w : Fin (orbitLen σ q) → F := fun j ↦ v (orbitEquiv σ ⟨q, j⟩)
    have hMw : aeval (M q) (orbitCharpoly σ b o) *ᵥ w = 0 := by
      ext j
      rw [← aeval_permMat_mul_diagonal_apply σ b (orbitCharpoly σ b o) v q j, hv, Pi.zero_apply,
        Pi.zero_apply]
    obtain ⟨u, t, hut⟩ := hcop (Set.mem_univ o) (Set.mem_univ q) hq_ne.symm
    have h1 : (1 : Matrix (Fin (orbitLen σ q)) (Fin (orbitLen σ q)) F) =
        aeval (M q) u * aeval (M q) (orbitCharpoly σ b o) := by
      have hev := congrArg (aeval (M q)) hut
      rw [map_add, map_mul, map_mul, map_one, hM_ann q, mul_zero, add_zero] at hev
      exact hev.symm
    have hw0 : w = 0 := by
      calc
        w = (1 : Matrix (Fin (orbitLen σ q)) (Fin (orbitLen σ q)) F) *ᵥ w :=
          (Matrix.one_mulVec w).symm
        _ = (aeval (M q) u * aeval (M q) (orbitCharpoly σ b o)) *ᵥ w := by rw [← h1]
        _ = aeval (M q) u *ᵥ (aeval (M q) (orbitCharpoly σ b o) *ᵥ w) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMw, Matrix.mulVec_zero]
    have hwk := congrFun hw0 k
    have hx_eq : orbitEquiv σ ⟨q, k⟩ = x := by rw [← p, Equiv.apply_symm_apply]
    simpa only [w, hx_eq, Pi.zero_apply] using hwk
  · intro hv
    ext x
    rcases p : (orbitEquiv σ).symm x with ⟨q, k⟩
    have hx_eq : orbitEquiv σ ⟨q, k⟩ = x := by rw [← p, Equiv.apply_symm_apply]
    rw [← hx_eq, aeval_permMat_mul_diagonal_apply, Pi.zero_apply]
    by_cases hqo : q = o
    · subst hqo
      rw [hM_ann q, Matrix.zero_mulVec, Pi.zero_apply]
    · have hw0 : (fun j ↦ v (orbitEquiv σ ⟨q, j⟩)) = 0 := by
        ext j
        apply hv
        rw [mem_orbitFinset_iff]
        have heq : orbitOf σ (orbitEquiv σ ⟨q, j⟩) = q := by
          rw [orbitEquiv_apply]
          exact (mem_orbitFinset_iff σ q _).mp (pow_orbitRep_mem_orbitFinset σ q j.1)
        rwa [heq]
      rw [hw0, Matrix.mulVec_zero, Pi.zero_apply]

private lemma restrict_aeval_coe_end {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : Module.End R M} {U : Submodule R M} (hU : ∀ x ∈ U, f x ∈ U) (p : R[X]) (u : U) :
    (aeval (f.restrict hU) p u : M) = aeval f p (u : M) := by
  induction p using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hq, hr]
  | monomial k c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Submodule.coe_smul_of_tower]
    congr 1
    clear c
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      exact congrArg f ih

/-- Orbit direct-sum decomposition of a generalized monomial code: if
`A = permMat F σ * diagonal b` has pairwise coprime cycle-block characteristic polynomials
`orbitCharpoly σ b o`, then every `A`-invariant monomial code `C` decomposes as the internal direct
sum `C = ⨆ o, (C ⊓ orbitSubspace σ o)`, where each summand is `A`-invariant and corresponds to
the simple monomial code `orbitCodeSlice σ o C`. -/
theorem monomialCodeFor_biSup_orbitSubspace_eq {F : Type*} [Field F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (b : Fin n → F)
    (hcop : (Set.univ : Set (CycleOrbit σ)).Pairwise
      fun o₁ o₂ ↦ IsCoprime (orbitCharpoly σ b o₁) (orbitCharpoly σ b o₂))
    {C : TauCeti.LinearCode F (Fin n)}
    (hC : IsMatrixMonomialCode (permMat F σ * Matrix.diagonal b) C) :
    iSupIndep (fun o : CycleOrbit σ ↦ C ⊓ orbitSubspace σ o) ∧
      (⨆ o : CycleOrbit σ, C ⊓ orbitSubspace σ o) = C ∧
      (∀ o : CycleOrbit σ,
        IsMatrixMonomialCode (permMat F σ * Matrix.diagonal b) (C ⊓ orbitSubspace σ o) ∧
          IsMonomialCode (orbitWeights σ b o) (orbitCodeSlice σ o C) ∧
          (orbitCodeSlice σ o C).map (orbitLift F σ o) = C ⊓ orbitSubspace σ o) := by
  let A : Matrix (Fin n) (Fin n) F := permMat F σ * Matrix.diagonal b
  have hA_mono : IsMonomialMatrix A := (isMatrixMonomialCode_iff.mp hC).1
  have hC_inv : C ∈ Module.End.invtSubmodule (Matrix.toLin' A) := (isMatrixMonomialCode_iff.mp hC).2
  have hC_sub : ∀ x ∈ C, Matrix.toLin' A x ∈ C :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (Matrix.toLin' A)).mp hC_inv
  let ΦC : Module.End F C := (Matrix.toLin' A).restrict hC_sub
  let P : F[X] := ∏ o : CycleOrbit σ, orbitCharpoly σ b o
  have hA_ann : aeval (Matrix.toLin' A) P = 0 := by
    refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
    rcases p : (orbitEquiv σ).symm x with ⟨q, k⟩
    have hx_eq : orbitEquiv σ ⟨q, k⟩ = x := by rw [← p, Equiv.apply_symm_apply]
    rw [← hx_eq, aeval_permMat_mul_diagonal_apply]
    have hdvd : orbitCharpoly σ b q ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ q)
    obtain ⟨r, hr⟩ := hdvd
    have hMq : aeval (simpleMonomialMatrix (orbitWeights σ b q)) (orbitCharpoly σ b q) = 0 := by
      rw [orbitCharpoly_def, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        ← prod_orbitWeights σ b q, simpleMonomialMatrix_pow_self, sub_self]
    rw [hr, map_mul, hMq, zero_mul, Matrix.zero_mulVec, Pi.zero_apply, LinearMap.zero_apply,
      Pi.zero_apply]
  have haeval_C : aeval ΦC P = 0 := by
    refine LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext ?_
    change (aeval ΦC P ⟨z, hz⟩ : Fin n → F) = (0 : Fin n → F)
    rw [restrict_aeval_coe_end hC_sub, hA_ann, LinearMap.zero_apply]
  have hker_top : LinearMap.ker (aeval ΦC P) = ⊤ := by rw [haeval_C, LinearMap.ker_zero]
  have hcop' : ((Finset.univ : Finset (CycleOrbit σ)) : Set (CycleOrbit σ)).Pairwise
      fun o₁ o₂ ↦ IsCoprime (orbitCharpoly σ b o₁) (orbitCharpoly σ b o₂) := by
    simpa using hcop
  have hdecomp := ΦC.ker_aeval_prod_eq_biSup_of_pairwise_isCoprime
    (Finset.univ : Finset (CycleOrbit σ)) (orbitCharpoly σ b) hcop'
  rw [show (∏ o ∈ (Finset.univ : Finset (CycleOrbit σ)), orbitCharpoly σ b o) = P from rfl,
    hker_top] at hdecomp
  have hsup : (⨆ o : CycleOrbit σ, C ⊓ orbitSubspace σ o) = C := by
    refine le_antisymm (iSup_le fun _ ↦ inf_le_left) fun z hz ↦ ?_
    have hz_mem : (⟨z, hz⟩ : C) ∈ ⨆ o ∈ (Finset.univ : Finset (CycleOrbit σ)),
        LinearMap.ker (aeval ΦC (orbitCharpoly σ b o)) := by
      rw [← hdecomp]; trivial
    have hmap :
        (⨆ o ∈ (Finset.univ : Finset (CycleOrbit σ)),
            LinearMap.ker (aeval ΦC (orbitCharpoly σ b o))).map C.subtype =
          ⨆ o : CycleOrbit σ, C ⊓ orbitSubspace σ o := by
      simp_rw [Submodule.map_iSup]
      refine iSup_congr fun o ↦ ?_
      rw [iSup_pos (Finset.mem_univ o)]
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
        Submodule.mem_inf]
      rw [← ker_aeval_orbitCharpoly_eq_orbitSubspace σ b hcop o, LinearMap.mem_ker]
      constructor
      · rintro ⟨w, hw, hw0, rfl⟩
        refine ⟨hw, ?_⟩
        have h0 := congrArg Subtype.val hw0
        rwa [restrict_aeval_coe_end hC_sub] at h0
      · rintro ⟨hxC, hx0⟩
        refine ⟨x, hxC, Subtype.ext ?_, rfl⟩
        change (aeval ΦC (orbitCharpoly σ b o) ⟨x, hxC⟩ : Fin n → F) = (0 : Fin n → F)
        rw [restrict_aeval_coe_end hC_sub, hx0]
    have hz_mapped : z ∈ (⨆ o ∈ (Finset.univ : Finset (CycleOrbit σ)),
        LinearMap.ker (aeval ΦC (orbitCharpoly σ b o))).map C.subtype :=
      ⟨⟨z, hz⟩, hz_mem, rfl⟩
    rwa [hmap] at hz_mapped
  refine ⟨(iSupIndep_orbitSubspace σ).mono fun _ ↦ inf_le_right, hsup, fun o ↦ ?_⟩
  refine ⟨isMatrixMonomialCode_iff.mpr ⟨hA_mono,
      Module.End.invtSubmodule.inf_mem hC_inv (orbitSubspace_mem_invtSubmodule σ b o)⟩,
    isMonomialCode_orbitCodeSlice σ b o hC_inv, map_orbitCodeSlice_eq_inf_orbitSubspace σ o C⟩

end OrbitSubspaceDecomposition

end Papers.arxiv_2304_00398
