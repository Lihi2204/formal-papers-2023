module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Zaare-Nahandi, "The image of the
   Veronese mapping is a determinantal variety; an elementary proof", arXiv:2309.11878 (v2),
   https://arxiv.org/abs/2309.11878v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Veronese.Embedding
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.LinearAlgebra.Projectivization.SegreVeronese
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Papers.arxiv_2309_11878.DeterminantalVariety

/-!
# Chartwise Algebraic Isomorphism, Scheme Bridge, Remark 1, and Witnesses

This module establishes the chartwise regular polynomial expressions for $\nu_d$ and $\varphi$ on
standard affine opens (showing $\mathbb{P}^n \cong W$ as an isomorphism of projective varieties),
bridges `veroneseDeterminantalIdeal` and `veroneseDeterminantalVariety` to `TauCeti.veronese` and
scheme-theoretic `AlgebraicGeometry.veroneseEmbedding`, formalizes Remark 1 (both the scheme-level
closed-image property of projective morphisms and the affine hyperbola $xy - 1 = 0$ counterexample),
and supplies general and $(n, d) = (2, 3)$ non-vacuity witnesses.

## Main declarations

- `ambientDimPredSuccEquiv`, `veroneseTargetChart`, `veroneseChartPoly`,
  `veroneseMap_mapsTo_veroneseChartOpen`, `affineChart_comp_veroneseMap_eq_eval`: chartwise
  monomial polynomial presentation of $\nu_d$.
- `veroneseLocalInverseProj_mapsTo_affineOpen`, `veroneseInverseChartPoly`,
  `affineChart_comp_veroneseInverse_eq_eval`, `pullbackVeronesePoly`: chartwise linear coordinate
  projection presentation of $\varphi_i$ and homogeneous pullback along $\nu_d$.
- `descToAscEquiv`, `veroneseTwoMinor_rename_mem_ker_veronesePolyHom`,
  `map_veroneseDeterminantalIdeal_le_ker_veronesePolyHom`,
  `map_descToAsc_veroneseDeterminantalVariety_eq_zeroLocus_veroneseRelation`,
  `isClosedMap_of_over_proper`, `isClosedMap_coordProjectiveSpace`,
  `isClosed_range_veroneseEmbedding`: bridges to `TauCeti.veronese` and scheme-theoretic
  closedness of projective morphisms.
- `affineHyperbola`, `isClosed_affineZariski_hyperbola`, `image_proj_affineHyperbola`,
  `not_isClosed_affineZariski_image_proj_hyperbola`, `affineHyperbola_witness_rat`: Remark 1
  affine hyperbola counterexample.
- `exists_nontrivial_mem_and_notMem_veroneseDeterminantalVariety`,
  `veroneseDeterminantalVariety_two_three_witness`: non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2309.11878v2`), Section 2, Theorem (`\nu_d` is
  an imbedding of `\mathbb{P}^n` onto `W`), Example (`n = 2, d = 3`), and Remark 1
  (lines 267–271).
-/

public section

open Finset MvPolynomial CategoryTheory AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2309_11878

universe u v

/-! ### Chartwise polynomial regularity and homogeneous pullback -/

section ChartRegularity

/-- Index isomorphism identifying `Fin ((veroneseAmbientDim n d - 1) + 1)` with
`Fin (veroneseAmbientDim n d)`. -/
def ambientDimPredSuccEquiv (n d : ℕ) :
    Fin ((veroneseAmbientDim n d - 1) + 1) ≃ Fin (veroneseAmbientDim n d) :=
  finCongr (Nat.sub_add_cancel (NeZero.pos (veroneseAmbientDim n d)))

/-- The standard affine chart on $\mathbb{P}^N$ where $z_{d e_i} \ne 0$, transported along
`ambientDimPredSuccEquiv n d`. -/
noncomputable def veroneseTargetChart (K : Type*) [Field K] (n d : ℕ) (i : Fin (n + 1)) :
    PartialEquiv (ℙ K (Fin (veroneseAmbientDim n d) → K))
      (Fin (veroneseAmbientDim n d - 1) → K) :=
  let e := LinearEquiv.funCongrLeft K K (ambientDimPredSuccEquiv n d)
  let eqP : ℙ K (Fin (veroneseAmbientDim n d) → K) ≃
      ℙ K (Fin ((veroneseAmbientDim n d - 1) + 1) → K) :=
    { toFun := Projectivization.map e.toLinearMap e.injective
      invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
      left_inv := fun P ↦ by
        induction P using Projectivization.ind with | h z hz =>
        rw [Projectivization.map_mk, Projectivization.map_mk]
        congr 1
      right_inv := fun P ↦ by
        induction P using Projectivization.ind with | h z hz =>
        rw [Projectivization.map_mk, Projectivization.map_mk]
        congr 1 }
  eqP.toPartialEquiv.trans
    (Projectivization.affineChart ((ambientDimPredSuccEquiv n d).symm (purePowerCoordIndex n d i)))

/-- The source of `veroneseTargetChart K n d i` is `affineOpen (purePowerCoordIndex n d i)`. -/
@[simp]
theorem veroneseTargetChart_source (K : Type*) [Field K] (n d : ℕ) (i : Fin (n + 1)) :
    (veroneseTargetChart K n d i).source =
      Projectivization.affineOpen (purePowerCoordIndex n d i) := by
  ext Q
  induction Q using Projectivization.ind with | h z hz =>
  simp [veroneseTargetChart, PartialEquiv.trans_source, Projectivization.map_mk,
    LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- Evaluation of `veroneseTargetChart` on homogeneous coordinates `[z]`. -/
@[simp]
theorem veroneseTargetChart_mk (K : Type*) [Field K] (n d : ℕ) (i : Fin (n + 1))
    (z : Fin (veroneseAmbientDim n d) → K) (hz : z ≠ 0)
    (k : Fin (veroneseAmbientDim n d - 1)) :
    veroneseTargetChart K n d i (Projectivization.mk K z hz) k =
      z (ambientDimPredSuccEquiv n d
          (((ambientDimPredSuccEquiv n d).symm (purePowerCoordIndex n d i)).succAbove k)) /
        z (purePowerCoordIndex n d i) := by
  simp [veroneseTargetChart, Projectivization.map_mk, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply]

/-- Evaluation of `(veroneseTargetChart K n d i).symm` on affine coordinates `y`. -/
theorem veroneseTargetChart_symm_apply (K : Type*) [Field K] (n d : ℕ) (i : Fin (n + 1))
    (y : Fin (veroneseAmbientDim n d - 1) → K) :
    let i₀ := (ambientDimPredSuccEquiv n d).symm (purePowerCoordIndex n d i)
    let v : Fin (veroneseAmbientDim n d) → K :=
      fun m ↦ (i₀.insertNth (α := fun _ ↦ K) 1 y) ((ambientDimPredSuccEquiv n d).symm m)
    (veroneseTargetChart K n d i).symm y = Projectivization.mk K v (fun hv ↦ by
      have hi₀ := congrFun hv (purePowerCoordIndex n d i)
      change i₀.insertNth (α := fun _ ↦ K) 1 y i₀ = 0 at hi₀
      simp at hi₀) := by
  change Projectivization.map
      (LinearEquiv.funCongrLeft K K (ambientDimPredSuccEquiv n d)).symm.toLinearMap
      (LinearEquiv.funCongrLeft K K (ambientDimPredSuccEquiv n d)).symm.injective
      ((Projectivization.affineChart
        ((ambientDimPredSuccEquiv n d).symm (purePowerCoordIndex n d i))).symm y) = _
  rw [Projectivization.affineChart_symm_apply, Projectivization.map_mk]
  rfl

/-- The polynomial in `n` affine coordinates giving the `k`-th coordinate of $\nu_d$ from the
$i$-th chart of $\mathbb{P}^n$ to the `purePowerCoordIndex n d i`-th chart of $\mathbb{P}^N$. -/
noncomputable def veroneseChartPoly (R : Type*) [CommRing R] (n d : ℕ) (i : Fin (n + 1))
    (k : Fin (veroneseAmbientDim n d - 1)) : MvPolynomial (Fin n) R :=
  let i₀ := (ambientDimPredSuccEquiv n d).symm (purePowerCoordIndex n d i)
  let α := veroneseDescExponent n d (ambientDimPredSuccEquiv n d (i₀.succAbove k))
  ∏ j : Fin n, MvPolynomial.X j ^ α (i.succAbove j)

/-- $\nu_d$ maps the $i$-th standard affine open of $\mathbb{P}^n$ into $W_i$. -/
theorem veroneseMap_mapsTo_veroneseChartOpen (K : Type*) [Field K] (n d : ℕ) [NeZero d]
    (i : Fin (n + 1)) :
    Set.MapsTo (veroneseMap K n d) (Projectivization.affineOpen i)
      (veroneseChartOpen K n d i) := by
  intro P hP
  rw [veroneseChartOpen_def]
  refine ⟨range_veroneseMap_subset_veroneseDeterminantalVariety K n d ⟨P, rfl⟩, ?_⟩
  induction P using Projectivization.ind with | h x hx =>
  rw [Projectivization.mk_mem_affineOpen_iff] at hP
  rw [veroneseMap_mk, Projectivization.mk_mem_affineOpen_iff, veroneseDescMonomials_apply,
    veroneseDescExponent_purePowerCoordIndex, Fintype.prod_pow_pi_single]
  exact pow_ne_zero d hP

/-- On the $i$-th standard affine chart of $\mathbb{P}^n$, every coordinate of $\nu_d$ is the
evaluation of the monomial polynomial `veroneseChartPoly K n d i k`. -/
theorem affineChart_comp_veroneseMap_eq_eval (K : Type*) [Field K] (n d : ℕ)
    (i : Fin (n + 1)) (z : Fin n → K) (k : Fin (veroneseAmbientDim n d - 1)) :
    veroneseTargetChart K n d i
        (veroneseMap K n d ((Projectivization.affineChart i).symm z)) k =
      eval z (veroneseChartPoly K n d i k) := by
  rw [Projectivization.affineChart_symm_apply, veroneseMap_mk, veroneseTargetChart_mk]
  have hden : veroneseDescMonomials d (i.insertNth 1 z) (purePowerCoordIndex n d i) = 1 := by
    rw [veroneseDescMonomials_apply, veroneseDescExponent_purePowerCoordIndex,
      Fintype.prod_pow_pi_single, Fin.insertNth_apply_same, one_pow]
  rw [hden, div_one, veroneseDescMonomials_apply, Fin.prod_univ_succAbove _ i,
    Fin.insertNth_apply_same, one_pow, one_mul]
  simp only [veroneseChartPoly, map_prod, map_pow, eval_X, Fin.insertNth_apply_succAbove]

/-- Each local inverse $\varphi_i$ maps the $z_{d e_i} \ne 0$ chart of $\mathbb{P}^N$ into the
$i$-th standard affine open of $\mathbb{P}^n$. -/
theorem veroneseLocalInverseProj_mapsTo_affineOpen (K : Type*) [Field K] (n d : ℕ) [NeZero d]
    (i : Fin (n + 1)) :
    Set.MapsTo (veroneseLocalInverseProj K n d i)
      (Projectivization.affineOpen (purePowerCoordIndex n d i))
      (Projectivization.affineOpen i) := by
  intro Q hQ
  induction Q using Projectivization.ind with | h z hz =>
  have hzi : z (purePowerCoordIndex n d i) ≠ 0 :=
    (Projectivization.mk_mem_affineOpen_iff (purePowerCoordIndex n d i) z hz).mp hQ
  rw [veroneseLocalInverseProj_mk_of_ne_zero K n d i z hz hzi,
    Projectivization.mk_mem_affineOpen_iff, veroneseColLinearMap_apply,
    veroneseMatrixIndex_purePowerCol]
  exact hzi

private lemma veroneseMatrixIndex_succAbove_ne_purePower (n d : ℕ) [NeZero d]
    (i : Fin (n + 1)) (j : Fin n) :
    veroneseMatrixIndex n d (i.succAbove j) (purePowerCol n d i) ≠ purePowerCoordIndex n d i := by
  intro h
  have h1 := congrFun (congrArg (veroneseDescExponent n d) h) i
  rw [veroneseDescExponent_veroneseMatrixIndex, veroneseEntryExponent_purePowerCol,
    veroneseDescExponent_purePowerCoordIndex, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same,
    Pi.single_eq_of_ne (Ne.symm (Fin.succAbove_ne i j)), add_zero] at h1
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  omega

private lemma exists_succAbove_eq_of_ne {m : ℕ} (i₀ m₀ : Fin (m + 1)) (h : m₀ ≠ i₀) :
    ∃ k : Fin m, i₀.succAbove k = m₀ := by
  rcases Fin.eq_self_or_eq_succAbove i₀ m₀ with rfl | ⟨k, rfl⟩
  · exact absurd rfl h
  · exact ⟨k, rfl⟩

private noncomputable def veroneseColChartCoordIndex (n d : ℕ) [NeZero d]
    (i : Fin (n + 1)) (j : Fin n) : Fin (veroneseAmbientDim n d - 1) :=
  let i₀ := (ambientDimPredSuccEquiv n d).symm (purePowerCoordIndex n d i)
  let m₀ := (ambientDimPredSuccEquiv n d).symm
    (veroneseMatrixIndex n d (i.succAbove j) (purePowerCol n d i))
  Classical.choose <| exists_succAbove_eq_of_ne i₀ m₀ fun h ↦
    veroneseMatrixIndex_succAbove_ne_purePower n d i j <| by
      have h' := congrArg (ambientDimPredSuccEquiv n d) h
      simpa [m₀, i₀] using h'

/-- The degree-$1$ coordinate polynomial giving the `j`-th affine coordinate of $\varphi_i$ on the
$z_{d e_i} \ne 0$ chart. -/
noncomputable def veroneseInverseChartPoly (R : Type*) [CommRing R] (n d : ℕ) [NeZero d]
    (i : Fin (n + 1)) (j : Fin n) : MvPolynomial (Fin (veroneseAmbientDim n d - 1)) R :=
  MvPolynomial.X (veroneseColChartCoordIndex n d i j)

/-- On the $z_{d e_i} \ne 0$ chart (and in particular on $W_i$), $\varphi_i$ is given in affine
coordinates by evaluating the degree-$1$ polynomial `veroneseInverseChartPoly`. -/
theorem affineChart_comp_veroneseInverse_eq_eval (K : Type*) [Field K] (n d : ℕ) [NeZero d]
    (i : Fin (n + 1)) (y : Fin (veroneseAmbientDim n d - 1) → K) (j : Fin n) :
    Projectivization.affineChart i
        (veroneseLocalInverseProj K n d i ((veroneseTargetChart K n d i).symm y)) j =
      eval y (veroneseInverseChartPoly K n d i j) := by
  let i₀ := (ambientDimPredSuccEquiv n d).symm (purePowerCoordIndex n d i)
  let v : Fin (veroneseAmbientDim n d) → K :=
    fun m ↦ (i₀.insertNth (α := fun _ ↦ K) 1 y) ((ambientDimPredSuccEquiv n d).symm m)
  have hv : v ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (purePowerCoordIndex n d i)
    change i₀.insertNth (α := fun _ ↦ K) 1 y i₀ = 0 at h1
    simp at h1
  have hvi : v (purePowerCoordIndex n d i) = 1 := by
    change i₀.insertNth (α := fun _ ↦ K) 1 y i₀ = 1
    simp
  rw [veroneseTargetChart_symm_apply,
    veroneseLocalInverseProj_mk_of_ne_zero K n d i v hv (by rw [hvi]; exact one_ne_zero),
    Projectivization.affineChart_mk]
  dsimp only
  rw [veroneseColLinearMap_apply, veroneseColLinearMap_apply,
    veroneseMatrixIndex_purePowerCol, hvi, div_one]
  dsimp only [v]
  let m₀ := (ambientDimPredSuccEquiv n d).symm
    (veroneseMatrixIndex n d (i.succAbove j) (purePowerCol n d i))
  have hm_ne : m₀ ≠ i₀ := fun h ↦ veroneseMatrixIndex_succAbove_ne_purePower n d i j <| by
    have h' := congrArg (ambientDimPredSuccEquiv n d) h
    simpa [m₀, i₀] using h'
  have hspec : i₀.succAbove (veroneseColChartCoordIndex n d i j) = m₀ :=
    Classical.choose_spec (exists_succAbove_eq_of_ne i₀ m₀ hm_ne)
  change (i₀.insertNth (α := fun _ ↦ K) 1 y) m₀ = eval y (veroneseInverseChartPoly K n d i j)
  rw [← hspec, Fin.insertNth_apply_succAbove]
  simp [veroneseInverseChartPoly]

/-- Pullback of a polynomial along `veroneseDescMonomials`. -/
noncomputable def pullbackVeronesePoly (R : Type*) [CommRing R] (n d : ℕ)
    (g : MvPolynomial (Fin (veroneseAmbientDim n d)) R) : MvPolynomial (Fin (n + 1)) R :=
  aeval (veroneseDescMonomials d MvPolynomial.X) g

/-- Pulling back a homogeneous polynomial of degree `m` along `veroneseDescMonomials` produces a
homogeneous polynomial of degree `d * m`. -/
theorem isHomogeneous_pullbackVeronesePoly {R : Type*} [CommRing R] {n d m : ℕ}
    {g : MvPolynomial (Fin (veroneseAmbientDim n d)) R} (hg : g.IsHomogeneous m) :
    (pullbackVeronesePoly R n d g).IsHomogeneous (d * m) := by
  refine hg.aeval _ fun k ↦ ?_
  rw [veroneseDescMonomials_apply]
  convert MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun r ↦ MvPolynomial.X (R := R) r ^ veroneseDescExponent n d k r)
    (veroneseDescExponent n d k) (fun r _ ↦ MvPolynomial.isHomogeneous_X_pow r _)
  exact (sum_veroneseDescExponent d k).symm

/-- Evaluation identity for `pullbackVeronesePoly`. -/
@[simp]
theorem eval_pullbackVeronesePoly {R : Type*} [CommRing R] (n d : ℕ)
    (g : MvPolynomial (Fin (veroneseAmbientDim n d)) R) (x : Fin (n + 1) → R) :
    eval x (pullbackVeronesePoly R n d g) = eval (veroneseDescMonomials d x) g := by
  have hring : (eval x).comp (aeval (R := R) (veroneseDescMonomials d MvPolynomial.X)).toRingHom =
      eval (veroneseDescMonomials d x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro k; simp [veroneseDescMonomials_apply]
  exact RingHom.congr_fun hring g

end ChartRegularity

/-! ### Canonical bridges to `TauCeti` and scheme-theoretic `veroneseEmbedding` -/

section CanonicalBridges

/-- Reindexing bijection sending decreasing lexicographic Veronese indices (`veroneseDescExponent`)
to ascending `TauCeti` Veronese indices (`TauCeti.veroneseExponent`). -/
noncomputable def descToAscEquiv (n d : ℕ) :
    Fin (veroneseAmbientDim n d) ≃ Fin (TauCeti.veroneseDim (n + 1) d) :=
  (veroneseDescExponentEquiv n d).trans (TauCeti.veroneseExponentEquiv (n + 1) d).symm

/-- `descToAscEquiv n d` preserves exponent vectors. -/
@[simp]
theorem veroneseExponent_descToAscEquiv (n d : ℕ) (k : Fin (veroneseAmbientDim n d)) :
    TauCeti.veroneseExponent (n + 1) d (descToAscEquiv n d k) = veroneseDescExponent n d k := by
  conv_rhs =>
    rw [← (veroneseDescExponentEquiv n d).symm_apply_apply k,
      veroneseDescExponent_veroneseDescExponentEquiv_symm]
  simp [descToAscEquiv]

/-- `descToAscEquiv n d` equals `Fin.rev` after `finCongr`. -/
theorem descToAscEquiv_apply (n d : ℕ) (k : Fin (veroneseAmbientDim n d)) :
    descToAscEquiv n d k = Fin.rev (finCongr (veroneseAmbientDim_def n d) k) := by
  apply TauCeti.veroneseExponent_injective d
  rw [veroneseExponent_descToAscEquiv, veroneseDescExponent_def]
  rfl

/-- Every $2$-minor of the coordinate matrix $M$, reindexed via `descToAscEquiv`, lies in the kernel
of `AlgebraicGeometry.veronesePolyHom R n d`. -/
theorem veroneseTwoMinor_rename_mem_ker_veronesePolyHom (R : Type*) [CommRing R] (n d : ℕ)
    [NeZero d] (row : Fin 2 → Fin (n + 1)) (col : Fin 2 → Fin (veroneseCatalecticantCols n d)) :
    MvPolynomial.rename (descToAscEquiv n d) (veroneseTwoMinor R n d row col) ∈
      RingHom.ker (AlgebraicGeometry.veronesePolyHom R n d).toRingHom := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
    MvPolynomial.gradedAlgebra
  rw [RingHom.mem_ker, veroneseTwoMinor_eq, map_sub, map_mul, map_mul,
    MvPolynomial.rename_X, MvPolynomial.rename_X, MvPolynomial.rename_X, MvPolynomial.rename_X]
  apply Subtype.ext
  change ((AlgebraicGeometry.veronesePolyHom R n d
    (MvPolynomial.X (descToAscEquiv n d (veroneseMatrixIndex n d (row 0) (col 0))) *
      MvPolynomial.X (descToAscEquiv n d (veroneseMatrixIndex n d (row 1) (col 1))) -
    MvPolynomial.X (descToAscEquiv n d (veroneseMatrixIndex n d (row 0) (col 1))) *
      MvPolynomial.X (descToAscEquiv n d (veroneseMatrixIndex n d (row 1) (col 0)))) :
    AlgebraicGeometry.veroneseSubalgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d) :
      MvPolynomial (Fin (n + 1)) R) = 0
  rw [map_sub, Subalgebra.coe_sub, map_mul, map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul,
    AlgebraicGeometry.coe_veronesePolyHom_X, AlgebraicGeometry.coe_veronesePolyHom_X,
    AlgebraicGeometry.coe_veronesePolyHom_X, AlgebraicGeometry.coe_veronesePolyHom_X,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [← pow_add, veroneseExponent_descToAscEquiv, veroneseDescExponent_veroneseMatrixIndex,
    veroneseEntryExponent_def, Pi.add_apply]
  rw [sub_eq_zero]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  congr 1
  ring

/-- The reindexed determinantal ideal $I_2(M)$ is contained in the defining ideal
`RingHom.ker (AlgebraicGeometry.veronesePolyHom R n d).toRingHom`. -/
theorem map_veroneseDeterminantalIdeal_le_ker_veronesePolyHom (R : Type*) [CommRing R] (n d : ℕ)
    [NeZero d] :
    Ideal.map (MvPolynomial.rename (descToAscEquiv n d)).toRingHom
        (veroneseDeterminantalIdeal R n d) ≤
      RingHom.ker (AlgebraicGeometry.veronesePolyHom R n d).toRingHom := by
  rw [veroneseDeterminantalIdeal_def, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  exact veroneseTwoMinor_rename_mem_ker_veronesePolyHom R n d p.1 p.2

/-- Reindexing $W = \mathbb{V}(I_2(M))$ via `descToAscEquiv` recovers
`Projectivization.zeroLocus (TauCeti.veroneseRelation K (n + 1) d)`. -/
theorem map_descToAsc_veroneseDeterminantalVariety_eq_zeroLocus_veroneseRelation
    (K : Type*) [Field K] (n d : ℕ) [NeZero d] :
    let e := LinearEquiv.funCongrLeft K K (descToAscEquiv n d).symm
    Projectivization.map e.toLinearMap e.injective '' veroneseDeterminantalVariety K n d =
      Projectivization.zeroLocus (TauCeti.veroneseRelation K (n + 1) d) := by
  intro e
  rw [← range_veroneseMap_eq_veroneseDeterminantalVariety K n d,
    ← Projectivization.range_veronese_eq_zeroLocus (N := n + 1) (K := K) (NeZero.ne d),
    ← Set.range_comp]
  congr 1
  ext P
  induction P using Projectivization.ind with | h x hx =>
  rw [Function.comp_apply, veroneseMap_mk, Projectivization.map_mk, Projectivization.veronese_mk]
  congr 1
  funext k
  change veroneseDescMonomials d x ((descToAscEquiv n d).symm k) =
    TauCeti.veroneseMonomials d x k
  rw [veroneseDescMonomials_apply, TauCeti.veroneseMonomials_apply,
    ← veroneseExponent_descToAscEquiv n d ((descToAscEquiv n d).symm k),
    (descToAscEquiv n d).apply_symm_apply]

/-- **Fundamental Theorem of Elimination Theory (scheme-level proper cancellation, Remark 1)**: any
morphism `f : X ⟶ Y` over `Spec (.of K)` from a universally closed scheme `X` to a separated scheme
`Y` is universally closed and hence a topologically closed map (`IsClosedMap f`). -/
theorem isClosedMap_of_over_proper {K : Type u} [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [f.IsOver (Spec (.of K))]
    [UniversallyClosed (X ↘ Spec (.of K))] [IsSeparated (Y ↘ Spec (.of K))] :
    IsClosedMap f := by
  have huc : UniversallyClosed (f ≫ (Y ↘ Spec (.of K))) := by
    rw [(Scheme.Hom.isOver_iff (Spec (.of K))).mp inferInstance]
    infer_instance
  let _ : UniversallyClosed f := UniversallyClosed.of_comp_of_isSeparated f (Y ↘ Spec (.of K))
  exact f.isClosedMap

/-- Any morphism between finite-dimensional projective spaces over `Spec (.of K)` is a closed
map. -/
theorem isClosedMap_coordProjectiveSpace {K : Type (max u v)} [Field K] {ι κ : Type v}
    [Finite ι] [Finite κ]
    (f : coordProjectiveSpace K ι ⟶ coordProjectiveSpace K κ)
    [f.IsOver (Spec (.of K))] :
    IsClosedMap f := by
  let _ : IsProper (coordProjectiveSpace K ι ↘ Spec (.of K)) := by
    rw [over_coordProjectiveSpace]
    infer_instance
  let _ : IsProper (coordProjectiveSpace K κ ↘ Spec (.of K)) := by
    rw [over_coordProjectiveSpace]
    infer_instance
  exact isClosedMap_of_over_proper (K := K) f

/-- The scheme-theoretic Veronese embedding `AlgebraicGeometry.veroneseEmbedding R n d` is a
closed map with closed image. -/
theorem isClosed_range_veroneseEmbedding (R : Type u) [CommRing R] (n d : ℕ) [NeZero d] :
    IsClosed (Set.range (AlgebraicGeometry.veroneseEmbedding R n d)) :=
  (AlgebraicGeometry.veroneseEmbedding R n d).isClosedMap.isClosed_range

end CanonicalBridges

/-! ### Remark 1: Non-closed projection of the affine hyperbola $xy - 1 = 0$ -/

section Remark1Hyperbola

/-- The affine hyperbola $\{(x, y) \in \mathbb{A}^2_K \mid xy - 1 = 0\}$. -/
def affineHyperbola (K : Type*) [Field K] : Set (Fin 2 → K) :=
  {p | p 0 * p 1 - 1 = 0}

/-- The hyperbola $xy - 1 = 0$ is closed in the affine Zariski topology on $\mathbb{A}^2_K$. -/
theorem isClosed_affineZariski_hyperbola (K : Type*) [Field K] :
    @IsClosed (Fin 2 → K) (affineZariskiTopology K (Fin 2)) (affineHyperbola K) := by
  have hzero :
      MvPolynomial.zeroLocus K
          (Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 - 1} : Set (MvPolynomial (Fin 2) K))) =
        affineHyperbola K := by
    rw [MvPolynomial.zeroLocus_span]
    ext p
    simp [affineHyperbola]
  rw [← hzero]
  exact isClosed_affineZariski_zeroLocus _

/-- The image of the hyperbola $xy - 1 = 0$ under projection to the $x$-coordinate is
$\{x \in \mathbb{A}^1_K \mid x \ne 0\}$. -/
theorem image_proj_affineHyperbola (K : Type*) [Field K] :
    (fun p : Fin 2 → K ↦ fun _ : Fin 1 ↦ p 0) '' affineHyperbola K =
      {q : Fin 1 → K | q 0 ≠ 0} := by
  ext q
  simp only [Set.mem_image, affineHyperbola, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩ hx0
    dsimp only at hx0
    rw [hx0, zero_mul, zero_sub] at hp
    exact one_ne_zero (neg_eq_zero.mp hp)
  · intro hq0
    refine ⟨![q 0, (q 0)⁻¹], ?_, ?_⟩
    · simp [mul_inv_cancel₀ hq0]
    · ext r
      fin_cases r
      rfl

/-- **Remark 1**: Over any infinite field $K$, the projection of the closed hyperbola $xy - 1 = 0$
onto its $x$-coordinate is not closed in the affine Zariski topology on $\mathbb{A}^1_K$. -/
theorem not_isClosed_affineZariski_image_proj_hyperbola (K : Type*) [Field K] [Infinite K] :
    ¬ @IsClosed (Fin 1 → K) (affineZariskiTopology K (Fin 1))
        ((fun p : Fin 2 → K ↦ fun _ : Fin 1 ↦ p 0) '' affineHyperbola K) := by
  rw [image_proj_affineHyperbola]
  intro hclosed
  obtain ⟨I, hI⟩ := isClosed_affineZariski_iff.mp hclosed
  have hzero_notMem : (0 : Fin 1 → K) ∉ MvPolynomial.zeroLocus K I := by
    rw [hI]
    simp
  rw [MvPolynomial.mem_zeroLocus_iff] at hzero_notMem
  push Not at hzero_notMem
  obtain ⟨f, hfI, hf0⟩ := hzero_notMem
  have hvan : MvPolynomial.X (0 : Fin 1) * f ∈
      MvPolynomial.vanishingIdeal K (Set.univ : Set (Fin 1 → K)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro q _
    rw [aeval_eq_eval, map_mul, eval_X]
    by_cases hq0 : q 0 = 0
    · simp [hq0]
    · have hqI : q ∈ MvPolynomial.zeroLocus K I := hI.symm ▸ hq0
      rw [← aeval_eq_eval, MvPolynomial.mem_zeroLocus_iff.mp hqI f hfI, mul_zero]
  rw [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot, mul_eq_zero] at hvan
  have hf_eq : f = 0 := hvan.resolve_left (MvPolynomial.X_ne_zero (0 : Fin 1))
  rw [hf_eq, map_zero] at hf0
  exact hf0 rfl

/-- Concrete rational witness for Remark 1: the hyperbola $xy - 1 = 0$ over $\mathbb{Q}$ is
Zariski-closed in $\mathbb{A}^2_\mathbb{Q}$, while its $x$-projection is not closed in
$\mathbb{A}^1_\mathbb{Q}$. -/
theorem affineHyperbola_witness_rat :
    @IsClosed (Fin 2 → ℚ) (affineZariskiTopology ℚ (Fin 2)) (affineHyperbola ℚ) ∧
    ¬ @IsClosed (Fin 1 → ℚ) (affineZariskiTopology ℚ (Fin 1))
        ((fun p : Fin 2 → ℚ ↦ fun _ : Fin 1 ↦ p 0) '' affineHyperbola ℚ) :=
  ⟨isClosed_affineZariski_hyperbola ℚ, not_isClosed_affineZariski_image_proj_hyperbola ℚ⟩

end Remark1Hyperbola

/-! ### Non-vacuity witnesses -/

section NonVacuity

/-- For all $n \ge 1$, $d \ge 2$, and any field $K$, the projective space $\mathbb{P}^N$ is
nontrivial and $W = \mathbb{V}(I_2(M))$ is a nonempty proper subset of $\mathbb{P}^N$. -/
theorem exists_nontrivial_mem_and_notMem_veroneseDeterminantalVariety
    (K : Type*) [Field K] {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) :
    have : NeZero d := ⟨by omega⟩
    ∃ Q_in Q_out : ℙ K (Fin (veroneseAmbientDim n d) → K),
      Nontrivial (ℙ K (Fin (veroneseAmbientDim n d) → K)) ∧
      Q_in ∈ veroneseDeterminantalVariety K n d ∧
      Q_out ∉ veroneseDeterminantalVariety K n d := by
  have : NeZero d := ⟨by omega⟩
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  have hidx_ne : purePowerCoordIndex n d i0 ≠ purePowerCoordIndex n d i1 := fun h ↦ by
    have h1 := congrFun (congrArg (veroneseDescExponent n d) h) i0
    rw [veroneseDescExponent_purePowerCoordIndex, veroneseDescExponent_purePowerCoordIndex,
      Pi.single_eq_same, Pi.single_eq_of_ne hi01] at h1
    omega
  let _ : Nontrivial (Fin (veroneseAmbientDim n d)) :=
    ⟨⟨purePowerCoordIndex n d i0, purePowerCoordIndex n d i1, hidx_ne⟩⟩
  let Q_in := veroneseMap K n d (Projectivization.mk K (fun _ ↦ (1 : K))
    (Function.ne_iff.mpr ⟨i0, one_ne_zero⟩))
  let z_out : Fin (veroneseAmbientDim n d) → K :=
    Pi.single (purePowerCoordIndex n d i0) 1 + Pi.single (purePowerCoordIndex n d i1) 1
  have hz_out : z_out ≠ 0 := Function.ne_iff.mpr ⟨purePowerCoordIndex n d i0, by
    simp [z_out, Pi.single_eq_same, Pi.single_eq_of_ne hidx_ne]⟩
  let Q_out := Projectivization.mk K z_out hz_out
  refine ⟨Q_in, Q_out, inferInstance,
    range_veroneseMap_subset_veroneseDeterminantalVariety K n d ⟨_, rfl⟩, fun hmem ↦ ?_⟩
  rw [mk_mem_veroneseDeterminantalVariety_iff] at hmem
  have hm := hmem i0 i1 (purePowerCol n d i0) (purePowerCol n d i1)
  have h01 : veroneseMatrixIndex n d i0 (purePowerCol n d i1) ≠ purePowerCoordIndex n d i0 :=
    fun h ↦ by
      have h' := congrFun (congrArg (veroneseDescExponent n d) h) i0
      rw [veroneseDescExponent_veroneseMatrixIndex, veroneseEntryExponent_purePowerCol,
        veroneseDescExponent_purePowerCoordIndex, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_same, Pi.single_eq_of_ne hi01, zero_add] at h'
      omega
  have h01' : veroneseMatrixIndex n d i0 (purePowerCol n d i1) ≠ purePowerCoordIndex n d i1 :=
    fun h ↦ by
      have h' := congrFun (congrArg (veroneseDescExponent n d) h) i0
      rw [veroneseDescExponent_veroneseMatrixIndex, veroneseEntryExponent_purePowerCol,
        veroneseDescExponent_purePowerCoordIndex, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hi01, Pi.single_eq_of_ne hi01] at h'
      omega
  have h10 : veroneseMatrixIndex n d i1 (purePowerCol n d i0) ≠ purePowerCoordIndex n d i0 :=
    fun h ↦ by
      have h' := congrFun (congrArg (veroneseDescExponent n d) h) i1
      rw [veroneseDescExponent_veroneseMatrixIndex, veroneseEntryExponent_purePowerCol,
        veroneseDescExponent_purePowerCoordIndex, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm hi01), Pi.single_eq_of_ne (Ne.symm hi01)] at h'
      omega
  have h10' : veroneseMatrixIndex n d i1 (purePowerCol n d i0) ≠ purePowerCoordIndex n d i1 :=
    fun h ↦ by
      have h' := congrFun (congrArg (veroneseDescExponent n d) h) i1
      rw [veroneseDescExponent_veroneseMatrixIndex, veroneseEntryExponent_purePowerCol,
        veroneseDescExponent_purePowerCoordIndex, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hi01), zero_add] at h'
      omega
  rw [veroneseMatrixIndex_purePowerCol, veroneseMatrixIndex_purePowerCol] at hm
  have hz0 : z_out (purePowerCoordIndex n d i0) = 1 := by
    simp [z_out, Pi.single_eq_same, Pi.single_eq_of_ne hidx_ne]
  have hz1 : z_out (purePowerCoordIndex n d i1) = 1 := by
    simp [z_out, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hidx_ne)]
  have hz01 : z_out (veroneseMatrixIndex n d i0 (purePowerCol n d i1)) = 0 := by
    simp [z_out, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01']
  have hz10 : z_out (veroneseMatrixIndex n d i1 (purePowerCol n d i0)) = 0 := by
    simp [z_out, Pi.single_eq_of_ne h10, Pi.single_eq_of_ne h10']
  rw [hz0, hz1, hz01, hz10] at hm
  norm_num at hm

/-- Concrete rational witness for $(n, d) = (2, 3)$ ($\nu_3 : \mathbb{P}^2_\mathbb{Q} \to
\mathbb{P}^9_\mathbb{Q}$). -/
theorem veroneseDeterminantalVariety_two_three_witness :
    ∃ Q_in Q_out : ℙ ℚ (Fin (veroneseAmbientDim 2 3) → ℚ),
      Nontrivial (ℙ ℚ (Fin (veroneseAmbientDim 2 3) → ℚ)) ∧
      Q_in ∈ veroneseDeterminantalVariety ℚ 2 3 ∧
      Q_out ∉ veroneseDeterminantalVariety ℚ 2 3 :=
  exists_nontrivial_mem_and_notMem_veroneseDeterminantalVariety ℚ (by omega) (by omega)

end NonVacuity

end Papers.arxiv_2309_11878
