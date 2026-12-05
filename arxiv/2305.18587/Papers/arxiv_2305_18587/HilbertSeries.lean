module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farrokhi Derakhshandeh Ghouchan,
   Ali Akbar Yazdan Pour, "Gr\"obner basis and Krull dimension of Lov\'asz-Saks-Sherijver ideal
   associated to a tree", arXiv:2305.18587, https://arxiv.org/abs/2305.18587. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.HilbertSeries
public import Papers.arxiv_2305_18587.AscendingGroebner
public import Papers.arxiv_2305_18587.InitialComplex

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Hilbert Series and Krull Dimension of LSS Ideals of Trees

Formalization of the Hilbert-series identities, regular-sequence multiplication formula,
Stanley–Reisner reduction, combinatorial Krull dimension, field-independence, and labeling
invariance of the face numbers of `treeInitialComplex` from Section 3 of `arXiv:2305.18587v1`,
all proved under standard Lean axioms.

## Main declarations

- `hilbertSeries_isSquarefreeMonomialIdeal`: Stanley–Reisner Hilbert-series formula for a
  squarefree monomial ideal in terms of the `f`-vector of its Stanley–Reisner complex.
- `hilbertSeries_quotient_eq_colon_add_sup`: exact colon-ideal Hilbert-series recurrence.
- `hilbertSeries_quotient_sup_regular`: Hilbert series modulo a homogeneous weakly regular
  sequence in a standard graded algebra with finite-dimensional degree-`1` piece.
- `hilbertSeries_lssTwoIdeal_eq_stanleyReisner`, `treeInitialComplex_ne_bot`,
  `hilbertSeries_lssTwoIdeal`, `hilbertSeries_lssTwoIdeal_sum_faces`,
  `hilbertSeries_lssTwoIdeal_indep_field`, `ringKrullDim_lssTwoIdeal_eq_sup_card`:
  Proposition 3.2 (`main.tex:579–584`) and field-independence of the Hilbert series of
  `S / L_T^K(2)`.
- `finrank_quotientPiece_lssTwoIdeal_congr`, `hilbertSeries_lssTwoIdeal_congr`,
  `ringKrullDim_lssTwoIdeal_congr`: invariance of graded piece dimensions, Hilbert series, and
  Krull dimension under graph isomorphisms.
- `hilbertSeries_lssTwoIdeal_mul_one_sub_X_pow`, `faceCount_treeInitialComplex_eq_of_iso`,
  `faceCount_treeInitialComplex_indep_labeling`: Remark 2 (`main.tex:626–632`, repaired to
  exponent `d = dim Δ + 1 = facesFinset.sup Finset.card`) and invariance of the face counts of
  `treeInitialComplex` under graph isomorphism and choice of ascending labeling.
-/

public section

namespace Papers.arxiv_2305_18587

/-! ### 1. General Graded and Stanley–Reisner Hilbert Series Identities -/

section GradedAndStanleyReisner

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Stanley–Reisner Hilbert-series expansion for any squarefree monomial ideal `J` in a finite
polynomial ring `K[σ]`. -/
theorem hilbertSeries_isSquarefreeMonomialIdeal
    {σ K : Type*} [Field K] [Fintype σ]
    {J : Ideal (MvPolynomial σ K)} (hJ : MvPolynomial.IsSquarefreeMonomialIdeal J) :
    let Δ := (MvPolynomial.stanleyReisnerComplex J).ofSetLowerSet
    let d := Δ.facesFinset.sup Finset.card
    GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) J) =
      ∑ i ∈ Finset.range (d + 1),
        (Δ.faceCount i : PowerSeries ℤ) *
          (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ i := by
  intro Δ d
  have hsr : MvPolynomial.stanleyReisnerIdeal K Δ.toSetLowerSet = J := by
    dsimp only [Δ]
    rw [MvPolynomial.toSetLowerSet_ofSetLowerSet_stanleyReisnerComplex]
    exact MvPolynomial.isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hJ
  rw [← hsr]
  exact MvPolynomial.hilbertSeries_stanleyReisnerRing_of_card_le K Δ
    fun τ hτ ↦ Finset.le_sup (LowerSet.mem_facesFinset.mpr hτ)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Exact colon-ideal Hilbert-series recurrence for a homogeneous ideal `I` of a finite-variable
polynomial ring `K[σ]` and a homogeneous element `u` of degree `d`:
`Hilb(K[σ] / I, t) = t^d * Hilb(K[σ] / (I : u), t) + Hilb(K[σ] / (I + (u)), t)`. -/
theorem hilbertSeries_quotient_eq_colon_add_sup
    {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K))
    {u : MvPolynomial σ K} {d : ℕ} (hu : u.IsHomogeneous d) :
    GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K) I) =
      PowerSeries.X ^ d *
          GradedAlgebra.hilbertSeries K
            (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K)
              (I.colon (Ideal.span {u}))) +
        GradedAlgebra.hilbertSeries K
          (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule σ K)
            (I ⊔ Ideal.span {u})) := by
  have hcolon : I.colon (Ideal.span {u}) = I.colon ({u} : Set (MvPolynomial σ K)) := by
    ext x
    rw [Ideal.mem_colon_span_singleton, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  rw [hcolon]
  exact MvPolynomial.hilbertSeries_quotient_eq_X_pow_mul_colon_add_sup hI hu

private lemma finite_grade_of_isStandardGraded
    {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (hstd : GradedAlgebra.IsStandardGraded K 𝒜) [Module.Finite K (𝒜 1)] (n : ℕ) :
    Module.Finite K (𝒜 n) := by
  induction n with
  | zero =>
    let f : K →ₗ[K] 𝒜 0 :=
      { toFun := fun c ↦ ⟨algebraMap K R c, by
          simpa [Algebra.smul_def] using (𝒜 0).smul_mem c SetLike.GradedOne.one_mem⟩
        map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
        map_smul' := fun c a ↦ Subtype.ext (by simp [Algebra.smul_def]) }
    exact Module.Finite.of_surjective f fun ⟨x, hx⟩ ↦
      let ⟨c, hc⟩ := Algebra.mem_bot.mp (hstd.1 x hx)
      ⟨c, Subtype.ext hc⟩
  | succ n ih =>
    rw [hstd.grade_succ_eq_mul n]
    rw [Module.Finite.iff_fg] at ih ⊢
    have h1 : (𝒜 1).FG := Module.Finite.iff_fg.mp inferInstance
    exact Submodule.FG.mul h1 ih

/-- Hilbert series of a quotient by a homogeneous weakly regular sequence modulo a homogeneous
ideal `I` in a standard graded `K`-algebra with finite-dimensional degree-`1` piece. -/
theorem hilbertSeries_quotient_sup_regular
    {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (hstd : GradedAlgebra.IsStandardGraded K 𝒜) [Module.Finite K (𝒜 1)]
    {I : Ideal R} (hI : I.IsHomogeneous 𝒜) (fs : List (R × ℕ))
    (hhom : ∀ p ∈ fs, p.1 ∈ 𝒜 p.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (R ⧸ I)
      (fs.map fun p ↦ Ideal.Quotient.mk I p.1)) :
    GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ Ideal.ofList (fs.map Prod.fst))) =
      GradedAlgebra.hilbertSeries K (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) *
        (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod := by
  have : ∀ n, Module.Finite K (𝒜 n) := finite_grade_of_isStandardGraded 𝒜 hstd
  exact GradedAlgebra.hilbertSeries_quotientPiece_sup_ofList_of_isWeaklyRegular
    𝒜 hI fs hhom hreg

end GradedAndStanleyReisner

/-! ### 2. Graph Isomorphism Invariance for LSS Ideals -/

section GraphIsoCongr

private lemma renameEquiv_sumCongr_lssTwoGen {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (K : Type*) [CommRing K] (e : G₁ ≃g G₂) (u v : V₁) :
    MvPolynomial.renameEquiv K (Equiv.sumCongr e.toEquiv e.toEquiv) (lssTwoGen u v) =
      lssTwoGen (e u) (e v) := by
  simp [lssTwoGen_def, xVar_apply, yVar_apply]

private lemma map_lssTwoIdeal_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (K : Type*) [CommRing K] (e : G₁ ≃g G₂) :
    lssTwoIdeal G₂ K =
      Ideal.map
        ((MvPolynomial.renameEquiv K (Equiv.sumCongr e.toEquiv e.toEquiv)).toRingEquiv :
          MvPolynomial (V₁ ⊕ V₁) K →+* MvPolynomial (V₂ ⊕ V₂) K)
        (lssTwoIdeal G₁ K) := by
  symm
  rw [lssTwoIdeal_def, Ideal.map_span, lssTwoIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv]
  constructor
  · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
    exact ⟨e u, e v, e.map_rel_iff.mpr huv, renameEquiv_sumCongr_lssTwoGen K e u v⟩
  · rintro ⟨u', v', huv', rfl⟩
    refine ⟨lssTwoGen (e.symm u') (e.symm v'), ⟨e.symm u', e.symm v',
      e.symm.map_rel_iff.mpr huv', rfl⟩, ?_⟩
    rw [renameEquiv_sumCongr_lssTwoGen]
    simp

private noncomputable def quotientLssTwoIdealAlgEquiv {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (K : Type*) [CommRing K] (e : G₁ ≃g G₂) :
    (MvPolynomial (V₁ ⊕ V₁) K ⧸ lssTwoIdeal G₁ K) ≃ₐ[K]
      (MvPolynomial (V₂ ⊕ V₂) K ⧸ lssTwoIdeal G₂ K) :=
  { toRingEquiv := Ideal.quotientEquiv (lssTwoIdeal G₁ K) (lssTwoIdeal G₂ K)
      (MvPolynomial.renameEquiv K (Equiv.sumCongr e.toEquiv e.toEquiv)).toRingEquiv
      (map_lssTwoIdeal_congr K e)
    commutes' := fun c ↦ by
      change Ideal.quotientEquiv (lssTwoIdeal G₁ K) (lssTwoIdeal G₂ K)
          (MvPolynomial.renameEquiv K (Equiv.sumCongr e.toEquiv e.toEquiv)).toRingEquiv
          (map_lssTwoIdeal_congr K e)
          (Ideal.Quotient.mk (lssTwoIdeal G₁ K) (algebraMap K _ c)) =
        Ideal.Quotient.mk (lssTwoIdeal G₂ K) (algebraMap K _ c)
      rw [Ideal.quotientEquiv_mk]
      exact congrArg (Ideal.Quotient.mk (lssTwoIdeal G₂ K))
        ((MvPolynomial.renameEquiv K (Equiv.sumCongr e.toEquiv e.toEquiv)).commutes c) }

private lemma quotientLssTwoIdealAlgEquiv_mk {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (K : Type*) [CommRing K] (e : G₁ ≃g G₂)
    (p : MvPolynomial (V₁ ⊕ V₁) K) :
    quotientLssTwoIdealAlgEquiv K e (Ideal.Quotient.mk (lssTwoIdeal G₁ K) p) =
      Ideal.Quotient.mk (lssTwoIdeal G₂ K)
        (MvPolynomial.renameEquiv K (Equiv.sumCongr e.toEquiv e.toEquiv) p) := by
  exact Ideal.quotientEquiv_mk (lssTwoIdeal G₁ K) (lssTwoIdeal G₂ K)
    (MvPolynomial.renameEquiv K (Equiv.sumCongr e.toEquiv e.toEquiv)).toRingEquiv
    (map_lssTwoIdeal_congr K e) p

private lemma map_homogeneousSubmodule_renameEquiv {σ₁ σ₂ K : Type*} [CommRing K]
    (f : σ₁ ≃ σ₂) (d : ℕ) :
    (MvPolynomial.homogeneousSubmodule σ₁ K d).map (MvPolynomial.renameEquiv K f).toLinearMap =
      MvPolynomial.homogeneousSubmodule σ₂ K d := by
  ext p
  rw [Submodule.mem_map, MvPolynomial.mem_homogeneousSubmodule]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [MvPolynomial.mem_homogeneousSubmodule] at hq
    exact MvPolynomial.IsHomogeneous.rename_isHomogeneous hq
  · intro hp
    refine ⟨MvPolynomial.renameEquiv K f.symm p, ?_, ?_⟩
    · rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.IsHomogeneous.rename_isHomogeneous hp
    · rw [← MvPolynomial.renameEquiv_symm]
      exact (MvPolynomial.renameEquiv K f).apply_symm_apply p

/-- Graph isomorphisms induce `K`-linear equivalences on each homogeneous quotient piece of
`lssTwoIdeal`, preserving `Module.finrank K` in every degree `d`. -/
theorem finrank_quotientPiece_lssTwoIdeal_congr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (K : Type*) [Field K]
    (e : G₁ ≃g G₂) (d : ℕ) :
    Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (V₁ ⊕ V₁) K) (lssTwoIdeal G₁ K) d) =
      Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (V₂ ⊕ V₂) K) (lssTwoIdeal G₂ K) d) := by
  let ψ := quotientLssTwoIdealAlgEquiv K e
  let φ := MvPolynomial.renameEquiv K (Equiv.sumCongr e.toEquiv e.toEquiv)
  have hcomp : ψ.toLinearEquiv.toLinearMap ∘ₗ
      (Ideal.Quotient.mkₐ K (lssTwoIdeal G₁ K)).toLinearMap =
      (Ideal.Quotient.mkₐ K (lssTwoIdeal G₂ K)).toLinearMap ∘ₗ φ.toLinearMap :=
    LinearMap.ext fun p ↦ quotientLssTwoIdealAlgEquiv_mk K e p
  have hmap :
      (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (V₁ ⊕ V₁) K) (lssTwoIdeal G₁ K) d).map
        ψ.toLinearEquiv.toLinearMap =
      TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (V₂ ⊕ V₂) K) (lssTwoIdeal G₂ K) d := by
    rw [TauCeti.GradedAlgebra.quotientPiece_def, TauCeti.GradedAlgebra.quotientPiece_def,
      ← Submodule.map_comp, hcomp, Submodule.map_comp, map_homogeneousSubmodule_renameEquiv]
  exact (ψ.toLinearEquiv.finrank_map_eq _).symm.trans
    (congrArg (fun M : Submodule K (MvPolynomial (V₂ ⊕ V₂) K ⧸ lssTwoIdeal G₂ K) ↦
      Module.finrank K M) hmap)

/-- Isomorphic graphs have identical `lssTwoIdeal` Hilbert series over any field `K`. -/
theorem hilbertSeries_lssTwoIdeal_congr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (K : Type*) [Field K] (e : G₁ ≃g G₂) :
    GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (V₁ ⊕ V₁) K) (lssTwoIdeal G₁ K)) =
      GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (V₂ ⊕ V₂) K) (lssTwoIdeal G₂ K)) := by
  ext d
  simp only [GradedAlgebra.coeff_hilbertSeries, finrank_quotientPiece_lssTwoIdeal_congr K e d]

/-- Isomorphic graphs have equal Krull dimension for `K[V ⊕ V] / lssTwoIdeal G K`. -/
theorem ringKrullDim_lssTwoIdeal_congr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (K : Type*) [CommRing K] (e : G₁ ≃g G₂) :
    ringKrullDim (MvPolynomial (V₁ ⊕ V₁) K ⧸ lssTwoIdeal G₁ K) =
      ringKrullDim (MvPolynomial (V₂ ⊕ V₂) K ⧸ lssTwoIdeal G₂ K) :=
  ringKrullDim_eq_of_ringEquiv (quotientLssTwoIdealAlgEquiv K e).toRingEquiv

end GraphIsoCongr

/-! ### 3. Proposition 3.2: Hilbert Series and Krull Dimension via `treeInitialComplex` -/

section Proposition32

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Hilbert series equality between the LSS quotient `S / L_T^K(2)` and the Stanley–Reisner
ring of `treeInitialComplex T hℓ`. -/
theorem hilbertSeries_lssTwoIdeal_eq_stanleyReisner
    {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (K : Type*) [Field K] (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n ⊕ Fin n) K) (lssTwoIdeal T K)) =
      GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n ⊕ Fin n) K)
          (MvPolynomial.stanleyReisnerIdeal K (treeInitialComplex T hℓ).toSetLowerSet)) := by
  rw [← MonomialOrder.hilbertSeries_quotient_initialIdeal_eq (lssOrder (Fin n))
      (isHomogeneous_lssTwoIdeal T K),
    initialIdeal_lssTwoIdeal_eq_ascendingInitialIdeal K hℓ,
    ← stanleyReisnerIdeal_lssSimplicialComplex_eq T K,
    lssSimplicialComplex_eq_treeInitialComplex K hℓ]

/-- The initial simplicial complex `treeInitialComplex T hℓ` is always nonempty (it contains `∅`).
-/
theorem treeInitialComplex_ne_bot {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    treeInitialComplex T hℓ ≠ ⊥ := by
  rw [← LowerSet.empty_mem_finset_iff_ne_bot, mem_treeInitialComplex_iff]
  refine ⟨fun u hu ↦ by simp at hu, fun P hP hsub ↦ ?_⟩
  rw [pathsStarOfSet_def] at hP
  obtain ⟨x, hx⟩ := nonempty_of_mem_pathsStarF hP
  have hmem : x ∈ (∅ : Finset (Fin n ⊕ Fin n)).toRight := hsub hx
  simp at hmem

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Hilbert series of `S / L_T^K(2)` expressed via the `f`-vector `faceCount` of
`treeInitialComplex T hℓ`. -/
theorem hilbertSeries_lssTwoIdeal
    {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (K : Type*) [Field K] (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n ⊕ Fin n) K) (lssTwoIdeal T K)) =
      ∑ i ∈ Finset.range ((treeInitialComplex T hℓ).facesFinset.sup Finset.card + 1),
        ((treeInitialComplex T hℓ).faceCount i : PowerSeries ℤ) *
          (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ i := by
  rw [hilbertSeries_lssTwoIdeal_eq_stanleyReisner K hℓ]
  exact MvPolynomial.hilbertSeries_stanleyReisnerRing_of_card_le K (treeInitialComplex T hℓ)
    fun σ hσ ↦ Finset.le_sup (LowerSet.mem_facesFinset.mpr hσ)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Face-sum form of the Hilbert series of `S / L_T^K(2)`:
`Hilb(S / L_T^K(2), t) = ∑_{S ∈ Δ(T, ℓ)} (t / (1 - t))^{|S|}`. -/
theorem hilbertSeries_lssTwoIdeal_sum_faces
    {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (K : Type*) [Field K] (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n ⊕ Fin n) K) (lssTwoIdeal T K)) =
      ∑ S ∈ (treeInitialComplex T hℓ).facesFinset,
        (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ S.card := by
  rw [hilbertSeries_lssTwoIdeal K hℓ,
    LowerSet.sum_facesFinset_eq_sum_range_of_card_le
      (fun σ hσ ↦ Finset.le_sup (LowerSet.mem_facesFinset.mpr hσ))
      (fun i ↦ (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 : PowerSeries ℤ) ^ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nsmul_eq_mul]

/-- Transporting an ascending labeling `ℓ : V ≃ Fin n` along `ℓ` gives an ascending labeling
`Equiv.refl (Fin n)` on `T.map ℓ.toEmbedding`. -/
theorem isAscendingLabeling_map {V : Type*} {n : ℕ} {T : SimpleGraph V} {ℓ : V ≃ Fin n}
    (hℓ : IsAscendingLabeling T ℓ) :
    IsAscendingLabeling (T.map ℓ.toEmbedding) (Equiv.refl (Fin n)) := by
  let e : T ≃g T.map ℓ.toEmbedding := SimpleGraph.Iso.map ℓ T
  have hT := hℓ.isTree
  have hconn : (T.map ℓ.toEmbedding).Connected := by
    have : Nonempty (Fin n) := ⟨ℓ hT.connected.nonempty.some⟩
    refine ⟨fun a b ↦ ?_⟩
    simpa [e] using (hT.connected (ℓ.symm a) (ℓ.symm b)).map e.toHom
  have hacyc : (T.map ℓ.toEmbedding).IsAcyclic := fun v c hc ↦
    hT.isAcyclic (c.map e.symm.toHom) (hc.map e.symm.injective)
  have hT' : (T.map ℓ.toEmbedding).IsTree := ⟨hconn, hacyc⟩
  refine (isAscendingLabeling_iff_unique_lt_neighbor hT' (Equiv.refl (Fin n))).mpr fun k hk ↦ ?_
  obtain ⟨u, ⟨hadj, hlt⟩, huniq⟩ :=
    (isAscendingLabeling_iff_unique_lt_neighbor hT ℓ).mp hℓ (ℓ.symm k) (by simpa using hk)
  refine ⟨ℓ u, ⟨?_, by simpa using hlt⟩, fun w ⟨hw_adj, hw_lt⟩ ↦ ?_⟩
  · have hadj' : T.Adj (e.symm k) u := by simpa [e] using hadj
    simpa [e] using (e.map_rel_iff.mpr hadj')
  · have hw_adj' : T.Adj (ℓ.symm k) (ℓ.symm w) := by
      simpa [e] using e.symm.map_rel_iff.mpr hw_adj
    have hw_eq : ℓ.symm w = u := huniq (ℓ.symm w) ⟨hw_adj', by simpa using hw_lt⟩
    exact (ℓ.apply_symm_apply w).symm.trans (congrArg ℓ hw_eq)

/-- The Hilbert series of `K[V ⊕ V] / L_T^K(2)` is independent of the base field `K` for any
finite tree `T`. -/
theorem hilbertSeries_lssTwoIdeal_indep_field
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (K₁ K₂ : Type*) [Field K₁] [Field K₂] :
    GradedAlgebra.hilbertSeries K₁
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (V ⊕ V) K₁) (lssTwoIdeal T K₁)) =
      GradedAlgebra.hilbertSeries K₂
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (V ⊕ V) K₂) (lssTwoIdeal T K₂)) := by
  cases nonempty_fintype V
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_isAscendingLabeling hT
  let T' := T.map ℓ.toEmbedding
  have hℓ' : IsAscendingLabeling T' (Equiv.refl (Fin (Fintype.card V))) :=
    isAscendingLabeling_map hℓ
  let e : T ≃g T' := SimpleGraph.Iso.map ℓ T
  rw [hilbertSeries_lssTwoIdeal_congr K₁ e, hilbertSeries_lssTwoIdeal_congr K₂ e,
    hilbertSeries_lssTwoIdeal K₁ hℓ', hilbertSeries_lssTwoIdeal K₂ hℓ']

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Combinatorial Krull dimension of `S / L_T^K(2)`:
`ringKrullDim (S / L_T^K(2)) = (treeInitialComplex T hℓ).facesFinset.sup Finset.card`. -/
theorem ringKrullDim_lssTwoIdeal_eq_sup_card
    {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (K : Type*) [Field K] (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    ringKrullDim (MvPolynomial (Fin n ⊕ Fin n) K ⧸ lssTwoIdeal T K) =
      (((treeInitialComplex T hℓ).facesFinset.sup Finset.card : ℕ) : WithBot ℕ∞) := by
  rw [← MonomialOrder.ringKrullDim_quotient_initialIdeal_eq_of_isHomogeneous (lssOrder (Fin n))
      (isHomogeneous_lssTwoIdeal T K),
    initialIdeal_lssTwoIdeal_eq_ascendingInitialIdeal K hℓ,
    ← stanleyReisnerIdeal_lssSimplicialComplex_eq T K,
    lssSimplicialComplex_eq_treeInitialComplex K hℓ]
  exact MvPolynomial.ringKrullDim_stanleyReisnerRing_eq_sup_card K (treeInitialComplex_ne_bot hℓ)

end Proposition32

/-! ### 4. Fraction-Free Hilbert Series and Invariance of Face Counts -/

section FractionFreeAndFaceInvariance

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Fraction-free Hilbert-series identity for `S / L_T^K(2)` with denominator exponent
`d = facesFinset.sup Finset.card = dim Δ(T, ℓ) + 1`. -/
theorem hilbertSeries_lssTwoIdeal_mul_one_sub_X_pow
    {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (K : Type*) [Field K] (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    let d := (treeInitialComplex T hℓ).facesFinset.sup Finset.card
    GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n ⊕ Fin n) K) (lssTwoIdeal T K)) *
        (1 - PowerSeries.X) ^ d =
      ∑ i ∈ Finset.range (d + 1),
        ((treeInitialComplex T hℓ).faceCount i : PowerSeries ℤ) *
          PowerSeries.X ^ i * (1 - PowerSeries.X) ^ (d - i) := by
  intro d
  rw [hilbertSeries_lssTwoIdeal_eq_stanleyReisner K hℓ]
  exact MvPolynomial.hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow K (treeInitialComplex T hℓ)
    fun σ hσ ↦ Finset.le_sup (LowerSet.mem_facesFinset.mpr hσ)

/-- `treeInitialComplex` does not depend on the `DecidableRel` instance on `T.Adj`. -/
theorem treeInitialComplex_congr_decidableRel {n : ℕ} (T : SimpleGraph (Fin n))
    (d₁ d₂ : DecidableRel T.Adj) (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    @treeInitialComplex n T d₁ hℓ = @treeInitialComplex n T d₂ hℓ := by
  rw [← @lssSimplicialComplex_eq_treeInitialComplex n T d₁ ℤ _ _ hℓ,
    ← @lssSimplicialComplex_eq_treeInitialComplex n T d₂ ℤ _ _ hℓ]

/-- Isomorphic ascendingly labeled trees on `Fin n` have identical face counts
`(treeInitialComplex T hℓ).faceCount i` in every cardinality `i`. -/
theorem faceCount_treeInitialComplex_eq_of_iso
    {n : ℕ} {T₁ T₂ : SimpleGraph (Fin n)} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (e : T₁ ≃g T₂)
    (hℓ₁ : IsAscendingLabeling T₁ (Equiv.refl (Fin n)))
    (hℓ₂ : IsAscendingLabeling T₂ (Equiv.refl (Fin n))) (i : ℕ) :
    (treeInitialComplex T₁ hℓ₁).faceCount i = (treeInitialComplex T₂ hℓ₂).faceCount i := by
  let Δ₁ := treeInitialComplex T₁ hℓ₁
  let Δ₂ := treeInitialComplex T₂ hℓ₂
  let r : ℕ := n + n
  have hr1 : ∀ σ ∈ Δ₁, σ.card ≤ r := fun σ _ ↦ σ.card_le_univ.trans_eq (by simp [r])
  have hr2 : ∀ σ ∈ Δ₂, σ.card ≤ r := fun σ _ ↦ σ.card_le_univ.trans_eq (by simp [r])
  by_cases hir : i ≤ r
  · have hhvec : ∀ j ≤ r, Δ₁.hVector r j = Δ₂.hVector r j := fun j hjr ↦ by
      have h1 := MvPolynomial.coeff_hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow ℚ Δ₁ hr1 j
      have h2 := MvPolynomial.coeff_hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow ℚ Δ₂ hr2 j
      have heq :
          GradedAlgebra.hilbertSeries ℚ
              (TauCeti.GradedAlgebra.quotientPiece
                (MvPolynomial.homogeneousSubmodule (Fin n ⊕ Fin n) ℚ)
                (MvPolynomial.stanleyReisnerIdeal ℚ Δ₁.toSetLowerSet)) =
            GradedAlgebra.hilbertSeries ℚ
              (TauCeti.GradedAlgebra.quotientPiece
                (MvPolynomial.homogeneousSubmodule (Fin n ⊕ Fin n) ℚ)
                (MvPolynomial.stanleyReisnerIdeal ℚ Δ₂.toSetLowerSet)) := by
        rw [← hilbertSeries_lssTwoIdeal_eq_stanleyReisner ℚ hℓ₁,
          ← hilbertSeries_lssTwoIdeal_eq_stanleyReisner ℚ hℓ₂]
        exact hilbertSeries_lssTwoIdeal_congr ℚ e
      have hcoeff := congrArg
        (fun H : PowerSeries ℤ ↦ PowerSeries.coeff j (H * (1 - PowerSeries.X) ^ r)) heq
      rw [h1, h2] at hcoeff
      simpa [hjr] using hcoeff
    have hf1 := Δ₁.faceCount_eq_sum_hVector hir
    have hf2 := Δ₂.faceCount_eq_sum_hVector hir
    have hsum : (Δ₁.faceCount i : ℤ) = (Δ₂.faceCount i : ℤ) := by
      rw [hf1, hf2]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hir
      rw [hhvec j hjr]
    exact Int.ofNat.inj hsum
  · have hgt : Fintype.card (Fin n ⊕ Fin n) < i := by
      simpa [r] using Nat.lt_of_not_ge hir
    rw [LowerSet.faceCount_eq_zero_of_gt_card hgt, LowerSet.faceCount_eq_zero_of_gt_card hgt]

/-- The face counts of `treeInitialComplex` are independent of the choice of ascending labeling
`ℓ : V ≃ Fin n` of a tree `T`. -/
theorem faceCount_treeInitialComplex_indep_labeling
    {V : Type*} {n : ℕ} {T : SimpleGraph V} {ℓ₁ ℓ₂ : V ≃ Fin n}
    (hℓ₁ : IsAscendingLabeling T ℓ₁) (hℓ₂ : IsAscendingLabeling T ℓ₂) (i : ℕ) :
    let T₁ := T.map ℓ₁.toEmbedding
    let T₂ := T.map ℓ₂.toEmbedding
    let _ := Classical.decRel T₁.Adj
    let _ := Classical.decRel T₂.Adj
    (treeInitialComplex T₁ (isAscendingLabeling_map hℓ₁)).faceCount i =
      (treeInitialComplex T₂ (isAscendingLabeling_map hℓ₂)).faceCount i := by
  intro T₁ T₂ _ _
  let e : T₁ ≃g T₂ := (SimpleGraph.Iso.map ℓ₁ T).symm.trans (SimpleGraph.Iso.map ℓ₂ T)
  exact faceCount_treeInitialComplex_eq_of_iso e
    (isAscendingLabeling_map hℓ₁) (isAscendingLabeling_map hℓ₂) i

end FractionFreeAndFaceInvariance

end Papers.arxiv_2305_18587
