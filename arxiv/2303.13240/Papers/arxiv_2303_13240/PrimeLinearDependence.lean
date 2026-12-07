module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail A. Mikheenko,
   Vitaly A. Roman'kov, "Equations over solvable groups", arXiv:2303.13240,
   https://arxiv.org/abs/2303.13240v3, DOI: https://doi.org/10.1016/j.jalgebra.2023.10.004.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic

import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Int.Basic

/-!
# Linear Dependence Modulo Prime Ideals in Free Modules

This module formalizes the prime-ideal reduction theorem for linear dependence in arbitrary
(possibly infinite-rank) free modules over integral domains, together with the quotient-module
identifications and `Finsupp.mapRange` corollaries used to reduce exponent-sum linear independence
over a group ring $\mathbb{Z}[A]$ to $\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2303_13240.finsuppQuotSMulTopEquiv`: the canonical `(R ⧸ I)`-linear equivalence
  `((B →₀ R) ⧸ (I • (⊤ : Submodule R (B →₀ R)))) ≃ₗ[R ⧸ I] (B →₀ R ⧸ I)`.
- `Papers.arxiv_2303_13240.quotSMulTopCongr`: functoriality of `M ⧸ (I • (⊤ : Submodule R M))`
  under `R`-linear
  equivalences.
- `Papers.arxiv_2303_13240.basisQuotSMulTopEquiv`: the `(R ⧸ I)`-linear equivalence
  `(M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R ⧸ I] (B →₀ R ⧸ I)` induced by an `R`-basis `b`.
- `Papers.arxiv_2303_13240.linearIndependent_finsupp_of_mapRange_ringHom`: for any ring
  homomorphism `f : R →+* S`
  between integral domains and any family `m : ι → (X →₀ R)`, `S`-linear independence of
  `fun i ↦ (m i).mapRange f (map_zero f)` implies `R`-linear independence of `m`.
- `Papers.arxiv_2303_13240.linearIndependent_of_linearIndependent_quotient`: contrapositive
  general-index form on an
  arbitrary free `R`-module `M` modulo a prime ideal `I`.
- `Papers.arxiv_2303_13240.not_linearIndependent_quotient_of_not_linearIndependent`: general
  index-type form of the
  prime-ideal reduction of linear dependence in a free module over a domain.
- `Papers.arxiv_2303_13240.not_linearIndependent_quotient_of_not_linearIndependent_fin`:
  finite-tuple form
  (`Fin k → M`) matching the source lemma verbatim.
- `Papers.arxiv_2303_13240.not_linearIndependent_quotient_infiniteRank_witness`: concrete
  nontrivial witness on the
  infinite-rank free `ℤ`-module `ℕ →₀ ℤ` modulo `Ideal.span {(2 : ℤ)}`.
- `Papers.arxiv_2303_13240.exists_not_isDomain_linearIndependent_quotient_counterexample`:
  sharpness counterexample
  over `ZMod 6` modulo `Ideal.span {(3 : ZMod 6)}` showing the `IsDomain R` hypothesis is
  essential.

## Source correspondence

Corresponds to `RAZR-U-E.TEX`, Section 3, Lemma 2 (lines 911–942):
- Lemma 2 (`lines 911–942`):
  `Papers.arxiv_2303_13240.not_linearIndependent_quotient_of_not_linearIndependent_fin`,
  `Papers.arxiv_2303_13240.not_linearIndependent_quotient_of_not_linearIndependent`,
  `Papers.arxiv_2303_13240.linearIndependent_of_linearIndependent_quotient`,
  `Papers.arxiv_2303_13240.linearIndependent_finsupp_of_mapRange_ringHom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_13240

section QuotientEquiv

variable {R : Type*} [CommRing R]

/-- The canonical `(R ⧸ I)`-linear equivalence identifying the quotient of a free module
`(B →₀ R)` by `I • ⊤` with `(B →₀ R ⧸ I)` via coefficientwise reduction modulo `I`. -/
noncomputable def finsuppQuotSMulTopEquiv (I : Ideal R) (B : Type*) :
    ((B →₀ R) ⧸ (I • (⊤ : Submodule R (B →₀ R)))) ≃ₗ[R ⧸ I] (B →₀ R ⧸ I) :=
  let toMap : (B →₀ R) →ₗ[R] (B →₀ R ⧸ I) := Finsupp.mapRange.linearMap I.mkQ
  have hle : I • (⊤ : Submodule R (B →₀ R)) ≤ LinearMap.ker toMap := by
    rw [Submodule.smul_le]
    intro r hr f _
    rw [LinearMap.mem_ker]
    ext b
    change I.mkQ (r • f b) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact I.mul_mem_right _ hr
  let fwd : ((B →₀ R) ⧸ (I • (⊤ : Submodule R (B →₀ R)))) →ₗ[R] (B →₀ R ⧸ I) :=
    Submodule.liftQ (I • (⊤ : Submodule R (B →₀ R))) toMap hle
  let inv : (B →₀ R ⧸ I) →ₗ[R ⧸ I] ((B →₀ R) ⧸ (I • (⊤ : Submodule R (B →₀ R)))) :=
    Finsupp.linearCombination (R ⧸ I)
      (fun b ↦ Submodule.Quotient.mk (Finsupp.single b (1 : R)))
  { toFun := fwd
    invFun := inv
    map_add' := fwd.map_add
    map_smul' := by
      intro q x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change fwd (Submodule.Quotient.mk (r • f)) =
        Ideal.Quotient.mk I r • fwd (Submodule.Quotient.mk f)
      ext b
      change Ideal.Quotient.mk I (r * f b) = Ideal.Quotient.mk I r * Ideal.Quotient.mk I (f b)
      exact map_mul (Ideal.Quotient.mk I) r (f b)
    left_inv := by
      intro x
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hfwd : fwd (Submodule.Quotient.mk f) =
          f.mapRange (Ideal.Quotient.mk I) (map_zero _) := rfl
      rw [hfwd]
      dsimp only [inv]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      have hterm :
          (f.sum fun b r ↦ Ideal.Quotient.mk I r •
            (Submodule.Quotient.mk (Finsupp.single b (1 : R)) :
              (B →₀ R) ⧸ (I • (⊤ : Submodule R (B →₀ R))))) =
          (I • (⊤ : Submodule R (B →₀ R))).mkQ (f.sum fun b r ↦ Finsupp.single b r) := by
        rw [map_finsuppSum]
        refine Finsupp.sum_congr fun b _ ↦ ?_
        rw [Submodule.mkQ_apply, Module.Quotient.mk_smul_mk, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      rw [hterm, Finsupp.sum_single, Submodule.mkQ_apply]
    right_inv := by
      intro g
      induction g using Finsupp.induction_linear with
      | zero => simp [inv, fwd]
      | add x y hx hy => simp [hx, hy]
      | single b q =>
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hinv : inv (Finsupp.single b (Ideal.Quotient.mk I r)) =
            Submodule.Quotient.mk (Finsupp.single b r) := by
          dsimp only [inv]
          rw [Finsupp.linearCombination_single, Module.Quotient.mk_smul_mk, Finsupp.smul_single,
            smul_eq_mul, mul_one]
        rw [hinv]
        ext b'
        simp [fwd, toMap, Ideal.Quotient.mk_eq_mk] }

/-- Evaluation of `finsuppQuotSMulTopEquiv` on a quotient class `Submodule.Quotient.mk f`. -/
@[simp, grind =]
theorem finsuppQuotSMulTopEquiv_mk (I : Ideal R) (B : Type*) (f : B →₀ R) :
    finsuppQuotSMulTopEquiv I B (Submodule.Quotient.mk f) =
      f.mapRange (Ideal.Quotient.mk I) (map_zero _) := by
  rfl

/-- Characterization of the inverse of `finsuppQuotSMulTopEquiv` as a
`Finsupp.linearCombination`. -/
theorem finsuppQuotSMulTopEquiv_symm_apply (I : Ideal R) (B : Type*) (g : B →₀ R ⧸ I) :
    (finsuppQuotSMulTopEquiv I B).symm g =
      Finsupp.linearCombination (R ⧸ I)
        (fun b ↦ Submodule.Quotient.mk (Finsupp.single b (1 : R))) g := by
  rfl

/-- Evaluation of `(finsuppQuotSMulTopEquiv I B).symm` on a single basis element. -/
@[simp, grind =]
theorem finsuppQuotSMulTopEquiv_symm_single (I : Ideal R) (B : Type*) (b : B) (q : R ⧸ I) :
    (finsuppQuotSMulTopEquiv I B).symm (Finsupp.single b q) =
      q • Submodule.Quotient.mk (Finsupp.single b (1 : R)) := by
  rw [finsuppQuotSMulTopEquiv_symm_apply, Finsupp.linearCombination_single]

/-- Functoriality of `M ⧸ (I • (⊤ : Submodule R M))` under an `R`-linear equivalence `M ≃ₗ[R] N`,
promoted to an `(R ⧸ I)`-linear equivalence. -/
def quotSMulTopCongr (I : Ideal R) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R ⧸ I] (N ⧸ (I • (⊤ : Submodule R N))) :=
  have hmap : Submodule.map (e : M →ₗ[R] N) (I • (⊤ : Submodule R M)) =
      I • (⊤ : Submodule R N) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  let eR := Submodule.Quotient.equiv (I • (⊤ : Submodule R M)) (I • (⊤ : Submodule R N)) e hmap
  { toFun := eR
    invFun := eR.symm
    map_add' := eR.map_add
    map_smul' := by
      intro q x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (e (r • m)) =
        Ideal.Quotient.mk I r • Submodule.Quotient.mk (e m)
      rw [map_smul]
      rfl
    left_inv := eR.left_inv
    right_inv := eR.right_inv }

/-- Evaluation of `quotSMulTopCongr` on a quotient class. -/
@[simp, grind =]
theorem quotSMulTopCongr_mk (I : Ideal R) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (x : M) :
    quotSMulTopCongr I e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) := by
  rfl

/-- Evaluation of `(quotSMulTopCongr I e).symm` on a quotient class. -/
@[simp, grind =]
theorem quotSMulTopCongr_symm_mk (I : Ideal R) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (y : N) :
    (quotSMulTopCongr I e).symm (Submodule.Quotient.mk y) = Submodule.Quotient.mk (e.symm y) := by
  rfl

/-- `quotSMulTopCongr` sends the identity equivalence to the identity equivalence. -/
@[simp]
theorem quotSMulTopCongr_refl (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    quotSMulTopCongr I (LinearEquiv.refl R M) =
      LinearEquiv.refl (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))) := by
  ext x
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- `quotSMulTopCongr` respects composition of `R`-linear equivalences. -/
@[simp]
theorem quotSMulTopCongr_trans (I : Ideal R) {M N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    quotSMulTopCongr I (e₁.trans e₂) =
      (quotSMulTopCongr I e₁).trans (quotSMulTopCongr I e₂) := by
  ext x
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- Given an `R`-basis `b` of `M` indexed by `B`, the canonical `(R ⧸ I)`-linear equivalence
`(M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R ⧸ I] (B →₀ R ⧸ I)`. -/
noncomputable def basisQuotSMulTopEquiv (I : Ideal R) {B M : Type*}
    [AddCommGroup M] [Module R M] (b : Module.Basis B R M) :
    (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R ⧸ I] (B →₀ R ⧸ I) :=
  (quotSMulTopCongr I b.repr).trans (finsuppQuotSMulTopEquiv I B)

/-- Unfolding lemma for `basisQuotSMulTopEquiv`. -/
theorem basisQuotSMulTopEquiv_def (I : Ideal R) {B M : Type*}
    [AddCommGroup M] [Module R M] (b : Module.Basis B R M) :
    basisQuotSMulTopEquiv I b =
      (quotSMulTopCongr I b.repr).trans (finsuppQuotSMulTopEquiv I B) := by
  rfl

/-- Evaluation of `basisQuotSMulTopEquiv` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem basisQuotSMulTopEquiv_mk (I : Ideal R) {B M : Type*}
    [AddCommGroup M] [Module R M] (b : Module.Basis B R M) (x : M) :
    basisQuotSMulTopEquiv I b (Submodule.Quotient.mk x) =
      (b.repr x).mapRange (Ideal.Quotient.mk I) (map_zero _) := by
  rfl

/-- Evaluation of `(basisQuotSMulTopEquiv I b).symm` on a single basis coordinate. -/
@[simp, grind =]
theorem basisQuotSMulTopEquiv_symm_single (I : Ideal R) {B M : Type*}
    [AddCommGroup M] [Module R M] (b : Module.Basis B R M) (i : B) (q : R ⧸ I) :
    (basisQuotSMulTopEquiv I b).symm (Finsupp.single i q) =
      q • Submodule.Quotient.mk (b i) := by
  rw [basisQuotSMulTopEquiv_def, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    finsuppQuotSMulTopEquiv_symm_single, map_smul, quotSMulTopCongr_symm_mk, b.repr_symm_single_one]

end QuotientEquiv

section PrimeLinearDependence

/-- Over a field `K`, a matrix `A : Matrix (Fin k) n K` with linearly independent rows admits a
`k × k` submatrix `(A.submatrix id col)` with nonzero determinant. -/
private lemma exists_submatrix_det_ne_zero_of_linearIndependent_rows
    {K : Type*} [Field K] {k : ℕ} {n : Type*} [_root_.Finite n]
    {A : Matrix (Fin k) n K} (hA : LinearIndependent K A.row) :
    ∃ col : Fin k → n, (A.submatrix id col).det ≠ 0 := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  have hrank : A.rank = k := by
    simpa using hA.rank_matrix
  have hspan_top : Submodule.span K (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← A.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha_inj, hsp, hli⟩ := exists_linearIndependent' K A.col
  have hκ_fin : _root_.Finite κ := _root_.Finite.of_injective a ha_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ K (Fin k → K) := Module.Basis.mk hli (by rw [hsp, hspan_top])
  have hcard : Fintype.card (Fin k) = Fintype.card κ := by
    rw [Fintype.card_fin, ← Module.finrank_fin_fun K (n := k), Module.finrank_eq_card_basis b]
  let e : Fin k ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    have heq : (A.submatrix id (a ∘ e)).col = (A.col ∘ a) ∘ e := by
      ext j i
      rfl
    rw [heq]
    exact hli.comp e e.injective
  have hunit : IsUnit (A.submatrix id (a ∘ e)) :=
    Matrix.linearIndependent_col_iff_isUnit.mp hcol
  exact (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero

/-- Finite-tuple form of `linearIndependent_finsupp_of_mapRange_ringHom`. -/
private lemma linearIndependent_finsupp_of_mapRange_ringHom_fin
    {R S X : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) {k : ℕ} (m : Fin k → (X →₀ R))
    (hli : LinearIndependent S (fun i ↦ (m i).mapRange f (map_zero f))) :
    LinearIndependent R m := by
  classical
  let s : Finset X := Finset.univ.biUnion fun i ↦ (m i).support
  let A : Matrix (Fin k) s R := fun i j ↦ m i j.1
  have hrowsS : LinearIndependent S (A.map f).row := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    refine hli c ?_
    ext x
    change Finsupp.lapply (R := S) x (∑ i, c i • (m i).mapRange f (map_zero f)) = 0
    rw [map_sum]
    by_cases hx : x ∈ s
    · have hcx := congr_fun hc ⟨x, hx⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] at hcx
      change ∑ i, c i * f (m i x) = 0 at hcx
      simpa only [Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.mapRange_apply] using hcx
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmi : m i x = 0 := by
        by_contra hne
        exact hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hne⟩)
      simp [Finsupp.mapRange_apply, hmi]
  let L := FractionRing S
  have hrowsL : LinearIndependent L (A.map ((algebraMap S L).comp f)).row := by
    have hbase : LinearIndependent L (fun i ↦ algebraMap S L ∘ (A.map f).row i) :=
      linearIndependent_algebraMap_comp_iff.mpr hrowsS
    convert hbase using 1
    ext i j
    rfl
  obtain ⟨col, hdetL⟩ := exists_submatrix_det_ne_zero_of_linearIndependent_rows hrowsL
  have hdetR : (A.submatrix id col).det ≠ 0 := by
    intro hzero
    apply hdetL
    have hmap : ((A.map ((algebraMap S L).comp f)).submatrix id col).det =
        ((algebraMap S L).comp f) (A.submatrix id col).det := by
      rw [Matrix.submatrix_map]
      exact (((algebraMap S L).comp f).map_det (A.submatrix id col)).symm
    rw [hmap, hzero, map_zero]
  have hrowsR : LinearIndependent R (fun i ↦ (A.submatrix id col) i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdetR
  let proj : (X →₀ R) →ₗ[R] (Fin k → R) :=
    LinearMap.pi fun j ↦ Finsupp.lapply (col j).1
  have hcomp : LinearIndependent R (proj ∘ m) := by
    have heq : proj ∘ m = fun i ↦ (A.submatrix id col) i := by
      ext i j
      rfl
    rwa [heq]
  exact hcomp.of_comp

/-- For any ring homomorphism `f : R →+* S` between integral domains and any family of finitely
supported functions `m : ι → (X →₀ R)`, `S`-linear independence of the coefficientwise images
`fun i ↦ (m i).mapRange f (map_zero f)` implies `R`-linear independence of `m`. -/
theorem linearIndependent_finsupp_of_mapRange_ringHom
    {R S X ι : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) (m : ι → (X →₀ R))
    (hli : LinearIndependent S (fun i ↦ (m i).mapRange f (map_zero f))) :
    LinearIndependent R m := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro t
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  have hli_fin : LinearIndependent S
      (fun j : Fin (Fintype.card t) ↦ (m (e j).1).mapRange f (map_zero f)) :=
    hli.comp (fun j : Fin (Fintype.card t) ↦ (e j).1) (Subtype.val_injective.comp e.injective)
  have hm_fin : LinearIndependent R (fun j : Fin (Fintype.card t) ↦ m (e j).1) :=
    linearIndependent_finsupp_of_mapRange_ringHom_fin f (fun j ↦ m (e j).1) hli_fin
  have hreindex : m ∘ Subtype.val = (fun j : Fin (Fintype.card t) ↦ m (e j).1) ∘ e.symm := by
    ext i
    simp
  rw [hreindex]
  exact hm_fin.comp e.symm e.symm.injective

/-- Contrapositive form of prime-ideal reduction on an arbitrary free module: if the images of a
family `m : ι → M` in `M ⧸ (I • ⊤)` are `(R ⧸ I)`-linearly independent for a prime ideal `I` of an
integral domain `R`, then `m` is `R`-linearly independent. -/
theorem linearIndependent_of_linearIndependent_quotient
    {R M ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.Free R M]
    (I : Ideal R) [I.IsPrime] (m : ι → M)
    (hli : LinearIndependent (R ⧸ I)
      (fun i ↦ (Submodule.Quotient.mk (m i) : M ⧸ (I • (⊤ : Submodule R M))))) :
    LinearIndependent R m := by
  let b := Module.Free.chooseBasis R M
  let e := basisQuotSMulTopEquiv I b
  have hli_map : LinearIndependent (R ⧸ I)
      (fun i ↦ (b.repr (m i)).mapRange (Ideal.Quotient.mk I) (map_zero _)) := by
    have hmapped : LinearIndependent (R ⧸ I)
        (e.toLinearMap ∘ fun i ↦
          (Submodule.Quotient.mk (m i) : M ⧸ (I • (⊤ : Submodule R M)))) :=
      hli.map' e.toLinearMap e.ker
    have heq : (e.toLinearMap ∘ fun i ↦
        (Submodule.Quotient.mk (m i) : M ⧸ (I • (⊤ : Submodule R M)))) =
        (fun i ↦ (b.repr (m i)).mapRange (Ideal.Quotient.mk I) (map_zero _)) := by
      ext i x
      exact congr_fun (congr_arg DFunLike.coe (basisQuotSMulTopEquiv_mk I b (m i))) x
    rwa [heq] at hmapped
  have hli_repr : LinearIndependent R (fun i ↦ b.repr (m i)) :=
    linearIndependent_finsupp_of_mapRange_ringHom (Ideal.Quotient.mk I) (fun i ↦ b.repr (m i))
      hli_map
  have hcomp : LinearIndependent R (b.repr.toLinearMap ∘ m) := hli_repr
  exact hcomp.of_comp

/-- General index-type form of prime-ideal reduction of linear dependence in a free module over an
integral domain: if `m : ι → M` is linearly dependent over `R`, then its reduction
`fun i ↦ Submodule.Quotient.mk (m i)` in `M ⧸ (I • ⊤)` is linearly dependent over `R ⧸ I` for any
prime ideal `I` of `R`. -/
theorem not_linearIndependent_quotient_of_not_linearIndependent
    {R M ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.Free R M]
    (I : Ideal R) [I.IsPrime] (m : ι → M)
    (hdep : ¬ LinearIndependent R m) :
    ¬ LinearIndependent (R ⧸ I)
      (fun i ↦ (Submodule.Quotient.mk (m i) : M ⧸ (I • (⊤ : Submodule R M)))) :=
  fun hli ↦ hdep (linearIndependent_of_linearIndependent_quotient I m hli)

/-- Finite-tuple form of prime-ideal reduction of linear dependence in a free module over an
integral domain: if `m : Fin k → M` is linearly dependent over `R`, then for any prime ideal `I` of
`R`, the images `m i + IM` in `M ⧸ (I • ⊤)` are linearly dependent over `R ⧸ I`. -/
theorem not_linearIndependent_quotient_of_not_linearIndependent_fin
    {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.Free R M]
    (I : Ideal R) [I.IsPrime] {k : ℕ} (m : Fin k → M)
    (hdep : ¬ LinearIndependent R m) :
    ¬ LinearIndependent (R ⧸ I)
      (fun i ↦ (Submodule.Quotient.mk (m i) : M ⧸ (I • (⊤ : Submodule R M)))) :=
  not_linearIndependent_quotient_of_not_linearIndependent I m hdep

end PrimeLinearDependence

section Witnesses

/-- Concrete non-vacuity witness on the infinite-rank free `ℤ`-module `ℕ →₀ ℤ` modulo the prime
ideal `Ideal.span {(2 : ℤ)}`: the family `m 0 = 3 e₀ + 3 e₁`, `m 1 = 5 e₀ + 5 e₁` is linearly
dependent over `ℤ`, remains elementwise nonzero modulo `2`, and has linearly dependent reduction
modulo `2` by `not_linearIndependent_quotient_of_not_linearIndependent_fin`. -/
theorem not_linearIndependent_quotient_infiniteRank_witness :
    let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let m : Fin 2 → (ℕ →₀ ℤ) :=
      ![(3 : ℤ) • Finsupp.single 0 1 + (3 : ℤ) • Finsupp.single 1 1,
        (5 : ℤ) • Finsupp.single 0 1 + (5 : ℤ) • Finsupp.single 1 1]
    ¬ Module.Finite ℤ (ℕ →₀ ℤ) ∧
    I.IsPrime ∧
    ¬ LinearIndependent ℤ m ∧
    (∀ i, (Submodule.Quotient.mk (m i) : (ℕ →₀ ℤ) ⧸ (I • (⊤ : Submodule ℤ (ℕ →₀ ℤ)))) ≠ 0) ∧
    ¬ LinearIndependent (ℤ ⧸ I)
      (fun i ↦ (Submodule.Quotient.mk (m i) : (ℕ →₀ ℤ) ⧸ (I • (⊤ : Submodule ℤ (ℕ →₀ ℤ))))) := by
  intro I m
  have hinf : ¬ Module.Finite ℤ (ℕ →₀ ℤ) := by
    intro hfin
    exact Module.Finite.not_linearIndependent_of_infinite
      (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ))
      (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ)).linearIndependent
  have hprime : I.IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.prime_iff_natAbs_prime.mpr Nat.prime_two
  have hdep : ¬ LinearIndependent ℤ m := by
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ i : Fin 2, (![(5 : ℤ), (-3 : ℤ)] i) • m i = 0 := by
      rw [Fin.sum_univ_two]
      ext n
      simp [m]
      ring
    have h0 := hli ![(5 : ℤ), (-3 : ℤ)] hsum 0
    norm_num at h0
  have hne : ∀ i,
      (Submodule.Quotient.mk (m i) : (ℕ →₀ ℤ) ⧸ (I • (⊤ : Submodule ℤ (ℕ →₀ ℤ)))) ≠ 0 := by
    intro i hi
    have hmap : finsuppQuotSMulTopEquiv I ℕ (Submodule.Quotient.mk (m i)) = 0 := by
      rw [hi, map_zero]
    rw [finsuppQuotSMulTopEquiv_mk] at hmap
    have h0 := congr_fun (congr_arg DFunLike.coe hmap) 0
    simp only [Finsupp.mapRange_apply, Finsupp.zero_apply, Ideal.Quotient.eq_zero_iff_mem] at h0
    fin_cases i
    · have h3 : (3 : ℤ) ∈ I := by simpa [m] using h0
      rw [Ideal.mem_span_singleton] at h3
      omega
    · have h5 : (5 : ℤ) ∈ I := by simpa [m] using h0
      rw [Ideal.mem_span_singleton] at h5
      omega
  have hquot := not_linearIndependent_quotient_of_not_linearIndependent_fin I m hdep
  exact ⟨hinf, hprime, hdep, hne, hquot⟩

/-- Sharpness counterexample showing the `IsDomain R` hypothesis is essential: over the
non-domain `ZMod 6` (as a rank-1 free module over itself), the element `2` is linearly dependent
(since `3 • 2 = 0`), whereas modulo the prime ideal `Ideal.span {(3 : ZMod 6)}` its image is
linearly independent over `ZMod 6 ⧸ Ideal.span {(3 : ZMod 6)}`. -/
theorem exists_not_isDomain_linearIndependent_quotient_counterexample :
    let I : Ideal (ZMod 6) := Ideal.span {(3 : ZMod 6)}
    ¬ IsDomain (ZMod 6) ∧
    I.IsPrime ∧
    ¬ LinearIndependent (ZMod 6) (fun _ : Fin 1 ↦ (2 : ZMod 6)) ∧
    LinearIndependent (ZMod 6 ⧸ I)
      (fun _ : Fin 1 ↦
        (Submodule.Quotient.mk (2 : ZMod 6) :
          ZMod 6 ⧸ (I • (⊤ : Submodule (ZMod 6) (ZMod 6))))) := by
  intro I
  have hndom : ¬ IsDomain (ZMod 6) := by
    intro hdom
    have hmul : (2 : ZMod 6) * (3 : ZMod 6) = 0 := by decide
    have h2 : (2 : ZMod 6) ≠ 0 := by decide
    have h3 : (3 : ZMod 6) ≠ 0 := by decide
    exact (mul_eq_zero.mp hmul).elim h2 h3
  let φ : ZMod 6 →+* ZMod 3 := ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)
  have hker : I = RingHom.ker φ := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      decide
    · intro x hx
      rw [RingHom.mem_ker] at hx
      rw [Ideal.mem_span_singleton]
      fin_cases x
      · exact ⟨0, rfl⟩
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact ⟨1, rfl⟩
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
  have : NoZeroDivisors (ZMod 3) := by
    constructor
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hab (by decide)
  have hprime : I.IsPrime := by
    rw [hker]
    exact RingHom.ker_isPrime φ
  have hdep : ¬ LinearIndependent (ZMod 6) (fun _ : Fin 1 ↦ (2 : ZMod 6)) := by
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ _i : Fin 1, (3 : ZMod 6) • (2 : ZMod 6) = 0 := by decide
    have h3 : (3 : ZMod 6) = 0 := hli (fun _ ↦ 3) hsum 0
    exact absurd h3 (by decide)
  have hli_quot : LinearIndependent (ZMod 6 ⧸ I)
      (fun _ : Fin 1 ↦
        (Submodule.Quotient.mk (2 : ZMod 6) :
          ZMod 6 ⧸ (I • (⊤ : Submodule (ZMod 6) (ZMod 6))))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (c 0)
    rw [Fin.sum_univ_one, ← hr, Module.Quotient.mk_smul_mk,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top] at hc
    rw [hker, RingHom.mem_ker, smul_eq_mul, map_mul] at hc
    have hφ2 : φ (2 : ZMod 6) ≠ 0 := by decide
    have hφr : φ r = 0 := (mul_eq_zero.mp hc).resolve_right hφ2
    change c 0 = 0
    rw [← hr, Ideal.Quotient.eq_zero_iff_mem, hker, RingHom.mem_ker]
    exact hφr
  exact ⟨hndom, hprime, hdep, hli_quot⟩

end Witnesses

end Papers.arxiv_2303_13240
