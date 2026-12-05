module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Krylov, Askar Tuganbaev, "Formal
   Matrix Rings: Isomorphism Problem", arXiv:2301.03219v1, https://arxiv.org/abs/2301.03219v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical
public import Papers.arxiv_2301_03219.CanonicalForm

import PaperLib.RingTheory.TwoSidedIdeal.Mul

/-!
# Prime Radical of $(s1)$-Formal Matrix Rings in Canonical Block Form

This module formalizes the prime radical computation in Section 3 (, lines
148–157) of P. A. Krylov and A. A. Tuganbaev, *Formal Matrix Rings: Isomorphism Problem*
(`arXiv:2301.03219v1`), under standard Lean axioms.

## Main declarations

- `ringPrimeRadical`: the Baer–McCoy prime radical $P(R) = (\bot : \mathrm{TwoSidedIdeal}\,R)'$
  of a unital associative ring $R$, together with quotient transport
  `RingEquiv.ringPrimeRadical_quotient`.
- `blockOffDiagRadical`: the two-sided ideal of `FormalMatrix (Fin n) R fs` consisting of
  matrices whose diagonal-block entries (`b i = b j`) lie in `ringPrimeRadical R`.
- `ringPrimeRadical_formalMatrix_eq`: equality
  $P(M(n, R, \Sigma)) = \mathrm{blockOffDiagRadical}$ when $s \in P(R)$, $R / P(R)$ is
  nontrivial, and the principal factor matrix is in canonical block form.
- `quotientPrimeRadicalRingEquiv`: the ring isomorphism
  $M(n, R, \Sigma) / P(M(n, R, \Sigma)) \simeq+* \prod_{r} M_{n_r}(R / P(R))$.

## Source correspondence

- `main.tex`:
  - Line 44 & lines 148–157: `ringPrimeRadical`, `RingEquiv.ringPrimeRadical_quotient`,
    `blockOffDiagRadical`, `ringPrimeRadical_formalMatrix_eq`, `quotientPrimeRadicalRingEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_03219

open scoped Matrix

universe u v

/-! ### 1. Prime Radical of a Ring and Quotient Transport -/

/-- The Baer–McCoy **prime radical** $P(R)$ of a unital associative ring $R$, defined as the prime
radical of the zero two-sided ideal `(⊥ : TwoSidedIdeal R)`. -/
def ringPrimeRadical (R : Type u) [Ring R] : TwoSidedIdeal R :=
  (⊥ : TwoSidedIdeal R).primeRadical

/-- Definitional expansion of `ringPrimeRadical`. -/
theorem ringPrimeRadical_def (R : Type u) [Ring R] :
    ringPrimeRadical R = (⊥ : TwoSidedIdeal R).primeRadical := by
  rw [ringPrimeRadical]

/-- An element belongs to `ringPrimeRadical R` iff it lies in every prime two-sided ideal of `R`. -/
@[simp]
theorem mem_ringPrimeRadical_iff {R : Type u} [Ring R] {x : R} :
    x ∈ ringPrimeRadical R ↔ ∀ P : TwoSidedIdeal R, P.IsPrime → x ∈ P := by
  simp [ringPrimeRadical]

/-- Every prime two-sided ideal of `R` contains `ringPrimeRadical R`. -/
theorem ringPrimeRadical_le_of_isPrime {R : Type u} [Ring R] {P : TwoSidedIdeal R}
    (hP : P.IsPrime) : ringPrimeRadical R ≤ P :=
  TwoSidedIdeal.primeRadical_le_of_isPrime hP bot_le

/-- `ringPrimeRadical R` is a semiprime two-sided ideal. -/
theorem isSemiprime_ringPrimeRadical (R : Type u) [Ring R] :
    (ringPrimeRadical R).IsSemiprime :=
  TwoSidedIdeal.instIsSemiprimePrimeRadical ⊥

/-- If `K ^ k ≤ ringPrimeRadical R`, then `K ≤ ringPrimeRadical R`. -/
theorem le_ringPrimeRadical_of_pow_le {R : Type u} [Ring R] {K : TwoSidedIdeal R} {k : ℕ}
    (h : K ^ k ≤ ringPrimeRadical R) : K ≤ ringPrimeRadical R :=
  (isSemiprime_ringPrimeRadical R).le_of_pow_le h

/-- A ring isomorphism `e : R ≃+* S` induces a ring isomorphism between the quotients modulo
their prime radicals `R ⧸ ringPrimeRadical R ≃+* S ⧸ ringPrimeRadical S`. -/
noncomputable def RingEquiv.ringPrimeRadical_quotient {R : Type u} {S : Type v} [Ring R] [Ring S]
    (e : R ≃+* S) :
    (R ⧸ ringPrimeRadical R) ≃+* (S ⧸ ringPrimeRadical S) := by
  let f : R →ₙ+* S ⧸ ringPrimeRadical S :=
    (TwoSidedIdeal.Quotient.mk (ringPrimeRadical S)).comp e.toNonUnitalRingHom
  have hsurj : Function.Surjective f :=
    (TwoSidedIdeal.Quotient.mk_surjective (ringPrimeRadical S)).comp e.surjective
  have hker : TwoSidedIdeal.ker f = ringPrimeRadical R := by
    ext x
    rw [TwoSidedIdeal.mem_ker]
    change TwoSidedIdeal.Quotient.mk (ringPrimeRadical S) (e x) = 0 ↔ x ∈ ringPrimeRadical R
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_ringPrimeRadical_iff, mem_ringPrimeRadical_iff]
    refine ⟨fun hx P hP ↦ ?_, fun hx Q hQ ↦ ?_⟩
    · have hmap_comap : (P.map e.toNonUnitalRingHom).comap e.toNonUnitalRingHom = P := by
        rw [TwoSidedIdeal.comap_map_of_surjective e.toNonUnitalRingHom e.surjective, sup_eq_left]
        intro y hy
        rw [TwoSidedIdeal.mem_ker] at hy
        change e y = 0 at hy
        rw [map_eq_zero_iff e e.injective] at hy
        rw [hy]
        exact P.zero_mem
      have hQ : (P.map e.toNonUnitalRingHom).IsPrime :=
        (TwoSidedIdeal.comap_isPrime_iff_of_surjective e.toNonUnitalRingHom e.surjective).mp
          (hmap_comap.symm ▸ hP)
      have hex : e x ∈ P.map e.toNonUnitalRingHom := hx _ hQ
      rw [← hmap_comap, TwoSidedIdeal.mem_comap]
      exact hex
    · have hmem : x ∈ Q.comap e.toNonUnitalRingHom :=
        hx (Q.comap e.toNonUnitalRingHom)
          ((TwoSidedIdeal.comap_isPrime_iff_of_surjective e.toNonUnitalRingHom e.surjective).mpr hQ)
      exact (TwoSidedIdeal.mem_comap (f := e.toNonUnitalRingHom)).mp hmem
  exact (TwoSidedIdeal.quotEquivOfEq hker.symm).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective f hsurj)

/-! ### 2. Prime Radical of an $(s1)$-Formal Matrix Ring in Canonical Block Form -/

section PrimeRadicalFormalMatrix

variable {n k : ℕ} {R : Type v} [Ring R] {s : R} {fs : FactorSystem (Fin n) R} {b : Fin n → Fin k}

private lemma ne_one_of_mem_ringPrimeRadical_of_nontrivial
    (hs : s ∈ ringPrimeRadical R) (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R)) :
    s ≠ 1 := by
  intro h1
  have htop : ringPrimeRadical R = ⊤ :=
    (ringPrimeRadical R).one_mem_iff.mp (h1 ▸ hs)
  exact (TwoSidedIdeal.nontrivial_quotient_iff.mp hR_nt) htop

private lemma sq_ne_one_of_mem_ringPrimeRadical_of_nontrivial
    (hs : s ∈ ringPrimeRadical R) (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R)) :
    s ^ 2 ≠ 1 := by
  have hs2 : s ^ 2 ∈ ringPrimeRadical R := by
    rw [sq]
    exact (ringPrimeRadical R).mul_mem_left s s hs
  exact ne_one_of_mem_ringPrimeRadical_of_nontrivial hs2 hR_nt

/-- The two-sided ideal of `FormalMatrix (Fin n) R fs` consisting of formal matrices whose
diagonal-block entries (`b i = b j`) lie in `ringPrimeRadical R`. -/
def blockOffDiagRadical (hbin : fs.IsBinary s) (hs : s ∈ ringPrimeRadical R)
    (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b) :
    TwoSidedIdeal (FormalMatrix (Fin n) R fs) :=
  let hs1 := ne_one_of_mem_ringPrimeRadical_of_nontrivial hs hR_nt
  let hs2 := sq_ne_one_of_mem_ringPrimeRadical_of_nontrivial hs hR_nt
  TwoSidedIdeal.mk'
    {A : FormalMatrix (Fin n) R fs | ∀ i j : Fin n, b i = b j → A.toMatrix i j ∈ ringPrimeRadical R}
    (fun i j _ ↦ by
      rw [FormalMatrix.toMatrix_zero, Matrix.zero_apply]
      exact (ringPrimeRadical R).zero_mem)
    (fun hA hB i j hij ↦ by
      rw [FormalMatrix.toMatrix_add, Matrix.add_apply]
      exact (ringPrimeRadical R).add_mem (hA i j hij) (hB i j hij))
    (fun hA i j hij ↦ by
      rw [FormalMatrix.toMatrix_neg, Matrix.neg_apply]
      exact (ringPrimeRadical R).neg_mem (hA i j hij))
    (fun {C A} hA i j hij ↦ by
      rw [FormalMatrix.toMatrix_mul_apply]
      refine sum_mem fun m _ ↦ ?_
      by_cases hmj : b m = b j
      · exact (ringPrimeRadical R).mul_mem_left _ _ (hA m j hmj)
      · have hmi : b m ≠ b i := by rwa [hij]
        rw [FactorSystem.IsBinary.s_eq_s_of_outer_eq_inner_ne hbin hb hs1 hs2 hij hmi]
        exact (ringPrimeRadical R).mul_mem_right _ _ ((ringPrimeRadical R).mul_mem_right _ _ hs))
    (fun {A C} hA i j hij ↦ by
      rw [FormalMatrix.toMatrix_mul_apply]
      refine sum_mem fun m _ ↦ ?_
      by_cases him : b i = b m
      · exact (ringPrimeRadical R).mul_mem_right _ _
          ((ringPrimeRadical R).mul_mem_left _ _ (hA i m him))
      · have hmi : b m ≠ b i := Ne.symm him
        rw [FactorSystem.IsBinary.s_eq_s_of_outer_eq_inner_ne hbin hb hs1 hs2 hij hmi]
        exact (ringPrimeRadical R).mul_mem_right _ _ ((ringPrimeRadical R).mul_mem_right _ _ hs))

/-- Membership characterization for `blockOffDiagRadical`. -/
@[simp]
theorem mem_blockOffDiagRadical_iff (hbin : fs.IsBinary s) (hs : s ∈ ringPrimeRadical R)
    (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b)
    (A : FormalMatrix (Fin n) R fs) :
    A ∈ blockOffDiagRadical hbin hs hR_nt hb ↔
      ∀ i j : Fin n, b i = b j → A.toMatrix i j ∈ ringPrimeRadical R := by
  dsimp only [blockOffDiagRadical]
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ A

/-- Projection of `FormalMatrix (Fin n) R fs` onto the product of diagonal-block matrix rings
`∀ r : Fin k, Matrix {p : Fin n // b p = r} {p : Fin n // b p = r} (R ⧸ ringPrimeRadical R)`. -/
private def quotientBlockHom (hbin : fs.IsBinary s) (hs : s ∈ ringPrimeRadical R)
    (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b) :
    FormalMatrix (Fin n) R fs →+*
      ∀ r : Fin k,
        Matrix {p : Fin n // b p = r} {p : Fin n // b p = r} (R ⧸ ringPrimeRadical R) where
  toFun A r :=
    Matrix.of fun p q ↦ TwoSidedIdeal.Quotient.mk (ringPrimeRadical R) (A.toMatrix p.1 q.1)
  map_one' := by
    ext r p q
    simp only [Pi.one_apply, Matrix.of_apply, FormalMatrix.toMatrix_one]
    by_cases hpq : p = q
    · subst hpq
      simp
    · have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
      simp [Matrix.one_apply_ne hpq', Matrix.one_apply_ne hpq]
  map_mul' A B := by
    have hs1 := ne_one_of_mem_ringPrimeRadical_of_nontrivial hs hR_nt
    have hs2 := sq_ne_one_of_mem_ringPrimeRadical_of_nontrivial hs hR_nt
    ext r p q
    simp only [Pi.mul_apply, Matrix.of_apply, FormalMatrix.toMatrix_mul_apply, map_sum,
      Matrix.mul_apply]
    have hpq : b p.1 = b q.1 := p.2.trans q.2.symm
    have hsplit :
        (∑ m : Fin n, TwoSidedIdeal.Quotient.mk (ringPrimeRadical R)
          (fs.s p.1 m q.1 * A.toMatrix p.1 m * B.toMatrix m q.1)) =
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ b m = r),
          TwoSidedIdeal.Quotient.mk (ringPrimeRadical R)
            (fs.s p.1 m q.1 * A.toMatrix p.1 m * B.toMatrix m q.1)) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ b m = r),
          TwoSidedIdeal.Quotient.mk (ringPrimeRadical R)
            (fs.s p.1 m q.1 * A.toMatrix p.1 m * B.toMatrix m q.1)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin n ↦ b m = r) _).symm
    rw [hsplit]
    have hzero :
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ b m = r),
          TwoSidedIdeal.Quotient.mk (ringPrimeRadical R)
            (fs.s p.1 m q.1 * A.toMatrix p.1 m * B.toMatrix m q.1)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmr : b m ≠ r := (Finset.mem_filter.mp hm).2
      have hmp : b m ≠ b p.1 := by rwa [p.2]
      rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem,
        FactorSystem.IsBinary.s_eq_s_of_outer_eq_inner_ne hbin hb hs1 hs2 hpq hmp]
      exact (ringPrimeRadical R).mul_mem_right _ _ ((ringPrimeRadical R).mul_mem_right _ _ hs)
    rw [hzero, add_zero]
    have hsub :
        (∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ b m = r),
          TwoSidedIdeal.Quotient.mk (ringPrimeRadical R)
            (fs.s p.1 m q.1 * A.toMatrix p.1 m * B.toMatrix m q.1)) =
        ∑ m : {m : Fin n // b m = r}, TwoSidedIdeal.Quotient.mk (ringPrimeRadical R)
          (fs.s p.1 m.1 q.1 * A.toMatrix p.1 m.1 * B.toMatrix m.1 q.1) :=
      Finset.sum_subtype (Finset.univ.filter (fun m : Fin n ↦ b m = r))
        (fun m ↦ by simp)
        (fun m ↦ TwoSidedIdeal.Quotient.mk (ringPrimeRadical R)
          (fs.s p.1 m q.1 * A.toMatrix p.1 m * B.toMatrix m q.1))
    rw [hsub]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [FactorSystem.IsBinary.s_eq_one_of_same_block hbin hb hs1 hs2
      (p.2.trans m.2.symm) (m.2.trans q.2.symm), one_mul, map_mul]
  map_zero' := by
    ext r p q
    simp
  map_add' A B := by
    ext r p q
    simp

private lemma quotientBlockHom_surjective (hbin : fs.IsBinary s) (hs : s ∈ ringPrimeRadical R)
    (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b) :
    Function.Surjective (quotientBlockHom hbin hs hR_nt hb) := by
  classical
  intro M
  let liftEntry : Fin n → Fin n → R := fun i j ↦
    if h : b i = b j then
      Classical.choose (TwoSidedIdeal.Quotient.mk_surjective (ringPrimeRadical R)
        (M (b i) ⟨i, rfl⟩ ⟨j, h.symm⟩))
    else 0
  refine ⟨FormalMatrix.ofMatrix (Matrix.of liftEntry), ?_⟩
  ext r p q
  rcases p with ⟨p, rfl⟩
  rcases q with ⟨q, hq⟩
  dsimp only [quotientBlockHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
  rw [FormalMatrix.toMatrix_ofMatrix, Matrix.of_apply]
  dsimp only [liftEntry]
  split_ifs with h
  · exact Classical.choose_spec (TwoSidedIdeal.Quotient.mk_surjective (ringPrimeRadical R)
      (M (b p) ⟨p, rfl⟩ ⟨q, hq⟩))
  · exact absurd hq.symm h

private lemma ker_quotientBlockHom (hbin : fs.IsBinary s) (hs : s ∈ ringPrimeRadical R)
    (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b) :
    TwoSidedIdeal.ker (quotientBlockHom hbin hs hR_nt hb).toNonUnitalRingHom =
      blockOffDiagRadical hbin hs hR_nt hb := by
  ext A
  rw [TwoSidedIdeal.mem_ker, mem_blockOffDiagRadical_iff hbin hs hR_nt hb]
  change quotientBlockHom hbin hs hR_nt hb A = 0 ↔ _
  simp only [funext_iff, ← Matrix.ext_iff, Pi.zero_apply, Matrix.zero_apply,
    quotientBlockHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  refine ⟨fun h i j hij ↦ h (b i) ⟨i, rfl⟩ ⟨j, hij.symm⟩,
    fun h r p q ↦ h p.1 q.1 (p.2.trans q.2.symm)⟩

private noncomputable def quotientBlockEquiv (hbin : fs.IsBinary s) (hs : s ∈ ringPrimeRadical R)
    (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b) :
    (FormalMatrix (Fin n) R fs ⧸ blockOffDiagRadical hbin hs hR_nt hb) ≃+*
      ∀ r : Fin k, Matrix {p : Fin n // b p = r} {p : Fin n // b p = r} (R ⧸ ringPrimeRadical R) :=
  (TwoSidedIdeal.quotEquivOfEq (ker_quotientBlockHom hbin hs hR_nt hb).symm).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective
      (quotientBlockHom hbin hs hR_nt hb).toNonUnitalRingHom
      (quotientBlockHom_surjective hbin hs hR_nt hb))

private lemma isSemiprime_blockOffDiagRadical (hbin : fs.IsBinary s) (hs : s ∈ ringPrimeRadical R)
    (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b) :
    (blockOffDiagRadical hbin hs hR_nt hb).IsSemiprime := by
  rw [TwoSidedIdeal.isSemiprime_iff_isSemiprimeRing_quotient]
  let e := quotientBlockEquiv hbin hs hR_nt hb
  have hpi : IsSemiprimeRing
      (∀ r : Fin k, Matrix {p : Fin n // b p = r} {p : Fin n // b p = r}
        (R ⧸ ringPrimeRadical R)) := by
    rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
    intro a ha
    funext r
    have hr : Nonempty {p : Fin n // b p = r} :=
      let ⟨p, hp⟩ := (isBlockCanonicalForm_iff _ _ _).mp hb |>.2.1 r
      ⟨⟨p, hp⟩⟩
    have hmat : IsSemiprimeRing
        (Matrix {p : Fin n // b p = r} {p : Fin n // b p = r} (R ⧸ ringPrimeRadical R)) := by
      rw [matrix_isSemiprimeRing_iff]
      exact TwoSidedIdeal.isSemiprime_iff_isSemiprimeRing_quotient.mp
        (isSemiprime_ringPrimeRadical R)
    rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero] at hmat
    refine hmat (a r) fun M ↦ ?_
    classical
    have hmul := congrFun (ha (Pi.single r M)) r
    simpa only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply] using hmul
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero] at hpi ⊢
  intro a ha
  apply e.injective
  rw [map_zero]
  refine hpi (e a) fun y ↦ ?_
  have hy := congrArg e (ha (e.symm y))
  simpa only [map_mul, e.apply_symm_apply, map_zero] using hy

private def entryRadicalIdeal : TwoSidedIdeal (FormalMatrix (Fin n) R fs) :=
  TwoSidedIdeal.mk'
    {A : FormalMatrix (Fin n) R fs | ∀ i j : Fin n, A.toMatrix i j ∈ ringPrimeRadical R}
    (fun i j ↦ by
      rw [FormalMatrix.toMatrix_zero, Matrix.zero_apply]
      exact (ringPrimeRadical R).zero_mem)
    (fun hA hB i j ↦ by
      rw [FormalMatrix.toMatrix_add, Matrix.add_apply]
      exact (ringPrimeRadical R).add_mem (hA i j) (hB i j))
    (fun hA i j ↦ by
      rw [FormalMatrix.toMatrix_neg, Matrix.neg_apply]
      exact (ringPrimeRadical R).neg_mem (hA i j))
    (fun {C A} hA i j ↦ by
      rw [FormalMatrix.toMatrix_mul_apply]
      exact sum_mem fun m _ ↦ (ringPrimeRadical R).mul_mem_left _ _ (hA m j))
    (fun {A C} hA i j ↦ by
      rw [FormalMatrix.toMatrix_mul_apply]
      exact sum_mem fun m _ ↦
        (ringPrimeRadical R).mul_mem_right _ _ ((ringPrimeRadical R).mul_mem_left _ _ (hA i m)))

@[simp]
private lemma mem_entryRadicalIdeal_iff (A : FormalMatrix (Fin n) R fs) :
    A ∈ entryRadicalIdeal (n := n) (fs := fs) ↔
      ∀ i j : Fin n, A.toMatrix i j ∈ ringPrimeRadical R :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ A

private lemma single_mem_entryRadicalIdeal {i j : Fin n} {x : R} (hx : x ∈ ringPrimeRadical R) :
    FormalMatrix.single (fs := fs) i j x ∈ entryRadicalIdeal (n := n) (fs := fs) := by
  rw [mem_entryRadicalIdeal_iff]
  intro p q
  rw [FormalMatrix.toMatrix_single]
  by_cases hp : i = p
  · subst hp
    by_cases hq : j = q
    · subst hq
      simpa using hx
    · rw [Matrix.single_apply_of_ne i j x i q (fun h : i = i ∧ j = q ↦ hq h.2)]
      exact (ringPrimeRadical R).zero_mem
  · rw [Matrix.single_apply_of_ne i j x p q (fun h : i = p ∧ j = q ↦ hp h.1)]
    exact (ringPrimeRadical R).zero_mem

private lemma entryRadicalIdeal_le_ringPrimeRadical :
    (entryRadicalIdeal (n := n) (fs := fs)) ≤
      ringPrimeRadical (FormalMatrix (Fin n) R fs) := by
  intro A hA_mem
  have hA : ∀ i j : Fin n, A.toMatrix i j ∈ ringPrimeRadical R :=
    (mem_entryRadicalIdeal_iff A).mp hA_mem
  rw [mem_ringPrimeRadical_iff]
  intro P hP
  let Q : TwoSidedIdeal R := TwoSidedIdeal.mk'
    {x : R | ∀ i j : Fin n, FormalMatrix.single i j x ∈ P}
    (fun i j ↦ by simp [P.zero_mem])
    (fun hx hy i j ↦ by
      rw [FormalMatrix.single_add]
      exact P.add_mem (hx i j) (hy i j))
    (fun hx i j ↦ by
      rw [FormalMatrix.single_neg]
      exact P.neg_mem (hx i j))
    (fun {r x} hx i j ↦ by
      have hmul : FormalMatrix.single (fs := fs) i i r * FormalMatrix.single i j x =
          FormalMatrix.single i j (r * x) := by
        simp [fs.s_self_left i j]
      rw [← hmul]
      exact P.mul_mem_left _ _ (hx i j))
    (fun {x r} hx i j ↦ by
      have hmul : FormalMatrix.single (fs := fs) i j x * FormalMatrix.single j j r =
          FormalMatrix.single i j (x * r) := by
        simp [fs.s_self_right i j]
      rw [← hmul]
      exact P.mul_mem_right _ _ (hx i j))
  have hQ_prime : Q.IsPrime := by
    rw [TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem]
    refine ⟨fun htop ↦ hP.ne_top ((P.one_mem_iff).mp ?_), fun a b hab ↦ ?_⟩
    · have h1Q : (1 : R) ∈ Q := htop ▸ TwoSidedIdeal.mem_top R
      have h1_eq : (1 : FormalMatrix (Fin n) R fs) =
          ∑ i : Fin n, FormalMatrix.single i i 1 := by
        apply FormalMatrix.ext
        intro p q
        rw [FormalMatrix.toMatrix_sum, Matrix.sum_apply]
        by_cases hpq : p = q
        · subst hpq
          rw [Finset.sum_eq_single p]
          · simp
          · intro i _ hip
            rw [FormalMatrix.toMatrix_single]
            exact Matrix.single_apply_of_ne i i (1 : R) p p (fun h ↦ hip h.1)
          · intro hp
            exact False.elim (hp (Finset.mem_univ p))
        · simp only [FormalMatrix.toMatrix_one, Matrix.one_apply_ne hpq,
            FormalMatrix.toMatrix_single]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hip : i = p
          · subst hip
            exact Matrix.single_apply_of_ne _ _ _ _ _ (fun h : i = i ∧ i = q ↦ hpq h.2)
          · exact Matrix.single_apply_of_ne _ _ _ _ _ (fun h : i = p ∧ i = q ↦ hip h.1)
      rw [h1_eq]
      exact sum_mem fun i _ ↦ (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ 1).mp h1Q i i
    · by_contra! hnot
      obtain ⟨haQ, hbQ⟩ := hnot
      rw [TwoSidedIdeal.mem_mk'] at haQ hbQ
      change ¬ ∀ i j : Fin n, FormalMatrix.single i j a ∈ P at haQ
      change ¬ ∀ i j : Fin n, FormalMatrix.single i j b ∈ P at hbQ
      push Not at haQ hbQ
      obtain ⟨i₀, j₀, haP⟩ := haQ
      obtain ⟨i₁, j₁, hbP⟩ := hbQ
      have hsand : ∃ C : FormalMatrix (Fin n) R fs,
          FormalMatrix.single (fs := fs) i₀ j₀ a * C * FormalMatrix.single i₁ j₁ b ∉ P := by
        by_contra! hall
        rcases hP.mem_or_mem_of_forall_mul_mul_mem hall with h1 | h2
        · exact haP h1
        · exact hbP h2
      obtain ⟨C, hC⟩ := hsand
      let r : R := fs.s i₀ i₁ j₁ * fs.s i₀ j₀ i₁ * C.toMatrix j₀ i₁
      have hmemQ : a * r * b ∈ Q := hab r
      have hsingle_mem : FormalMatrix.single (fs := fs) i₀ j₁ (a * r * b) ∈ P :=
        (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (a * r * b)).mp hmemQ i₀ j₁
      have hprod_eq : FormalMatrix.single (fs := fs) i₀ j₀ a * C * FormalMatrix.single i₁ j₁ b =
          FormalMatrix.single i₀ j₁ (a * r * b) := by
        rw [C.eq_sum_single, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_eq_single j₀]
        · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i₁]
          · simp only [FormalMatrix.single_mul_single]
            congr 1
            dsimp only [r]
            have hcomm : fs.s i₀ i₁ j₁ * (fs.s i₀ j₀ i₁ * a) =
                a * (fs.s i₀ i₁ j₁ * fs.s i₀ j₀ i₁) := by
              rw [← fs.s_commute_right i₀ j₀ i₁ a, ← mul_assoc,
                ← fs.s_commute_right i₀ i₁ j₁ a, mul_assoc]
            calc
              fs.s i₀ i₁ j₁ * (fs.s i₀ j₀ i₁ * a * C.toMatrix j₀ i₁) * b
                = (fs.s i₀ i₁ j₁ * (fs.s i₀ j₀ i₁ * a)) * C.toMatrix j₀ i₁ * b := by
                  simp only [mul_assoc]
              _ = a * (fs.s i₀ i₁ j₁ * fs.s i₀ j₀ i₁) * C.toMatrix j₀ i₁ * b := by
                  rw [hcomm]
              _ = a * (fs.s i₀ i₁ j₁ * fs.s i₀ j₀ i₁ * C.toMatrix j₀ i₁) * b := by
                  simp only [mul_assoc]
          · intro v _ hv
            rw [FormalMatrix.single_mul_single,
              FormalMatrix.single_mul_single_of_ne i₀ v i₁ j₁ hv]
          · intro hi₁
            exact False.elim (hi₁ (Finset.mem_univ i₁))
        · intro u _ hu
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          rw [FormalMatrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hu), zero_mul]
        · intro hj₀
          exact False.elim (hj₀ (Finset.mem_univ j₀))
      rw [hprod_eq] at hC
      exact hC hsingle_mem
  rw [A.eq_sum_single]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
  have hijQ : A.toMatrix i j ∈ Q := ringPrimeRadical_le_of_isPrime hQ_prime (hA i j)
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (A.toMatrix i j)).mp hijQ i j

private noncomputable def finChainProd (fs : FactorSystem (Fin n) R)
    {m : ℕ} (idx : Fin (m + 1) → Fin n) (val : Fin m → R) :
    FormalMatrix (Fin n) R fs :=
  (List.ofFn fun t : Fin m ↦ FormalMatrix.single (idx t.castSucc) (idx t.succ) (val t)).prod

private lemma finChainProd_zero (fs : FactorSystem (Fin n) R)
    (idx : Fin 1 → Fin n) (val : Fin 0 → R) :
    finChainProd fs idx val = 1 := by
  simp [finChainProd]

private lemma finChainProd_succ (fs : FactorSystem (Fin n) R) {m : ℕ}
    (idx : Fin (m + 2) → Fin n) (val : Fin (m + 1) → R) :
    finChainProd fs idx val =
      finChainProd fs (Fin.init idx) (Fin.init val) *
        FormalMatrix.single
          (idx (Fin.last m).castSucc) (idx (Fin.last m).succ) (val (Fin.last m)) := by
  let f : Fin (m + 1) → FormalMatrix (Fin n) R fs :=
    fun t ↦ FormalMatrix.single (idx t.castSucc) (idx t.succ) (val t)
  have hofFn : List.ofFn f = List.ofFn (Fin.init f) ++ [f (Fin.last m)] := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
      split_ifs with hlt
      · rfl
      · have heq : i = m := by
          simp only [List.length_ofFn] at hi₁
          omega
        subst heq
        rfl
  change (List.ofFn f).prod = (List.ofFn (Fin.init f)).prod * f (Fin.last m)
  rw [hofFn, List.prod_append, List.prod_singleton]

private lemma finChainProd_snoc (fs : FactorSystem (Fin n) R) {m : ℕ}
    (idx : Fin (m + 1) → Fin n) (val : Fin m → R) (j : Fin n) (a : R) :
    finChainProd fs (Fin.snoc idx j) (Fin.snoc val a) =
      finChainProd fs idx val * FormalMatrix.single (idx (Fin.last m)) j a := by
  rw [finChainProd_succ]
  simp [Fin.init_snoc, Fin.snoc_last]

private lemma finChainProd_mem_pow (hbin : fs.IsBinary s) (hs : s ∈ ringPrimeRadical R)
    (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b) :
    ∀ {m : ℕ} (idx : Fin (m + 1) → Fin n) (val : Fin m → R),
      (∀ t : Fin m, b (idx t.castSucc) ≠ b (idx t.succ)) →
      finChainProd fs idx val ∈ (blockOffDiagRadical hbin hs hR_nt hb) ^ m
  | 0, idx, val, _ => by
    rw [finChainProd_zero, pow_zero, TwoSidedIdeal.one_eq_top]
    exact TwoSidedIdeal.mem_top _
  | m + 1, idx, val, hdiff => by
    rw [pow_succ, finChainProd_succ]
    refine TwoSidedIdeal.mul_mem_mul
      (finChainProd_mem_pow hbin hs hR_nt hb (Fin.init idx) (Fin.init val) fun t ↦ hdiff t.castSucc)
      ((mem_blockOffDiagRadical_iff hbin hs hR_nt hb _).mpr fun p q hpq ↦ ?_)
    rw [FormalMatrix.toMatrix_single]
    by_cases hp : idx (Fin.last m).castSucc = p
    · subst hp
      by_cases hq : idx (Fin.last m).succ = q
      · subst hq
        exact False.elim (hdiff (Fin.last m) hpq)
      · rw [Matrix.single_apply_of_ne _ _ _ _ _
          (fun h : idx (Fin.last m).castSucc = idx (Fin.last m).castSucc ∧
            idx (Fin.last m).succ = q ↦ hq h.2)]
        exact (ringPrimeRadical R).zero_mem
    · rw [Matrix.single_apply_of_ne _ _ _ _ _
        (fun h : idx (Fin.last m).castSucc = p ∧ idx (Fin.last m).succ = q ↦ hp h.1)]
      exact (ringPrimeRadical R).zero_mem

private lemma finChainProd_eq_single_of_pos (fs : FactorSystem (Fin n) R) :
    ∀ {m : ℕ} (_hm : 1 ≤ m) (idx : Fin (m + 1) → Fin n) (val : Fin m → R),
      ∃ c : R, finChainProd fs idx val = FormalMatrix.single (idx 0) (idx (Fin.last m)) c
  | 0, hm, _, _ => by omega
  | 1, _, idx, val => by
    refine ⟨val 0, ?_⟩
    rw [finChainProd_succ, finChainProd_zero, one_mul]
    rfl
  | m + 2, _, idx, val => by
    obtain ⟨c, hc⟩ := finChainProd_eq_single_of_pos fs (by omega : 1 ≤ m + 1)
      (Fin.init idx) (Fin.init val)
    refine ⟨fs.s (idx 0) (idx (Fin.last (m + 1)).castSucc) (idx (Fin.last (m + 1)).succ) *
      c * val (Fin.last (m + 1)), ?_⟩
    have hinit0 : Fin.init idx 0 = idx 0 := rfl
    have hinitLast : Fin.init idx (Fin.last (m + 1)) = idx (Fin.last (m + 1)).castSucc := rfl
    have hlastSucc : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
    rw [finChainProd_succ, hc, hinit0, hinitLast, FormalMatrix.single_mul_single, hlastSucc]

private lemma finChainProd_split (fs : FactorSystem (Fin n) R) {m : ℕ} (u : ℕ) (hu : u ≤ m)
    (idx : Fin (m + 1) → Fin n) (val : Fin m → R) :
    finChainProd fs idx val =
      finChainProd fs (fun t : Fin (u + 1) ↦ idx ⟨t.1, by have := t.2; omega⟩)
        (fun t : Fin u ↦ val ⟨t.1, by have := t.2; omega⟩) *
      finChainProd fs (fun t : Fin ((m - u) + 1) ↦ idx ⟨u + t.1, by have := t.2; omega⟩)
        (fun t : Fin (m - u) ↦ val ⟨u + t.1, by have := t.2; omega⟩) := by
  let l : List (FormalMatrix (Fin n) R fs) :=
    List.ofFn fun t : Fin m ↦ FormalMatrix.single (idx t.castSucc) (idx t.succ) (val t)
  have htake :
      l.take u = List.ofFn fun t : Fin u ↦
        FormalMatrix.single (idx ⟨t.1, by have := t.2; omega⟩)
          (idx ⟨t.1 + 1, by have := t.2; omega⟩) (val ⟨t.1, by have := t.2; omega⟩) := by
    apply List.ext_getElem
    · simp [l, hu]
    · intro i hi₁ hi₂
      simp [l]
  have hdrop :
      l.drop u = List.ofFn fun t : Fin (m - u) ↦
        FormalMatrix.single (idx ⟨u + t.1, by have := t.2; omega⟩)
          (idx ⟨u + t.1 + 1, by have := t.2; omega⟩) (val ⟨u + t.1, by have := t.2; omega⟩) := by
    apply List.ext_getElem
    · simp [l]
    · intro i hi₁ hi₂
      simp only [l, List.getElem_drop, List.getElem_ofFn, Fin.castSucc_mk, Fin.succ_mk]
  calc
    finChainProd fs idx val = l.prod := rfl
    _ = (l.take u ++ l.drop u).prod := by rw [List.take_append_drop]
    _ = (l.take u).prod * (l.drop u).prod := List.prod_append
    _ = _ := by
      rw [htake, hdrop]
      rfl

private lemma finChainProd_mem_entryRadical_of_not_injective
    (hbin : fs.IsBinary s) (hs : s ∈ ringPrimeRadical R)
    (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b) :
    ∀ {m : ℕ} (_hm : 1 ≤ m) (idx : Fin (m + 1) → Fin n) (val : Fin m → R),
      (∀ t : Fin m, b (idx t.castSucc) ≠ b (idx t.succ)) →
      ¬ Function.Injective (b ∘ idx) →
      finChainProd fs idx val ∈ entryRadicalIdeal (n := n) (fs := fs)
  | 0, hm, _, _, _, _ => by omega
  | m + 1, _, idx, val, hdiff, hnot_inj => by
    by_cases hinit_inj : Function.Injective (b ∘ Fin.init idx)
    · have hex_u : ∃ u : Fin (m + 1), b (idx u.castSucc) = b (idx (Fin.last (m + 1))) := by
        by_contra! hall
        apply hnot_inj
        intro a c hac
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp a.2) with ha | ha <;>
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp c.2) with hc | hc
        · have heq : (⟨a.1, ha⟩ : Fin (m + 1)) = ⟨c.1, hc⟩ :=
            hinit_inj (a₁ := ⟨a.1, ha⟩) (a₂ := ⟨c.1, hc⟩) hac
          exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) heq)
        · have hc' : c = Fin.last (m + 1) := Fin.ext hc
          subst hc'
          exact False.elim (hall ⟨a.1, ha⟩ hac)
        · have ha' : a = Fin.last (m + 1) := Fin.ext ha
          subst ha'
          exact False.elim (hall ⟨c.1, hc⟩ hac.symm)
        · exact Fin.ext (ha.trans hc.symm)
      obtain ⟨u, hu_eq⟩ := hex_u
      have hu_le : u.1 ≤ m + 1 := Nat.le_of_lt u.2
      rw [finChainProd_split fs u.1 hu_le idx val]
      refine (entryRadicalIdeal (n := n) (fs := fs)).mul_mem_left _ _ ?_
      let idx₂ : Fin ((m + 1 - u.1) + 1) → Fin n :=
        fun t ↦ idx ⟨u.1 + t.1, by have := t.2; omega⟩
      let val₂ : Fin (m + 1 - u.1) → R :=
        fun t ↦ val ⟨u.1 + t.1, by have := t.2; omega⟩
      have hdiff₂ : ∀ t : Fin (m + 1 - u.1), b (idx₂ t.castSucc) ≠ b (idx₂ t.succ) := by
        intro t
        exact hdiff ⟨u.1 + t.1, by have := t.2; omega⟩
      have hpow₂ := finChainProd_mem_pow hbin hs hR_nt hb idx₂ val₂ hdiff₂
      have hmem₂ : finChainProd fs idx₂ val₂ ∈ blockOffDiagRadical hbin hs hR_nt hb :=
        (TwoSidedIdeal.pow_le_self (by omega : m + 1 - u.1 ≠ 0)) hpow₂
      obtain ⟨c₂, hc₂⟩ := finChainProd_eq_single_of_pos fs (by omega : 1 ≤ m + 1 - u.1) idx₂ val₂
      rw [hc₂] at hmem₂ ⊢
      have hb_ends : b (idx₂ 0) = b (idx₂ (Fin.last (m + 1 - u.1))) := by
        have h0 : idx₂ 0 = idx u.castSucc := congrArg idx (Fin.ext (by simp))
        have hlast : idx₂ (Fin.last (m + 1 - u.1)) = idx (Fin.last (m + 1)) :=
          congrArg idx (Fin.ext (by dsimp [idx₂, Fin.last]; omega))
        rw [h0, hlast, hu_eq]
      have hc₂_rad : c₂ ∈ ringPrimeRadical R := by
        have h1 := (mem_blockOffDiagRadical_iff hbin hs hR_nt hb _).mp hmem₂
          (idx₂ 0) (idx₂ (Fin.last (m + 1 - u.1))) hb_ends
        rw [FormalMatrix.toMatrix_single, Matrix.single_apply_same] at h1
        exact h1
      exact single_mem_entryRadicalIdeal hc₂_rad
    · have hm1 : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · exfalso
          apply hinit_inj
          intro a c _
          exact Fin.ext (by omega)
        · omega
      rw [finChainProd_succ]
      exact (entryRadicalIdeal (n := n) (fs := fs)).mul_mem_right _ _
        (finChainProd_mem_entryRadical_of_not_injective hbin hs hR_nt hb hm1
          (Fin.init idx) (Fin.init val) (fun t ↦ hdiff t.castSucc) hinit_inj)

private noncomputable def blockDiagPart (b : Fin n → Fin k) (A : FormalMatrix (Fin n) R fs) :
    FormalMatrix (Fin n) R fs :=
  FormalMatrix.ofMatrix (Matrix.of fun i j ↦ if b i = b j then A.toMatrix i j else 0)

private noncomputable def blockOffDiagPart (b : Fin n → Fin k) (A : FormalMatrix (Fin n) R fs) :
    FormalMatrix (Fin n) R fs :=
  FormalMatrix.ofMatrix (Matrix.of fun i j ↦ if b i = b j then 0 else A.toMatrix i j)

private lemma eq_blockDiagPart_add_blockOffDiagPart (b : Fin n → Fin k)
    (A : FormalMatrix (Fin n) R fs) :
    A = blockDiagPart b A + blockOffDiagPart b A := by
  apply FormalMatrix.ext
  intro i j
  dsimp only [blockDiagPart, blockOffDiagPart]
  simp only [FormalMatrix.toMatrix_add, FormalMatrix.toMatrix_ofMatrix, Matrix.add_apply,
    Matrix.of_apply]
  split_ifs <;> simp

private lemma blockOffDiagPart_eq_sum (b : Fin n → Fin k) (A : FormalMatrix (Fin n) R fs) :
    blockOffDiagPart b A =
      ∑ i : Fin n, ∑ j : Fin n,
        if b i = b j then 0 else FormalMatrix.single i j (A.toMatrix i j) := by
  apply FormalMatrix.ext
  intro p q
  dsimp only [blockOffDiagPart]
  simp only [FormalMatrix.toMatrix_ofMatrix, Matrix.of_apply, FormalMatrix.toMatrix_sum,
    Matrix.sum_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · split_ifs
      · simp
      · simp [FormalMatrix.toMatrix_single, Matrix.single_apply_same]
    · intro j _ hjq
      split_ifs
      · simp
      · rw [FormalMatrix.toMatrix_single,
          Matrix.single_apply_of_ne p j (A.toMatrix p j) p q (fun h ↦ hjq h.2)]
    · intro hq
      exact False.elim (hq (Finset.mem_univ q))
  · intro i _ hip
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs
    · simp
    · rw [FormalMatrix.toMatrix_single,
        Matrix.single_apply_of_ne i j (A.toMatrix i j) p q (fun h ↦ hip h.1)]
  · intro hp
    exact False.elim (hp (Finset.mem_univ p))

private lemma blockDiagPart_mem_entryRadical (hbin : fs.IsBinary s)
    (hs : s ∈ ringPrimeRadical R) (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b)
    {A : FormalMatrix (Fin n) R fs} (hA : A ∈ blockOffDiagRadical hbin hs hR_nt hb) :
    blockDiagPart b A ∈ entryRadicalIdeal (n := n) (fs := fs) := by
  refine (mem_entryRadicalIdeal_iff _).mpr fun i j ↦ ?_
  dsimp only [blockDiagPart]
  rw [FormalMatrix.toMatrix_ofMatrix, Matrix.of_apply]
  split_ifs with hij
  · exact (mem_blockOffDiagRadical_iff hbin hs hR_nt hb A).mp hA i j hij
  · exact (ringPrimeRadical R).zero_mem

private def offDiagChainSubgroup (fs : FactorSystem (Fin n) R) (b : Fin n → Fin k) (m : ℕ) :
    AddSubgroup (FormalMatrix (Fin n) R fs) :=
  AddSubgroup.closure {A : FormalMatrix (Fin n) R fs |
    ∃ (idx : Fin (m + 1) → Fin n) (val : Fin m → R),
      (∀ t : Fin m, b (idx t.castSucc) ≠ b (idx t.succ)) ∧
      A = finChainProd fs idx val}

private lemma offDiagChainSubgroup_mul_single {m : ℕ} (hm : 1 ≤ m)
    {X : FormalMatrix (Fin n) R fs} (hX : X ∈ offDiagChainSubgroup fs b m)
    {p q : Fin n} (hpq : b p ≠ b q) (a : R) :
    X * FormalMatrix.single p q a ∈ offDiagChainSubgroup fs b (m + 1) := by
  induction hX using AddSubgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨idx, val, hdiff, rfl⟩
    by_cases hp : idx (Fin.last m) = p
    · subst hp
      let idx' : Fin (m + 2) → Fin n := Fin.snoc idx q
      let val' : Fin (m + 1) → R := Fin.snoc val a
      refine AddSubgroup.subset_closure ⟨idx', val', fun t ↦ ?_, ?_⟩
      · induction t using Fin.lastCases with
        | last =>
          have h1 : idx' (Fin.last m).castSucc = idx (Fin.last m) := by simp [idx']
          have h2 : idx' (Fin.last m).succ = q := by simp [idx']
          rw [h1, h2]
          exact hpq
        | cast t' =>
          have h1 : idx' t'.castSucc.castSucc = idx t'.castSucc := by simp [idx']
          have h2 : idx' t'.castSucc.succ = idx t'.succ := by
            simp [idx', ← Fin.castSucc_succ]
          rw [h1, h2]
          exact hdiff t'
      · exact (finChainProd_snoc fs idx val q a).symm
    · obtain ⟨c, hc⟩ := finChainProd_eq_single_of_pos fs hm idx val
      rw [hc, FormalMatrix.single_mul_single_of_ne _ _ _ _ hp]
      exact (offDiagChainSubgroup fs b (m + 1)).zero_mem
  | zero =>
    rw [zero_mul]
    exact (offDiagChainSubgroup fs b (m + 1)).zero_mem
  | add _ _ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact (offDiagChainSubgroup fs b (m + 1)).add_mem ih₁ ih₂
  | neg _ _ ih =>
    rw [neg_mul]
    exact (offDiagChainSubgroup fs b (m + 1)).neg_mem ih

/-- **Prime radical of an $(s1)$-formal matrix ring in canonical block form** (Theorem 3.1.1,
lines 148–157): when `s ∈ ringPrimeRadical R` and `R ⧸ ringPrimeRadical R` is nontrivial, the prime
radical of `FormalMatrix (Fin n) R fs` equals `blockOffDiagRadical`. -/
theorem ringPrimeRadical_formalMatrix_eq (hbin : fs.IsBinary s)
    (hs : s ∈ ringPrimeRadical R) (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b) :
    ringPrimeRadical (FormalMatrix (Fin n) R fs) = blockOffDiagRadical hbin hs hR_nt hb := by
  refine le_antisymm ?_ ?_
  · have hsemi := isSemiprime_blockOffDiagRadical hbin hs hR_nt hb
    rw [← TwoSidedIdeal.isSemiprime_iff_primeRadical_eq_self.mp hsemi]
    exact TwoSidedIdeal.primeRadical_mono bot_le
  · rcases eq_or_ne n 0 with rfl | hn0
    · intro A _
      have hsub : Subsingleton (FormalMatrix (Fin 0) R fs) :=
        ⟨fun X Y ↦ by apply FormalMatrix.ext; intro i; exact Fin.elim0 i⟩
      rw [Subsingleton.elim A 0]
      exact (ringPrimeRadical _).zero_mem
    · have hk_pos : 1 ≤ k := by
        have h0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
        exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt (b h0).2)
      let M₀ : TwoSidedIdeal (FormalMatrix (Fin n) R fs) := entryRadicalIdeal
      have hpow_mem : ∀ (m : ℕ) (A : FormalMatrix (Fin n) R fs),
          A ∈ (blockOffDiagRadical hbin hs hR_nt hb) ^ (m + 1) →
          ∃ (D C : FormalMatrix (Fin n) R fs),
            D ∈ M₀ ∧ C ∈ offDiagChainSubgroup fs b (m + 1) ∧ A = D + C := by
        intro m
        induction m with
        | zero =>
          intro A hA
          rw [pow_one] at hA
          refine ⟨blockDiagPart b A, blockOffDiagPart b A,
            blockDiagPart_mem_entryRadical hbin hs hR_nt hb hA, ?_,
            eq_blockDiagPart_add_blockOffDiagPart b A⟩
          rw [blockOffDiagPart_eq_sum]
          refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
          split_ifs with hij
          · exact (offDiagChainSubgroup fs b 1).zero_mem
          · refine AddSubgroup.subset_closure ⟨![i, j], fun _ ↦ A.toMatrix i j, fun t ↦ ?_, ?_⟩
            · fin_cases t
              simpa using hij
            · rw [finChainProd_succ, finChainProd_zero, one_mul]
              rfl
        | succ m ihm =>
          intro A hA
          rw [pow_succ] at hA
          refine TwoSidedIdeal.mul_induction_on hA ?_ ?_ ?_ ?_
          · intro X hX Y hY
            obtain ⟨D, C, hD, hC, rfl⟩ := ihm X hX
            refine ⟨D * Y + C * blockDiagPart b Y, C * blockOffDiagPart b Y,
              M₀.add_mem (M₀.mul_mem_right _ _ hD)
                (M₀.mul_mem_left _ _ (blockDiagPart_mem_entryRadical hbin hs hR_nt hb hY)),
              ?_, ?_⟩
            · rw [blockOffDiagPart_eq_sum, Finset.mul_sum]
              refine sum_mem fun p _ ↦ ?_
              rw [Finset.mul_sum]
              refine sum_mem fun q _ ↦ ?_
              split_ifs with hpq
              · rw [mul_zero]
                exact (offDiagChainSubgroup fs b (m + 2)).zero_mem
              · exact offDiagChainSubgroup_mul_single (by omega) hC hpq (Y.toMatrix p q)
            · rw [add_mul, add_assoc, ← mul_add C, ← eq_blockDiagPart_add_blockOffDiagPart]
          · exact ⟨0, 0, M₀.zero_mem, (offDiagChainSubgroup fs b (m + 2)).zero_mem,
              (add_zero 0).symm⟩
          · rintro X Y ⟨D₁, C₁, hD₁, hC₁, rfl⟩ ⟨D₂, C₂, hD₂, hC₂, rfl⟩
            exact ⟨D₁ + D₂, C₁ + C₂, M₀.add_mem hD₁ hD₂,
              (offDiagChainSubgroup fs b (m + 2)).add_mem hC₁ hC₂, add_add_add_comm _ _ _ _⟩
          · rintro X ⟨D, C, hD, hC, rfl⟩
            exact ⟨-D, -C, M₀.neg_mem hD, (offDiagChainSubgroup fs b (m + 2)).neg_mem hC,
              neg_add D C⟩
      have hchain_k : ∀ C ∈ offDiagChainSubgroup fs b k, C ∈ M₀ := by
        intro C hC
        induction hC using AddSubgroup.closure_induction with
        | mem _ h =>
          rcases h with ⟨idx, val, hdiff, rfl⟩
          refine finChainProd_mem_entryRadical_of_not_injective hbin hs hR_nt hb
            hk_pos idx val hdiff fun hinj ↦ ?_
          have hcard := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin] at hcard
          omega
        | zero => exact M₀.zero_mem
        | add _ _ _ _ ih₁ ih₂ => exact M₀.add_mem ih₁ ih₂
        | neg _ _ ih => exact M₀.neg_mem ih
      have hpow : (blockOffDiagRadical hbin hs hR_nt hb) ^ k ≤
          ringPrimeRadical (FormalMatrix (Fin n) R fs) := by
        intro A hA
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [show (blockOffDiagRadical hbin hs hR_nt hb) ^ k =
          (blockOffDiagRadical hbin hs hR_nt hb) ^ (k' + 1) from congrArg _ hk'] at hA
        obtain ⟨D, C, hD, hC, rfl⟩ := hpow_mem k' A hA
        have hC' : C ∈ offDiagChainSubgroup fs b k := hk'.symm ▸ hC
        exact entryRadicalIdeal_le_ringPrimeRadical (M₀.add_mem hD (hchain_k C hC'))
      exact le_ringPrimeRadical_of_pow_le hpow

/-- **Quotient of an $(s1)$-formal matrix ring by its prime radical** (Equation on line 154):
when `s ∈ ringPrimeRadical R`, `R ⧸ ringPrimeRadical R` is nontrivial, and
`fs.principalFactorMatrix` is in canonical block form with block map `b : Fin n → Fin k`, the
quotient `FormalMatrix (Fin n) R fs ⧸ ringPrimeRadical (FormalMatrix (Fin n) R fs)` is
ring-isomorphic to
`∀ r : Fin k, Matrix {p : Fin n // b p = r} {p : Fin n // b p = r} (R ⧸ ringPrimeRadical R)`. -/
noncomputable def quotientPrimeRadicalRingEquiv (hbin : fs.IsBinary s)
    (hs : s ∈ ringPrimeRadical R) (hR_nt : Nontrivial (R ⧸ ringPrimeRadical R))
    (hb : IsBlockCanonicalForm s fs.principalFactorMatrix b) :
    (FormalMatrix (Fin n) R fs ⧸ ringPrimeRadical (FormalMatrix (Fin n) R fs)) ≃+*
      ∀ r : Fin k, Matrix {p : Fin n // b p = r} {p : Fin n // b p = r} (R ⧸ ringPrimeRadical R) :=
  (TwoSidedIdeal.quotEquivOfEq (ringPrimeRadical_formalMatrix_eq hbin hs hR_nt hb)).trans
    (quotientBlockEquiv hbin hs hR_nt hb)

end PrimeRadicalFormalMatrix

end Papers.arxiv_2301_03219
