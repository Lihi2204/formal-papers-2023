module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, Han-Bom Moon, Peter Wu,
   "Distribution of the number of zeros of polynomials over a finite field", arXiv:2308.14580,
   https://arxiv.org/abs/2308.14580, DOI: https://doi.org/10.2140/involve.2025.18.707. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2308_14580.Samples
public import Papers.arxiv_2308_14580.UniformMoments

import Mathlib.Data.Nat.Squarefree
import Papers.arxiv_2308_14580.AffineMean
import Papers.arxiv_2308_14580.Interpolation
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Squarefree modular zero counts and CRT stabilization (`arXiv:2308.14580`, Section 5)

Formalization of the squarefree Chinese Remainder Theorem remarks and conjecture in Section 5
(`\label{rmk: squarefree}`, lines 554–573) of *Distribution of the
number of zeros of polynomials over a finite field* (`arXiv:2308.14580`):

1. CRT polynomial space equivalences (`restrictDegreePiEquiv`, `restrictDegreeZModEquivPi`) and
   multiplicative factorization of `evalZeroCount` over `m.primeFactors`.
2. Product uniform law (`map_restrictDegreeZModEquivPi_uniformOn_univ`), mutual independence of
   prime-factor reductions (`iIndepFun_restrictDegreeZModEquivPi`,
   `iIndepFun_evalZeroCount_restrictDegreeZModEquivPi`), and product distribution identity
   (`identDistrib_evalZeroCount_zmod_pi_prod`).
3. Proof of `\label{conj: squarefree}` under standard Lean axioms: expectation
   `m ^ ((n : ℤ) - 1)` (`m ^ (n - 1)` for `1 ≤ n`) and distributional stabilization for
   `∀ p ∈ m.primeFactors, p - 1 ≤ d` (and threshold `m.primeFactors.max' _ - 1 ≤ d` for `1 < m`),
   together with a joint `ZMod 6` non-vacuity witness.

## Main declarations

- `Papers.arxiv_2308_14580.restrictDegreePiEquiv`,
  `Papers.arxiv_2308_14580.restrictDegreePiEquiv_apply`,
  `Papers.arxiv_2308_14580.restrictDegreePiEquiv_symm_apply`,
  `Papers.arxiv_2308_14580.eval_restrictDegreePiEquiv`,
  `Papers.arxiv_2308_14580.evalZeroCount_restrictDegreePiEquiv`
- `Papers.arxiv_2308_14580.zmodEquivPiOfSquarefree`,
  `Papers.arxiv_2308_14580.zmodEquivPiOfSquarefree_apply`,
  `Papers.arxiv_2308_14580.restrictDegreeZModEquivPi`,
  `Papers.arxiv_2308_14580.restrictDegreeZModEquivPi_apply`,
  `Papers.arxiv_2308_14580.restrictDegreeZModEquivPi_symm_apply`,
  `Papers.arxiv_2308_14580.map_castHom_restrictDegreeZModEquivPi_symm`,
  `Papers.arxiv_2308_14580.evalZeroCount_restrictDegreeZModEquivPi`
- `Papers.arxiv_2308_14580.map_restrictDegreeZModEquivPi_uniformOn_univ`,
  `Papers.arxiv_2308_14580.iIndepFun_restrictDegreeZModEquivPi`,
  `Papers.arxiv_2308_14580.iIndepFun_evalZeroCount_restrictDegreeZModEquivPi`,
  `Papers.arxiv_2308_14580.identDistrib_evalZeroCount_zmod_pi_prod`
- `Papers.arxiv_2308_14580.expectation_evalZeroCount_zmod`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_zmod_of_pos`,
  `Papers.arxiv_2308_14580.map_evalZeroCount_zmod_eq_of_squarefree`,
  `Papers.arxiv_2308_14580.identDistrib_evalZeroCount_zmod_of_squarefree`,
  `Papers.arxiv_2308_14580.probReal_evalZeroCount_zmod_eq_of_squarefree`,
  `Papers.arxiv_2308_14580.identDistrib_evalZeroCount_zmod_of_squarefree_max'`,
  `Papers.arxiv_2308_14580.probReal_evalZeroCount_zmod_eq_of_squarefree_max'`,
  `Papers.arxiv_2308_14580.squarefreeZeros_witness`

## Source correspondence

`Probability_distribution.tex` (Section 5, lines 554–573):
- `\label{rmk: squarefree}`: `restrictDegreePiEquiv`, `restrictDegreeZModEquivPi`,
  `evalZeroCount_restrictDegreeZModEquivPi`, `iIndepFun_restrictDegreeZModEquivPi`,
  `iIndepFun_evalZeroCount_restrictDegreeZModEquivPi`, `identDistrib_evalZeroCount_zmod_pi_prod`.
- `\label{conj: squarefree}`: `expectation_evalZeroCount_zmod`,
  `expectation_evalZeroCount_zmod_of_pos`, `map_evalZeroCount_zmod_eq_of_squarefree`,
  `identDistrib_evalZeroCount_zmod_of_squarefree`, `probReal_evalZeroCount_zmod_eq_of_squarefree`,
  `identDistrib_evalZeroCount_zmod_of_squarefree_max'`,
  `probReal_evalZeroCount_zmod_eq_of_squarefree_max'`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14580

open MeasureTheory MvPolynomial ProbabilityTheory
open scoped FiniteFieldPolyZeros

/-! ### 1. CRT isomorphism on bounded-degree polynomial spaces -/

private lemma map_mem_restrictDegree {σ A B : Type*} [CommSemiring A] [CommSemiring B]
    {d : ℕ} (φ : A →+* B) {p : MvPolynomial σ A} (hp : p ∈ restrictDegree σ A d) :
    map φ p ∈ restrictDegree σ B d := by
  rw [mem_restrictDegree] at hp ⊢
  exact fun s hs i ↦ hp s (support_map_subset _ _ hs) i

section PiEquiv

variable {ι : Type*} [Fintype ι] {d : ℕ} {R : Type*} {S : ι → Type*}
  [CommRing R] [∀ i, CommRing (S i)]

/-- Additive equivalence identifying `MvPolynomial.restrictDegree σ R d` with
`Π i, MvPolynomial.restrictDegree σ (S i) d` induced by `e : R ≃+* Π i, S i`. -/
def restrictDegreePiEquiv {σ : Type*} (e : R ≃+* Π i, S i) :
    restrictDegree σ R d ≃+ (Π i, restrictDegree σ (S i) d) where
  toFun f i := ⟨map ((Pi.evalRingHom S i).comp e.toRingHom) f.1, map_mem_restrictDegree _ f.2⟩
  invFun g := by
    classical
    let supp := Finset.univ.biUnion fun i ↦ (g i).1.support
    let p : MvPolynomial σ R := ∑ s ∈ supp, monomial s (e.symm fun i ↦ (g i).1.coeff s)
    refine ⟨p, (mem_restrictDegree _ _ _).mpr fun s hs i ↦ ?_⟩
    have hsub : s ∈ supp := by
      by_contra hns
      refine notMem_support_iff.mpr ?_ hs
      dsimp only [p]
      rw [coeff_sum]
      exact Finset.sum_eq_zero fun t ht ↦ by
        rw [coeff_monomial, ite_eq_right_iff]
        exact fun h ↦ absurd h (fun hts ↦ hns (hts ▸ ht))
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hsub
    exact (mem_restrictDegree _ _ _).mp (g j).2 s hj i
  map_add' _ _ := by ext i : 2; simp
  left_inv f := by
    classical
    apply Subtype.ext
    ext s
    dsimp only
    rw [coeff_sum]
    have hcoeff (t : σ →₀ ℕ) : (monomial t (e.symm fun i ↦
        (map ((Pi.evalRingHom S i).comp e.toRingHom) f.1).coeff t)).coeff s =
        if t = s then f.1.coeff s else 0 := by
      rw [coeff_monomial]
      split_ifs with hts
      · subst hts
        simp_rw [coeff_map, RingHom.comp_apply, Pi.evalRingHom_apply,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        exact e.symm_apply_apply _
      · rfl
    simp_rw [hcoeff, Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · have he0 : e (f.1.coeff s) = 0 := funext fun i ↦ by
        simpa [notMem_support_iff, coeff_map] using
          fun hm ↦ hs (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)
      exact (e.injective (by rw [he0, map_zero])).symm
  right_inv g := by
    classical
    ext i s
    dsimp only
    rw [coeff_map, RingHom.comp_apply, Pi.evalRingHom_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, coeff_sum]
    have hcoeff (t : σ →₀ ℕ) : (monomial t (e.symm fun j ↦ (g j).1.coeff t)).coeff s =
        if t = s then e.symm fun j ↦ (g j).1.coeff s else 0 := by
      rw [coeff_monomial]
      split_ifs with hts <;> simp_all
    simp_rw [hcoeff, Finset.sum_ite_eq']
    split_ifs with hs
    · change e (e.symm fun j ↦ (g j).1.coeff s) i = (g i).1.coeff s
      rw [e.apply_symm_apply]
    · rw [map_zero, Pi.zero_apply, notMem_support_iff.mp fun hm ↦
        hs (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)]

@[simp]
theorem restrictDegreePiEquiv_apply {σ : Type*} (e : R ≃+* Π i, S i)
    (f : restrictDegree σ R d) (i : ι) :
    (restrictDegreePiEquiv e f i : MvPolynomial σ (S i)) =
      map ((Pi.evalRingHom S i).comp e.toRingHom) f.1 :=
  (rfl)

@[simp]
theorem restrictDegreePiEquiv_symm_apply {σ : Type*} (e : R ≃+* Π i, S i)
    (g : Π i, restrictDegree σ (S i) d) (s : σ →₀ ℕ) :
    ((restrictDegreePiEquiv e).symm g : MvPolynomial σ R).coeff s =
      e.symm (fun i ↦ (g i : MvPolynomial σ (S i)).coeff s) := by
  refine e.eq_symm_apply.mpr (funext fun i ↦ ?_)
  have hi := congrArg (fun h : Π j, restrictDegree σ (S j) d ↦
    (h i : MvPolynomial σ (S i)).coeff s) ((restrictDegreePiEquiv e).apply_symm_apply g)
  rwa [restrictDegreePiEquiv_apply, coeff_map] at hi

/-- Evaluating the `i`-th coordinate polynomial of `restrictDegreePiEquiv e f` at
`fun j ↦ e (x j) i` equals `e (eval x f.1) i`. -/
theorem eval_restrictDegreePiEquiv {σ : Type*} (e : R ≃+* Π i, S i)
    (f : restrictDegree σ R d) (x : σ → R) (i : ι) :
    eval (fun j ↦ e (x j) i) (restrictDegreePiEquiv e f i : MvPolynomial σ (S i)) =
      e (eval x f.1) i := by
  rw [restrictDegreePiEquiv_apply, eval_map]
  change eval₂ ((Pi.evalRingHom S i).comp e.toRingHom)
      (fun j ↦ ((Pi.evalRingHom S i).comp e.toRingHom) (x j)) f.1 =
    ((Pi.evalRingHom S i).comp e.toRingHom) (eval x f.1)
  rw [← eval₂_id f.1, hom_eval₂]
  rfl

/-- Under `e : R ≃+* Π i, S i`, `evalZeroCount` factors multiplicatively over `ι`. -/
theorem evalZeroCount_restrictDegreePiEquiv {n : ℕ} (e : R ≃+* Π i, S i)
    (f : restrictDegree (Fin n) R d) :
    evalZeroCount f.1 = ∏ i : ι, evalZeroCount (restrictDegreePiEquiv e f i).1 := by
  rw [evalZeroCount_def]
  simp_rw [evalZeroCount_def]
  let eqvPts : (Fin n → R) ≃ (Π i : ι, Fin n → S i) :=
    ⟨fun x i j ↦ e (x j) i, fun y j ↦ e.symm (fun i ↦ y i j),
     fun x ↦ funext fun j ↦ e.symm_apply_apply (x j),
     fun y ↦ funext fun i ↦ funext fun j ↦ congrFun (e.apply_symm_apply (fun k ↦ y k j)) i⟩
  have hiff (x : Fin n → R) : eval x f.1 = 0 ↔
      ∀ i : ι, eval (eqvPts x i) (restrictDegreePiEquiv e f i).1 = 0 := by
    rw [← e.map_eq_zero_iff]
    dsimp [eqvPts]
    simp_rw [eval_restrictDegreePiEquiv]
    exact funext_iff
  let eqvZeros : {x : Fin n → R // eval x f.1 = 0} ≃
      Π i : ι, {y : Fin n → S i // eval y (restrictDegreePiEquiv e f i).1 = 0} :=
    ⟨fun x i ↦ ⟨eqvPts x.1 i, (hiff x.1).mp x.2 i⟩, fun y ↦ ⟨eqvPts.symm (fun i ↦ (y i).1),
      (hiff _).mpr fun i ↦ by simpa [eqvPts.apply_symm_apply] using (y i).2⟩,
     fun x ↦ Subtype.ext (eqvPts.symm_apply_apply x.1),
     fun y ↦ funext fun i ↦ Subtype.ext (congrFun (eqvPts.apply_symm_apply _) i)⟩
  rw [Nat.card_congr eqvZeros, Nat.card_pi]

end PiEquiv

/-- Chinese Remainder Theorem ring isomorphism `ZMod m ≃+* Π p : m.primeFactors, ZMod (p : ℕ)`
for nonzero squarefree `m`. -/
def zmodEquivPiOfSquarefree {m : ℕ} (hm : m ≠ 0) (hsq : Squarefree m) :
    ZMod m ≃+* Π p : m.primeFactors, ZMod (p : ℕ) :=
  (ZMod.equivPi m hm).trans (RingEquiv.piCongrRight fun p ↦ ZMod.ringEquivCongr (by
    rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors p.2)
      (Nat.dvd_of_mem_primeFactors p.2), pow_one]))

@[simp]
theorem zmodEquivPiOfSquarefree_apply {m : ℕ} (hm : m ≠ 0) (hsq : Squarefree m)
    (x : ZMod m) (p : m.primeFactors) : zmodEquivPiOfSquarefree hm hsq x p =
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ)) x := by
  let _ : NeZero m := ⟨hm⟩
  rw [← ZMod.natCast_zmod_val x]
  change ((Pi.evalRingHom _ p).comp (zmodEquivPiOfSquarefree hm hsq).toRingHom) (x.val : ZMod m) =
    ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ)) (x.val : ZMod m)
  rw [map_natCast, map_natCast]

/-- CRT additive equivalence identifying `MvPolynomial.restrictDegree (Fin n) (ZMod m) d` with
`Π p : m.primeFactors, MvPolynomial.restrictDegree (Fin n) (ZMod (p : ℕ)) d` for nonzero
squarefree `m`. -/
def restrictDegreeZModEquivPi (n m d : ℕ) (hm : m ≠ 0) (hsq : Squarefree m) :
    restrictDegree (Fin n) (ZMod m) d ≃+
      (Π p : m.primeFactors, restrictDegree (Fin n) (ZMod (p : ℕ)) d) :=
  restrictDegreePiEquiv (zmodEquivPiOfSquarefree hm hsq)

@[simp]
theorem restrictDegreeZModEquivPi_apply {n m d : ℕ} (hm : m ≠ 0) (hsq : Squarefree m)
    (f : restrictDegree (Fin n) (ZMod m) d) (p : m.primeFactors) :
    (restrictDegreeZModEquivPi n m d hm hsq f p : MvPolynomial (Fin n) (ZMod (p : ℕ))) =
      map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ))) f.1 := by
  change (restrictDegreePiEquiv (zmodEquivPiOfSquarefree hm hsq) f p :
      MvPolynomial (Fin n) (ZMod (p : ℕ))) = _
  rw [restrictDegreePiEquiv_apply]
  congr 2
  exact RingHom.ext fun x ↦ zmodEquivPiOfSquarefree_apply hm hsq x p

@[simp]
theorem restrictDegreeZModEquivPi_symm_apply {n m d : ℕ} (hm : m ≠ 0)
    (hsq : Squarefree m) (g : Π p : m.primeFactors, restrictDegree (Fin n) (ZMod (p : ℕ)) d)
    (s : Fin n →₀ ℕ) :
    ((restrictDegreeZModEquivPi n m d hm hsq).symm g : MvPolynomial (Fin n) (ZMod m)).coeff s =
      (zmodEquivPiOfSquarefree hm hsq).symm
        fun p ↦ (g p : MvPolynomial (Fin n) (ZMod (p : ℕ))).coeff s :=
  restrictDegreePiEquiv_symm_apply (zmodEquivPiOfSquarefree hm hsq) g s

@[simp]
theorem map_castHom_restrictDegreeZModEquivPi_symm {n m d : ℕ} (hm : m ≠ 0)
    (hsq : Squarefree m) (g : Π p : m.primeFactors, restrictDegree (Fin n) (ZMod (p : ℕ)) d)
    (p : m.primeFactors) :
    map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod (p : ℕ)))
        ((restrictDegreeZModEquivPi n m d hm hsq).symm g : MvPolynomial (Fin n) (ZMod m)) =
      (g p : MvPolynomial (Fin n) (ZMod (p : ℕ))) := by
  rw [← restrictDegreeZModEquivPi_apply hm hsq ((restrictDegreeZModEquivPi n m d hm hsq).symm g) p,
    AddEquiv.apply_symm_apply]

/-- For nonzero squarefree `m`, `evalZeroCount` over `ZMod m` factors over `m.primeFactors`. -/
theorem evalZeroCount_restrictDegreeZModEquivPi {n m d : ℕ} (hm : m ≠ 0) (hsq : Squarefree m)
    (f : restrictDegree (Fin n) (ZMod m) d) :
    evalZeroCount f.1 =
      ∏ p : m.primeFactors, evalZeroCount (restrictDegreeZModEquivPi n m d hm hsq f p).1 :=
  evalZeroCount_restrictDegreePiEquiv (zmodEquivPiOfSquarefree hm hsq) f

/-! ### 2. Independence and product law under CRT -/

/-- Pushing forward `uniformOn Set.univ` along `restrictDegreeZModEquivPi` gives the product
uniform measure on `m.primeFactors`. -/
theorem map_restrictDegreeZModEquivPi_uniformOn_univ {n m d : ℕ} (hm : m ≠ 0)
    (hsq : Squarefree m) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m) d))).map
        (restrictDegreeZModEquivPi n m d hm hsq) =
      Measure.pi fun p : m.primeFactors ↦
        uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod (p : ℕ)) d)) := by
  let _ : NeZero m := ⟨hm⟩
  let _ (p : m.primeFactors) : NeZero (p : ℕ) :=
    ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  change (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m) d))).map
      (restrictDegreeZModEquivPi n m d hm hsq).toEquiv = _
  rw [Equiv.map_uniformOn_univ (restrictDegreeZModEquivPi n m d hm hsq).toEquiv,
    uniformOn_univ_pi_eq_measurePi]

/-- The prime-factor reductions of a uniform random polynomial in
`MvPolynomial.restrictDegree (Fin n) (ZMod m) d` are mutually independent. -/
theorem iIndepFun_restrictDegreeZModEquivPi {n m d : ℕ} (hm : m ≠ 0) (hsq : Squarefree m) :
    iIndepFun (fun (p : m.primeFactors) (f : restrictDegree (Fin n) (ZMod m) d) ↦
        restrictDegreeZModEquivPi n m d hm hsq f p)
      (uniformOn Set.univ) := by
  let _ : NeZero m := ⟨hm⟩
  let _ := instIsProbabilityMeasure_uniformOn_univ (Ω := restrictDegree (Fin n) (ZMod m) d)
  have hprob (p : m.primeFactors) : IsProbabilityMeasure
      (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod (p : ℕ)) d))) :=
    let _ : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    instIsProbabilityMeasure_uniformOn_univ
  let e := restrictDegreeZModEquivPi n m d hm hsq
  refine (iIndepFun_iff_map_fun_eq_pi_map fun p ↦ (measurable_of_finite _).aemeasurable).mpr ?_
  have hmap := map_restrictDegreeZModEquivPi_uniformOn_univ (n := n) (d := d) hm hsq
  change (uniformOn _).map (fun f p ↦ e f p) = _
  rw [show (fun f (p : m.primeFactors) ↦ e f p) = e from rfl, hmap]
  congr 1
  ext p : 1
  have hmp := measurePreserving_eval (fun q : m.primeFactors ↦
    uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod (q : ℕ)) d))) p
  rw [show (fun f : restrictDegree (Fin n) (ZMod m) d ↦ e f p) = Function.eval p ∘ e from rfl,
    ← Measure.map_map (measurable_pi_apply p) (measurable_of_finite e), hmap, hmp.map_eq]

/-- The coordinate zero counts
`fun f ↦ evalZeroCount (restrictDegreeZModEquivPi n m d hm hsq f p).1` indexed by prime factors
`p : m.primeFactors` are mutually independent under `uniformOn Set.univ`. -/
theorem iIndepFun_evalZeroCount_restrictDegreeZModEquivPi {n m d : ℕ} (hm : m ≠ 0)
    (hsq : Squarefree m) :
    iIndepFun (fun (p : m.primeFactors) (f : restrictDegree (Fin n) (ZMod m) d) ↦
        evalZeroCount (restrictDegreeZModEquivPi n m d hm hsq f p).1)
      (uniformOn Set.univ) :=
  (iIndepFun_restrictDegreeZModEquivPi hm hsq).comp (fun (p : m.primeFactors)
    (g : restrictDegree (Fin n) (ZMod (p : ℕ)) d) ↦ evalZeroCount g.1) fun p ↦ by
    let _ : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    exact measurable_of_finite _

/-- Distributional CRT equivalence: `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin n) (ZMod m) d` has the same law as the product of coordinate
`evalZeroCount`s under the product uniform measure on `m.primeFactors`. -/
theorem identDistrib_evalZeroCount_zmod_pi_prod {n m d : ℕ} (hm : m ≠ 0) (hsq : Squarefree m) :
    IdentDistrib
      (fun f : restrictDegree (Fin n) (ZMod m) d ↦ evalZeroCount f.1)
      (fun g : Π p : m.primeFactors, restrictDegree (Fin n) (ZMod (p : ℕ)) d ↦
        ∏ p : m.primeFactors, evalZeroCount (g p).1)
      (uniformOn Set.univ) (Measure.pi fun _ ↦ uniformOn Set.univ) := by
  let _ : NeZero m := ⟨hm⟩
  let e := restrictDegreeZModEquivPi n m d hm hsq
  have hg : Measurable (fun g : Π p : m.primeFactors,
      restrictDegree (Fin n) (ZMod (p : ℕ)) d ↦
        ∏ p : m.primeFactors, evalZeroCount (g p).1) :=
    Finset.measurable_prod _ fun p _ ↦ by
      let _ : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
      exact (measurable_of_finite (fun h : restrictDegree (Fin n) (ZMod (p : ℕ)) d ↦
        evalZeroCount h.1)).comp (measurable_pi_apply p)
  refine ⟨(measurable_of_finite _).aemeasurable, hg.aemeasurable, ?_⟩
  rw [show (fun f : restrictDegree (Fin n) (ZMod m) d ↦ evalZeroCount f.1) =
        (fun g : Π p : m.primeFactors, restrictDegree (Fin n) (ZMod (p : ℕ)) d ↦
          ∏ p : m.primeFactors, evalZeroCount (g p).1) ∘ e from
      funext (evalZeroCount_restrictDegreeZModEquivPi hm hsq),
    ← Measure.map_map hg (measurable_of_finite e),
    map_restrictDegreeZModEquivPi_uniformOn_univ hm hsq]

/-! ### 3. Squarefree expectation and distribution stabilization -/

/-- Expected number of affine zeros in `(ZMod m) ^ n` of a uniform random polynomial in
`MvPolynomial.restrictDegree (Fin n) (ZMod m) d` for `m ≠ 0`. -/
theorem expectation_evalZeroCount_zmod {n m d : ℕ} (hm : m ≠ 0) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m) d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = (m : ℝ) ^ ((n : ℤ) - 1) := by
  let _ : NeZero m := ⟨hm⟩
  rw [expectation_evalZeroCount_restrictDegree, Nat.card_zmod]

/-- For `1 ≤ n` and `m ≠ 0`, the expected number of affine zeros in `(ZMod m) ^ n` is
`(m : ℝ) ^ (n - 1)`. -/
theorem expectation_evalZeroCount_zmod_of_pos {n m d : ℕ} (hm : m ≠ 0) (hn : 1 ≤ n) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m) d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = (m : ℝ) ^ (n - 1) := by
  let _ : NeZero m := ⟨hm⟩
  rw [expectation_evalZeroCount_restrictDegree_of_pos hn, Nat.card_zmod]

private lemma map_evalZeroCount_zmod_prime_eq {n p d₁ d₂ : ℕ} (hp : p.Prime)
    (hd₁ : p - 1 ≤ d₁) (hd₂ : p - 1 ≤ d₂) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod p) d₁))).map
        (fun f : restrictDegree (Fin n) (ZMod p) d₁ ↦ evalZeroCount f.1) =
      (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod p) d₂))).map
        (fun f : restrictDegree (Fin n) (ZMod p) d₂ ↦ evalZeroCount f.1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let ev (d : ℕ) : restrictDegree (Fin n) (ZMod p) d →+ ((Fin n → ZMod p) → ZMod p) :=
    { toFun := fun f x ↦ eval x f.1
      map_zero' := by ext x; simp
      map_add' := fun f g ↦ by ext x; simp }
  let zc : ((Fin n → ZMod p) → ZMod p) → ℕ := fun g ↦ Nat.card {x : Fin n → ZMod p // g x = 0}
  have hev_zc (d : ℕ) :
      (fun f : restrictDegree (Fin n) (ZMod p) d ↦ evalZeroCount f.1) = zc ∘ ev d :=
    funext fun f ↦ evalZeroCount_def f.1
  rw [hev_zc d₁, hev_zc d₂,
    ← Measure.map_map (measurable_of_finite zc) (measurable_of_finite (ev d₁)),
    ← Measure.map_map (measurable_of_finite zc) (measurable_of_finite (ev d₂)),
    uniformOn_map_surjective_addMonoidHom (ev d₁) (surjective_eval_restrictDegree
      (n := n) (F := ZMod p) (by simpa [ZMod.card] using hd₁)),
    uniformOn_map_surjective_addMonoidHom (ev d₂) (surjective_eval_restrictDegree
      (n := n) (F := ZMod p) (by simpa [ZMod.card] using hd₂))]

/-- Measure-equality degree stabilization for squarefree moduli: for nonzero squarefree `m`, if
`∀ p ∈ m.primeFactors, p - 1 ≤ d₁` and `p - 1 ≤ d₂`, then `evalZeroCount` has the same pushforward
law at `d₁` and `d₂`. -/
theorem map_evalZeroCount_zmod_eq_of_squarefree {n m d₁ d₂ : ℕ} (hm : m ≠ 0)
    (hsq : Squarefree m) (hd₁ : ∀ p ∈ m.primeFactors, p - 1 ≤ d₁)
    (hd₂ : ∀ p ∈ m.primeFactors, p - 1 ≤ d₂) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m) d₁))).map
        (fun f : restrictDegree (Fin n) (ZMod m) d₁ ↦ evalZeroCount f.1) =
      (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m) d₂))).map
        (fun f : restrictDegree (Fin n) (ZMod m) d₂ ↦ evalZeroCount f.1) := by
  let _ : NeZero m := ⟨hm⟩
  have hprob (p : m.primeFactors) (d : ℕ) : IsProbabilityMeasure
      (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod (p : ℕ)) d))) :=
    let _ : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    instIsProbabilityMeasure_uniformOn_univ
  let prodMap : (m.primeFactors → ℕ) → ℕ := fun c ↦ ∏ p : m.primeFactors, c p
  have hside (d : ℕ) :
      (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m) d))).map
          (fun f : restrictDegree (Fin n) (ZMod m) d ↦ evalZeroCount f.1) =
        (Measure.pi fun p : m.primeFactors ↦
            (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod (p : ℕ)) d))).map
              (fun f : restrictDegree (Fin n) (ZMod (p : ℕ)) d ↦ evalZeroCount f.1)).map
          prodMap := by
    rw [(identDistrib_evalZeroCount_zmod_pi_prod (n := n) (d := d) hm hsq).map_eq]
    have hcoord_meas : Measurable (fun (g : Π p : m.primeFactors,
        restrictDegree (Fin n) (ZMod (p : ℕ)) d) p ↦ evalZeroCount (g p).1) :=
      measurable_pi_iff.mpr fun p ↦ by
        let _ : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
        exact (measurable_of_finite (fun h : restrictDegree (Fin n) (ZMod (p : ℕ)) d ↦
          evalZeroCount h.1)).comp (measurable_pi_apply p)
    have hae (p : m.primeFactors) : AEMeasurable
        (fun f : restrictDegree (Fin n) (ZMod (p : ℕ)) d ↦ evalZeroCount f.1)
        (uniformOn Set.univ) := by
      let _ : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
      exact (measurable_of_finite _).aemeasurable
    rw [show (fun g : Π p : m.primeFactors, restrictDegree (Fin n) (ZMod (p : ℕ)) d ↦
          ∏ p : m.primeFactors, evalZeroCount (g p).1) =
        prodMap ∘ (fun g p ↦ evalZeroCount (g p).1) from rfl,
      ← Measure.map_map (Finset.measurable_prod _ fun p _ ↦ measurable_pi_apply p) hcoord_meas,
      Measure.pi_map_pi hae]
  rw [hside d₁, hside d₂]
  congr 2
  ext p : 1
  exact map_evalZeroCount_zmod_prime_eq (Nat.prime_of_mem_primeFactors p.2) (hd₁ p.1 p.2)
    (hd₂ p.1 p.2)

/-- Identical-distribution degree stabilization for squarefree moduli: for nonzero squarefree `m`,
`evalZeroCount` at `d₁` and `d₂` satisfying `∀ p ∈ m.primeFactors, p - 1 ≤ dᵢ` are identically
distributed. -/
theorem identDistrib_evalZeroCount_zmod_of_squarefree {n m d₁ d₂ : ℕ} (hm : m ≠ 0)
    (hsq : Squarefree m) (hd₁ : ∀ p ∈ m.primeFactors, p - 1 ≤ d₁)
    (hd₂ : ∀ p ∈ m.primeFactors, p - 1 ≤ d₂) :
    IdentDistrib
      (fun f : restrictDegree (Fin n) (ZMod m) d₁ ↦ evalZeroCount f.1)
      (fun f : restrictDegree (Fin n) (ZMod m) d₂ ↦ evalZeroCount f.1)
      (uniformOn Set.univ) (uniformOn Set.univ) := by
  let _ : NeZero m := ⟨hm⟩
  exact ⟨(measurable_of_finite _).aemeasurable, (measurable_of_finite _).aemeasurable,
    map_evalZeroCount_zmod_eq_of_squarefree hm hsq hd₁ hd₂⟩

/-- Pointwise singleton probability equality for squarefree `m` when
`∀ p ∈ m.primeFactors, p - 1 ≤ dᵢ`. -/
theorem probReal_evalZeroCount_zmod_eq_of_squarefree {n m d₁ d₂ : ℕ} (hm : m ≠ 0)
    (hsq : Squarefree m) (hd₁ : ∀ p ∈ m.primeFactors, p - 1 ≤ d₁)
    (hd₂ : ∀ p ∈ m.primeFactors, p - 1 ≤ d₂) (k : ℕ) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m) d₁))).real
        {f | evalZeroCount f.1 = k} =
      (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m) d₂))).real
        {f | evalZeroCount f.1 = k} :=
  congrArg ENNReal.toReal
    ((identDistrib_evalZeroCount_zmod_of_squarefree hm hsq hd₁ hd₂).measure_mem_eq
      (measurableSet_singleton k))

/-- Sharp threshold stabilization for squarefree moduli: for squarefree `m > 1`, the distribution
at any degree `d ≥ m.primeFactors.max' _ - 1` (the largest prime factor of `m` minus `1`) equals
that at `m.primeFactors.max' _ - 1`. -/
theorem identDistrib_evalZeroCount_zmod_of_squarefree_max' {n m d : ℕ} (hm1 : 1 < m)
    (hsq : Squarefree m) (hd : m.primeFactors.max' (Nat.nonempty_primeFactors.mpr hm1) - 1 ≤ d) :
    IdentDistrib
      (fun f : restrictDegree (Fin n) (ZMod m) d ↦ evalZeroCount f.1)
      (fun f : restrictDegree (Fin n) (ZMod m)
          (m.primeFactors.max' (Nat.nonempty_primeFactors.mpr hm1) - 1) ↦
        evalZeroCount f.1)
      (uniformOn Set.univ) (uniformOn Set.univ) :=
  identDistrib_evalZeroCount_zmod_of_squarefree (by omega) hsq
    (fun p hp ↦ (Nat.sub_le_sub_right (Finset.le_max' m.primeFactors p hp) 1).trans hd)
    fun p hp ↦ Nat.sub_le_sub_right (Finset.le_max' m.primeFactors p hp) 1

/-- Pointwise singleton probability stabilization at `m.primeFactors.max' _ - 1` (the largest
prime factor of `m` minus `1`) for squarefree `m > 1`. -/
theorem probReal_evalZeroCount_zmod_eq_of_squarefree_max' {n m d : ℕ} (hm1 : 1 < m)
    (hsq : Squarefree m) (hd : m.primeFactors.max' (Nat.nonempty_primeFactors.mpr hm1) - 1 ≤ d)
    (k : ℕ) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m) d))).real
        {f | evalZeroCount f.1 = k} =
      (uniformOn (Set.univ : Set (restrictDegree (Fin n) (ZMod m)
          (m.primeFactors.max' (Nat.nonempty_primeFactors.mpr hm1) - 1)))).real
        {f | evalZeroCount f.1 = k} :=
  congrArg ENNReal.toReal
    ((identDistrib_evalZeroCount_zmod_of_squarefree_max' hm1 hsq hd).measure_mem_eq
      (measurableSet_singleton k))

/-! ### 4. Intended-domain non-vacuity witness (`ZMod 6`) -/

/-- Joint intended-domain non-vacuity witness for the squarefree modulus `m = 6 = 2 * 3` in
`n = 2` variables, verifying the expectation `6`, CRT zero-count factorization for any
`f : MvPolynomial.restrictDegree (Fin 2) (ZMod 6) 2`, and stabilization at the sharp threshold
`3 - 1 = 2`. -/
theorem squarefreeZeros_witness :
    (uniformOn (Set.univ : Set (restrictDegree (Fin 2) (ZMod 6) 2)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = (6 : ℝ) ∧
      IdentDistrib
        (fun f : restrictDegree (Fin 2) (ZMod 6) 2 ↦ evalZeroCount f.1)
        (fun f : restrictDegree (Fin 2) (ZMod 6) 3 ↦ evalZeroCount f.1)
        (uniformOn Set.univ) (uniformOn Set.univ) ∧
      ∀ d : ℕ, 2 ≤ d →
        IdentDistrib
          (fun f : restrictDegree (Fin 2) (ZMod 6) d ↦ evalZeroCount f.1)
          (fun f : restrictDegree (Fin 2) (ZMod 6) 2 ↦ evalZeroCount f.1)
          (uniformOn Set.univ) (uniformOn Set.univ) := by
  have hsq6 : Squarefree (6 : ℕ) := by
    intro x hx
    have hle : x ≤ 2 := by nlinarith [Nat.le_of_dvd (by decide) hx]
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
    · revert hx; decide
    · exact isUnit_one
    · revert hx; decide
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩⟩
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hp2 := hp.two_le
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6) with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hp (by decide)
  refine ⟨(expectation_evalZeroCount_zmod_of_pos (n := 2) (m := 6) (d := 2) (by decide)
      (by decide)).trans (by norm_num),
    identDistrib_evalZeroCount_zmod_of_squarefree (n := 2) (m := 6) (d₁ := 2) (d₂ := 3) (by decide)
      hsq6 (fun p hp ↦ by rw [hpf6] at hp; simp at hp; omega)
      (fun p hp ↦ by rw [hpf6] at hp; simp at hp; omega),
    fun d hd ↦ identDistrib_evalZeroCount_zmod_of_squarefree (n := 2) (m := 6) (d₁ := d) (d₂ := 2)
      (by decide) hsq6 (fun p hp ↦ by rw [hpf6] at hp; simp at hp; omega)
      (fun p hp ↦ by rw [hpf6] at hp; simp at hp; omega)⟩

end Papers.arxiv_2308_14580
