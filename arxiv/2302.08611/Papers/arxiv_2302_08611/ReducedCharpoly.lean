module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yossef Musleh, Éric Schost, "Computing the
   Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using Crystalline
   Cohomology", arXiv:2302.08611, https://arxiv.org/abs/2302.08611. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08611.SkewFracMod
public import TauCeti.Algebra.CentralSimple.Degree

import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.Algebra.CentralSimple.FiniteGalois
import TauCeti.Algebra.CentralSimple.Splitting
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# Reduced Characteristic Polynomial and Anglès's Crystalline Comparison (Theorem 3)

This module formalizes Definition 2 (reduced characteristic polynomial of an endomorphism of a
finite Drinfeld module) and proves Theorem 3 (`theorem_cpoly`, `main.tex:729-732`; originally
Anglès 1997, Theorem 3.2) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2302_08611.polyNorm`: the polynomial norm `S[X] →* K[X]` for a finite field
  extension `S / K`.
* `Papers.arxiv_2302_08611.reducedCharpolyCSA`: the reduced characteristic polynomial of an
  element of a finite-dimensional central simple algebra over a field, constructed by Galois
  descent from a finite Galois splitting field via Skolem–Noether.
* `Papers.arxiv_2302_08611.reducedCharpolyK`: the reduced characteristic polynomial over
  `K = F(x)` of an element of `End_L^0(φ)` (Definition 2).
* `Papers.arxiv_2302_08611.drinfeldCharpoly`: the characteristic polynomial `charpoly(u) ∈ A[Z]`
  of `u ∈ End_L(φ)` (Definition 2, `main.tex:355-360`).

## Main results

* `Papers.arxiv_2302_08611.charpoly_restrictScalars`: restriction of scalars relates the
  characteristic polynomial to `polyNorm`.
* `Papers.arxiv_2302_08611.reducedCharpolyCSA_pow_eq_charpoly_mulRight`: for an element `u` of
  a central simple `F₀`-algebra `A` of degree `s`, `(LinearMap.mulRight F₀ u).charpoly = P^s`.
* `Papers.arxiv_2302_08611.drinfeldCharpoly_eq_crysCharpolyA`: the reduced characteristic
  polynomial equals the crystalline characteristic polynomial `crysCharpolyA φ u`.
* `Papers.arxiv_2302_08611.theorem_cpoly`: Theorem 3 (`main.tex:729-732`),
  `(drinfeldCharpoly φ u).map (iotaW γ).toRingHom = charpolyW φ u`.
* `Papers.arxiv_2302_08611.natDegree_coeff_drinfeldCharpoly_le` and
  `Papers.arxiv_2302_08611.eval_drinfeldCharpoly_eq_zero`: Pink's degree bound and
  Cayley–Hamilton (`main.tex:362-369`).
-/

public section

open scoped Polynomial TensorProduct

namespace Papers.arxiv_2302_08611

noncomputable section

section LinearAlgebraHelpers

private theorem coeff_finsetSum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff R k) f s

private theorem finsupp_finsetSum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

/-- Product basis for a scalar tower `R → S → V` from an `R`-basis of `S` and an `S`-basis of
`V`. -/
def basisProdTower {R S V ι₁ ι₂ : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    [Fintype ι₁] [Fintype ι₂]
    (bS : Module.Basis ι₁ R S) (bV : Module.Basis ι₂ S V) :
    Module.Basis (ι₁ × ι₂) R V := by
  let vec : ι₁ × ι₂ → V := fun p => bS p.1 • bV p.2
  have hli : LinearIndependent R vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hsum : (∑ j : ι₂, (∑ i : ι₁, c (i, j) • bS i) • bV j) = 0 := by
      have h1 : ∀ j : ι₂, (∑ i : ι₁, c (i, j) • bS i) • bV j =
          ∑ i : ι₁, c (i, j) • vec (i, j) := fun j => by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ => smul_assoc (c (i, j)) (bS i) (bV j)
      simp_rw [h1]
      exact (Fintype.sum_prod_type_right fun p : ι₁ × ι₂ => c p • vec p).symm.trans hc
    have hj : ∑ i : ι₁, c (i, p.2) • bS i = 0 :=
      Fintype.linearIndependent_iff.mp bV.linearIndependent _ hsum p.2
    exact Fintype.linearIndependent_iff.mp bS.linearIndependent _ hj p.1
  have hsp : ⊤ ≤ Submodule.span R (Set.range vec) := by
    intro v _
    rw [← bV.sum_repr v]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← bS.sum_repr (bV.repr v j), Finset.sum_smul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  exact Module.Basis.mk hli hsp

theorem basisProdTower_apply {R S V ι₁ ι₂ : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    [Fintype ι₁] [Fintype ι₂]
    (bS : Module.Basis ι₁ R S) (bV : Module.Basis ι₂ S V) (p : ι₁ × ι₂) :
    basisProdTower bS bV p = bS p.1 • bV p.2 := by
  simp [basisProdTower]

/-- Uniqueness of monic `n`-th roots in `K[X]` for a field `K` and `n > 0`. -/
theorem eq_of_monic_pow_eq {K : Type*} [Field K] {p q : K[X]} {n : ℕ}
    (hn : 0 < n) (hp : p.Monic) (hq : q.Monic) (h : p ^ n = q ^ n) : p = q := by
  classical
  have hnf : n • UniqueFactorizationMonoid.normalizedFactors p =
      n • UniqueFactorizationMonoid.normalizedFactors q := by
    rw [← UniqueFactorizationMonoid.normalizedFactors_pow,
      ← UniqueFactorizationMonoid.normalizedFactors_pow, h]
  have hnf' : UniqueFactorizationMonoid.normalizedFactors p =
      UniqueFactorizationMonoid.normalizedFactors q := by
    refine Multiset.ext.mpr fun a => ?_
    have hc := congrArg (Multiset.count a) hnf
    simp only [Multiset.count_nsmul] at hc
    exact Nat.eq_of_mul_eq_mul_left hn hc
  have hassoc : Associated p q :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
      hp.ne_zero hq.ne_zero).mpr hnf'
  exact Polynomial.eq_of_monic_of_associated hp hq hassoc

/-- Characteristic polynomial of the diagonal action of `f` on `Fin d → V` is `f.charpoly ^ d`. -/
theorem charpoly_pi_const {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (d : ℕ) (f : V →ₗ[K] V) :
    (LinearMap.pi fun i : Fin d => f.comp (LinearMap.proj i)).charpoly = f.charpoly ^ d := by
  induction d with
  | zero =>
    have h0 : (LinearMap.pi fun i : Fin 0 => f.comp (LinearMap.proj i)) =
        (LinearMap.id : (Fin 0 → V) →ₗ[K] (Fin 0 → V)) :=
      LinearMap.ext fun _ => funext fun i => Fin.elim0 i
    rw [h0, pow_zero]
    let b0 : Module.Basis (Fin 0) K (Fin 0 → V) :=
      Module.Basis.mk (v := fun i => Fin.elim0 i) linearIndependent_empty_type (fun v _ => by
        have hv : v = 0 := funext fun i => Fin.elim0 i
        rw [hv]; exact Submodule.zero_mem _)
    rw [← LinearMap.charpoly_toMatrix _ b0]
    simp [Matrix.charpoly, Matrix.det_isEmpty]
  | succ d ih =>
    let e : (Fin (d + 1) → V) ≃ₗ[K] V × (Fin d → V) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => by
          apply Prod.ext <;> simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hconj : e.conj (LinearMap.pi fun i : Fin (d + 1) => f.comp (LinearMap.proj i)) =
        f.prodMap (LinearMap.pi fun i : Fin d => f.comp (LinearMap.proj i)) := by
      apply LinearMap.ext; intro p
      apply Prod.ext
      · simp [e, LinearEquiv.conj_apply]
      · funext j; simp [e, LinearEquiv.conj_apply]
    rw [← LinearEquiv.charpoly_conj e, hconj, LinearMap.charpoly_prodMap, ih, pow_succ']

/-- The polynomial norm `S[X] →* K[X]` for a finite field extension `S / K`, computed via the
finite free `K[X]`-algebra `S[X]`. -/
def polyNorm (K S : Type*) [Field K] [Field S] [Algebra K S] :
    S[X] →* K[X] :=
  let _ : Algebra K[X] S[X] := (Polynomial.mapRingHom (algebraMap K S)).toAlgebra
  Algebra.norm K[X]

private def polyBasis (K S : Type*) [Field K] [Field S] [Algebra K S] [FiniteDimensional K S] :
    let _ : Algebra K[X] S[X] := (Polynomial.mapRingHom (algebraMap K S)).toAlgebra
    Module.Basis (Fin (Module.finrank K S)) K[X] S[X] := by
  let _ : Algebra K[X] S[X] := (Polynomial.mapRingHom (algebraMap K S)).toAlgebra
  let b := Module.finBasis K S
  have hsmul : ∀ (p : K[X]) (q : S[X]), p • q = p.map (algebraMap K S) * q := fun _ _ => rfl
  have hli : LinearIndependent K[X] (fun i : Fin (Module.finrank K S) => Polynomial.C (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    change (c i).coeff k = (0 : K[X]).coeff k
    rw [Polynomial.coeff_zero]
    have hk := congrArg (fun p : S[X] => p.coeff k) hc
    rw [Polynomial.coeff_zero, coeff_finsetSum] at hk
    have hsum : (∑ j : Fin (Module.finrank K S), ((c j • Polynomial.C (b j)).coeff k)) =
        ∑ j : Fin (Module.finrank K S), (c j).coeff k • b j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsmul, Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def, mul_comm]
    rw [hsum] at hk
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => (c j).coeff k) hk i
  have hsp : ⊤ ≤ Submodule.span K[X] (Set.range fun i : Fin (Module.finrank K S) =>
      Polynomial.C (b i)) := by
    intro q _
    let coords : Fin (Module.finrank K S) → K[X] := fun i =>
      ∑ k ∈ q.support, Polynomial.monomial k (b.repr (q.coeff k) i)
    have hq : q = ∑ i : Fin (Module.finrank K S), coords i • Polynomial.C (b i) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      change q.coeff k = (∑ i, coords i • Polynomial.C (b i)).coeff k
      rw [coeff_finsetSum]
      have hterm : ∀ i : Fin (Module.finrank K S),
          (coords i • Polynomial.C (b i)).coeff k = b.repr (q.coeff k) i • b i := by
        intro i
        rw [hsmul, Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def]
        congr 1
        congr 1
        rw [coeff_finsetSum]
        by_cases hk : k ∈ q.support
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
          · intro h; exact absurd hk h
        · have hq0 : q.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
          rw [hq0, map_zero, Finsupp.zero_apply]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjk : j ≠ k := fun h => hk (h ▸ hj)
          simp [Polynomial.coeff_monomial, hjk]
      simp_rw [hterm]
      exact (b.sum_repr (q.coeff k)).symm
    rw [hq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Module.Basis.mk hli hsp

/-- `polyNorm K S` on a polynomial mapped from `K[X]` raises it to the power `[S : K]`. -/
theorem polyNorm_map (K S : Type*) [Field K] [Field S] [Algebra K S] [FiniteDimensional K S]
    (p : K[X]) :
    polyNorm K S (p.map (algebraMap K S)) = p ^ Module.finrank K S := by
  let _ : Algebra K[X] S[X] := (Polynomial.mapRingHom (algebraMap K S)).toAlgebra
  have h := Algebra.norm_algebraMap_of_basis (polyBasis K S) p
  simpa [polyNorm, Fintype.card_fin] using h

/-- `polyNorm K S` preserves monicity of polynomials. -/
theorem polyNorm_monic (K S : Type*) [Field K] [Field S] [Algebra K S] [FiniteDimensional K S]
    {p : S[X]} (hp : p.Monic) : (polyNorm K S p).Monic := by
  let _ : Algebra K[X] S[X] := (Polynomial.mapRingHom (algebraMap K S)).toAlgebra
  let b := Module.finBasis K S
  let bP := polyBasis K S
  let m := Module.finrank K S
  let d := p.natDegree
  let M : Matrix (Fin m) (Fin m) K[X] := Algebra.leftMulMatrix bP p
  have hdet : polyNorm K S p = M.det := by
    change Algebra.norm K[X] p = _
    rw [Algebra.norm_eq_matrix_det bP]
  have hMcoeff : ∀ i j k, (M i j).coeff k = b.repr (p.coeff k * b j) i := by
    intro i j k
    have hbP : ∀ l : Fin m, bP l = Polynomial.C (b l) := fun l => by
      simp [bP, polyBasis, b]
    have hmul : p * Polynomial.C (b j) = ∑ l : Fin m, (M l j) • Polynomial.C (b l) := by
      have h1 := (bP.sum_repr (p * bP j)).symm
      rw [hbP j] at h1
      refine h1.trans (Finset.sum_congr rfl fun l _ => ?_)
      rw [hbP l]
      congr 1
      rw [← hbP j]
      exact (Algebra.leftMulMatrix_eq_repr_mul bP p l j).symm
    have hcoeff := congrArg (fun q : S[X] => q.coeff k) hmul
    rw [Polynomial.coeff_mul_C, coeff_finsetSum] at hcoeff
    have hrhs : (∑ l : Fin m, (M l j • Polynomial.C (b l)).coeff k) =
        ∑ l : Fin m, (M l j).coeff k • b l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      change ((M l j).map (algebraMap K S) * Polynomial.C (b l)).coeff k = _
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def, mul_comm]
    rw [hrhs] at hcoeff
    have hrepr := congrArg (fun x => b.repr x i) hcoeff
    rw [map_sum, finsupp_finsetSum_apply, Finset.sum_eq_single i] at hrepr
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at hrepr
      exact hrepr.symm
    · intro l _ hli
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hli.symm, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdeg_le : ∀ i j, (M i j).degree ≤ (d : WithBot ℕ) := by
    intro i j
    refine (Polynomial.degree_le_iff_coeff_zero (M i j) d).mpr fun k hk => ?_
    have hk' : d < k := WithBot.coe_lt_coe.mp hk
    rw [hMcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk', zero_mul, map_zero,
      Finsupp.zero_apply]
  have hdiag_coeff : ∀ i j, (M i j).coeff d = if i = j then 1 else 0 := by
    intro i j
    rw [hMcoeff, hp.coeff_natDegree, one_mul, Module.Basis.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdiag_monic : ∀ i, (M i i).Monic ∧ (M i i).natDegree = d := by
    intro i
    have hcd : (M i i).coeff d = 1 := by rw [hdiag_coeff]; simp
    have hne : M i i ≠ 0 := fun h => by
      rw [h, Polynomial.coeff_zero] at hcd; exact zero_ne_one hcd
    have hnd_le : (M i i).natDegree ≤ d := Polynomial.natDegree_le_of_degree_le (hdeg_le i i)
    have hnd_ge : d ≤ (M i i).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcd]; exact one_ne_zero)
    have hnd : (M i i).natDegree = d := le_antisymm hnd_le hnd_ge
    refine ⟨?_, hnd⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hcd]
  have hoff_lt : ∀ i j, i ≠ j → (M i j).degree < (d : WithBot ℕ) := by
    intro i j hij
    have hle := hdeg_le i j
    refine lt_of_le_of_ne hle fun heq => ?_
    have hne : M i j ≠ 0 := by
      intro h0; rw [h0, Polynomial.degree_zero] at heq; exact absurd heq (WithBot.bot_ne_coe)
    have hnd : (M i j).natDegree = d := Polynomial.natDegree_eq_of_degree_eq_some heq
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [Polynomial.leadingCoeff, hnd, hdiag_coeff i j, ite_eq_right_iff.mpr (fun h => absurd h hij)]
      at hlc
    exact hlc rfl
  rw [hdet, Matrix.det_apply]
  have hmain : (∏ i : Fin m, M i i).Monic ∧ (∏ i : Fin m, M i i).natDegree = m * d := by
    have hmon : (∏ i : Fin m, M i i).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => (hdiag_monic i).1
    have hdeg : (∏ i : Fin m, M i i).natDegree = m * d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (hdiag_monic i).1]
      simp [fun i => (hdiag_monic i).2, m]
    exact ⟨hmon, hdeg⟩
  let rest : K[X] := ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
    Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i
  have hsplit : (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i) =
      (∏ i : Fin m, M i i) + rest := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
    simp [rest]
  have hrest_lt : rest.degree < (∏ i : Fin m, M i i).degree := by
    rw [Polynomial.degree_eq_natDegree hmain.1.ne_zero, hmain.2]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro σ hσ
    have hne1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hex : ∃ i0 : Fin m, σ i0 ≠ i0 := by
      by_contra hall
      push Not at hall
      exact hne1 (Equiv.ext hall)
    obtain ⟨i0, hi0⟩ := hex
    have hterm_lt : (∏ i : Fin m, M (σ i) i).degree < ((m * d : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_prod_le _ _).trans_lt ?_
      have hsplit_sum : (∑ i : Fin m, (M (σ i) i).degree) =
          (M (σ i0) i0).degree + ∑ i ∈ Finset.univ.erase i0, (M (σ i) i).degree :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
      rw [hsplit_sum]
      have hrest_le : (∑ i ∈ Finset.univ.erase i0, (M (σ i) i).degree) ≤
          ∑ _i ∈ Finset.univ.erase i0, (d : WithBot ℕ) :=
        Finset.sum_le_sum fun i _ => hdeg_le (σ i) i
      have hcard : (Finset.univ.erase i0 : Finset (Fin m)).card = m - 1 := by
        simp [Finset.card_erase_of_mem, m]
      have hsum_d : (∑ _i ∈ Finset.univ.erase i0, (d : WithBot ℕ)) =
          (((m - 1) * d : ℕ) : WithBot ℕ) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        norm_cast
      have hm_pos : 1 ≤ m := Module.finrank_pos
      have hm_eq : d + (m - 1) * d = m * d := by
        calc d + (m - 1) * d = (1 + (m - 1)) * d := by ring
          _ = m * d := by rw [Nat.add_sub_of_le hm_pos]
      calc (M (σ i0) i0).degree + ∑ i ∈ Finset.univ.erase i0, (M (σ i) i).degree
          ≤ (M (σ i0) i0).degree + (((m - 1) * d : ℕ) : WithBot ℕ) :=
            add_le_add_right (hrest_le.trans_eq hsum_d) _
        _ < (d : WithBot ℕ) + (((m - 1) * d : ℕ) : WithBot ℕ) :=
            WithBot.add_lt_add_right WithBot.coe_ne_bot (hoff_lt (σ i0) i0 hi0)
        _ = ((m * d : ℕ) : WithBot ℕ) := by norm_cast
    have hsign : (Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i).degree ≤
        (∏ i : Fin m, M (σ i) i).degree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    exact hsign.trans_lt hterm_lt
  rw [hsplit]
  exact hmain.1.add_of_left hrest_lt

/-- Restriction of scalars along a finite field extension `S / K` turns the characteristic
polynomial into `polyNorm K S f.charpoly`. -/
theorem charpoly_restrictScalars (K S : Type*) {V : Type*} [Field K] [Field S] [Algebra K S]
    [FiniteDimensional K S] [AddCommGroup V] [Module K V] [Module S V] [IsScalarTower K S V]
    [FiniteDimensional S V] [FiniteDimensional K V] (f : V →ₗ[S] V) :
    (f.restrictScalars K).charpoly = polyNorm K S f.charpoly := by
  let _ : Algebra K[X] S[X] := (Polynomial.mapRingHom (algebraMap K S)).toAlgebra
  let b := Module.finBasis K S
  let eV := Module.finBasis S V
  let bP := polyBasis K S
  let m := Module.finrank K S
  let r := Module.finrank S V
  let M : Matrix (Fin r) (Fin r) S := LinearMap.toMatrix eV eV f
  let T : (Fin r → S[X]) →ₗ[S[X]] (Fin r → S[X]) := Matrix.toLin' M.charmatrix
  have hTdet : T.det = f.charpoly := by
    rw [← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin', ← Matrix.charpoly,
      LinearMap.charpoly_toMatrix f eV]
  have hrestr_det : (T.restrictScalars K[X]).det = polyNorm K S f.charpoly := by
    have _ : Module.Free K[X] S[X] := Module.Free.of_basis bP
    have _ : Module.Finite K[X] S[X] := Module.Finite.of_basis bP
    have h := LinearMap.det_restrictScalars (R := K[X]) (S := S[X]) (f := T)
    rw [hTdet] at h
    exact h
  let eVK : Module.Basis (Fin m × Fin r) K V := basisProdTower b eV
  let ePK : Module.Basis (Fin m × Fin r) K[X] (Fin r → S[X]) :=
    basisProdTower bP (Pi.basisFun S[X] (Fin r))
  have heVK_apply : ∀ p : Fin m × Fin r, eVK p = b p.1 • eV p.2 :=
    basisProdTower_apply b eV
  have hePK_apply : ∀ p : Fin m × Fin r, ePK p = Pi.single p.2 (Polynomial.C (b p.1)) := fun p => by
    rw [basisProdTower_apply]
    ext j
    have hbP : bP p.1 = Polynomial.C (b p.1) := by simp [bP, polyBasis, b]
    rw [Pi.smul_apply, hbP, Pi.basisFun_apply, smul_eq_mul]
    by_cases h : j = p.2
    · subst h; simp
    · simp [h]
  have hmat_eq : LinearMap.toMatrix ePK ePK (T.restrictScalars K[X]) =
      (LinearMap.toMatrix eVK eVK (f.restrictScalars K)).charmatrix := by
    have hreprK : ∀ (i : Fin m) (j : Fin r),
        f (b i • eV j) = ∑ p : Fin m × Fin r,
          (b.repr (M p.2 j * b i) p.1) • eVK p := by
      intro i j
      rw [map_smul, ← eV.sum_repr (f (eV j)), Finset.smul_sum]
      calc ∑ j' : Fin r, b i • ((eV.repr (f (eV j))) j' • eV j')
          = ∑ j' : Fin r, (M j' j * b i) • eV j' := by
            refine Finset.sum_congr rfl fun j' _ => ?_
            have hM : M j' j = (eV.repr (f (eV j))) j' := LinearMap.toMatrix_apply eV eV f j' j
            rw [smul_smul, mul_comm (b i), hM]
        _ = ∑ j' : Fin r, ∑ i' : Fin m, (b.repr (M j' j * b i) i' • b i') • eV j' := by
            refine Finset.sum_congr rfl fun j' _ => ?_
            rw [← Finset.sum_smul, b.sum_repr]
        _ = ∑ p : Fin m × Fin r, b.repr (M p.2 j * b i) p.1 • eVK p := by
            rw [Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => ?_
            rw [heVK_apply, smul_assoc]
    have htoMatVK : ∀ p q : Fin m × Fin r,
        LinearMap.toMatrix eVK eVK (f.restrictScalars K) p q =
          b.repr (M p.2 q.2 * b q.1) p.1 := by
      intro p q
      rw [LinearMap.toMatrix_apply]
      change eVK.repr (f (eVK q)) p = _
      rw [heVK_apply, hreprK, map_sum, finsupp_finsetSum_apply, Finset.sum_eq_single p]
      · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro p' _ hp'
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne hp'.symm, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hreprT : ∀ q : Fin m × Fin r,
        T (ePK q) = ∑ p : Fin m × Fin r,
          ((LinearMap.toMatrix eVK eVK (f.restrictScalars K)).charmatrix p q) • ePK p := by
      intro q
      funext j'
      rw [Finset.sum_apply]
      have hlhs : T (ePK q) j' =
          (if j' = q.2 then Polynomial.X * Polynomial.C (b q.1) else 0) -
            Polynomial.C (M j' q.2 * b q.1) := by
        change (M.charmatrix.mulVec (ePK q)) j' = _
        rw [hePK_apply, Matrix.mulVec_single]
        simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          Matrix.col_apply, Matrix.charmatrix_apply]
        by_cases h : j' = q.2
        · subst h; simp [sub_mul, Polynomial.C_mul]
        · simp [h, Polynomial.C_mul]
      rw [hlhs]
      have hterm : ∀ p : Fin m × Fin r,
          ((LinearMap.toMatrix eVK eVK (f.restrictScalars K)).charmatrix p q • ePK p) j' =
            if j' = p.2 then
              ((if p = q then Polynomial.X else 0) -
                Polynomial.C (b.repr (M p.2 q.2 * b q.1) p.1)).map (algebraMap K S) *
                Polynomial.C (b p.1)
            else 0 := by
        intro p
        rw [Pi.smul_apply, hePK_apply]
        change ((LinearMap.toMatrix eVK eVK (f.restrictScalars K)).charmatrix p q).map
          (algebraMap K S) * Pi.single (M := fun _ => S[X]) p.2 (Polynomial.C (b p.1)) j' = _
        by_cases h : j' = p.2
        · subst h
          rw [Pi.single_eq_same, ite_eq_left_iff.mpr (fun hn => absurd rfl hn),
            Matrix.charmatrix_apply, htoMatVK]
          by_cases hpq : p = q <;> simp [hpq]
        · rw [Pi.single_eq_of_ne h, mul_zero, ite_eq_right_iff.mpr (fun he => absurd he h)]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single j']
      · simp only [ite_true, Polynomial.map_sub, Polynomial.map_C, sub_mul, Finset.sum_sub_distrib]
        congr 1
        · by_cases hj : j' = q.2
          · rw [Finset.sum_eq_single q.1]
            · simp [hj]
            · intro i' _ hi'
              have hne : (i', j') ≠ q := fun h => hi' (congrArg Prod.fst h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hj)]
            symm
            refine Finset.sum_eq_zero fun i' _ => ?_
            have hne : (i', j') ≠ q := fun h => hj (congrArg Prod.snd h)
            simp [hne]
        · simp only [← Polynomial.C_mul, ← map_sum]
          congr 1
          have hsum := (b.sum_repr (M j' q.2 * b q.1)).symm
          simpa only [Algebra.smul_def] using hsum
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact absurd (Finset.mem_univ _) h
    apply Matrix.ext; intro p q
    rw [LinearMap.toMatrix_apply]
    change ePK.repr (T (ePK q)) p = _
    rw [hreprT q, map_sum, finsupp_finsetSum_apply, Finset.sum_eq_single p]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro p' _ hp'
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hp'.symm, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hrestr_det, ← LinearMap.det_toMatrix ePK, hmat_eq, ← Matrix.charpoly,
    LinearMap.charpoly_toMatrix _ eVK]

end LinearAlgebraHelpers

section ReducedCharpolyCSA

private theorem matrix_charpoly_map {R S n : Type*} [CommRing R] [CommRing S] [Fintype n]
    [DecidableEq n] (f : R →+* S) (A : Matrix n n R) :
    (A.map f).charpoly = A.charpoly.map f := by
  rw [Matrix.charpoly, Matrix.charpoly]
  change (A.map f).charmatrix.det = (Polynomial.mapRingHom f) A.charmatrix.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem matrix_charpoly_conj {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (g : GL n R) (A : Matrix n n R) :
    ((g : Matrix n n R) * A * (g⁻¹ : GL n R)).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm ((g : Matrix n n R) * A) (g⁻¹ : GL n R), ← Matrix.mul_assoc]
  have h1 : (g⁻¹ : GL n R).1 * (g : Matrix n n R) = 1 := by
    exact_mod_cast g.inv_mul
  rw [h1, Matrix.one_mul]

private theorem charpoly_baseChange (F₀ M A : Type*) [Field F₀] [Field M] [Algebra F₀ M]
    [AddCommGroup A] [Module F₀ A] [FiniteDimensional F₀ A] (f : A →ₗ[F₀] A) :
    f.charpoly.map (algebraMap F₀ M) = (f.baseChange M).charpoly := by
  let bA := Module.finBasis F₀ A
  let bMA : Module.Basis (Fin (Module.finrank F₀ A)) M (M ⊗[F₀] A) := bA.baseChange M
  rw [← LinearMap.charpoly_toMatrix f bA, ← LinearMap.charpoly_toMatrix (f.baseChange M) bMA,
    ← matrix_charpoly_map]
  congr 1
  apply Matrix.ext; intro i j
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have h1 : (f.baseChange M) (bMA j) = 1 ⊗ₜ[F₀] (f (bA j)) := by
    simp [bMA]
  have hsum : (∑ k, (1 : M) ⊗ₜ[F₀] ((bA.repr (f (bA j))) k • bA k)) =
      ∑ k, algebraMap F₀ M ((bA.repr (f (bA j))) k) • bMA k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul M]
    simp [bMA]
  conv_rhs =>
    rw [h1, ← bA.sum_repr (f (bA j)), TensorProduct.tmul_sum, hsum, map_sum bMA.repr,
      finsupp_finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro k _ hki
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hki.symm, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem charpoly_mulRight_baseChange_eq_pow (F₀ M A : Type*) [Field F₀] [Field M]
    [Algebra F₀ M] [Ring A] [Algebra F₀ A] [FiniteDimensional F₀ A] (s : ℕ)
    (e : M ⊗[F₀] A ≃ₐ[M] Matrix (Fin s) (Fin s) M) (u : A) :
    ((LinearMap.mulRight F₀ u).baseChange M).charpoly = (e (1 ⊗ₜ[F₀] u)).charpoly ^ s := by
  let B : Matrix (Fin s) (Fin s) M := e (1 ⊗ₜ[F₀] u)
  have hconj1 : e.toLinearEquiv.conj ((LinearMap.mulRight F₀ u).baseChange M) =
      LinearMap.mulRight M B := by
    apply LinearMap.ext; intro X
    change e (((LinearMap.mulRight F₀ u).baseChange M) (e.symm X)) = X * B
    have hmul : ∀ z : M ⊗[F₀] A,
        ((LinearMap.mulRight F₀ u).baseChange M) z = z * (1 ⊗ₜ[F₀] u) := by
      intro z
      refine TensorProduct.inductionOn z ?_ ?_
      · intro m a
        simp [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mulRight_apply]
      · intro x y ihx ihy; rw [map_add, add_mul, ihx, ihy]
    rw [hmul, map_mul, e.apply_symm_apply]
  rw [← LinearEquiv.charpoly_conj e.toLinearEquiv, hconj1]
  let eRows : Matrix (Fin s) (Fin s) M ≃ₗ[M] (Fin s → (Fin s → M)) :=
    { toFun := fun X i j => X i j
      invFun := fun f => Matrix.of f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hconj2 : eRows.conj (LinearMap.mulRight M B) =
      LinearMap.pi fun i : Fin s => B.transpose.mulVecLin.comp (LinearMap.proj i) := by
    apply LinearMap.ext; intro f
    funext i j
    change (Matrix.of f * B) i j = (B.transpose.mulVec (f i)) j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [← LinearEquiv.charpoly_conj eRows, hconj2, charpoly_pi_const,
    Matrix.charpoly_mulVecLin, Matrix.charpoly_transpose]

/-- Existence of the Galois-descended reduced characteristic polynomial of an element `u` of a
finite-dimensional central simple algebra `A` over a field `F₀`. -/
private theorem exists_reducedCharpolyCSA (F₀ A : Type*) [Field F₀] [Ring A] [Algebra F₀ A]
    [FiniteDimensional F₀ A] [Algebra.IsCentral F₀ A] [IsSimpleRing A] (u : A) :
    ∃ P : F₀[X], P.Monic ∧ P.natDegree = TauCeti.Algebra.deg F₀ A ∧
      P ^ TauCeti.Algebra.deg F₀ A = (LinearMap.mulRight F₀ u).charpoly := by
  classical
  obtain ⟨M, hMfin, hMgal, hMsplit⟩ := TauCeti.Algebra.exists_finiteGalois_splittingField F₀ A
  let _ := hMfin
  let _ := hMgal
  let s := TauCeti.Algebra.deg F₀ A
  obtain ⟨e⟩ := hMsplit.nonempty_algEquiv_matrix_deg
  let B : Matrix (Fin s) (Fin s) M := e (1 ⊗ₜ[F₀] u)
  let PM : M[X] := B.charpoly
  have hgal_inv : ∀ σ : M ≃ₐ[F₀] M, PM.map σ.toRingHom = PM := by
    intro σ
    rw [← matrix_charpoly_map]
    let σTens : M ⊗[F₀] A ≃ₐ[F₀] M ⊗[F₀] A :=
      Algebra.TensorProduct.congr σ (AlgEquiv.refl (R := F₀))
    let eσ : M ⊗[F₀] A ≃ₐ[M] Matrix (Fin s) (Fin s) M :=
      { toFun := fun z => (e (σTens.symm z)).map σ.toRingHom
        invFun := fun X => σTens (e.symm (X.map σ.symm.toRingHom))
        left_inv := fun z => by
          dsimp only
          have hmap : ((e (σTens.symm z)).map σ.toRingHom).map σ.symm.toRingHom =
              e (σTens.symm z) := by
            ext i j; simp
          rw [hmap, e.symm_apply_apply, σTens.apply_symm_apply]
        right_inv := fun X => by
          dsimp only
          rw [σTens.symm_apply_apply, e.apply_symm_apply]
          ext i j; simp
        map_mul' := fun z₁ z₂ => by
          rw [map_mul σTens.symm, ← Matrix.map_mul]
          exact congrArg (·.map σ.toRingHom) (e.map_mul' _ _)
        map_add' := fun z₁ z₂ => by
          rw [map_add σTens.symm]
          have h := e.map_add' (σTens.symm z₁) (σTens.symm z₂)
          apply Matrix.ext; intro i j
          simp only [Matrix.map_apply, Matrix.add_apply]
          rw [← map_add σ.toRingHom]
          exact congrArg (fun X : Matrix (Fin s) (Fin s) M => σ.toRingHom (X i j)) h
        commutes' := fun m => by
          have h1 : algebraMap M (M ⊗[F₀] A) m = m ⊗ₜ[F₀] (1 : A) := rfl
          rw [h1]
          have h2 : σTens.symm (m ⊗ₜ[F₀] (1 : A)) = σ.symm m ⊗ₜ[F₀] (1 : A) := rfl
          rw [h2]
          have h3 : e (σ.symm m ⊗ₜ[F₀] (1 : A)) =
              algebraMap M (Matrix (Fin s) (Fin s) M) (σ.symm m) :=
            e.commutes (σ.symm m)
          rw [h3]
          ext i j
          by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij] }
    obtain ⟨g, hg⟩ := AlgEquiv.exists_forall_eq_mul_mul_inv e eσ
    have hgu : B.map σ.toRingHom =
        (g : Matrix (Fin s) (Fin s) M) * B * (g⁻¹ : GL (Fin s) M) := by
      have h1 := hg (1 ⊗ₜ[F₀] u)
      have h2 : σTens.symm (1 ⊗ₜ[F₀] u) = 1 ⊗ₜ[F₀] u := by
        change σ.symm 1 ⊗ₜ[F₀] u = 1 ⊗ₜ[F₀] u
        rw [map_one]
      change (e (σTens.symm (1 ⊗ₜ[F₀] u))).map σ.toRingHom =
        (g : Matrix (Fin s) (Fin s) M) * e (1 ⊗ₜ[F₀] u) * (g⁻¹ : GL (Fin s) M) at h1
      rw [h2] at h1
      exact h1
    rw [hgu]
    exact matrix_charpoly_conj g B
  have hcoeff_mem : ∀ k : ℕ, ∃ c : F₀, algebraMap F₀ M c = PM.coeff k := by
    intro k
    have hfix : PM.coeff k ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[F₀] M)) := by
      intro σ
      have hk := congrArg (fun p : M[X] => p.coeff k) (hgal_inv σ.1)
      rw [Polynomial.coeff_map] at hk
      exact hk
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
    exact hfix
  choose c hc using hcoeff_mem
  let P : F₀[X] := ∑ k ∈ PM.support, Polynomial.monomial k (c k)
  have hPmap : P.map (algebraMap F₀ M) = PM := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    change (P.map (algebraMap F₀ M)).coeff k = PM.coeff k
    rw [Polynomial.coeff_map]
    dsimp only [P]
    rw [coeff_finsetSum]
    by_cases hk : k ∈ PM.support
    · rw [Finset.sum_eq_single k]
      · simp [hc k]
      · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
      · intro h; exact absurd hk h
    · have h0 : PM.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [h0]
      have hsum0 : (∑ j ∈ PM.support, (Polynomial.monomial j (c j)).coeff k) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hjk : j ≠ k := fun h => hk (h ▸ hj)
          simp [Polynomial.coeff_monomial, hjk]
      rw [hsum0, map_zero]
  have hPmonic : P.Monic := by
    have hPM : PM.Monic := B.charpoly_monic
    rw [← hPmap] at hPM
    exact Polynomial.monic_of_injective (algebraMap F₀ M).injective hPM
  have hPdeg : P.natDegree = s := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (algebraMap F₀ M).injective (p := P)
    rw [hPmap] at h1
    rw [← h1, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hpow : P ^ s = (LinearMap.mulRight F₀ u).charpoly := by
    refine Polynomial.map_injective (algebraMap F₀ M) (algebraMap F₀ M).injective ?_
    rw [Polynomial.map_pow, hPmap, charpoly_baseChange F₀ M A (LinearMap.mulRight F₀ u),
      charpoly_mulRight_baseChange_eq_pow F₀ M A s e u]
  exact ⟨P, hPmonic, hPdeg, hpow⟩

/-- The reduced characteristic polynomial of an element `u` of a finite-dimensional central simple
algebra `A` over a field `F₀` (`Reiner03`, §9.13). -/
def reducedCharpolyCSA (F₀ A : Type*) [Field F₀] [Ring A] [Algebra F₀ A]
    [FiniteDimensional F₀ A] [Algebra.IsCentral F₀ A] [IsSimpleRing A] (u : A) : F₀[X] :=
  Classical.choose (exists_reducedCharpolyCSA F₀ A u)

/-- `reducedCharpolyCSA` is monic. -/
theorem reducedCharpolyCSA_monic (F₀ A : Type*) [Field F₀] [Ring A] [Algebra F₀ A]
    [FiniteDimensional F₀ A] [Algebra.IsCentral F₀ A] [IsSimpleRing A] (u : A) :
    (reducedCharpolyCSA F₀ A u).Monic :=
  (Classical.choose_spec (exists_reducedCharpolyCSA F₀ A u)).1

/-- `reducedCharpolyCSA` has degree equal to `TauCeti.Algebra.deg F₀ A`. -/
theorem reducedCharpolyCSA_natDegree (F₀ A : Type*) [Field F₀] [Ring A] [Algebra F₀ A]
    [FiniteDimensional F₀ A] [Algebra.IsCentral F₀ A] [IsSimpleRing A] (u : A) :
    (reducedCharpolyCSA F₀ A u).natDegree = TauCeti.Algebra.deg F₀ A :=
  (Classical.choose_spec (exists_reducedCharpolyCSA F₀ A u)).2.1

/-- The `deg(A)`-th power of `reducedCharpolyCSA F₀ A u` equals the characteristic polynomial of
right multiplication by `u` on `A`. -/
theorem reducedCharpolyCSA_pow_eq_charpoly_mulRight (F₀ A : Type*) [Field F₀] [Ring A]
    [Algebra F₀ A] [FiniteDimensional F₀ A] [Algebra.IsCentral F₀ A] [IsSimpleRing A] (u : A) :
    (reducedCharpolyCSA F₀ A u) ^ TauCeti.Algebra.deg F₀ A =
      (LinearMap.mulRight F₀ u).charpoly :=
  (Classical.choose_spec (exists_reducedCharpolyCSA F₀ A u)).2.2

/-- Uniqueness of `reducedCharpolyCSA`: any monic polynomial whose `deg(A)`-th power equals
`(LinearMap.mulRight F₀ u).charpoly` is equal to `reducedCharpolyCSA F₀ A u`. -/
theorem eq_reducedCharpolyCSA_of_monic_pow {F₀ A : Type*} [Field F₀] [Ring A] [Algebra F₀ A]
    [FiniteDimensional F₀ A] [Algebra.IsCentral F₀ A] [IsSimpleRing A] {u : A} {P : F₀[X]}
    (hP : P.Monic) (hpow : P ^ TauCeti.Algebra.deg F₀ A = (LinearMap.mulRight F₀ u).charpoly) :
    P = reducedCharpolyCSA F₀ A u :=
  eq_of_monic_pow_eq (TauCeti.Algebra.deg_pos F₀ A) hP (reducedCharpolyCSA_monic F₀ A u)
    (hpow.trans (reducedCharpolyCSA_pow_eq_charpoly_mulRight F₀ A u).symm)

end ReducedCharpolyCSA

section DrinfeldReducedCharpoly

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] [FiniteDimensional F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

private theorem fSub_mul_comm (φ : DrinfeldModule F L γ r) (a b : FSub φ) :
    a * b = b * a :=
  (isField_fSub φ).mul_comm a b

/-- Wrapper around `FSub φ` carrying the `K = F(x)`-algebra structure via `x ↦ φ_x`
(`embedKtoFSub φ`), separated from the central `Z₀ = F(τ^n)`-algebra structure on `FSub φ`. -/
@[ext]
private structure FSubK (φ : DrinfeldModule F L γ r) where
  val : FSub φ

private def fSubKEquiv (φ : DrinfeldModule F L γ r) : FSubK φ ≃ FSub φ :=
  ⟨FSubK.val, FSubK.mk, fun _ => rfl, fun _ => rfl⟩

private instance instFieldFSubK (φ : DrinfeldModule F L γ r) : Field (FSubK φ) := by
  let _instF : Field (FSub φ) := (isField_fSub φ).toField
  exact (fSubKEquiv φ).field

private def fSubKRingEquiv (φ : DrinfeldModule F L γ r) : FSubK φ ≃+* FSub φ where
  toEquiv := fSubKEquiv φ
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private instance instAlgebraRatFuncFSubK (φ : DrinfeldModule F L γ r) :
    Algebra (RatFunc F) (FSubK φ) :=
  ((fSubKRingEquiv φ).symm.toRingHom.comp (embedKtoFSub φ).toRingHom).toAlgebra

private instance instFiniteDimensionalRatFuncFSubK (φ : DrinfeldModule F L γ r) :
    FiniteDimensional (RatFunc F) (FSubK φ) := by
  let f : FSubK φ →ₗ[RatFunc F] SkewFracMod φ :=
    { toFun := fun a => ⟨a.val.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun k a => by
        apply SkewFracMod.ext
        rw [skewFracMod_smul_ratFunc_val, Algebra.smul_def]
        have hmul : (algebraMap (RatFunc F) (FSubK φ) k * a).val.1 =
            (embedKtoFSub φ k * a.val).1 := rfl
        change (algebraMap (RatFunc F) (FSubK φ) k * a).val.1 = a.val.1 * embedK φ k
        rw [hmul, ← embedKtoFSub_val φ k]
        exact congrArg Subtype.val (fSub_mul_comm φ (embedKtoFSub φ k) a.val) }
  have hinj : Function.Injective f := fun a b h =>
    FSubK.ext (Subtype.ext (congrArg SkewFracMod.val h))
  exact Module.Finite.of_injective f hinj

/-- Wrapper around `End0 φ` carrying the `K = F(x)`-algebra and `FSubK φ`-algebra structures. -/
@[ext]
private structure End0K (φ : DrinfeldModule F L γ r) where
  val : End0 φ

private def end0KEquiv (φ : DrinfeldModule F L γ r) : End0K φ ≃ End0 φ :=
  ⟨End0K.val, End0K.mk, fun _ => rfl, fun _ => rfl⟩

private instance instDivisionRingEnd0K (φ : DrinfeldModule F L γ r) : DivisionRing (End0K φ) :=
  (end0KEquiv φ).divisionRing

private instance instAlgebraFSubKEnd0K (φ : DrinfeldModule F L γ r) :
    Algebra (FSubK φ) (End0K φ) :=
  RingHom.toAlgebra'
    { toFun := fun a => ⟨⟨a.val.1, fun x hx =>
        congrArg Subtype.val (fSub_mul_comm φ ⟨x, hx⟩ a.val)⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    fun a x => by
      apply End0K.ext; apply Subtype.ext
      exact x.val.2 a.val.1 a.val.2

private instance instAlgebraRatFuncEnd0K (φ : DrinfeldModule F L γ r) :
    Algebra (RatFunc F) (End0K φ) :=
  RingHom.toAlgebra'
    { toFun := fun k => ⟨⟨embedK φ k, fun x hx => by
        rw [← embedKtoFSub_val φ k]
        exact congrArg Subtype.val (fSub_mul_comm φ ⟨x, hx⟩ (embedKtoFSub φ k))⟩⟩
      map_one' := by apply End0K.ext; apply Subtype.ext; exact map_one (embedK φ)
      map_mul' := fun _ _ => by apply End0K.ext; apply Subtype.ext; exact map_mul (embedK φ) _ _
      map_zero' := by apply End0K.ext; apply Subtype.ext; exact map_zero (embedK φ)
      map_add' := fun _ _ => by apply End0K.ext; apply Subtype.ext; exact map_add (embedK φ) _ _ }
    fun k x => by
      apply End0K.ext; apply Subtype.ext
      exact x.val.2 (embedK φ k) (embedK_mem_fSub φ k)

private instance instIsScalarTowerEnd0K (φ : DrinfeldModule F L γ r) :
    IsScalarTower (RatFunc F) (FSubK φ) (End0K φ) :=
  IsScalarTower.of_algebraMap_eq fun k => by
    apply End0K.ext; apply Subtype.ext
    exact (embedKtoFSub_val φ k).symm

private instance instFiniteDimensionalRatFuncEnd0K (φ : DrinfeldModule F L γ r) :
    FiniteDimensional (RatFunc F) (End0K φ) := by
  let f : End0K φ →ₗ[RatFunc F] SkewFracMod φ :=
    { toFun := fun a => ⟨a.val.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun k a => by
        apply SkewFracMod.ext
        rw [skewFracMod_smul_ratFunc_val, Algebra.smul_def]
        exact a.val.2 (embedK φ k) (embedK_mem_fSub φ k) }
  have hinj : Function.Injective f := fun a b h =>
    End0K.ext (Subtype.ext (congrArg SkewFracMod.val h))
  exact Module.Finite.of_injective f hinj

private instance instFiniteDimensionalFSubKEnd0K (φ : DrinfeldModule F L γ r) :
    FiniteDimensional (FSubK φ) (End0K φ) :=
  Module.Finite.of_restrictScalars_finite (RatFunc F) (FSubK φ) (End0K φ)

private instance instIsCentralFSubKEnd0K (φ : DrinfeldModule F L γ r) :
    Algebra.IsCentral (FSubK φ) (End0K φ) := by
  open scoped IsMulCommutative in
  have hcent := isCentral_fSub_end0 φ
  constructor
  intro x hx
  have hx' : x.val ∈ Subalgebra.center (FSub φ) (End0 φ) :=
    Subalgebra.mem_center_iff.mpr fun y => congrArg End0K.val (Subalgebra.mem_center_iff.mp hx ⟨y⟩)
  obtain ⟨c, hc⟩ := hcent.out hx'
  refine ⟨⟨c⟩, ?_⟩
  apply End0K.ext; apply Subtype.ext
  exact congrArg Subtype.val hc

private theorem finrank_end0_eq_mul (φ : DrinfeldModule F L γ r) :
    Module.finrank (RatFunc F) (End0 φ) =
      Module.finrank (RatFunc F) (FSub φ) * Module.finrank (FSubK φ) (End0K φ) := by
  let K := RatFunc F
  let b1 := Module.finBasis K (FSub φ)
  let b2 := Module.finBasis (FSubK φ) (End0K φ)
  let vec : Fin (Module.finrank K (FSub φ)) × Fin (Module.finrank (FSubK φ) (End0K φ)) → End0 φ :=
    fun p => ⟨(b1 p.1).1 * (b2 p.2).val.1, fun x hx => by
      have h1 : x * (b1 p.1).1 = (b1 p.1).1 * x :=
        congrArg Subtype.val (fSub_mul_comm φ ⟨x, hx⟩ (b1 p.1))
      have h2 : x * (b2 p.2).val.1 = (b2 p.2).val.1 * x := (b2 p.2).val.2 x hx
      calc x * ((b1 p.1).1 * (b2 p.2).val.1)
          = (x * (b1 p.1).1) * (b2 p.2).val.1 := (mul_assoc _ _ _).symm
        _ = (b1 p.1).1 * (x * (b2 p.2).val.1) := by rw [h1, mul_assoc]
        _ = (b1 p.1).1 * (b2 p.2).val.1 * x := by rw [h2, ← mul_assoc]⟩
  have hli : LinearIndependent K vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    let s : Fin (Module.finrank (FSubK φ) (End0K φ)) → FSubK φ :=
      fun j => ⟨∑ i, c (i, j) • b1 i⟩
    have hsum : (∑ j, s j • b2 j) = 0 := by
      apply End0K.ext; apply Subtype.ext
      have hval : (∑ j, s j • b2 j).val.1 = ∑ q, (c q • vec q).1 := by
        have hs1 : ∀ (t : Finset (Fin (Module.finrank (FSubK φ) (End0K φ))))
            (g : Fin (Module.finrank (FSubK φ) (End0K φ)) → End0K φ),
            (∑ j ∈ t, g j).val.1 = ∑ j ∈ t, (g j).val.1 := by
          intro t g; classical
          induction t using Finset.induction_on with
          | empty => rfl
          | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        rw [hs1, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsm : (s j • b2 j).val.1 = (s j).val.1 * (b2 j).val.1 := rfl
        rw [hsm]
        have hsj : (s j).val.1 = ∑ i, (c (i, j) • b1 i).1 := map_sum (FSub φ).val _ _
        rw [hsj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change algebraMap K (SkewFrac F L) (c (i, j)) * (b1 i).1 * (b2 j).val.1 =
          algebraMap K (SkewFrac F L) (c (i, j)) * ((b1 i).1 * (b2 j).val.1)
        exact mul_assoc _ _ _
      rw [hval]
      have hcval := congrArg Subtype.val hc
      have hs2 : (∑ q, c q • vec q).1 = ∑ q, (c q • vec q).1 := map_sum (End0 φ).val _ _
      exact hs2.symm.trans hcval
    have hs0 : s p.2 = 0 := Fintype.linearIndependent_iff.mp b2.linearIndependent s hsum p.2
    have hsum1 : ∑ i, c (i, p.2) • b1 i = 0 := congrArg FSubK.val hs0
    exact Fintype.linearIndependent_iff.mp b1.linearIndependent _ hsum1 p.1
  have hsp : ⊤ ≤ Submodule.span K (Set.range vec) := by
    intro z _
    let coords : Fin (Module.finrank K (FSub φ)) × Fin (Module.finrank (FSubK φ) (End0K φ)) → K :=
      fun p => b1.repr (b2.repr ⟨z⟩ p.2).val p.1
    have hz : z = ∑ p, coords p • vec p := by
      apply Subtype.ext
      have hz2 : (⟨z⟩ : End0K φ) = ∑ j, b2.repr ⟨z⟩ j • b2 j := (b2.sum_repr ⟨z⟩).symm
      have hzval := congrArg (fun x : End0K φ => x.val.1) hz2
      have hs1 : ∀ (t : Finset (Fin (Module.finrank (FSubK φ) (End0K φ))))
          (g : Fin (Module.finrank (FSubK φ) (End0K φ)) → End0K φ),
          (∑ j ∈ t, g j).val.1 = ∑ j ∈ t, (g j).val.1 := by
        intro t g; classical
        induction t using Finset.induction_on with
        | empty => rfl
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [hs1] at hzval
      have hs2 : (∑ p, coords p • vec p).1 = ∑ p, (coords p • vec p).1 :=
        map_sum (End0 φ).val _ _
      rw [hzval, hs2, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (b2.repr ⟨z⟩ j).val.1 * (b2 j).val.1 = _
      have hb1 : (b2.repr ⟨z⟩ j).val = ∑ i, b1.repr (b2.repr ⟨z⟩ j).val i • b1 i :=
        (b1.sum_repr _).symm
      have hfsub_sum : (∑ i, b1.repr (b2.repr ⟨z⟩ j).val i • b1 i).1 =
          ∑ i, (b1.repr (b2.repr ⟨z⟩ j).val i • b1 i).1 :=
        map_sum (FSub φ).val _ _
      rw [hb1, hfsub_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change algebraMap K (SkewFrac F L) (coords (i, j)) * (b1 i).1 * (b2 j).val.1 =
        algebraMap K (SkewFrac F L) (coords (i, j)) * ((b1 i).1 * (b2 j).val.1)
      exact mul_assoc _ _ _
    rw [hz]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let bAll := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis bAll, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The reduced characteristic polynomial over `K = F(x)` of an element `u ∈ End_L^0(φ)`
(Definition 2, `main.tex:355-360`): the norm from the center `Z(End_L^0(φ)) = FSub φ` down to
`K = F(x)` of the reduced characteristic polynomial in the central simple algebra `End_L^0(φ)`. -/
def reducedCharpolyK (φ : DrinfeldModule F L γ r) (u : End0 φ) : (RatFunc F)[X] :=
  polyNorm (RatFunc F) (FSubK φ) (reducedCharpolyCSA (FSubK φ) (End0K φ) ⟨u⟩)

/-- `reducedCharpolyK` is monic. -/
theorem reducedCharpolyK_monic (φ : DrinfeldModule F L γ r) (u : End0 φ) :
    (reducedCharpolyK φ u).Monic :=
  polyNorm_monic (RatFunc F) (FSubK φ) (reducedCharpolyCSA_monic (FSubK φ) (End0K φ) ⟨u⟩)

/-- Core comparison theorem (Anglès 1997, Theorem 3.2): over `K = F(x)`, the reduced
characteristic polynomial `reducedCharpolyK φ (endToEnd0 φ u)` equals the image of the
crystalline characteristic polynomial `crysCharpolyA φ u`. -/
theorem reducedCharpolyK_eq_crysCharpolyA (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    reducedCharpolyK φ (endToEnd0 φ u) =
      (crysCharpolyA φ u).map (algebraMap F[X] (RatFunc F)) := by
  let K := RatFunc F
  let n := Module.finrank F L
  let d := Module.finrank K (FSub φ)
  let s := TauCeti.Algebra.deg (FSubK φ) (End0K φ)
  have hds : d * s = n := by
    have hmul := finrank_fSub_mul_finrank_end0 φ
    have hdeg_sq : s ^ 2 = Module.finrank (FSubK φ) (End0K φ) :=
      TauCeti.Algebra.deg_sq (FSubK φ) (End0K φ)
    have hfin_end0 : Module.finrank K (End0 φ) = d * s ^ 2 := by
      rw [finrank_end0_eq_mul φ, ← hdeg_sq]
    have hsq : (d * s) ^ 2 = n ^ 2 := by
      calc (d * s) ^ 2 = d * (d * s ^ 2) := by ring
        _ = d * Module.finrank K (End0 φ) := by rw [hfin_end0]
        _ = n * n := hmul
        _ = n ^ 2 := by ring
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  -- Way 1: compute `((endoSkewFracMod φ u).restrictScalars K).charpoly` via `LKField F L / K`.
  have hway1 : ((endoSkewFracMod φ u).restrictScalars K).charpoly =
      ((crysCharpolyA φ u).map (algebraMap F[X] K)) ^ n := by
    rw [charpoly_restrictScalars K (LKField F L) (endoSkewFracMod φ u)]
    have hchar : (endoSkewFracMod φ u).charpoly =
        ((crysCharpolyA φ u).map (algebraMap F[X] K)).map (algebraMap K (LKField F L)) := by
      rw [← LinearMap.charpoly_toMatrix (endoSkewFracMod φ u) (skewFracLKBasis φ),
        toMatrix_endoSkewFracMod, matrix_charpoly_map, ← charpolyLPoly_eq, ← map_crysCharpolyA,
        Polynomial.map_map, Polynomial.map_map]
      congr 1
      refine RingHom.ext fun p => ?_
      change embedLPolyToLK F L (embedAtoLPoly F L p) =
        algebraMap K (LKField F L) (algebraMap F[X] K p)
      exact (embedKtoLK_algebraMap F L p).symm
    rw [hchar, polyNorm_map K (LKField F L), finrank_lkField F L]
  -- Way 2: compute `((endoSkewFracMod φ u).restrictScalars K).charpoly` via right `End0 φ`-action.
  have hway2 : ((endoSkewFracMod φ u).restrictScalars K).charpoly =
      (reducedCharpolyK φ (endToEnd0 φ u)) ^ n := by
    let _ : Module (End0 φ)ᵐᵒᵖ (SkewFrac F L) :=
      { smul := fun a z => z * a.unop.1
        one_smul := fun z => mul_one z
        mul_smul := fun a b z => (mul_assoc z b.unop.1 a.unop.1).symm
        smul_zero := fun a => zero_mul a.unop.1
        smul_add := fun a z₁ z₂ => add_mul z₁ z₂ a.unop.1
        add_smul := fun a b z => mul_add z a.unop.1 b.unop.1
        zero_smul := fun z => mul_zero z }
    let _ : IsScalarTower K (End0 φ)ᵐᵒᵖ (SkewFrac F L) :=
      { smul_assoc := fun k a z => by
          change z * (k • a.unop).1 = k • (z * a.unop.1)
          rw [Algebra.smul_def, Algebra.smul_def]
          change z * (algebraMap K (SkewFrac F L) k * a.unop.1) =
            algebraMap K (SkewFrac F L) k * (z * a.unop.1)
          rw [← mul_assoc, ← Algebra.commutes k z, mul_assoc] }
    have _ : FiniteDimensional (End0 φ)ᵐᵒᵖ (SkewFrac F L) :=
      Module.Finite.of_restrictScalars_finite K (End0 φ)ᵐᵒᵖ (SkewFrac F L)
    have hfin_right : Module.finrank (End0 φ)ᵐᵒᵖ (SkewFrac F L) = d := by
      have htower := Module.finrank_mul_finrank K (End0 φ)ᵐᵒᵖ (SkewFrac F L)
      have hop : Module.finrank K (End0 φ)ᵐᵒᵖ = Module.finrank K (End0 φ) :=
        (MulOpposite.opLinearEquiv K (M := End0 φ)).symm.finrank_eq
      rw [hop, finrank_skewFrac F L, ← finrank_fSub_mul_finrank_end0 φ] at htower
      have hpos : 0 < Module.finrank K (End0 φ) := Module.finrank_pos
      exact Nat.eq_of_mul_eq_mul_left hpos (htower.trans (mul_comm _ _))
    let bR : Module.Basis (Fin d) (End0 φ)ᵐᵒᵖ (SkewFrac F L) :=
      (Module.finBasis (End0 φ)ᵐᵒᵖ (SkewFrac F L)).reindex (finCongr hfin_right)
    let Ψ : (Fin d → End0K φ) ≃ₗ[K] SkewFracMod φ :=
      { toFun := fun v => ⟨∑ i : Fin d, bR i * (v i).val.1⟩
        invFun := fun z i => ⟨(bR.repr z.val i).unop⟩
        left_inv := fun v => by
          funext i
          dsimp only
          apply End0K.ext
          have hsum : (∑ j : Fin d, bR j * (v j).val.1) =
              ∑ j : Fin d, MulOpposite.op (v j).val • bR j := rfl
          rw [hsum, map_sum, finsupp_finsetSum_apply, Finset.sum_eq_single i]
          · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
              smul_eq_mul, mul_one]
            rfl
          · intro j _ hji
            rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
              Finsupp.single_eq_of_ne hji.symm, smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        right_inv := fun z => by
          dsimp only
          apply SkewFracMod.ext
          exact bR.sum_repr z.val
        map_add' := fun v w => by
          apply SkewFracMod.ext
          change (∑ i : Fin d, bR i * ((v i).val.1 + (w i).val.1)) =
            (∑ i : Fin d, bR i * (v i).val.1) + (∑ i : Fin d, bR i * (w i).val.1)
          simp only [mul_add, Finset.sum_add_distrib]
        map_smul' := fun k v => by
          apply SkewFracMod.ext
          rw [skewFracMod_smul_ratFunc_val, Finset.sum_mul]
          dsimp only
          refine Finset.sum_congr rfl fun i _ => ?_
          change bR i * (k • v i).val.1 = bR i * (v i).val.1 * embedK φ k
          rw [Algebra.smul_def]
          change bR i * (embedK φ k * (v i).val.1) = bR i * (v i).val.1 * embedK φ k
          rw [(v i).val.2 (embedK φ k) (embedK_mem_fSub φ k), mul_assoc] }
    let mulU : End0K φ →ₗ[FSubK φ] End0K φ := LinearMap.mulRight (FSubK φ) ⟨endToEnd0 φ u⟩
    have hconj : Ψ.symm.conj ((endoSkewFracMod φ u).restrictScalars K) =
        LinearMap.pi fun i : Fin d => (mulU.restrictScalars K).comp (LinearMap.proj i) := by
      apply LinearMap.ext; intro v
      apply Ψ.injective
      change Ψ (Ψ.symm ((endoSkewFracMod φ u) (Ψ v))) = _
      rw [Ψ.apply_symm_apply]
      apply SkewFracMod.ext
      rw [endoSkewFracMod_apply_val]
      change (∑ i : Fin d, bR i * (v i).val.1) * toSkewFrac F L u.1 =
        ∑ i : Fin d, bR i * ((v i).val.1 * (endToEnd0 φ u).1)
      rw [Finset.sum_mul, endToEnd0_val]
      refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [← LinearEquiv.charpoly_conj Ψ.symm, hconj, charpoly_pi_const,
      charpoly_restrictScalars K (FSubK φ) mulU,
      ← reducedCharpolyCSA_pow_eq_charpoly_mulRight (FSubK φ) (End0K φ) ⟨endToEnd0 φ u⟩,
      map_pow, ← pow_mul, mul_comm s d, hds]
    rfl
  have hn_pos : 0 < n := Module.finrank_pos
  have hmon1 : (reducedCharpolyK φ (endToEnd0 φ u)).Monic :=
    reducedCharpolyK_monic φ (endToEnd0 φ u)
  have hmon2 : ((crysCharpolyA φ u).map (algebraMap F[X] K)).Monic :=
    (crysCharpolyA_monic φ u).map _
  exact eq_of_monic_pow_eq hn_pos hmon1 hmon2 (hway2.symm.trans hway1)

/-- Existence of `drinfeldCharpoly φ u ∈ A[Z]` whose image in `K[Z]` equals
`reducedCharpolyK φ (endToEnd0 φ u)`. -/
private theorem exists_drinfeldCharpoly (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    ∃ P : F[X][X], P.map (algebraMap F[X] (RatFunc F)) = reducedCharpolyK φ (endToEnd0 φ u) :=
  ⟨crysCharpolyA φ u, (reducedCharpolyK_eq_crysCharpolyA φ u).symm⟩

/-- **Definition 2** (`main.tex:355-360`): the characteristic polynomial `charpoly(u) ∈ A[Z]` of an
endomorphism `u ∈ End_L(φ)` of a rank-`r` Drinfeld module `φ`, characterized as the unique
polynomial in `A[Z]` whose image in `K[Z]` equals the reduced characteristic polynomial
`reducedCharpolyK φ (endToEnd0 φ u)`. -/
def drinfeldCharpoly (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) : F[X][X] :=
  Classical.choose (exists_drinfeldCharpoly φ u)

/-- Defining property of `drinfeldCharpoly`: its image in `K[Z]` equals `reducedCharpolyK`. -/
theorem drinfeldCharpoly_map_ratFunc (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    (drinfeldCharpoly φ u).map (algebraMap F[X] (RatFunc F)) =
      reducedCharpolyK φ (endToEnd0 φ u) :=
  Classical.choose_spec (exists_drinfeldCharpoly φ u)

/-- The reduced characteristic polynomial equals the crystalline characteristic polynomial in
`A[Z]`. -/
theorem drinfeldCharpoly_eq_crysCharpolyA (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    drinfeldCharpoly φ u = crysCharpolyA φ u :=
  Polynomial.map_injective (algebraMap F[X] (RatFunc F)) (RatFunc.algebraMap_injective F) <|
    (drinfeldCharpoly_map_ratFunc φ u).trans (reducedCharpolyK_eq_crysCharpolyA φ u)

/-- **Theorem 3** (`theorem_cpoly`, `main.tex:729-732`; Anglès 1997, Theorem 3.2):
for every `u ∈ End_L(φ)`, applying `ι : A → W` coefficient-wise to `charpoly(u)` yields the
crystalline characteristic polynomial `charpoly_W(u*)`. -/
theorem theorem_cpoly (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    (drinfeldCharpoly φ u).map (iotaW γ).toRingHom = charpolyW φ u := by
  rw [drinfeldCharpoly_eq_crysCharpolyA, map_iotaW_crysCharpolyA]

/-- `drinfeldCharpoly φ u` is monic (`main.tex:362`). -/
theorem drinfeldCharpoly_monic (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    (drinfeldCharpoly φ u).Monic := by
  rw [drinfeldCharpoly_eq_crysCharpolyA]
  exact crysCharpolyA_monic φ u

/-- `drinfeldCharpoly φ u` has degree `r` (`main.tex:362`). -/
theorem drinfeldCharpoly_natDegree (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    (drinfeldCharpoly φ u).natDegree = r := by
  rw [drinfeldCharpoly_eq_crysCharpolyA]
  exact crysCharpolyA_natDegree φ u

/-- Pink's degree bound on the coefficients of `drinfeldCharpoly φ u` (`main.tex:364-366`,
Pink 1997 Prop. 4.3): `r * deg(a_i) ≤ deg_τ(u) * (r - i)` for every `i`. -/
theorem natDegree_coeff_drinfeldCharpoly_le (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (i : ℕ) :
    r * ((drinfeldCharpoly φ u).coeff i).natDegree ≤ skewNatDegree u.1 * (r - i) := by
  rw [drinfeldCharpoly_eq_crysCharpolyA, mul_comm]
  exact natDegree_coeff_crysCharpolyA_le φ u i

/-- Cayley–Hamilton identity for `drinfeldCharpoly φ u` (`main.tex:368`):
`u^r + ∑_{i=0}^{r-1} φ(a_i) u^i = 0`. -/
theorem eval_drinfeldCharpoly_eq_zero (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    u.1 ^ r + ∑ i : Fin r, φ.toAlgHom ((drinfeldCharpoly φ u).coeff i.1) * u.1 ^ i.1 = 0 := by
  rw [drinfeldCharpoly_eq_crysCharpolyA]
  have h := eval_crysCharpolyA_eq_zero φ u
  rw [Finset.sum_range_succ, add_comm, ← Fin.sum_univ_eq_sum_range] at h
  have hlead : (crysCharpolyA φ u).coeff r = 1 := by
    have hdeg := crysCharpolyA_natDegree φ u
    have hmon := (crysCharpolyA_monic φ u).leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at hmon
    exact hmon
  rw [hlead, map_one, one_mul] at h
  exact h

end DrinfeldReducedCharpoly

end

end Papers.arxiv_2302_08611
