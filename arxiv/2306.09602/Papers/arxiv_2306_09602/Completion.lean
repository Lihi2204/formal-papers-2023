module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Kapur, Paliath Narendran, "Existence
   and Construction of a Gr\"obner Basis for a Polynomial Ideal", arXiv:2306.09602,
   https://arxiv.org/abs/2306.09602v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09602.CriticalPairs
public import Papers.arxiv_2306_09602.Existence
import Mathlib.RingTheory.Int.Basic

/-!
# Critical-Pair Completion and Unconditional Termination

Formalizes Section 6 of Kapur and Narendran (`arXiv:2306.09602`, lines 199–203):

- `unique_canonicalSection5GB_of_criticalPairs`: remark after Theorem 6.2 (`main.tex` line 199).
- `IsCompletionStep`, `headMonomialIdeal`, `exists_finset_hc_mem_span_of_mem_headMonomialIdeal`:
  critical-pair completion transition and head-monomial ideal coefficient extraction.
- `completion_terminates` and `completion_terminates_strong`: unconditional Noetherian termination
  (`main.tex` line 202) yielding weak and strong polynomial Gröbner bases.
- `exists_completion_step`, `exists_completion_sequence`,
  `exists_weakPolyGroebnerBasis_by_completion`, `exists_strongPolyGroebnerBasis_by_completion`:
  existence of completion sequences and Gröbner bases obtained by completion.
- `exists_finite_completion_step`, `exists_finite_completion_sequence`,
  `exists_finite_weakPolyGroebnerBasis_by_completion`,
  `exists_finite_strongPolyGroebnerBasis_by_completion`: finiteness-preserving completion steps,
  sequences, and Gröbner bases starting from finite bases and finite syzygy generating sets.
- `completion_witness_int_2x_3x`: non-vacuity witness on `B₀ = {2x, 3x} ⊆ ℤ[x]`.
-/

public section

namespace Papers.arxiv_2306_09602

open MvPolynomial
open scoped MonomialOrder

section RemarkAfterTheorem62

/-- **Remark after Theorem 6.2** (Section 6, line 199): if every ideal of `R` admits a unique
finite canonical strong Gröbner basis under `unitRep`, and `B` satisfies the single-representation
G-polynomial and M-polynomial reduction conditions with respect to a `StrongGroebnerOracle`, then
`B` is a strong Gröbner basis of `(B)`, `(B)` has a unique finite canonical Section 5 strong
Gröbner basis `B*`, and if `B` is canonical in the Section 5 sense then `B = B*`. -/
theorem unique_canonicalSection5GB_of_criticalPairs {σ R : Type*} [CommRing R]
    [IsNoetherianRing R] [Finite σ] (m : MonomialOrder σ) (sys : ReductionSystem R)
    (unitRep : R → Prop)
    (hfin : ∀ J : Ideal R, ∃ G : Finset R, sys.IsCanonicalStrongGroebnerBasis unitRep (G : Set R) J)
    (huniq : ∀ (J : Ideal R) (G₁ G₂ : Set R),
      sys.IsCanonicalStrongGroebnerBasis unitRep G₁ J →
      sys.IsCanonicalStrongGroebnerBasis unitRep G₂ J → G₁ = G₂)
    (oracle : StrongGroebnerOracle sys)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    {B : Set (MvPolynomial σ R)}
    (hG : HasGPolyRedStarZero m oracle.toWeakGroebnerOracle B B)
    (hM : ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q → PolyRedStar m sys B q 0) :
    IsStrongPolyGroebnerBasis m sys B (Ideal.span B) ∧
      (∃! Bstar : Set (MvPolynomial σ R),
        IsCanonicalSection5GB m sys unitRep Bstar (Ideal.span B) ∧
          IsStrongPolyGroebnerBasis m sys Bstar (Ideal.span B) ∧ Bstar.Finite) ∧
      (IsCanonicalSection5GB m sys unitRep B (Ideal.span B) →
        ∀ Bstar : Set (MvPolynomial σ R),
          IsCanonicalSection5GB m sys unitRep Bstar (Ideal.span B) → B = Bstar) :=
  ⟨strongPolyGroebnerBasis_of_criticalPairs_exists m sys hsyz hG hM,
    existsUnique_canonicalSection5GB m sys unitRep hfin huniq (Ideal.span B),
    fun hcan _ hstar ↦ unique_canonicalSection5GB m huniq hcan hstar⟩

end RemarkAfterTheorem62

section CompletionDefs

variable {σ R : Type*} [CommRing R]

/-- One step `B → B'` of critical-pair completion (Section 6, line 201): `B'` extends `B` inside
`(B)` by nonzero normal forms wrt `B`, achieves `HasGPolyRedStarZero m oracle B B'`, and stops
(`B' = B`) iff all G-polynomial and M-polynomial critical pairs of `B` already reduce to `0` using
`B`. -/
@[expose] def IsCompletionStep (m : MonomialOrder σ) (sys : ReductionSystem R)
    (oracle : WeakGroebnerOracle sys)
    (syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R))
    (B B' : Set (MvPolynomial σ R)) : Prop :=
  B ⊆ B' ∧
  (∀ p ∈ B', p ∈ Ideal.span B) ∧
  (∀ p ∈ B' \ B, p ≠ 0 ∧ IsPolyNormalForm m sys B p) ∧
  HasGPolyRedStarZero m oracle B B' ∧
  ((HasGPolyRedStarZero m oracle B B ∧
    ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q → PolyRedStar m sys B q 0) ↔ B' = B)

/-- Unfolding lemma for `IsCompletionStep`. -/
lemma isCompletionStep_def (m : MonomialOrder σ) (sys : ReductionSystem R)
    (oracle : WeakGroebnerOracle sys)
    (syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R))
    (B B' : Set (MvPolynomial σ R)) :
    IsCompletionStep m sys oracle syzGen B B' =
      (B ⊆ B' ∧
        (∀ p ∈ B', p ∈ Ideal.span B) ∧
        (∀ p ∈ B' \ B, p ≠ 0 ∧ IsPolyNormalForm m sys B p) ∧
        HasGPolyRedStarZero m oracle B B' ∧
        ((HasGPolyRedStarZero m oracle B B ∧
          ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q → PolyRedStar m sys B q 0) ↔ B' = B)) :=
  rfl

/-- Characterization of `IsCompletionStep`. -/
@[simp, grind =]
lemma isCompletionStep_iff (m : MonomialOrder σ) (sys : ReductionSystem R)
    (oracle : WeakGroebnerOracle sys)
    (syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R))
    (B B' : Set (MvPolynomial σ R)) :
    IsCompletionStep m sys oracle syzGen B B' ↔
      B ⊆ B' ∧
        (∀ p ∈ B', p ∈ Ideal.span B) ∧
        (∀ p ∈ B' \ B, p ≠ 0 ∧ IsPolyNormalForm m sys B p) ∧
        HasGPolyRedStarZero m oracle B B' ∧
        ((HasGPolyRedStarZero m oracle B B ∧
          ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q → PolyRedStar m sys B q 0) ↔ B' = B) :=
  Iff.rfl

/-- Ideal of `R[x₁, ..., xₙ]` generated by the nonzero head monomials `{HC(f) • HT(f) | f ∈ B}`. -/
@[expose] noncomputable def headMonomialIdeal (m : MonomialOrder σ)
    (B : Set (MvPolynomial σ R)) : Ideal (MvPolynomial σ R) :=
  Ideal.span {monomial (ht m f) (hc m f) | (f : MvPolynomial σ R) (_ : f ∈ B) (_ : f ≠ 0)}

/-- Unfolding lemma for `headMonomialIdeal`. -/
lemma headMonomialIdeal_def (m : MonomialOrder σ) (B : Set (MvPolynomial σ R)) :
    headMonomialIdeal m B =
      Ideal.span
        {monomial (ht m f) (hc m f) | (f : MvPolynomial σ R) (_ : f ∈ B) (_ : f ≠ 0)} :=
  rfl

/-- Extracting a finite subset `F ⊆ B` of nonzero polynomials with `HT(f) ≤ t` whose head
coefficients span `c` whenever `monomial t c ∈ headMonomialIdeal m B`. -/
lemma exists_finset_hc_mem_span_of_mem_headMonomialIdeal
    (m : MonomialOrder σ) {B : Set (MvPolynomial σ R)} {t : σ →₀ ℕ} {c : R}
    (hmem : monomial t c ∈ headMonomialIdeal m B) :
    ∃ F : Finset (MvPolynomial σ R),
      (F : Set (MvPolynomial σ R)) ⊆ B ∧
      (∀ f ∈ F, f ≠ 0) ∧
      (∀ f ∈ F, ht m f ≤ t) ∧
      c ∈ Ideal.span ((@Finset.image _ _ (Classical.decEq R) (hc m) F : Finset R) : Set R) := by
  classical
  let S : Set (MvPolynomial σ R) :=
    {monomial (ht m f) (hc m f) | (f : MvPolynomial σ R) (_ : f ∈ B) (_ : f ≠ 0)}
  change monomial t c ∈ Ideal.span S at hmem
  obtain ⟨r, hr⟩ :=
    (Finsupp.mem_span_iff_linearCombination (MvPolynomial σ R) S (monomial t c)).1 hmem
  have hex_f : ∀ x : S, ∃ f ∈ B, f ≠ 0 ∧ monomial (ht m f) (hc m f) = x.1 := fun x ↦ by
    rcases x.2 with ⟨f, hfB, hfnz, heq⟩
    exact ⟨f, hfB, hfnz, heq⟩
  choose f_of hfB hfnz hfeq using hex_f
  let F : Finset (MvPolynomial σ R) :=
    (r.support.attach.filter fun x ↦ ht m (f_of x.1) ≤ t).image (fun x ↦ f_of x.1)
  refine ⟨F, fun _ hf ↦ ?_, fun _ hf ↦ ?_, fun _ hf ↦ ?_, ?_⟩
  · rcases Finset.mem_image.1 hf with ⟨x, _, rfl⟩; exact hfB x.1
  · rcases Finset.mem_image.1 hf with ⟨x, _, rfl⟩; exact hfnz x.1
  · rcases Finset.mem_image.1 hf with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.1 hx).2
  · have hc_eq :
        c = ∑ x ∈ r.support, (r x * monomial (ht m (f_of x)) (hc m (f_of x))).coeff t := by
      calc c = (monomial t c).coeff t := by simp [MvPolynomial.coeff_monomial]
        _ = (∑ x ∈ r.support, r x * x.1).coeff t := by
          rw [← hr, Finsupp.linearCombination_apply, Finsupp.sum]
          simp only [smul_eq_mul]
        _ = ∑ x ∈ r.support, (r x * monomial (ht m (f_of x)) (hc m (f_of x))).coeff t := by
          rw [MvPolynomial.coeff_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [hfeq x]
    rw [hc_eq]
    refine Ideal.sum_mem _ fun x hx ↦ ?_
    by_cases hxt : ht m (f_of x) ≤ t
    · have ht_sub : t - ht m (f_of x) + ht m (f_of x) = t := tsub_add_cancel_of_le hxt
      have hcoeff_t : (r x * monomial (ht m (f_of x)) (hc m (f_of x))).coeff t =
          (r x).coeff (t - ht m (f_of x)) * hc m (f_of x) := by
        have h1 : (r x * monomial (ht m (f_of x)) (hc m (f_of x))).coeff
              (t - ht m (f_of x) + ht m (f_of x)) =
            (r x).coeff (t - ht m (f_of x)) * hc m (f_of x) :=
              MvPolynomial.coeff_mul_monomial _ _ _ _
        rwa [ht_sub] at h1
      rw [hcoeff_t]
      have hfF : f_of x ∈ F := Finset.mem_image.2 ⟨⟨x, hx⟩,
        Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hxt⟩, rfl⟩
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.2
        (Finset.mem_image_of_mem (hc m) hfF)))
    · rw [MvPolynomial.coeff_mul_monomial']; simp [hxt]

end CompletionDefs

section CompletionTermination

variable {σ R : Type*} [CommRing R]

private lemma exists_coeff_sum_of_mem_span_image_hc {dec : DecidableEq R}
    (m : MonomialOrder σ) {F : Finset (MvPolynomial σ R)} {c : R}
    (hc_span : c ∈ Ideal.span ((@Finset.image _ _ dec (hc m) F : Finset R) : Set R)) :
    ∃ k : F → R, ∑ b : F, k b * hc m b.1 = c := by
  classical
  let img : Finset R := @Finset.image _ _ dec (hc m) F
  change c ∈ Ideal.span (img : Set R) at hc_span
  obtain ⟨r, hr⟩ := (Finsupp.mem_span_iff_linearCombination R (img : Set R) c).1 hc_span
  have hex_b : ∀ y : (img : Set R), ∃ b : F, hc m b.1 = y.1 := fun y ↦ by
    rcases Finset.mem_image.1 (Finset.mem_coe.1 y.2) with ⟨b, hbF, hby⟩; exact ⟨⟨b, hbF⟩, hby⟩
  choose b_of hb_of using hex_b
  refine ⟨fun b ↦ ∑ y : (img : Set R), if b_of y = b then r y else 0, ?_⟩
  rw [← hr, Finsupp.linearCombination_apply, Finsupp.sum_fintype r _ (fun _ ↦ by simp)]
  have h1 : (∑ y : (img : Set R), r y • y.1) =
      ∑ y : (img : Set R), ∑ b : F, (if b_of y = b then r y else 0) * hc m b.1 :=
    Finset.sum_congr rfl fun y _ ↦ by simp [smul_eq_mul, hb_of y]
  rw [h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]

private lemma polyRedSet_self_zero (m : MonomialOrder σ) (sys : ReductionSystem R)
    {B : Set (MvPolynomial σ R)} {p : MvPolynomial σ R} (hpB : p ∈ B) (hp0 : p ≠ 0) :
    polyRedSet m sys B p 0 := by
  classical
  refine ⟨{p}, by simpa using hpB, Finset.singleton_nonempty p,
    fun f hf ↦ by simp only [Finset.mem_singleton] at hf; exact hf ▸ hp0,
    ht m p, ht_mem_support m hp0,
    fun f hf ↦ by simp only [Finset.mem_singleton] at hf; subst hf; exact le_rfl,
    0, fun _ ↦ 1, ?_, ?_, ?_⟩
  · rw [Finset.image_singleton, coeff_ht]
    exact sys.redFinset_zero_of_dvd ((hc_ne_zero_iff m).2 hp0) (Finset.mem_singleton_self _) dvd_rfl
  · simp [coeff_ht]
  · simp [tsub_self]

/-- **Unconditional termination of critical-pair completion** (Section 6, line 202): any
sequence `B : ℕ → Set (MvPolynomial σ R)` advancing via `IsCompletionStep` over a Noetherian ring
`R` and finitely many variables `σ` stabilizes at some `N : ℕ` (`B (N + 1) = B N`), yielding a
weak polynomial Gröbner basis of `Ideal.span (B 0)`. -/
theorem completion_terminates [IsNoetherianRing R] [Finite σ]
    (m : MonomialOrder σ) (sys : ReductionSystem R) (oracle : WeakGroebnerOracle sys)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    (B : ℕ → Set (MvPolynomial σ R))
    (hstep : ∀ n : ℕ, IsCompletionStep m sys oracle syzGen (B n) (B (n + 1))) :
    ∃ N : ℕ,
      B (N + 1) = B N ∧
      Ideal.span (B N) = Ideal.span (B 0) ∧
      IsWeakPolyGroebnerBasis m sys (B N) (Ideal.span (B 0)) := by
  classical
  have hspan_eq : ∀ n : ℕ, Ideal.span (B n) = Ideal.span (B 0) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      exact (le_antisymm (Ideal.span_le.2 (hstep k).2.1) (Ideal.span_mono (hstep k).1)).trans ih
  let H : ℕ → Ideal (MvPolynomial σ R) := fun n ↦ headMonomialIdeal m (B n)
  have hH_mono : Monotone H := monotone_nat_of_le_succ fun n ↦ Ideal.span_mono <| by
    rintro _ ⟨f, hfB, hfnz, rfl⟩; exact ⟨f, (hstep n).1 hfB, hfnz, rfl⟩
  have hwf : WellFounded (GT.gt : Ideal (MvPolynomial σ R) → _ → Prop) := inferInstance
  obtain ⟨J₀, ⟨N₀, hN₀⟩, hmax⟩ := WellFounded.has_min hwf (Set.range H) ⟨H 0, 0, rfl⟩
  have hH_stab : ∀ k : ℕ, N₀ ≤ k → H k = H N₀ := fun k hk ↦ by_contra fun hne ↦
    hmax (H k) ⟨k, rfl⟩ (hN₀ ▸ lt_of_le_of_ne (hH_mono hk) (Ne.symm hne))
  have hB_eq : B (N₀ + 2) = B (N₀ + 1) := by
    refine Set.Subset.antisymm (fun p hp2 ↦ by_contra fun hp1 ↦ ?_) (hstep (N₀ + 1)).1
    obtain ⟨hp0, hp_nf⟩ := (hstep (N₀ + 1)).2.2.1 p ⟨hp2, hp1⟩
    have hmon_mem : monomial (ht m p) (hc m p) ∈ H (N₀ + 2) :=
      Ideal.subset_span ⟨p, hp2, hp0, rfl⟩
    rw [hH_stab (N₀ + 2) (by omega)] at hmon_mem
    obtain ⟨F, hFB0, hFnz, hFle, hc_span⟩ :=
      exists_finset_hc_mem_span_of_mem_headMonomialIdeal m hmon_mem
    have hred_star : sys.RedStar
        (oracle.groebner (@Finset.image _ _ (Classical.decEq R) (hc m) F) : Set R)
        (hc m p) 0 := (oracle.isWeakGroebnerBasis _).2.2 (hc m p) hc_span
    rcases Relation.ReflTransGen.cases_head hred_star with h0 | ⟨_, ⟨_, hS₀G, hred₀⟩, _⟩
    · exact (hc_ne_zero_iff m).2 hp0 h0
    · obtain ⟨F', hF'B1, hF'nz, hF'le_lcm, _, hredF'⟩ := exists_redFinset_hc_of_redFinset_groebner
        m sys (hstep N₀).2.2.2.1 hFB0 hFnz hS₀G hred₀
      have hF'le : ∀ b ∈ F', ht m b ≤ ht m p :=
        fun b hb ↦ (hF'le_lcm b hb).trans (Finset.sup_le hFle)
      rw [← coeff_ht m p] at hredF'
      obtain ⟨q', hstep_p⟩ :=
        polyRedSet_of_redFinset_hc m sys hF'B1 hF'nz (ht_mem_support m hp0) hF'le hredF'
      exact hp_nf q' hstep_p
  refine ⟨N₀ + 1, hB_eq, hspan_eq (N₀ + 1), ?_⟩
  obtain ⟨hG, hM⟩ := (hstep (N₀ + 1)).2.2.2.2.2 hB_eq
  have hweak := weakPolyGroebnerBasis_of_criticalPairs_exists m sys hsyz hG hM
  rwa [hspan_eq (N₀ + 1)] at hweak

/-- Strong-oracle version of `completion_terminates`: when `oracle` is a `StrongGroebnerOracle`,
the stabilized completion basis is a strong polynomial Gröbner basis of `Ideal.span (B 0)`. -/
theorem completion_terminates_strong [IsNoetherianRing R] [Finite σ]
    (m : MonomialOrder σ) (sys : ReductionSystem R) (oracle : StrongGroebnerOracle sys)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    (B : ℕ → Set (MvPolynomial σ R))
    (hstep : ∀ n : ℕ,
      IsCompletionStep m sys oracle.toWeakGroebnerOracle syzGen (B n) (B (n + 1))) :
    ∃ N : ℕ,
      B (N + 1) = B N ∧
      Ideal.span (B N) = Ideal.span (B 0) ∧
      IsStrongPolyGroebnerBasis m sys (B N) (Ideal.span (B 0)) := by
  obtain ⟨N, hB_eq, hspan, _⟩ :=
    completion_terminates m sys oracle.toWeakGroebnerOracle hsyz B hstep
  obtain ⟨hG, hM⟩ := (hstep N).2.2.2.2.2 hB_eq
  exact ⟨N, hB_eq, hspan, hspan ▸ strongPolyGroebnerBasis_of_criticalPairs_exists m sys hsyz hG hM⟩

/-- For any basis `B : Set (MvPolynomial σ R)`, there exists a next basis `B'` satisfying
`IsCompletionStep`. -/
theorem exists_completion_step (m : MonomialOrder σ) (sys : ReductionSystem R)
    (oracle : WeakGroebnerOracle sys)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    (B : Set (MvPolynomial σ R)) :
    ∃ B' : Set (MvPolynomial σ R), IsCompletionStep m sys oracle syzGen B B' := by
  classical
  let B' : Set (MvPolynomial σ R) :=
    B ∪ {r : MvPolynomial σ R |
      r ≠ 0 ∧ IsPolyNormalForm m sys B r ∧
      ∃ q : MvPolynomial σ R,
        (IsGPoly m oracle B q ∨ IsMPoly m syzGen B q) ∧ PolyRedStar m sys B q r}
  have hcrit_mem_span : ∀ q : MvPolynomial σ R,
      IsGPoly m oracle B q ∨ IsMPoly m syzGen B q → q ∈ Ideal.span B := by
    rintro q (⟨F, hFB, _, _, h, _, _, rfl⟩ | ⟨F, hFB, _, b, _, rfl⟩) <;>
      exact Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hFB p.2))
  have hspan_B' : ∀ p ∈ B', p ∈ Ideal.span B := by
    rintro p (hpB | ⟨_, _, q, hq, hqp⟩)
    · exact Ideal.subset_span hpB
    · exact (show p = q - (q - p) by ring) ▸
        Ideal.sub_mem _ (hcrit_mem_span q hq) (sub_mem_span_of_polyRedStar m sys hqp)
  have hnf_B' : ∀ p ∈ B' \ B, p ≠ 0 ∧ IsPolyNormalForm m sys B p := by
    rintro p ⟨hpB' | ⟨hp0, hpnf, _⟩, hpnotB⟩
    · exact False.elim (hpnotB hpB')
    · exact ⟨hp0, hpnf⟩
  have hG_rep : ∀ (F : Finset (MvPolynomial σ R)), (F : Set (MvPolynomial σ R)) ⊆ B →
      (∀ p ∈ F, p ≠ 0) →
      ∀ g ∈ oracle.groebner (@Finset.image _ _ (Classical.decEq R) (hc m) F),
        ∃ h : F → R, g = ∑ p : F, h p * hc m p.1 ∧
          IsGPoly m oracle B (∑ p : F, monomial (cofactorTerm m F p.1) (h p) * p.1) := by
    intro F hFB hFnz g hg
    obtain ⟨h, hh⟩ := exists_coeff_sum_of_mem_span_image_hc m ((oracle.isWeakGroebnerBasis _).1 hg)
    exact ⟨h, hh.symm, F, hFB, hFnz, g, h, by convert hg, hh.symm, rfl⟩
  have hG_B' : HasGPolyRedStarZero m oracle B B' := by
    intro F hFB hFnz g hg
    obtain ⟨h, hh, hqG⟩ := hG_rep F hFB hFnz g hg
    obtain ⟨r, hqr, hrnf⟩ := exists_polyRedStar_isPolyNormalForm m sys B _
    refine ⟨h, hh, ?_⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · exact polyRedStar_mono m sys Set.subset_union_left hqr
    · exact (polyRedStar_mono m sys Set.subset_union_left hqr).tail
        (polyRedSet_self_zero m sys (Or.inr ⟨hr0, hrnf, _, .inl hqG, hqr⟩) hr0)
  refine ⟨B', Set.subset_union_left, hspan_B', hnf_B', hG_B', ?_⟩
  constructor
  · rintro ⟨hG, hM⟩
    have hweak := weakPolyGroebnerBasis_of_criticalPairs_exists m sys hsyz hG hM
    refine Set.Subset.antisymm (fun r hrB' ↦ ?_) Set.subset_union_left
    by_cases hrB : r ∈ B
    · exact hrB
    · obtain ⟨hr0, hrnf⟩ := hnf_B' r ⟨hrB', hrB⟩
      rcases Relation.ReflTransGen.cases_head (hweak.2.2 r (hspan_B' r hrB')) with
        rfl | ⟨_, hstep, _⟩
      · exact False.elim (hr0 rfl)
      · exact False.elim (hrnf _ hstep)
  · intro hBB
    have hcrit_zero : ∀ q : MvPolynomial σ R,
        IsGPoly m oracle B q ∨ IsMPoly m syzGen B q → PolyRedStar m sys B q 0 := by
      intro q hq
      obtain ⟨r, hqr, hrnf⟩ := exists_polyRedStar_isPolyNormalForm m sys B q
      by_cases hr0 : r = 0
      · rwa [hr0] at hqr
      · exact False.elim (hrnf 0
          (polyRedSet_self_zero m sys (hBB ▸ Or.inr ⟨hr0, hrnf, q, hq, hqr⟩) hr0))
    refine ⟨fun F hFB hFnz g hg ↦ ?_, fun q hqM ↦ hcrit_zero q (.inr hqM)⟩
    obtain ⟨h, hh, hqG⟩ := hG_rep F hFB hFnz g hg
    exact ⟨h, hh, hcrit_zero _ (.inl hqG)⟩

/-- From any initial basis `B₀`, there exists a sequence `B : ℕ → Set (MvPolynomial σ R)` starting
at `B₀` and advancing by `IsCompletionStep`. -/
theorem exists_completion_sequence (m : MonomialOrder σ) (sys : ReductionSystem R)
    (oracle : WeakGroebnerOracle sys)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    (B₀ : Set (MvPolynomial σ R)) :
    ∃ B : ℕ → Set (MvPolynomial σ R),
      B 0 = B₀ ∧ ∀ n : ℕ, IsCompletionStep m sys oracle syzGen (B n) (B (n + 1)) :=
  let B : ℕ → Set (MvPolynomial σ R) :=
    Nat.rec B₀ (fun _ prev ↦ (exists_completion_step m sys oracle hsyz prev).choose)
  ⟨B, rfl, fun n ↦ (exists_completion_step m sys oracle hsyz (B n)).choose_spec⟩

/-- Existence of a weak polynomial Gröbner basis of `Ideal.span B₀` via a terminating
critical-pair completion sequence. -/
theorem exists_weakPolyGroebnerBasis_by_completion [IsNoetherianRing R] [Finite σ]
    (m : MonomialOrder σ) (sys : ReductionSystem R) (oracle : WeakGroebnerOracle sys)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    (B₀ : Set (MvPolynomial σ R)) :
    ∃ (B : ℕ → Set (MvPolynomial σ R)) (N : ℕ),
      B 0 = B₀ ∧
      (∀ n : ℕ, IsCompletionStep m sys oracle syzGen (B n) (B (n + 1))) ∧
      B (N + 1) = B N ∧
      Ideal.span (B N) = Ideal.span B₀ ∧
      IsWeakPolyGroebnerBasis m sys (B N) (Ideal.span B₀) := by
  obtain ⟨B, rfl, hstep⟩ := exists_completion_sequence m sys oracle hsyz B₀
  obtain ⟨N, hB_eq, hspan, hweak⟩ := completion_terminates m sys oracle hsyz B hstep
  exact ⟨B, N, rfl, hstep, hB_eq, hspan, hweak⟩

/-- Existence of a strong polynomial Gröbner basis of `Ideal.span B₀` via a terminating
critical-pair completion sequence over a ring with a `StrongGroebnerOracle`. -/
theorem exists_strongPolyGroebnerBasis_by_completion [IsNoetherianRing R] [Finite σ]
    (m : MonomialOrder σ) (sys : ReductionSystem R) (oracle : StrongGroebnerOracle sys)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    (B₀ : Set (MvPolynomial σ R)) :
    ∃ (B : ℕ → Set (MvPolynomial σ R)) (N : ℕ),
      B 0 = B₀ ∧
      (∀ n : ℕ,
        IsCompletionStep m sys oracle.toWeakGroebnerOracle syzGen (B n) (B (n + 1))) ∧
      B (N + 1) = B N ∧
      Ideal.span (B N) = Ideal.span B₀ ∧
      IsStrongPolyGroebnerBasis m sys (B N) (Ideal.span B₀) := by
  obtain ⟨B, rfl, hstep⟩ :=
    exists_completion_sequence m sys oracle.toWeakGroebnerOracle hsyz B₀
  obtain ⟨N, hB_eq, hspan, hstrong⟩ := completion_terminates_strong m sys oracle hsyz B hstep
  exact ⟨B, N, rfl, hstep, hB_eq, hspan, hstrong⟩

/-- Finiteness-preserving one-step critical-pair completion (Section 6, lines 201–202): if `B` is
finite and `syzGen F` is finite for every finite `F`, there exists a finite next basis `B'`
satisfying `IsCompletionStep m sys oracle syzGen B B'`, built by adjoining one chosen nonzero normal
form for one chosen G-polynomial representation of each `(F, g)` with `F ⊆ B` nonzero and
`g ∈ Gröbner(HC(F))` and one chosen nonzero normal form of each M-polynomial from `syzGen F`. -/
theorem exists_finite_completion_step (m : MonomialOrder σ) (sys : ReductionSystem R)
    (oracle : WeakGroebnerOracle sys)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    (hsyz_fin : ∀ F : Finset (MvPolynomial σ R), (syzGen F).Finite)
    {B : Set (MvPolynomial σ R)} (hBfin : B.Finite) :
    ∃ B' : Set (MvPolynomial σ R), B'.Finite ∧ IsCompletionStep m sys oracle syzGen B B' := by
  classical
  let Bfin : Finset (MvPolynomial σ R) := hBfin.toFinset
  have hBfin_coe : (Bfin : Set (MvPolynomial σ R)) = B := hBfin.coe_toFinset
  let subsets : Finset (Finset (MvPolynomial σ R)) :=
    Bfin.powerset.filter fun F ↦ ∀ p ∈ F, p ≠ 0
  have hmem_subsets : ∀ {F : Finset (MvPolynomial σ R)},
      F ∈ subsets ↔ (F : Set (MvPolynomial σ R)) ⊆ B ∧ ∀ p ∈ F, p ≠ 0 := by
    intro F
    simp [subsets, ← hBfin_coe, Finset.subset_iff, Set.subset_def]
  let gRep (F : Finset (MvPolynomial σ R)) (g : R) : F → R :=
    if hg : g ∈ oracle.groebner (@Finset.image _ _ (Classical.decEq R) (hc m) F) then
      (exists_coeff_sum_of_mem_span_image_hc m ((oracle.isWeakGroebnerBasis _).1 hg)).choose
    else 0
  have hgRep_spec : ∀ {F : Finset (MvPolynomial σ R)} {g : R},
      g ∈ oracle.groebner (@Finset.image _ _ (Classical.decEq R) (hc m) F) →
      g = ∑ p : F, gRep F g p * hc m p.1 := by
    intro F g hg
    dsimp only [gRep]
    split_ifs
    exact ((exists_coeff_sum_of_mem_span_image_hc m
      ((oracle.isWeakGroebnerBasis _).1 hg)).choose_spec).symm
  let gPoly (F : Finset (MvPolynomial σ R)) (g : R) : MvPolynomial σ R :=
    ∑ p : F, monomial (cofactorTerm m F p.1) (gRep F g p) * p.1
  let mPoly (F : Finset (MvPolynomial σ R)) (b : F → R) : MvPolynomial σ R :=
    ∑ p : F, monomial (cofactorTerm m F p.1) (b p) * p.1
  let nf (q : MvPolynomial σ R) : MvPolynomial σ R :=
    (exists_polyRedStar_isPolyNormalForm m sys B q).choose
  have hnf_red : ∀ q : MvPolynomial σ R, PolyRedStar m sys B q (nf q) := fun q ↦
    (exists_polyRedStar_isPolyNormalForm m sys B q).choose_spec.1
  have hnf_nf : ∀ q : MvPolynomial σ R, IsPolyNormalForm m sys B (nf q) := fun q ↦
    (exists_polyRedStar_isPolyNormalForm m sys B q).choose_spec.2
  let gNFs : Finset (MvPolynomial σ R) :=
    (subsets.biUnion fun F ↦
      (oracle.groebner (@Finset.image _ _ (Classical.decEq R) (hc m) F)).image
        (fun g ↦ nf (gPoly F g))).filter (· ≠ 0)
  let mNFs : Finset (MvPolynomial σ R) :=
    (subsets.biUnion fun F ↦
      (hsyz_fin F).toFinset.image (fun b ↦ nf (mPoly F b))).filter (· ≠ 0)
  let B'fin : Finset (MvPolynomial σ R) := Bfin ∪ gNFs ∪ mNFs
  let B' : Set (MvPolynomial σ R) := (B'fin : Set (MvPolynomial σ R))
  have hBB' : B ⊆ B' := by
    rw [← hBfin_coe]
    exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_left)
  have hcomb_mem_span : ∀ {F : Finset (MvPolynomial σ R)},
      (F : Set (MvPolynomial σ R)) ⊆ B → ∀ c : F → R,
        (∑ p : F, monomial (cofactorTerm m F p.1) (c p) * p.1) ∈ Ideal.span B :=
    fun hFB c ↦ Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hFB p.2))
  have hnf_mem_span : ∀ {q : MvPolynomial σ R}, q ∈ Ideal.span B → nf q ∈ Ideal.span B := by
    intro q hq
    exact (show nf q = q - (q - nf q) by ring) ▸
      Ideal.sub_mem _ hq (sub_mem_span_of_polyRedStar m sys (hnf_red q))
  have hspan_B' : ∀ p ∈ B', p ∈ Ideal.span B := by
    intro p hp
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hp) with hpBG | hpM
    · rcases Finset.mem_union.1 hpBG with hpB | hpG
      · exact Ideal.subset_span (hBfin_coe ▸ Finset.mem_coe.2 hpB)
      · rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hpG).1 with ⟨F, hFsub, hpg⟩
        rcases Finset.mem_image.1 hpg with ⟨g, _, rfl⟩
        exact hnf_mem_span (hcomb_mem_span (hmem_subsets.1 hFsub).1 _)
    · rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hpM).1 with ⟨F, hFsub, hpm⟩
      rcases Finset.mem_image.1 hpm with ⟨b, _, rfl⟩
      exact hnf_mem_span (hcomb_mem_span (hmem_subsets.1 hFsub).1 _)
  have hnf_B' : ∀ p ∈ B' \ B, p ≠ 0 ∧ IsPolyNormalForm m sys B p := by
    rintro p ⟨hpB', hpnotB⟩
    have hpnotBfin : p ∉ Bfin := fun hp ↦ hpnotB (hBfin_coe ▸ Finset.mem_coe.2 hp)
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hpB') with hpBG | hpM
    · rcases Finset.mem_union.1 hpBG with hpB | hpG
      · exact False.elim (hpnotBfin hpB)
      · obtain ⟨hp_mem, hp0⟩ := Finset.mem_filter.1 hpG
        rcases Finset.mem_biUnion.1 hp_mem with ⟨F, _, hpg⟩
        rcases Finset.mem_image.1 hpg with ⟨g, _, rfl⟩
        exact ⟨hp0, hnf_nf _⟩
    · obtain ⟨hp_mem, hp0⟩ := Finset.mem_filter.1 hpM
      rcases Finset.mem_biUnion.1 hp_mem with ⟨F, _, hpm⟩
      rcases Finset.mem_image.1 hpm with ⟨b, _, rfl⟩
      exact ⟨hp0, hnf_nf _⟩
  have hG_B' : HasGPolyRedStarZero m oracle B B' := by
    intro F hFB hFnz g hg
    refine ⟨gRep F g, hgRep_spec hg, ?_⟩
    have hqr : PolyRedStar m sys B (gPoly F g) (nf (gPoly F g)) := hnf_red _
    rcases eq_or_ne (nf (gPoly F g)) 0 with h0 | hr0
    · exact polyRedStar_mono m sys hBB' (h0 ▸ hqr)
    · have hrG : nf (gPoly F g) ∈ gNFs := Finset.mem_filter.2
        ⟨Finset.mem_biUnion.2 ⟨F, hmem_subsets.2 ⟨hFB, hFnz⟩, Finset.mem_image_of_mem _ hg⟩, hr0⟩
      have hrB' : nf (gPoly F g) ∈ B' := Finset.mem_coe.2
        (Finset.mem_union_left _ (Finset.mem_union_right _ hrG))
      exact (polyRedStar_mono m sys hBB' hqr).tail (polyRedSet_self_zero m sys hrB' hr0)
  refine ⟨B', B'fin.finite_toSet, hBB', hspan_B', hnf_B', hG_B', ?_⟩
  constructor
  · rintro ⟨hG, hM⟩
    have hweak := weakPolyGroebnerBasis_of_criticalPairs_exists m sys hsyz hG hM
    refine Set.Subset.antisymm (fun r hrB' ↦ ?_) hBB'
    by_cases hrB : r ∈ B
    · exact hrB
    · obtain ⟨hr0, hrnf⟩ := hnf_B' r ⟨hrB', hrB⟩
      rcases Relation.ReflTransGen.cases_head (hweak.2.2 r (hspan_B' r hrB')) with
        rfl | ⟨_, hstep, _⟩
      · exact False.elim (hr0 rfl)
      · exact False.elim (hrnf _ hstep)
  · intro hBB
    refine ⟨hBB ▸ hG_B', fun q hqM ↦ ?_⟩
    rcases hqM with ⟨F, hFB, hFnz, b, hb, rfl⟩
    have hqr : PolyRedStar m sys B (mPoly F b) (nf (mPoly F b)) := hnf_red _
    by_cases hr0 : nf (mPoly F b) = 0
    · exact hr0 ▸ hqr
    · have hrM : nf (mPoly F b) ∈ mNFs := Finset.mem_filter.2
        ⟨Finset.mem_biUnion.2 ⟨F, hmem_subsets.2 ⟨hFB, hFnz⟩,
          Finset.mem_image_of_mem _ ((hsyz_fin F).mem_toFinset.2 hb)⟩, hr0⟩
      have hrB : nf (mPoly F b) ∈ B :=
        hBB ▸ Finset.mem_coe.2 (Finset.mem_union_right _ hrM)
      exact False.elim (hnf_nf (mPoly F b) 0 (polyRedSet_self_zero m sys hrB hr0))

/-- From any finite initial basis `B₀` and finite syzygy generating sets `syzGen F`, there exists a
completion sequence `B : ℕ → Set (MvPolynomial σ R)` with `(B n).Finite` for every `n : ℕ`. -/
theorem exists_finite_completion_sequence (m : MonomialOrder σ) (sys : ReductionSystem R)
    (oracle : WeakGroebnerOracle sys)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    (hsyz_fin : ∀ F : Finset (MvPolynomial σ R), (syzGen F).Finite)
    (B₀ : Set (MvPolynomial σ R)) (hB₀ : B₀.Finite) :
    ∃ B : ℕ → Set (MvPolynomial σ R),
      B 0 = B₀ ∧
      (∀ n : ℕ, (B n).Finite) ∧
      ∀ n : ℕ, IsCompletionStep m sys oracle syzGen (B n) (B (n + 1)) :=
  let Bpair : ℕ → {S : Set (MvPolynomial σ R) // S.Finite} :=
    Nat.rec ⟨B₀, hB₀⟩ fun _ prev ↦
      ⟨(exists_finite_completion_step m sys oracle hsyz hsyz_fin prev.2).choose,
        (exists_finite_completion_step m sys oracle hsyz hsyz_fin prev.2).choose_spec.1⟩
  let B : ℕ → Set (MvPolynomial σ R) := fun n ↦ (Bpair n).1
  ⟨B, rfl, fun n ↦ (Bpair n).2, fun n ↦
    (exists_finite_completion_step m sys oracle hsyz hsyz_fin (Bpair n).2).choose_spec.2⟩

/-- Existence of a finite weak polynomial Gröbner basis of `Ideal.span B₀` via a terminating
finiteness-preserving critical-pair completion sequence. -/
theorem exists_finite_weakPolyGroebnerBasis_by_completion [IsNoetherianRing R] [Finite σ]
    (m : MonomialOrder σ) (sys : ReductionSystem R) (oracle : WeakGroebnerOracle sys)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    (hsyz_fin : ∀ F : Finset (MvPolynomial σ R), (syzGen F).Finite)
    (B₀ : Set (MvPolynomial σ R)) (hB₀ : B₀.Finite) :
    ∃ (B : ℕ → Set (MvPolynomial σ R)) (N : ℕ),
      B 0 = B₀ ∧
      (∀ n : ℕ, (B n).Finite) ∧
      (∀ n : ℕ, IsCompletionStep m sys oracle syzGen (B n) (B (n + 1))) ∧
      B (N + 1) = B N ∧
      (B N).Finite ∧
      Ideal.span (B N) = Ideal.span B₀ ∧
      IsWeakPolyGroebnerBasis m sys (B N) (Ideal.span B₀) := by
  obtain ⟨B, rfl, hfin, hstep⟩ :=
    exists_finite_completion_sequence m sys oracle hsyz hsyz_fin B₀ hB₀
  obtain ⟨N, hB_eq, hspan, hweak⟩ := completion_terminates m sys oracle hsyz B hstep
  exact ⟨B, N, rfl, hfin, hstep, hB_eq, hfin N, hspan, hweak⟩

/-- Existence of a finite strong polynomial Gröbner basis of `Ideal.span B₀` via a terminating
finiteness-preserving critical-pair completion sequence over a ring with a
`StrongGroebnerOracle`. -/
theorem exists_finite_strongPolyGroebnerBasis_by_completion [IsNoetherianRing R] [Finite σ]
    (m : MonomialOrder σ) (sys : ReductionSystem R) (oracle : StrongGroebnerOracle sys)
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    (hsyz_fin : ∀ F : Finset (MvPolynomial σ R), (syzGen F).Finite)
    (B₀ : Set (MvPolynomial σ R)) (hB₀ : B₀.Finite) :
    ∃ (B : ℕ → Set (MvPolynomial σ R)) (N : ℕ),
      B 0 = B₀ ∧
      (∀ n : ℕ, (B n).Finite) ∧
      (∀ n : ℕ,
        IsCompletionStep m sys oracle.toWeakGroebnerOracle syzGen (B n) (B (n + 1))) ∧
      B (N + 1) = B N ∧
      (B N).Finite ∧
      Ideal.span (B N) = Ideal.span B₀ ∧
      IsStrongPolyGroebnerBasis m sys (B N) (Ideal.span B₀) := by
  obtain ⟨B, rfl, hfin, hstep⟩ :=
    exists_finite_completion_sequence m sys oracle.toWeakGroebnerOracle hsyz hsyz_fin B₀ hB₀
  obtain ⟨N, hB_eq, hspan, hstrong⟩ := completion_terminates_strong m sys oracle hsyz B hstep
  exact ⟨B, N, rfl, hfin, hstep, hB_eq, hfin N, hspan, hstrong⟩

end CompletionTermination

section NonVacuityWitness

/-- Non-vacuity witness on `B₀ = {2x, 3x} ⊆ ℤ[x]` with `intEuclideanReductionSystem` and
`intWeakGroebnerOracle`: the monomial `1 • x` already belongs to `headMonomialIdeal m B₀` even
though `x` is in normal form with respect to `B₀`, and `exists_weakPolyGroebnerBasis_by_completion`
produces a terminating completion sequence yielding a weak Gröbner basis of `Ideal.span B₀`. -/
theorem completion_witness_int_2x_3x :
    let m : MonomialOrder Unit := MonomialOrder.lex
    let B₀ : Set (MvPolynomial Unit ℤ) :=
      {(2 : ℤ) • MvPolynomial.X (), (3 : ℤ) • MvPolynomial.X ()}
    let syzGen : ∀ F : Finset (MvPolynomial Unit ℤ), Set (F → ℤ) :=
      fun F ↦ (headCoeffSyzygySubmodule m F : Set (F → ℤ))
    monomial (ht m (MvPolynomial.X () : MvPolynomial Unit ℤ))
        (hc m (MvPolynomial.X () : MvPolynomial Unit ℤ)) ∈ headMonomialIdeal m B₀ ∧
      IsPolyNormalForm m intEuclideanReductionSystem B₀ (MvPolynomial.X ()) ∧
      ∃ (B : ℕ → Set (MvPolynomial Unit ℤ)) (N : ℕ),
        B 0 = B₀ ∧
        (∀ n : ℕ, IsCompletionStep m intEuclideanReductionSystem intWeakGroebnerOracle syzGen
          (B n) (B (n + 1))) ∧
        B (N + 1) = B N ∧
        Ideal.span (B N) = Ideal.span B₀ ∧
        IsWeakPolyGroebnerBasis m intEuclideanReductionSystem (B N) (Ideal.span B₀) := by
  intro m B₀ syzGen
  have hx_ht : ht m (MvPolynomial.X () : MvPolynomial Unit ℤ) = Finsupp.single () 1 :=
    m.degree_X
  have hx_hc : hc m (MvPolynomial.X () : MvPolynomial Unit ℤ) = 1 := by
    rw [← coeff_ht, hx_ht, MvPolynomial.coeff_X]; simp
  have hsmul_ht_hc : ∀ c : ℤ, c ≠ 0 →
      (c • MvPolynomial.X () : MvPolynomial Unit ℤ) ≠ 0 ∧
      ht m (c • MvPolynomial.X () : MvPolynomial Unit ℤ) = Finsupp.single () 1 ∧
      hc m (c • MvPolynomial.X () : MvPolynomial Unit ℤ) = c := by
    intro c hc0
    have hp_eq : (c • MvPolynomial.X () : MvPolynomial Unit ℤ) =
        monomial (Finsupp.single () 1) c := by
      rw [MvPolynomial.X, smul_monomial, smul_eq_mul, mul_one]
    have hp0 : (c • MvPolynomial.X () : MvPolynomial Unit ℤ) ≠ 0 := fun h0 ↦ hc0 <| by
      have h := congrArg (fun q : MvPolynomial Unit ℤ ↦ q.coeff (Finsupp.single () 1)) h0
      rwa [hp_eq, MvPolynomial.coeff_monomial, ite_eq_left rfl] at h
    have hpt : ht m (c • MvPolynomial.X () : MvPolynomial Unit ℤ) = Finsupp.single () 1 := by
      change m.degree _ = _; rw [hp_eq, m.degree_monomial, ite_eq_right hc0]
    exact ⟨hp0, hpt, by rw [← coeff_ht m _, hpt, hp_eq, MvPolynomial.coeff_monomial,
      ite_eq_left rfl]⟩
  have hmem_smul : ∀ c : ℤ, c ≠ 0 → c • MvPolynomial.X () ∈ B₀ →
      monomial (Finsupp.single () 1) c ∈ headMonomialIdeal m B₀ := by
    intro c hc0 hcB
    obtain ⟨h0, ht', hc'⟩ := hsmul_ht_hc c hc0
    have hmem : monomial (ht m (c • MvPolynomial.X ())) (hc m (c • MvPolynomial.X ())) ∈
        headMonomialIdeal m B₀ := Ideal.subset_span ⟨c • MvPolynomial.X (), hcB, h0, rfl⟩
    rwa [ht', hc'] at hmem
  refine ⟨?_, ?_, ?_⟩
  · have hm2 := hmem_smul 2 (by decide) (Set.mem_insert _ _)
    have hm3 := hmem_smul 3 (by decide) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [hx_ht, hx_hc, show monomial (Finsupp.single () 1) (1 : ℤ) =
        monomial (Finsupp.single () 1) (3 : ℤ) - monomial (Finsupp.single () 1) (2 : ℤ) by
      rw [← map_sub]; norm_num]
    exact Ideal.sub_mem _ hm3 hm2
  · rintro q ⟨F, hFB₀, _, _, t, htsupp, _, d, _, hred, _, _⟩
    rw [MvPolynomial.support_X, Finset.mem_singleton] at htsupp
    rw [htsupp, MvPolynomial.coeff_X, ite_eq_left rfl] at hred
    rcases hred with ⟨_, _, b, hbimg, _, hle, _, _⟩
    obtain ⟨f, hfF, rfl⟩ : ∃ f ∈ F, hc m f = b := by simpa only [Finset.mem_image] using hbimg
    rcases hFB₀ hfF with rfl | hf3
    · rw [(hsmul_ht_hc 2 (by decide)).2.2] at hle; simp at hle
    · rw [Set.mem_singleton_iff.1 hf3, (hsmul_ht_hc 3 (by decide)).2.2] at hle; simp at hle
  · exact exists_weakPolyGroebnerBasis_by_completion m intEuclideanReductionSystem
      intWeakGroebnerOracle (fun F ↦ Submodule.span_eq _) B₀

end NonVacuityWitness

end Papers.arxiv_2306_09602
