module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "A
   Gr\"{o}bner Basis Approach to Combinatorial Nullstellensatz", arXiv:2304.07701,
   https://arxiv.org/abs/2304.07701. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2304_07701.DomMonic

import PaperLib.RingTheory.MvPolynomial.ProductVanishing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Tactic.TFAE

/-!
# Characterizations of Dominant-Monic Gröbner Bases (`arXiv:2304.07701`, Section 3 & Section 1)

This module formalizes the multivariate division algorithm for families of dominant-monic
polynomials (`Lemma 3.1`), the six equivalent characterizations of dominant-monic Gröbner bases
(`Theorem 3.1`), and the recovery of Alon's Combinatorial Nullstellensatz (`Theorems 1.1 and 1.2`)
and Lasoń's theorem via `Example 3.1` from Yang Xu, Haibin Kan, and Guangyue Han, *A Gröbner
Basis Approach to Combinatorial Nullstellensatz*.

## Main declarations

* `Papers.arxiv_2304_07701.exists_linearCombination_remainder_of_isDomMonic`: division algorithm
  for dominant-monic families (`Lemma 3.1`).
* `Papers.arxiv_2304_07701.isDomGrobnerBasis_tfae`: the 6-part TFAE characterization of
  dominant-monic Gröbner bases (`Theorem 3.1`).
* `Papers.arxiv_2304_07701.isDomGrobnerBasis_iff_disjoint_restrictSupport`,
  `Papers.arxiv_2304_07701.isDomGrobnerBasis_iff_forall_mem_ideal_support_subset`,
  `Papers.arxiv_2304_07701.isDomGrobnerBasis_iff_forall_maximal_support`,
  `Papers.arxiv_2304_07701.isDomGrobnerBasis_iff_forall_mem_ideal_orderDeg_le`,
  `Papers.arxiv_2304_07701.isDomGrobnerBasis_iff_forall_top_support`: pairwise characterizations
  and contrapositive forms of `(4)` and `(6)`.
* `Papers.arxiv_2304_07701.vanishingIdeal_grid`,
  `Papers.arxiv_2304_07701.isDomGrobnerBasis_gridProd`: `Example 3.1`.
* `Papers.arxiv_2304_07701.alon_combinatorial_nullstellensatz_one`,
  `Papers.arxiv_2304_07701.alon_combinatorial_nullstellensatz_one_subring`,
  `Papers.arxiv_2304_07701.alon_combinatorial_nullstellensatz_two`,
  `Papers.arxiv_2304_07701.lason_combinatorial_nullstellensatz`: Alon's Theorems 1.1–1.2 and
  Lasoń's theorem derived from Theorem 3.1.

## Source correspondence

Corresponds to Theorems 1.1 and 1.2 (lines 88–97), Lemma 3.1 (lines 308–340), Theorem 3.1
(lines 348–396), and Example 3.1 (lines 408–413) of `main.tex`
(`arXiv:2304.07701`).

## Formalization Notes

None. Note that `Theorem 3.1 (5)` uses `orderDeg : MvPolynomial σ R → WithBot ℕ` so that `0` has
degree `⊥` (`-∞`), ensuring `orderDeg (p λ) + orderDeg (g λ) ≤ orderDeg f` holds even when
`p λ = 0` or `f = 0`; an explicit `totalDegree` corollary is also provided when `p λ ≠ 0`.
-/

public section

namespace Papers.arxiv_2304_07701

open MvPolynomial Set
open scoped Pointwise

/-! ### Support lower-closure and `orderDeg` helpers -/

section Helpers

variable {σ R : Type*} [CommSemiring R]

private lemma degreeSum_lt_of_lt {α β : σ →₀ ℕ} (h : α < β) :
    (α.sum fun _ e ↦ e) < β.sum fun _ e ↦ e := by
  classical
  obtain ⟨hle, hne⟩ := h
  have hne_fun : ∃ i, α i < β i := by
    by_contra! hge
    exact hne fun i ↦ hge i
  obtain ⟨k, hk⟩ := hne_fun
  let s : Finset σ := insert k (α.support ∪ β.support)
  have ha : (α.sum fun _ e ↦ e) = ∑ i ∈ s, α i :=
    Finsupp.sum_of_support_subset α (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      _ fun _ _ ↦ rfl
  have hb : (β.sum fun _ e ↦ e) = ∑ i ∈ s, β i :=
    Finsupp.sum_of_support_subset β (Finset.subset_union_right.trans (Finset.subset_insert _ _))
      _ fun _ _ ↦ rfl
  rw [ha, hb]
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨k, Finset.mem_insert_self k _, hk⟩

private lemma degreeSum_mono {α β : σ →₀ ℕ} (h : α ≤ β) :
    (α.sum fun _ e ↦ e) ≤ β.sum fun _ e ↦ e := by
  classical
  exact Finsupp.sum_le_sum_index h (fun _ _ ↦ monotone_id) (by simp)

/-- If `(p.support : Set _) + (g.support : Set _) ⊆ lowerClosure (f.support : Set _)` and `g ≠ 0`,
then `orderDeg p + orderDeg g ≤ orderDeg f`. -/
theorem orderDeg_add_le_of_support_add_subset {p g f : MvPolynomial σ R} (hg : g ≠ 0)
    (hsub : (p.support : Set (σ →₀ ℕ)) + (g.support : Set (σ →₀ ℕ)) ⊆
      (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ))) :
    orderDeg p + orderDeg g ≤ orderDeg f := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hf : f = 0
  · obtain ⟨α, hα⟩ := support_nonempty.mpr hp
    obtain ⟨β, hβ⟩ := support_nonempty.mpr hg
    have hmem := hsub (Set.add_mem_add hα hβ)
    simp only [hf, support_zero, Finset.coe_empty, SetLike.mem_coe, mem_lowerClosure,
      Set.mem_empty_iff_false, false_and, exists_false] at hmem
  obtain ⟨α, hα, hpdeg⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e
  obtain ⟨β, hβ, hgdeg⟩ := Finset.exists_mem_eq_sup g.support (support_nonempty.mpr hg)
    fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e
  have hmem : α + β ∈ (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ)) :=
    hsub (Set.add_mem_add hα hβ)
  rw [SetLike.mem_coe, mem_lowerClosure] at hmem
  obtain ⟨γ, hγ, hle⟩ := hmem
  rw [orderDeg_eq_coe hp, orderDeg_eq_coe hg, orderDeg_eq_coe hf, ← Nat.cast_add, Nat.cast_le,
    totalDegree, totalDegree, hpdeg, hgdeg]
  have hsum_add : ((α + β).sum fun _ e ↦ e) =
      (α.sum fun _ e ↦ e) + (β.sum fun _ e ↦ e) := by
    classical
    simp [Finsupp.sum_add_index']
  rw [← hsum_add]
  exact (degreeSum_mono hle).trans (le_totalDegree hγ)

/-- If `(τ.support : Set _) ⊆ lowerClosure (f.support : Set _)`, then
`orderDeg τ ≤ orderDeg f`. -/
theorem orderDeg_le_of_support_subset {τ f : MvPolynomial σ R}
    (hsub : (τ.support : Set (σ →₀ ℕ)) ⊆
      (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ))) :
    orderDeg τ ≤ orderDeg f := by
  by_cases hτ : τ = 0
  · simp [hτ]
  by_cases hf : f = 0
  · obtain ⟨α, hα⟩ := support_nonempty.mpr hτ
    have hmem := hsub hα
    simp only [hf, support_zero, Finset.coe_empty, SetLike.mem_coe, mem_lowerClosure,
      Set.mem_empty_iff_false, false_and, exists_false] at hmem
  obtain ⟨α, hα, hτdeg⟩ := Finset.exists_mem_eq_sup τ.support (support_nonempty.mpr hτ)
    fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e
  have hmem := hsub hα
  rw [SetLike.mem_coe, mem_lowerClosure] at hmem
  obtain ⟨γ, hγ, hle⟩ := hmem
  rw [orderDeg_eq_coe hτ, orderDeg_eq_coe hf, Nat.cast_le, totalDegree, hτdeg]
  exact (degreeSum_mono hle).trans (le_totalDegree hγ)

private noncomputable def degreeMultiset (f : MvPolynomial σ R) : Multiset ℕ :=
  f.support.val.map fun s ↦ s.sum fun _ e ↦ e

private lemma isDershowitzMannaLT_degreeMultiset
    {h f : MvPolynomial σ R} {γ : σ →₀ ℕ} (hγf : γ ∈ f.support) (hγh : γ ∉ h.support)
    (hlt : ∀ δ : σ →₀ ℕ, δ ∈ h.support → δ ∉ f.support →
      (δ.sum fun _ e ↦ e) < γ.sum fun _ e ↦ e) :
    Multiset.IsDershowitzMannaLT (degreeMultiset h) (degreeMultiset f) := by
  classical
  let deg : (σ →₀ ℕ) → ℕ := fun s ↦ s.sum fun _ e ↦ e
  let I : Finset (σ →₀ ℕ) := h.support ∩ f.support
  refine ⟨I.val.map deg, (h.support \ f.support).val.map deg,
    (f.support \ h.support).val.map deg, ?_, ?_, ?_, ?_⟩
  · intro hempty
    have hmem : deg γ ∈ (f.support \ h.support).val.map deg :=
      Multiset.mem_map_of_mem deg (Finset.mem_sdiff.mpr ⟨hγf, hγh⟩)
    rw [hempty] at hmem
    exact Multiset.notMem_zero _ hmem
  · have hpart : I.val + (h.support \ f.support).val = h.support.val := by
      refine Multiset.ext.mpr fun a ↦ ?_
      rw [Multiset.count_add]
      simp only [I, Finset.inter_val, Finset.sdiff_val, Multiset.count_inter, Multiset.count_sub]
      by_cases ha1 : a ∈ h.support <;> by_cases ha2 : a ∈ f.support <;>
      [ rw [Multiset.count_eq_one_of_mem h.support.nodup ha1,
          Multiset.count_eq_one_of_mem f.support.nodup ha2];
        rw [Multiset.count_eq_one_of_mem h.support.nodup ha1,
          Multiset.count_eq_zero_of_notMem ha2];
        rw [Multiset.count_eq_zero_of_notMem ha1,
          Multiset.count_eq_one_of_mem f.support.nodup ha2];
        rw [Multiset.count_eq_zero_of_notMem ha1, Multiset.count_eq_zero_of_notMem ha2] ] <;>
        omega
    rw [degreeMultiset, ← Multiset.map_add, hpart]
  · have hpart : I.val + (f.support \ h.support).val = f.support.val := by
      refine Multiset.ext.mpr fun a ↦ ?_
      rw [Multiset.count_add]
      simp only [I, Finset.inter_val, Finset.sdiff_val, Multiset.count_inter, Multiset.count_sub]
      by_cases ha1 : a ∈ h.support <;> by_cases ha2 : a ∈ f.support <;>
      [ rw [Multiset.count_eq_one_of_mem h.support.nodup ha1,
          Multiset.count_eq_one_of_mem f.support.nodup ha2];
        rw [Multiset.count_eq_one_of_mem h.support.nodup ha1,
          Multiset.count_eq_zero_of_notMem ha2];
        rw [Multiset.count_eq_zero_of_notMem ha1,
          Multiset.count_eq_one_of_mem f.support.nodup ha2];
        rw [Multiset.count_eq_zero_of_notMem ha1, Multiset.count_eq_zero_of_notMem ha2] ] <;>
        omega
    rw [degreeMultiset, ← Multiset.map_add, hpart]
  · intro y hy
    obtain ⟨δ, hδ, rfl⟩ := Multiset.mem_map.mp hy
    rw [Finset.mem_val, Finset.mem_sdiff] at hδ
    exact ⟨deg γ, Multiset.mem_map_of_mem deg (Finset.mem_sdiff.mpr ⟨hγf, hγh⟩),
      hlt δ hδ.1 hδ.2⟩

end Helpers

/-! ### Lemma 3.1: Division algorithm for dominant-monic families -/

section Lemma31

private lemma coeff_monomial_mul_domLeadingExp {σ R : Type*} [CommSemiring R]
    {g : MvPolynomial σ R} (hg : IsDomMonic g) (u : σ →₀ ℕ) (c : R) :
    (monomial u c * g).coeff (u + domLeadingExp g) = c := by
  classical
  rw [coeff_mul, Finset.sum_eq_single_of_mem (u, domLeadingExp g)
    (Finset.mem_antidiagonal.2 rfl)]
  · simp [coeff_monomial, coeff_domLeadingExp hg]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    dsimp only at hab ⊢
    by_cases ha : a = u
    · subst ha
      have hb : b = domLeadingExp g := add_left_cancel hab
      subst hb
      exact absurd rfl hne
    · simp [coeff_monomial, Ne.symm ha]

/-- For any finite family `(g r | r : Λ)` of dominant-monic polynomials and any polynomial `f`,
there exist `p : Λ → MvPolynomial σ R` and remainder `τ : MvPolynomial σ R` satisfying:
1. `f = (∑ r, p r * g r) + τ`;
2. `((p r).support : Set _) + ((g r).support : Set _) ⊆ lowerClosure (f.support : Set _)`
   for all `r`;
3. `¬ domLeadingExp (g r) ≤ α` for all `r` and `α ∈ τ.support`;
4. `(τ.support : Set _) ⊆ lowerClosure (f.support : Set _)`. -/
theorem exists_linearCombination_remainder_of_isDomMonic {σ R Λ : Type*} [CommRing R]
    [Fintype Λ] {g : Λ → MvPolynomial σ R} (hg : ∀ r, IsDomMonic (g r))
    (f : MvPolynomial σ R) :
    ∃ (p : Λ → MvPolynomial σ R) (τ : MvPolynomial σ R),
      f = (∑ r : Λ, p r * g r) + τ ∧
      (∀ r : Λ, ((p r).support : Set (σ →₀ ℕ)) + ((g r).support : Set (σ →₀ ℕ)) ⊆
        (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ))) ∧
      (∀ r : Λ, ∀ α ∈ τ.support, ¬ domLeadingExp (g r) ≤ α) ∧
      (τ.support : Set (σ →₀ ℕ)) ⊆ (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ)) := by
  classical
  refine (InvImage.wf degreeMultiset Multiset.wellFounded_isDershowitzMannaLT).induction
    (C := fun f ↦ ∃ (p : Λ → MvPolynomial σ R) (τ : MvPolynomial σ R),
      f = (∑ r : Λ, p r * g r) + τ ∧
      (∀ r : Λ, ((p r).support : Set (σ →₀ ℕ)) + ((g r).support : Set (σ →₀ ℕ)) ⊆
        (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ))) ∧
      (∀ r : Λ, ∀ α ∈ τ.support, ¬ domLeadingExp (g r) ≤ α) ∧
      (τ.support : Set (σ →₀ ℕ)) ⊆ (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ))) f ?_
  intro f ih
  by_cases hred : ∃ (t : Λ) (γ : σ →₀ ℕ), γ ∈ f.support ∧ domLeadingExp (g t) ≤ γ
  · obtain ⟨t, γ, hγf, hle⟩ := hred
    let u : σ →₀ ℕ := γ - domLeadingExp (g t)
    have hu_add : u + domLeadingExp (g t) = γ := tsub_add_cancel_of_le hle
    let term : MvPolynomial σ R := monomial u (f.coeff γ) * g t
    let h : MvPolynomial σ R := f - term
    have hterm_le : ∀ δ ∈ term.support, δ ≤ γ := by
      intro δ hδ
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hδ)
      have hau : a = u := Finset.mem_singleton.mp (support_monomial_subset ha)
      subst hau
      exact (add_le_add_right (le_domLeadingExp (hg t) hb) u).trans_eq hu_add
    have hγh : γ ∉ h.support := by
      have hc := coeff_monomial_mul_domLeadingExp (hg t) u (f.coeff γ)
      rw [hu_add] at hc
      rw [mem_support_iff, not_not, coeff_sub, show term.coeff γ = f.coeff γ from hc, sub_self]
    have hlt : ∀ δ : σ →₀ ℕ, δ ∈ h.support → δ ∉ f.support →
        (δ.sum fun _ e ↦ e) < γ.sum fun _ e ↦ e := by
      intro δ hδh hδf
      have hδterm : δ ∈ term.support := by
        rw [show h = f + (-term) from sub_eq_add_neg _ _] at hδh
        rcases Finset.mem_union.mp (support_add hδh) with hfδ | hneg
        · exact absurd hfδ hδf
        · simpa using hneg
      have hδne : δ ≠ γ := fun hEq ↦ hδf (hEq ▸ hγf)
      exact degreeSum_lt_of_lt (lt_of_le_of_ne (hterm_le δ hδterm) hδne)
    have hwf : Multiset.IsDershowitzMannaLT (degreeMultiset h) (degreeMultiset f) :=
      isDershowitzMannaLT_degreeMultiset hγf hγh hlt
    have hsub_h : (lowerClosure (h.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ)) ⊆
        (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ)) := by
      intro δ hδ
      rw [SetLike.mem_coe, mem_lowerClosure] at hδ ⊢
      obtain ⟨μ, hμ, hδμ⟩ := hδ
      rw [Finset.mem_coe, show h = f + (-term) from sub_eq_add_neg _ _] at hμ
      rcases Finset.mem_union.mp (support_add hμ) with hfμ | hneg
      · exact ⟨μ, hfμ, hδμ⟩
      · have hneg' : μ ∈ term.support := by simpa using hneg
        exact ⟨γ, hγf, hδμ.trans (hterm_le μ hneg')⟩
    obtain ⟨q, τ, hdecomp, hqsub, hτrem, hτsub⟩ := ih h hwf
    refine ⟨Function.update q t (q t + monomial u (f.coeff γ)), τ, ?_, ?_, hτrem,
      hτsub.trans hsub_h⟩
    · have hsum : (∑ r : Λ, Function.update q t (q t + monomial u (f.coeff γ)) r * g r) =
          (∑ r : Λ, q r * g r) + term := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t), Function.update_self]
        have herase :
            ∑ r ∈ Finset.univ.erase t,
              Function.update q t (q t + monomial u (f.coeff γ)) r * g r =
            ∑ r ∈ Finset.univ.erase t, q r * g r :=
          Finset.sum_congr rfl fun r hr ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
        rw [herase, add_mul, add_right_comm,
          Finset.add_sum_erase Finset.univ (fun r ↦ q r * g r) (Finset.mem_univ t)]
      rw [hsum, add_right_comm, ← hdecomp]
      simp [h, term]
    · intro r x hx
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      by_cases hrt : r = t
      · subst hrt
        rw [Finset.mem_coe, Function.update_self] at ha
        rcases Finset.mem_union.mp (support_add ha) with haq | hau
        · exact hsub_h (hqsub r (Set.add_mem_add haq hb))
        · have hau' : a = u := Finset.mem_singleton.mp (support_monomial_subset hau)
          subst hau'
          rw [SetLike.mem_coe, mem_lowerClosure]
          exact ⟨γ, hγf, (add_le_add_right (le_domLeadingExp (hg r) hb) u).trans_eq hu_add⟩
      · rw [Finset.mem_coe, Function.update_of_ne hrt] at ha
        exact hsub_h (hqsub r (Set.add_mem_add ha hb))
  · push Not at hred
    refine ⟨fun _ ↦ 0, f, ?_, ?_, ?_, ?_⟩
    · simp
    · intro r x hx
      rcases hx with ⟨a, ha, _⟩
      simp at ha
    · exact fun r α hα ↦ hred r α hα
    · exact fun α hα ↦ subset_lowerClosure hα

end Lemma31

/-! ### Theorem 3.1: Characterizations of dominant-monic Gröbner bases -/

section Theorem31

variable {σ R Λ : Type*} [CommRing R]

/-- Six equivalent characterizations of a dominant-monic Gröbner basis: for a finite family
`(g r | r : Λ)` of dominant-monic polynomials contained in an ideal `Q`, the following six
statements are equivalent:
1. `(g r | r : Λ)` is a dominant-monic Gröbner basis of `Q`.
2. `Q ∩ restrictSupport R (upperClosure (Set.range (domLeadingExp ∘ g)))ᶜ = {0}`.
3. Every `f ∈ Q` is a combination `∑ r, p r * g r` with
   `(p r).support + (g r).support ⊆ lowerClosure f.support`.
4. For every `f ∈ Q` and maximal `β ∈ f.support`, `∃ r, domLeadingExp (g r) ≤ β`.
5. Every `f ∈ Q` is a combination `∑ r, p r * g r` with
   `orderDeg (p r) + orderDeg (g r) ≤ orderDeg f`.
6. For every `f ∈ Q`, `f ≠ 0`, and `β ∈ f.support` with `orderDeg f = β.sum (fun _ e ↦ e)`,
   `∃ r, domLeadingExp (g r) ≤ β`. -/
theorem isDomGrobnerBasis_tfae [Fintype Λ] {g : Λ → MvPolynomial σ R} (hg : ∀ r, IsDomMonic (g r))
    {Q : Ideal (MvPolynomial σ R)} (hgQ : Set.range g ⊆ (Q : Set (MvPolynomial σ R))) :
    List.TFAE [
      IsDomGrobnerBasis g Q,
      (Q : Set (MvPolynomial σ R)) ∩
        (MvPolynomial.restrictSupport R
          (upperClosure (Set.range fun r ↦ domLeadingExp (g r)) : Set (σ →₀ ℕ))ᶜ :
          Set (MvPolynomial σ R)) = {0},
      ∀ f ∈ Q, ∃ p : Λ → MvPolynomial σ R,
        f = ∑ r : Λ, p r * g r ∧
        ∀ r : Λ, ((p r).support : Set (σ →₀ ℕ)) + ((g r).support : Set (σ →₀ ℕ)) ⊆
          (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ)),
      ∀ f ∈ Q, ∀ β : σ →₀ ℕ, Maximal (· ∈ (f.support : Set (σ →₀ ℕ))) β →
        ∃ r : Λ, domLeadingExp (g r) ≤ β,
      ∀ f ∈ Q, ∃ p : Λ → MvPolynomial σ R,
        f = ∑ r : Λ, p r * g r ∧
        ∀ r : Λ, orderDeg (p r) + orderDeg (g r) ≤ orderDeg f,
      ∀ f ∈ Q, f ≠ 0 → ∀ β ∈ f.support,
        orderDeg f = ((β.sum fun _ e ↦ e : ℕ) : WithBot ℕ) →
        ∃ r : Λ, domLeadingExp (g r) ≤ β
    ] := by
  classical
  tfae_have 1 ↔ 2 := by
    constructor
    · intro hgb
      ext τ
      simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_restrictSupport_iff,
        Set.subset_def, Set.mem_compl_iff, mem_upperClosure, Set.mem_range,
        exists_exists_eq_and, not_exists, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hτQ, hτsupp⟩
        by_contra hτ0
        obtain ⟨α, hα, r, hle⟩ := hgb.exists_domLeadingExp_le hτQ hτ0
        exact hτsupp α hα r hle
      · rintro rfl
        refine ⟨Q.zero_mem, fun α hα ↦ ?_⟩
        simp at hα
    · intro hinter
      refine isDomGrobnerBasis_iff.mpr ⟨hg, hgQ, fun τ hτQ hτ0 ↦ ?_⟩
      by_contra! hnot
      have hmem : τ ∈ (Q : Set (MvPolynomial σ R)) ∩
          (MvPolynomial.restrictSupport R
            (upperClosure (Set.range fun r ↦ domLeadingExp (g r)) : Set (σ →₀ ℕ))ᶜ :
            Set (MvPolynomial σ R)) := by
        refine ⟨hτQ, ?_⟩
        rw [SetLike.mem_coe, mem_restrictSupport_iff]
        intro α hα
        simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_upperClosure, Set.mem_range,
          exists_exists_eq_and, not_exists]
        exact hnot α hα
      rw [hinter, Set.mem_singleton_iff] at hmem
      exact hτ0 hmem
  tfae_have 1 → 3 := by
    intro hgb f hfQ
    obtain ⟨p, τ, hdecomp, hpsub, hτrem, -⟩ :=
      exists_linearCombination_remainder_of_isDomMonic hg f
    have hτQ : τ ∈ Q := by
      have hsumQ : ∑ r : Λ, p r * g r ∈ Q :=
        Q.sum_mem fun r _ ↦ Q.mul_mem_left _ (hgQ ⟨r, rfl⟩)
      have hsub : f - ∑ r : Λ, p r * g r ∈ Q := Q.sub_mem hfQ hsumQ
      rwa [show f - ∑ r : Λ, p r * g r = τ by rw [hdecomp]; ring] at hsub
    have hτ0 : τ = 0 := by
      by_contra hne
      obtain ⟨α, hα, r, hle⟩ := hgb.exists_domLeadingExp_le hτQ hne
      exact hτrem r α hα hle
    subst hτ0
    rw [add_zero] at hdecomp
    exact ⟨p, hdecomp, hpsub⟩
  tfae_have 3 → 4 := by
    intro h3 f hfQ β hβmax
    obtain ⟨p, hdecomp, hpsub⟩ := h3 f hfQ
    have hβsupp : β ∈ (∑ r : Λ, p r * g r).support := hdecomp ▸ hβmax.prop
    obtain ⟨ξ, -, hβξ⟩ := Finset.mem_biUnion.mp (support_sum hβsupp)
    obtain ⟨α, hα, γ, hγ, hβeq⟩ := Finset.mem_add.mp (support_mul (p ξ) (g ξ) hβξ)
    have hγle : γ ≤ domLeadingExp (g ξ) := le_domLeadingExp (hg ξ) hγ
    have hβle : β ≤ α + domLeadingExp (g ξ) := hβeq ▸ add_le_add_right hγle α
    have hmem_lc : α + domLeadingExp (g ξ) ∈
        (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ)) :=
      hpsub ξ (Set.add_mem_add hα (domLeadingExp_mem_support (hg ξ)))
    rw [SetLike.mem_coe, mem_lowerClosure] at hmem_lc
    obtain ⟨μ, hμ, hleμ⟩ := hmem_lc
    have hβμ : β = μ := hβmax.eq_of_le hμ (hβle.trans hleμ)
    subst hβμ
    have hα_add : α + domLeadingExp (g ξ) = β := le_antisymm hleμ hβle
    exact ⟨ξ, hα_add ▸ le_add_self⟩
  tfae_have 4 → 6 := by
    intro h4 f hfQ hf0 β hβ hdeg
    refine h4 f hfQ β ⟨hβ, fun γ hγ hβγ ↦ ?_⟩
    by_contra hne
    have hlt : β < γ := lt_of_le_not_ge hβγ hne
    have hsum_lt := degreeSum_lt_of_lt hlt
    have hle := le_orderDeg_of_mem_support hγ
    rw [hdeg] at hle
    exact absurd (hsum_lt.trans_le (WithBot.coe_le_coe.mp hle)) (lt_irrefl _)
  tfae_have 6 → 1 := by
    intro h6
    refine isDomGrobnerBasis_iff.mpr ⟨hg, hgQ, fun τ hτQ hτ0 ↦ ?_⟩
    obtain ⟨β, hβ, hdeg⟩ := Finset.exists_mem_eq_sup τ.support (support_nonempty.mpr hτ0)
      fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e
    have hord : orderDeg τ = ((β.sum fun _ e ↦ e : ℕ) : WithBot ℕ) := by
      rw [orderDeg_eq_coe hτ0, totalDegree, hdeg]
    obtain ⟨r, hr⟩ := h6 τ hτQ hτ0 β hβ hord
    exact ⟨β, hβ, r, hr⟩
  tfae_have 3 → 5 := by
    intro h3 f hfQ
    obtain ⟨p, hdecomp, hpsub⟩ := h3 f hfQ
    exact ⟨p, hdecomp, fun r ↦ orderDeg_add_le_of_support_add_subset (hg r).ne_zero (hpsub r)⟩
  tfae_have 5 → 6 := by
    intro h5 f hfQ hf0 β hβ hdeg
    obtain ⟨p, hdecomp, hord⟩ := h5 f hfQ
    have hβsupp : β ∈ (∑ r : Λ, p r * g r).support := hdecomp ▸ hβ
    obtain ⟨ξ, -, hβξ⟩ := Finset.mem_biUnion.mp (support_sum hβsupp)
    have hmax_prod : Maximal (· ∈ ((p ξ * g ξ).support : Set (σ →₀ ℕ))) β := by
      refine ⟨hβξ, fun δ hδ hβδ ↦ ?_⟩
      by_contra hne
      have hlt : β < δ := lt_of_le_not_ge hβδ hne
      have hsum_lt := degreeSum_lt_of_lt hlt
      have hle_deg : ((δ.sum fun _ e ↦ e : ℕ) : WithBot ℕ) ≤ orderDeg (p ξ * g ξ) :=
        le_orderDeg_of_mem_support hδ
      rw [(hg ξ).orderDeg_mul] at hle_deg
      have hle_f := hle_deg.trans (hord ξ)
      rw [hdeg] at hle_f
      exact absurd (hsum_lt.trans_le (WithBot.coe_le_coe.mp hle_f)) (lt_irrefl _)
    have hmem_max : β ∈ maximalExponents ((p ξ).support : Set (σ →₀ ℕ)) +
        {domLeadingExp (g ξ)} := by
      rw [← (hg ξ).maximal_support_mul]
      exact mem_maximalExponents_iff.mpr
        ⟨hmax_prod.1, fun δ hδ hle ↦ (hmax_prod.eq_of_le hδ hle).symm⟩
    rcases hmem_max with ⟨α, -, _, rfl, hβeq⟩
    exact ⟨ξ, hβeq ▸ le_add_self⟩
  tfae_finish

/-- Equivalence between `IsDomGrobnerBasis g Q` and disjointness of `Q` from
`restrictSupport R (upperClosure (Set.range (domLeadingExp ∘ g)))ᶜ`. -/
theorem isDomGrobnerBasis_iff_disjoint_restrictSupport [Finite Λ] {g : Λ → MvPolynomial σ R}
    (hg : ∀ r, IsDomMonic (g r)) {Q : Ideal (MvPolynomial σ R)}
    (hgQ : Set.range g ⊆ (Q : Set (MvPolynomial σ R))) :
    IsDomGrobnerBasis g Q ↔
      (Q : Set (MvPolynomial σ R)) ∩
        (MvPolynomial.restrictSupport R
          (upperClosure (Set.range fun r ↦ domLeadingExp (g r)) : Set (σ →₀ ℕ))ᶜ :
          Set (MvPolynomial σ R)) = {0} := by
  let _ : Fintype Λ := Fintype.ofFinite Λ
  exact (isDomGrobnerBasis_tfae hg hgQ).out 1 2

/-- Submodule-infimum characterization of `IsDomGrobnerBasis g Q`. -/
theorem isDomGrobnerBasis_iff_inf_restrictSupport_eq_bot [Finite Λ] {g : Λ → MvPolynomial σ R}
    (hg : ∀ r, IsDomMonic (g r)) {Q : Ideal (MvPolynomial σ R)}
    (hgQ : Set.range g ⊆ (Q : Set (MvPolynomial σ R))) :
    IsDomGrobnerBasis g Q ↔
      Q.restrictScalars R ⊓
        MvPolynomial.restrictSupport R
          (upperClosure (Set.range fun r ↦ domLeadingExp (g r)) : Set (σ →₀ ℕ))ᶜ = ⊥ := by
  rw [isDomGrobnerBasis_iff_disjoint_restrictSupport hg hgQ]
  constructor
  · intro h
    rw [eq_bot_iff]
    intro f hf
    have hf' : f ∈ (Q : Set (MvPolynomial σ R)) ∩
        (MvPolynomial.restrictSupport R
          (upperClosure (Set.range fun r ↦ domLeadingExp (g r)) : Set (σ →₀ ℕ))ᶜ :
          Set (MvPolynomial σ R)) :=
      ⟨hf.1, hf.2⟩
    rw [h, Set.mem_singleton_iff] at hf'
    simpa using hf'
  · intro h
    ext f
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro ⟨hfQ, hfS⟩
      have hf : f ∈ Q.restrictScalars R ⊓
          MvPolynomial.restrictSupport R
            (upperClosure (Set.range fun r ↦ domLeadingExp (g r)) : Set (σ →₀ ℕ))ᶜ :=
        ⟨hfQ, hfS⟩
      rw [h, Submodule.mem_bot] at hf
      exact hf
    · rintro rfl
      exact ⟨Q.zero_mem, Submodule.zero_mem _⟩

/-- Equivalence between `IsDomGrobnerBasis g Q` and support-bounded ideal representations. -/
theorem isDomGrobnerBasis_iff_forall_mem_ideal_support_subset [Fintype Λ]
    {g : Λ → MvPolynomial σ R} (hg : ∀ r, IsDomMonic (g r)) {Q : Ideal (MvPolynomial σ R)}
    (hgQ : Set.range g ⊆ (Q : Set (MvPolynomial σ R))) :
    IsDomGrobnerBasis g Q ↔
      ∀ f ∈ Q, ∃ p : Λ → MvPolynomial σ R,
        f = ∑ r : Λ, p r * g r ∧
        ∀ r : Λ, ((p r).support : Set (σ →₀ ℕ)) + ((g r).support : Set (σ →₀ ℕ)) ⊆
          (lowerClosure (f.support : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ)) :=
  (isDomGrobnerBasis_tfae hg hgQ).out 1 3

/-- Equivalence between `IsDomGrobnerBasis g Q` and leading-exponent divisibility on maximal
support exponents. -/
theorem isDomGrobnerBasis_iff_forall_maximal_support [Finite Λ] {g : Λ → MvPolynomial σ R}
    (hg : ∀ r, IsDomMonic (g r)) {Q : Ideal (MvPolynomial σ R)}
    (hgQ : Set.range g ⊆ (Q : Set (MvPolynomial σ R))) :
    IsDomGrobnerBasis g Q ↔
      ∀ f ∈ Q, ∀ β : σ →₀ ℕ, Maximal (· ∈ (f.support : Set (σ →₀ ℕ))) β →
        ∃ r : Λ, domLeadingExp (g r) ≤ β := by
  let _ : Fintype Λ := Fintype.ofFinite Λ
  exact (isDomGrobnerBasis_tfae hg hgQ).out 1 4

/-- Contrapositive non-membership characterization via a maximal support exponent. -/
theorem isDomGrobnerBasis_iff_not_mem_of_maximal_support [Finite Λ] {g : Λ → MvPolynomial σ R}
    (hg : ∀ r, IsDomMonic (g r)) {Q : Ideal (MvPolynomial σ R)}
    (hgQ : Set.range g ⊆ (Q : Set (MvPolynomial σ R))) :
    IsDomGrobnerBasis g Q ↔
      ∀ h : MvPolynomial σ R,
        (∃ γ : σ →₀ ℕ, Maximal (· ∈ (h.support : Set (σ →₀ ℕ))) γ ∧
          ∀ r : Λ, ¬ domLeadingExp (g r) ≤ γ) → h ∉ Q := by
  rw [isDomGrobnerBasis_iff_forall_maximal_support hg hgQ]
  constructor
  · intro h h_poly ⟨γ, hγ, hnot⟩ hQ
    obtain ⟨r, hr⟩ := h h_poly hQ γ hγ
    exact hnot r hr
  · intro h f hfQ β hβ
    by_contra! hnot
    exact h f ⟨β, hβ, hnot⟩ hfQ

/-- Equivalence between `IsDomGrobnerBasis g Q` and `orderDeg`-bounded ideal representations. -/
theorem isDomGrobnerBasis_iff_forall_mem_ideal_orderDeg_le [Fintype Λ]
    {g : Λ → MvPolynomial σ R} (hg : ∀ r, IsDomMonic (g r)) {Q : Ideal (MvPolynomial σ R)}
    (hgQ : Set.range g ⊆ (Q : Set (MvPolynomial σ R))) :
    IsDomGrobnerBasis g Q ↔
      ∀ f ∈ Q, ∃ p : Λ → MvPolynomial σ R,
        f = ∑ r : Λ, p r * g r ∧
        ∀ r : Λ, orderDeg (p r) + orderDeg (g r) ≤ orderDeg f :=
  (isDomGrobnerBasis_tfae hg hgQ).out 1 5

/-- Equivalence between `IsDomGrobnerBasis g Q` and leading-exponent divisibility on top-degree
support exponents. -/
theorem isDomGrobnerBasis_iff_forall_top_support [Finite Λ] {g : Λ → MvPolynomial σ R}
    (hg : ∀ r, IsDomMonic (g r)) {Q : Ideal (MvPolynomial σ R)}
    (hgQ : Set.range g ⊆ (Q : Set (MvPolynomial σ R))) :
    IsDomGrobnerBasis g Q ↔
      ∀ f ∈ Q, f ≠ 0 → ∀ β ∈ f.support,
        orderDeg f = ((β.sum fun _ e ↦ e : ℕ) : WithBot ℕ) →
        ∃ r : Λ, domLeadingExp (g r) ≤ β := by
  let _ : Fintype Λ := Fintype.ofFinite Λ
  exact (isDomGrobnerBasis_tfae hg hgQ).out 1 6

/-- Contrapositive non-membership characterization via a top-degree support exponent. -/
theorem isDomGrobnerBasis_iff_not_mem_of_top_support [Finite Λ] {g : Λ → MvPolynomial σ R}
    (hg : ∀ r, IsDomMonic (g r)) {Q : Ideal (MvPolynomial σ R)}
    (hgQ : Set.range g ⊆ (Q : Set (MvPolynomial σ R))) :
    IsDomGrobnerBasis g Q ↔
      ∀ h : MvPolynomial σ R, h ≠ 0 →
        (∃ γ ∈ h.support, orderDeg h = ((γ.sum fun _ e ↦ e : ℕ) : WithBot ℕ) ∧
          ∀ r : Λ, ¬ domLeadingExp (g r) ≤ γ) → h ∉ Q := by
  rw [isDomGrobnerBasis_iff_forall_top_support hg hgQ]
  constructor
  · intro h h_poly hh0 ⟨γ, hγ, hdeg, hnot⟩ hQ
    obtain ⟨r, hr⟩ := h h_poly hQ hh0 γ hγ hdeg
    exact hnot r hr
  · intro h f hfQ hf0 β hβ hdeg
    by_contra! hnot
    exact h f hf0 ⟨β, hβ, hdeg, hnot⟩ hfQ

end Theorem31

/-! ### Example 3.1, Alon's Theorems 1.1–1.2, and Lasoń's theorem -/

section AlonAndLason

/-- Ideal of polynomials in `MvPolynomial (Fin n) R` vanishing on the finite grid `∏ k, S k`. -/
def vanishingIdeal_grid {n : ℕ} {R : Type*} [CommRing R]
    (S : Fin n → Finset R) : Ideal (MvPolynomial (Fin n) R) where
  carrier := {f | ∀ a : Fin n → R, (∀ k, a k ∈ S k) → f.eval a = 0}
  add_mem' ha hb a haS := by simp [ha a haS, hb a haS]
  zero_mem' a _ := by simp
  smul_mem' c f hf a haS := by simp [smul_eq_mul, hf a haS]

@[simp]
theorem mem_vanishingIdeal_grid_iff {n : ℕ} {R : Type*} [CommRing R]
    {S : Fin n → Finset R} {f : MvPolynomial (Fin n) R} :
    f ∈ vanishingIdeal_grid S ↔ ∀ a : Fin n → R, (∀ k, a k ∈ S k) → f.eval a = 0 :=
  Iff.rfl

/-- Each univariate factor `∏ u ∈ S k, (X k - C u)` is dominant-monic with leading exponent
`Finsupp.single k (S k).card`. -/
theorem isDomMonic_prod_X_sub_C {σ R : Type*} [CommRing R] [Nontrivial R]
    (k : σ) (S : Finset R) :
    IsDomMonic (∏ u ∈ S, (X k - C u : MvPolynomial σ R)) :=
  isDomMonic_prod S _ fun u _ ↦ isDomMonic_X_sub_C k u

/-- Leading exponent of `∏ u ∈ S, (X k - C u)` is `Finsupp.single k S.card`. -/
@[simp]
theorem domLeadingExp_prod_X_sub_C {σ R : Type*} [CommRing R] [Nontrivial R]
    (k : σ) (S : Finset R) :
    domLeadingExp (∏ u ∈ S, (X k - C u : MvPolynomial σ R)) = Finsupp.single k S.card := by
  rw [domLeadingExp_prod S _ fun u _ ↦ isDomMonic_X_sub_C k u]
  simp [domLeadingExp_X_sub_C]

private lemma range_gridProd_subset_vanishingIdeal_grid {n : ℕ} {R : Type*} [CommRing R]
    (S : Fin n → Finset R) :
    Set.range (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R)) ⊆
      (vanishingIdeal_grid S : Set (MvPolynomial (Fin n) R)) := by
  rintro _ ⟨k, rfl⟩ a ha
  simp only [map_prod, map_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (ha k) (sub_self _)

/-- Over an integral domain `R`, for nonempty finite subsets `S 0, ..., S (n-1)` of `R`, the
family `g k = ∏ u ∈ S k, (X k - C u)` is a dominant-monic Gröbner basis of the grid-vanishing
ideal `vanishingIdeal_grid S`. -/
theorem isDomGrobnerBasis_gridProd {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (S : Fin n → Finset R) (hSne : ∀ k, (S k).Nonempty) :
    IsDomGrobnerBasis (fun k ↦ ∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R))
      (vanishingIdeal_grid S) := by
  let g : Fin n → MvPolynomial (Fin n) R := fun k ↦ ∏ u ∈ S k, (X k - C u)
  rw [isDomGrobnerBasis_iff_disjoint_restrictSupport (fun k ↦ isDomMonic_prod_X_sub_C k (S k))
    (range_gridProd_subset_vanishingIdeal_grid S)]
  ext f
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_vanishingIdeal_grid_iff,
    mem_restrictSupport_iff, Set.subset_def, Set.mem_compl_iff, mem_upperClosure, Set.mem_range,
    exists_exists_eq_and, not_exists, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hfQ, hfS⟩
    refine eq_zero_of_degreeOf_lt_card_of_eval_eq_zero (fun k ↦ ?_) hfQ
    rw [degreeOf_lt_iff (hSne k).card_pos]
    intro α hα
    have hnot : ¬ domLeadingExp (g k) ≤ α := hfS α hα k
    rw [show domLeadingExp (g k) = Finsupp.single k (S k).card from
      domLeadingExp_prod_X_sub_C k (S k)] at hnot
    by_contra! hge
    exact hnot (Finsupp.single_le_iff.mpr hge)
  · rintro rfl
    refine ⟨fun a _ ↦ by simp, fun α hα ↦ ?_⟩
    simp at hα

/-- Alon's Combinatorial Nullstellensatz (ideal-membership form): if `f` over an integral domain
`R` vanishes on `∏ k, S k` for nonempty finite subsets `S k`, then
`f = ∑ k, h k * ∏ u ∈ S k, (X k - C u)` with `orderDeg (h k) + orderDeg (g k) ≤ orderDeg f`
(and `h k ≠ 0 → (h k).totalDegree + (g k).totalDegree ≤ f.totalDegree`). -/
theorem alon_combinatorial_nullstellensatz_one {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (S : Fin n → Finset R) (hSne : ∀ k, (S k).Nonempty) (f : MvPolynomial (Fin n) R)
    (hf : ∀ a : Fin n → R, (∀ k, a k ∈ S k) → f.eval a = 0) :
    ∃ h : Fin n → MvPolynomial (Fin n) R,
      f = ∑ k, h k * ∏ u ∈ S k, (X k - C u) ∧
      (∀ k, orderDeg (h k) + orderDeg (∏ u ∈ S k, (X k - C u)) ≤ orderDeg f) ∧
      (∀ k, h k ≠ 0 →
        (h k).totalDegree + (∏ u ∈ S k, (X k - C u)).totalDegree ≤ f.totalDegree) := by
  have hg : ∀ k, IsDomMonic (∏ u ∈ S k, (X k - C u : MvPolynomial (Fin n) R)) :=
    fun k ↦ isDomMonic_prod_X_sub_C k (S k)
  obtain ⟨h, hdecomp, hord⟩ :=
    (isDomGrobnerBasis_iff_forall_mem_ideal_orderDeg_le hg
      (range_gridProd_subset_vanishingIdeal_grid S)).mp (isDomGrobnerBasis_gridProd S hSne) f hf
  refine ⟨h, hdecomp, hord, fun k hk0 ↦ ?_⟩
  have hf0 : f ≠ 0 := by
    intro hf0
    have hk := hord k
    rw [hf0, orderDeg_zero, orderDeg_eq_coe hk0, orderDeg_eq_coe (hg k).ne_zero,
      ← Nat.cast_add] at hk
    exact WithBot.coe_ne_bot (le_bot_iff.mp hk)
  have hk := hord k
  rwa [orderDeg_eq_coe hk0, orderDeg_eq_coe (hg k).ne_zero, orderDeg_eq_coe hf0,
    ← Nat.cast_add, Nat.cast_le] at hk

/-- Alon's Combinatorial Nullstellensatz (subring refinement): if `R : Subring F` and
`fR, gR k ∈ R[x₁,...,xₙ]` map under `R.subtype` to `f` vanishing on `∏ k, S k` and
`∏ u ∈ S k, (X k - C u)` respectively, then the multipliers `hR k` can be chosen in `R[x₁,...,xₙ]`
with `orderDeg (hR k) + orderDeg (gR k) ≤ orderDeg fR`. -/
theorem alon_combinatorial_nullstellensatz_one_subring {n : ℕ} {F : Type*} [Field F]
    (R : Subring F) (S : Fin n → Finset F) (hSne : ∀ k, (S k).Nonempty)
    (fR : MvPolynomial (Fin n) R) (gR : Fin n → MvPolynomial (Fin n) R)
    (hgR : ∀ k, MvPolynomial.map R.subtype (gR k) = ∏ u ∈ S k, (X k - C u))
    (hf : ∀ a : Fin n → F, (∀ k, a k ∈ S k) → (MvPolynomial.map R.subtype fR).eval a = 0) :
    ∃ hR : Fin n → MvPolynomial (Fin n) R,
      fR = ∑ k, hR k * gR k ∧
      ∀ k, orderDeg (hR k) + orderDeg (gR k) ≤ orderDeg fR := by
  have hinj : Function.Injective (MvPolynomial.map R.subtype : MvPolynomial (Fin n) R →+*
      MvPolynomial (Fin n) F) := MvPolynomial.map_injective R.subtype Subtype.val_injective
  have hgDomF : ∀ k, IsDomMonic (MvPolynomial.map R.subtype (gR k)) := fun k ↦ by
    rw [hgR k]
    exact isDomMonic_prod_X_sub_C k (S k)
  have hgDomR : ∀ k, IsDomMonic (gR k) := fun k ↦ by
    have hF := hgDomF k
    let θ := domLeadingExp (MvPolynomial.map R.subtype (gR k))
    have hcoeff1 : (gR k).coeff θ = 1 := by
      apply Subtype.ext
      change R.subtype ((gR k).coeff θ) = R.subtype 1
      rw [← coeff_map, coeff_domLeadingExp hF, map_one]
    have hsupp : θ ∈ (gR k).support := by
      rw [mem_support_iff, hcoeff1]
      exact one_ne_zero
    refine isDomMonic_iff.mpr ⟨θ, hsupp, hcoeff1, fun γ hγ ↦ ?_⟩
    have hγF : γ ∈ (MvPolynomial.map R.subtype (gR k)).support := by
      rw [mem_support_iff, coeff_map]
      intro h0
      exact (mem_support_iff.mp hγ) (Subtype.ext h0)
    exact le_domLeadingExp hF hγF
  let QR : Ideal (MvPolynomial (Fin n) R) :=
    (vanishingIdeal_grid S).comap (MvPolynomial.map R.subtype)
  have hgQR : Set.range gR ⊆ (QR : Set (MvPolynomial (Fin n) R)) := by
    rintro _ ⟨k, rfl⟩
    change MvPolynomial.map R.subtype (gR k) ∈ vanishingIdeal_grid S
    rw [hgR k]
    intro a ha
    simp only [map_prod, map_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (ha k) (sub_self _)
  have hgbR : IsDomGrobnerBasis gR QR := by
    rw [isDomGrobnerBasis_iff_disjoint_restrictSupport hgDomR hgQR]
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_restrictSupport_iff,
      Set.subset_def, Set.mem_compl_iff, mem_upperClosure, Set.mem_range, exists_exists_eq_and,
      not_exists, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hpQ, hpS⟩
      have hpF : MvPolynomial.map R.subtype p ∈ vanishingIdeal_grid S := hpQ
      have hdegF : ∀ k, (MvPolynomial.map R.subtype p).degreeOf k < (S k).card := fun k ↦ by
        rw [degreeOf_lt_iff (hSne k).card_pos]
        intro α hα
        have hαR : α ∈ p.support := support_map_subset R.subtype p hα
        have hnot : ¬ domLeadingExp (gR k) ≤ α := hpS α hαR k
        have hle_eq : domLeadingExp (gR k) = Finsupp.single k (S k).card := by
          have h1 := (hgDomR k).domLeadingExp_map R.subtype
          rw [hgR k, domLeadingExp_prod_X_sub_C] at h1
          exact h1.symm
        rw [hle_eq] at hnot
        by_contra! hge
        exact hnot (Finsupp.single_le_iff.mpr hge)
      have hpF0 : MvPolynomial.map R.subtype p = 0 :=
        eq_zero_of_degreeOf_lt_card_of_eval_eq_zero hdegF hpF
      exact hinj (by simpa using hpF0)
    · rintro rfl
      refine ⟨QR.zero_mem, fun α hα ↦ ?_⟩
      simp at hα
  exact (isDomGrobnerBasis_iff_forall_mem_ideal_orderDeg_le hgDomR hgQR).mp hgbR fR hf

/-- Alon's Combinatorial Nullstellensatz (non-vanishing form over an integral domain): if
`orderDeg f = ∑ k, t k`, `f.coeff t ≠ 0`, and `t k ≤ (S k).card - 1` for nonempty finite subsets
`S k`, then `f` does not vanish identically on `∏ k, S k`. -/
theorem alon_combinatorial_nullstellensatz_two {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (S : Fin n → Finset R) (hSne : ∀ k, (S k).Nonempty) (f : MvPolynomial (Fin n) R)
    (t : Fin n →₀ ℕ) (hdeg : orderDeg f = ((t.sum fun _ e ↦ e : ℕ) : WithBot ℕ))
    (hcoeff : f.coeff t ≠ 0) (ht : ∀ k, t k ≤ (S k).card - 1) :
    ∃ a : Fin n → R, (∀ k, a k ∈ S k) ∧ f.eval a ≠ 0 := by
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, orderDeg_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  have hnotQ : f ∉ vanishingIdeal_grid S := by
    refine (isDomGrobnerBasis_iff_not_mem_of_top_support (fun k ↦ isDomMonic_prod_X_sub_C k (S k))
      (range_gridProd_subset_vanishingIdeal_grid S)).mp (isDomGrobnerBasis_gridProd S hSne) f hf0
      ⟨t, mem_support_iff.mpr hcoeff, hdeg, fun k hle ↦ ?_⟩
    rw [domLeadingExp_prod_X_sub_C] at hle
    have hcard : (S k).card ≤ t k := Finsupp.single_le_iff.mp hle
    have hpos : 0 < (S k).card := (hSne k).card_pos
    have htk := ht k
    omega
  rw [mem_vanishingIdeal_grid_iff] at hnotQ
  push Not at hnotQ
  exact hnotQ

/-- Lasoń's maximal-monomial Combinatorial Nullstellensatz: if `t` is maximal in `f.support` and
`t k ≤ (S k).card - 1` for nonempty finite subsets `S k`, then `f` does not vanish identically
on `∏ k, S k`. -/
theorem lason_combinatorial_nullstellensatz {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (S : Fin n → Finset R) (hSne : ∀ k, (S k).Nonempty) (f : MvPolynomial (Fin n) R)
    (t : Fin n →₀ ℕ) (htmax : Maximal (· ∈ (f.support : Set (Fin n →₀ ℕ))) t)
    (ht : ∀ k, t k ≤ (S k).card - 1) :
    ∃ a : Fin n → R, (∀ k, a k ∈ S k) ∧ f.eval a ≠ 0 := by
  have hnotQ : f ∉ vanishingIdeal_grid S := by
    refine (isDomGrobnerBasis_iff_not_mem_of_maximal_support
      (fun k ↦ isDomMonic_prod_X_sub_C k (S k))
      (range_gridProd_subset_vanishingIdeal_grid S)).mp (isDomGrobnerBasis_gridProd S hSne) f
      ⟨t, htmax, fun k hle ↦ ?_⟩
    rw [domLeadingExp_prod_X_sub_C] at hle
    have hcard : (S k).card ≤ t k := Finsupp.single_le_iff.mp hle
    have hpos : 0 < (S k).card := (hSne k).card_pos
    have htk := ht k
    omega
  rw [mem_vanishingIdeal_grid_iff] at hnotQ
  push Not at hnotQ
  exact hnotQ

end AlonAndLason

end Papers.arxiv_2304_07701
