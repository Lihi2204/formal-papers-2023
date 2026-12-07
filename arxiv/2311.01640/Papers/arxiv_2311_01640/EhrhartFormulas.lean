module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danai Deligeorgaki, Daniel McGinnis, Andrés
   R. Vindas-Meléndez, "Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of
   Chain Forests", arXiv:2311.01640, https://arxiv.org/abs/2311.01640, DOI:
   https://doi.org/10.1137/25m1738103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Panhandle
public import Papers.arxiv_2311_01640.FactorPolynomials
public import Papers.arxiv_2311_01640.ValuedForests

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi

/-!
# Ehrhart Polynomial Formulas for Panhandle Matroids and Stressed-Hyperplane Relaxations

Explicit Ehrhart counting formulas and Ehrhart polynomials for panhandle matroids
$\mathrm{Pan}_{r,s,n}$, stressed-hyperplane relaxations $\mathrm{Rel}_H(M)$, and the
direct-sum / hypersimplex-product comparison identity from Danai Deligeorgaki, Daniel McGinnis,
and Andrés R. Vindas-Meléndez, *"Ehrhart Bounds for Panhandle and Paving Matroids through
Enumeration of Chain Forests"* (`arXiv:2311.01640v3`), proved under standard Lean axioms.

## Main declarations

- **Box-bounded weak compositions**: `card_boxBoundedWeakCompositions`.
- **Panhandle Ehrhart polynomial**: `panhandleEhrhartPoly`, `panhandleEhrhartPoly_def`,
  `eval_panhandleEhrhartPoly`, `panhandleEhrhartPoly_natDegree_le`, `panhandle_ehrhartCount_eq`,
  `isEhrhartPoly_panhandle`.
- **Stressed-hyperplane relaxation Ehrhart formula**: `relaxExcessPoly`, `relaxExcessPoly_def`,
  `eval_relaxExcessPoly`, `relaxExcessPoly_natDegree_le`, `relaxSet_ehrhartCount_eq`,
  `isEhrhartPoly_relaxSet`.
- **Direct-sum and hypersimplex-product difference identities**:
  `panhandle_ehrhartCount_sub_disjointSum_eq`, `disjointSum_unifOn_ehrhartCount_eq_mul`,
  `disjointSum_unifOn_ehrhartCount_eq_prod_hypersimplex`,
  `panhandle_ehrhartCount_sub_prod_hypersimplex_eq`,
  `panhandleEhrhartPoly_sub_eq_relaxExcessPoly`.

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v3`):

- `\label{formula for positivity}` (lines 202–212): `panhandleEhrhartPoly`,
  `eval_panhandleEhrhartPoly`, `panhandle_ehrhartCount_eq`, `isEhrhartPoly_panhandle`.
- `\label{thm:Ehrhart-paving-improved-formula}` (lines 1370–1379): `relaxExcessPoly`,
  `eval_relaxExcessPoly`, `relaxSet_ehrhartCount_eq`, `isEhrhartPoly_relaxSet`.
- `\label{rmk:better positivity}` (lines 1394–1399): `panhandle_ehrhartCount_sub_disjointSum_eq`,
  `disjointSum_unifOn_ehrhartCount_eq_mul`,
  `disjointSum_unifOn_ehrhartCount_eq_prod_hypersimplex`,
  `panhandle_ehrhartCount_sub_prod_hypersimplex_eq`,
  `panhandleEhrhartPoly_sub_eq_relaxExcessPoly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01640

/-! ### 1. Box-Bounded Weak Compositions via Inclusion-Exclusion -/

private def finWeakCompositions (k R : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (R + 1)).filter fun x ↦ ∑ j, x j = R

private lemma mem_finWeakCompositions_iff {k R : ℕ} {x : Fin k → ℕ} :
    x ∈ finWeakCompositions k R ↔ ∑ j, x j = R := by
  simp only [finWeakCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun j ↦ ?_, hsum⟩⟩
  have hle := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma sum_ofFn_nat : ∀ {k : ℕ} (x : Fin k → ℕ), (List.ofFn x).sum = ∑ j : Fin k, x j
  | 0, _ => by simp
  | _ + 1, x => by rw [List.ofFn_succ, List.sum_cons, sum_ofFn_nat, Fin.sum_univ_succ]

private lemma card_finWeakCompositions {k : ℕ} (hk : 1 ≤ k) (R : ℕ) :
    (finWeakCompositions k R).card = Nat.choose (R + k - 1) (k - 1) := by
  have hbij : (finWeakCompositions k R).card = (Combinatorics.weakCompositions k R).card := by
    refine Finset.card_bij (fun x _ ↦ List.ofFn x)
      (fun x hx ↦ by
        rw [mem_finWeakCompositions_iff] at hx
        rw [Combinatorics.mem_weakCompositions_iff, List.length_ofFn, sum_ofFn_nat]
        exact ⟨rfl, hx⟩)
      (fun _ _ _ _ hEq ↦ List.ofFn_injective hEq) fun v hv ↦ ?_
    rw [Combinatorics.mem_weakCompositions_iff] at hv
    let x : Fin k → ℕ := fun j ↦ v[j.1]'(by omega)
    have hEq : List.ofFn x = v := List.ext_getElem (by simp [hv.1]) fun _ _ _ ↦ by simp [x]
    exact ⟨x, mem_finWeakCompositions_iff.mpr (by rw [← sum_ofFn_nat, hEq, hv.2]), hEq⟩
  rw [hbij, card_weakCompositions hk R, show k - 1 + R = R + k - 1 by omega]

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ I ∈ A.powerset, (-1 : ℝ) ^ I.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun I hI₁ hI₂ ↦ by
      rcases Finset.mem_image.mp hI₂ with ⟨J, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hI₁ (Finset.mem_insert_self a J)))]
    have himg : ∑ I ∈ A.powerset.image (insert a), (-1 : ℝ) ^ I.card =
        -(∑ I ∈ A.powerset, (-1 : ℝ) ^ I.card) := by
      rw [Finset.sum_image (fun I₁ hI₁ I₂ hI₂ hEq ↦ by
        have ha₁ : a ∉ I₁ := fun h ↦ ha (Finset.mem_powerset.mp hI₁ h)
        have ha₂ : a ∉ I₂ := fun h ↦ ha (Finset.mem_powerset.mp hI₂ h)
        ext z; by_cases hza : z = a
        · subst hza; simp [ha₁, ha₂]
        · simpa [hza] using Finset.ext_iff.mp hEq z), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hI h)), pow_succ]; ring
    rw [himg, add_neg_cancel]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_ne_empty a A)).symm

private lemma card_finWeakCompositions_lowerBound {s : ℕ} (hs : 1 ≤ s) (R t : ℕ)
    (I : Finset (Fin s)) :
    ((finWeakCompositions s R).filter (fun x ↦ ∀ j ∈ I, t + 1 ≤ x j)).card =
      if I.card * (t + 1) ≤ R then Nat.choose (R - I.card * (t + 1) + s - 1) (s - 1) else 0 := by
  have hsum_ind : ∑ j : Fin s, (if j ∈ I then t + 1 else 0) = I.card * (t + 1) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul]
  split_ifs with hle
  · rw [← card_finWeakCompositions hs (R - I.card * (t + 1))]
    refine Finset.card_bij (fun x _ j ↦ if j ∈ I then x j - (t + 1) else x j) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, mem_finWeakCompositions_iff] at hx ⊢
      have hadd : (∑ j : Fin s, if j ∈ I then x j - (t + 1) else x j) + I.card * (t + 1) = R := by
        rw [← hsum_ind, ← Finset.sum_add_distrib]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hx.1
        by_cases hj : j ∈ I; · simp [hj, Nat.sub_add_cancel (hx.2 j hj)]
        · simp [hj]
      omega
    · intro x₁ hx₁ x₂ hx₂ hEq; simp only [Finset.mem_filter] at hx₁ hx₂
      ext j; have hj := congr_fun hEq j
      by_cases hjI : j ∈ I
      · simp only [hjI, ↓reduceIte] at hj; have := hx₁.2 j hjI; have := hx₂.2 j hjI; omega
      · simpa [hjI] using hj
    · intro y hy; rw [mem_finWeakCompositions_iff] at hy
      let x : Fin s → ℕ := fun j ↦ if j ∈ I then y j + (t + 1) else y j
      refine ⟨x, ?_, by ext j; by_cases hj : j ∈ I <;> simp [x, hj]⟩
      simp only [Finset.mem_filter, mem_finWeakCompositions_iff]
      refine ⟨?_, fun j hj ↦ by simp [x, hj]⟩
      have hadd : ∑ j : Fin s, x j = (∑ j : Fin s, y j) + I.card * (t + 1) := by
        rw [← hsum_ind, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ I <;> simp [x, hj]
      rw [hadd, hy, Nat.sub_add_cancel hle]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hlow; rw [mem_finWeakCompositions_iff] at hx
    have hge : I.card * (t + 1) ≤ ∑ j : Fin s, x j := by
      simpa [Finset.sum_const, smul_eq_mul] using (Finset.sum_le_sum hlow).trans
        (Finset.sum_le_univ_sum_of_nonneg (f := x) fun _ ↦ Nat.zero_le _)
    omega

/-- Inclusion-exclusion count for weak compositions in `[0, t]^s` summing to `t * (s - r) + m`
when `1 ≤ r ≤ s` and `m ≤ t`. -/
theorem card_boxBoundedWeakCompositions {r s t m : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hmt : m ≤ t) :
    (((Fintype.piFinset fun _ : Fin s ↦ Finset.range (t + 1)).filter
        (fun x ↦ ∑ j, x j = t * (s - r) + m)).card : ℝ) =
      ∑ i ∈ Finset.range (s - r + 1),
        (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
          Ring.choose ((t * (s - r) + m - i * (t + 1) + s - 1 : ℤ) : ℝ) (s - 1) := by
  have hs : 1 ≤ s := hr.trans hrs
  set R : ℕ := t * (s - r) + m
  set U : Finset (Fin s → ℕ) := finWeakCompositions s R
  let J : (Fin s → ℕ) → Finset (Fin s) := fun x ↦ Finset.univ.filter fun j ↦ t + 1 ≤ x j
  have hfilter_eq :
      (Fintype.piFinset fun _ : Fin s ↦ Finset.range (t + 1)).filter (fun x ↦ ∑ j, x j = R) =
        U.filter (fun x ↦ J x = ∅) := by
    ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, U,
      mem_finWeakCompositions_iff, J, Finset.filter_eq_empty_iff, Finset.mem_univ,
      forall_true_left]
    exact ⟨fun ⟨hb, hsum⟩ ↦ ⟨hsum, fun j ↦ by have := hb j; omega⟩,
      fun ⟨hsum, hb⟩ ↦ ⟨fun j ↦ by have := @hb j; omega, hsum⟩⟩
  have hcard_sum : ((U.filter (fun x ↦ J x = ∅)).card : ℝ) =
      ∑ I ∈ (Finset.univ : Finset (Fin s)).powerset,
        (-1 : ℝ) ^ I.card * (((U.filter (fun x ↦ ∀ j ∈ I, t + 1 ≤ x j)).card : ℕ) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    calc
      ∑ x ∈ U, ((if J x = ∅ then 1 else 0 : ℕ) : ℝ)
          = ∑ x ∈ U, ∑ I ∈ (J x).powerset, (-1 : ℝ) ^ I.card := Finset.sum_congr rfl fun x _ ↦ by
            rw [sum_powerset_neg_one_pow (J x)]; by_cases hJ : J x = ∅ <;> simp [hJ]
      _ = ∑ x ∈ U, ∑ I ∈ (Finset.univ : Finset (Fin s)).powerset,
            if ∀ j ∈ I, t + 1 ≤ x j then (-1 : ℝ) ^ I.card else 0 :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [← Finset.sum_filter]
              exact Finset.sum_congr (by ext I; simp [J, Finset.subset_iff]) fun _ _ ↦ rfl
      _ = ∑ I ∈ (Finset.univ : Finset (Fin s)).powerset,
            ∑ x ∈ U, if ∀ j ∈ I, t + 1 ≤ x j then (-1 : ℝ) ^ I.card else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun I _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let c : ℕ → ℝ := fun i ↦
    if i * (t + 1) ≤ R then ((Nat.choose (R - i * (t + 1) + s - 1) (s - 1) : ℕ) : ℝ) else 0
  have hpowerset_sum :
      ∑ I ∈ (Finset.univ : Finset (Fin s)).powerset,
          (-1 : ℝ) ^ I.card * (((U.filter (fun x ↦ ∀ j ∈ I, t + 1 ≤ x j)).card : ℕ) : ℝ) =
        ∑ i ∈ Finset.range (s + 1), (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) * c i := by
    rw [Finset.sum_congr rfl (g := fun I : Finset (Fin s) ↦ (-1 : ℝ) ^ I.card * c I.card)
        (fun I _ ↦ by
          rw [card_finWeakCompositions_lowerBound hs R t I]; dsimp only [c]; split_ifs <;> simp),
      ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (s + 1)) fun I _ ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfib : ((Finset.univ : Finset (Fin s)).powerset.filter (fun I ↦ I.card = i)) =
        (Finset.univ : Finset (Fin s)).powersetCard i := by ext I; simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl (fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]),
      hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have htrunc : ∑ i ∈ Finset.range (s + 1), (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) * c i =
      ∑ i ∈ Finset.range (s - r + 1), (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) * c i := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_).symm
    have hge : s - r + 1 ≤ i := by simpa using hi
    have hgt : R < i * (t + 1) :=
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left hmt _) (by nlinarith :
        t * (s - r) + t < (s - r + 1) * (t + 1))).trans_le (Nat.mul_le_mul_right (t + 1) hge)
    rw [show c i = 0 from ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hgt), mul_zero]
  rw [hfilter_eq, hcard_sum, hpowerset_sum, htrunc]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hile : i ≤ s - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  congr 1
  set Z : ℤ := (t * (s - r) + m - i * (t + 1) + s - 1 : ℤ)
  have hZ_eq : Z = (R : ℤ) - ((i * (t + 1) : ℕ) : ℤ) + ((s - 1 : ℕ) : ℤ) := by
    dsimp only [Z, R]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hrs, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub hs, Nat.cast_one]; ring
  have hZ_nonneg : 0 ≤ Z := by
    have : (0 : ℤ) ≤ (t : ℤ) * ((s : ℤ) - (r : ℤ) - (i : ℤ)) :=
      mul_nonneg (Nat.cast_nonneg t) (by omega)
    dsimp only [Z]; linarith [show (i : ℤ) + 1 ≤ (s : ℤ) by omega, Nat.cast_nonneg (α := ℤ) m]
  have hZ_cast : (Z : ℝ) = ((Z.toNat : ℕ) : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hZ_nonneg).symm
  rw [hZ_cast, Ring.choose_natCast]; dsimp only [c]; split_ifs with hle
  · rw [show Z.toNat = R - i * (t + 1) + s - 1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega : Z.toNat < s - 1), Nat.cast_zero]

/-! ### 2. Unified Hyperplane-Complement Slice Enumeration on `Fin n → ℤ` -/

private lemma ncard_latticeSlice_eq {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    {H : Set (Fin n)} [DecidablePred (· ∈ H)] (hs : H.ncard = s) (t u : ℕ) (hu : u ≤ t + 1) :
    ((Set.ncard {z : Fin n → ℤ |
        (∀ i, 0 ≤ z i ∧ z i ≤ (t : ℤ)) ∧ (∑ i, z i = (t * r : ℤ)) ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ H), z i < (u : ℤ))} : ℕ) : ℝ) =
      ∑ m ∈ Finset.range u,
        ((Nat.choose (m + n - s - 1) (n - s - 1) : ℕ) : ℝ) *
          ∑ i ∈ Finset.range (s - r + 1),
            (-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
              Ring.choose ((t * (s - r) + m - i * (t + 1) + s - 1 : ℤ) : ℝ) (s - 1) := by
  set Hfin : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i ∈ H)
  set Hcfin : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i ∉ H)
  have hHcoe : (Hfin : Set (Fin n)) = H := by ext i; simp [Hfin]
  have hHcard : Hfin.card = s := by rw [← Set.ncard_coe_finset, hHcoe, hs]
  have hHccard : Hcfin.card = n - s := by
    have hun : Hfin ∪ Hcfin = Finset.univ := by ext i; simp [Hfin, Hcfin, em (i ∈ H)]
    have hdj : Disjoint Hfin Hcfin := Finset.disjoint_filter.mpr fun _ _ hi hni ↦ hni hi
    have htot := Finset.card_union_of_disjoint hdj
    rw [hun, Finset.card_univ, Fintype.card_fin, hHcard] at htot; omega
  let eH : Hfin ≃ Fin s := Fintype.equivFinOfCardEq (by simpa using hHcard)
  let eHc : Hcfin ≃ Fin (n - s) := Fintype.equivFinOfCardEq (by simpa using hHccard)
  let Bbox : ℕ → Finset (Fin s → ℕ) := fun m ↦
    (Fintype.piFinset fun _ : Fin s ↦ Finset.range (t + 1)).filter
      (fun y ↦ ∑ j, y j = t * (s - r) + m)
  let Target : Finset (Σ _ : ℕ, (Fin s → ℕ) × (Fin (n - s) → ℕ)) :=
    (Finset.range u).sigma fun m ↦ Bbox m ×ˢ finWeakCompositions (n - s) m
  set S : Set (Fin n → ℤ) := {z : Fin n → ℤ |
    (∀ i, 0 ≤ z i ∧ z i ≤ (t : ℤ)) ∧ (∑ i, z i = (t * r : ℤ)) ∧ (∑ i ∈ Hcfin, z i < (u : ℤ))}
  have hsum_split : ∀ z : Fin n → ℤ, ∑ i ∈ Hfin, z i + ∑ i ∈ Hcfin, z i = ∑ i : Fin n, z i :=
    fun z ↦ Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i ∈ H) z
  have hsum_H : ∀ z : Fin n → ℤ, ∑ i ∈ Hfin, z i = ∑ j : Fin s, z (eH.symm j).1 := fun z ↦ by
    rw [← Hfin.sum_attach z, ← Finset.univ_eq_attach]
    exact (Equiv.sum_comp eH.symm (fun x : Hfin ↦ z x.1)).symm
  have hsum_Hc : ∀ z : Fin n → ℤ, ∑ i ∈ Hcfin, z i = ∑ k : Fin (n - s), z (eHc.symm k).1 :=
    fun z ↦ by
      rw [← Hcfin.sum_attach z, ← Finset.univ_eq_attach]
      exact (Equiv.sum_comp eHc.symm (fun x : Hcfin ↦ z x.1)).symm
  have hncard : S.ncard = Target.card := by
    rw [← Set.ncard_coe_finset Target]
    refine Set.ncard_congr
      (fun z _ ↦ ⟨(∑ i ∈ Hcfin, z i).toNat,
        (fun j ↦ ((t : ℤ) - z (eH.symm j).1).toNat, fun k ↦ (z (eHc.symm k).1).toNat)⟩) ?_ ?_ ?_
    · rintro z ⟨hb, htot, hlt⟩
      set m : ℕ := (∑ i ∈ Hcfin, z i).toNat
      have hm_eq : (m : ℤ) = ∑ i ∈ Hcfin, z i :=
        Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ ↦ (hb i).1)
      simp only [Finset.mem_coe, Target, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
        Bbox, Finset.mem_filter, Fintype.mem_piFinset, mem_finWeakCompositions_iff]
      refine ⟨by omega, ⟨fun j ↦ by have := hb (eH.symm j).1; omega, ?_⟩, ?_⟩
      · apply Nat.cast_injective (R := ℤ)
        rw [Nat.cast_sum, Finset.sum_congr rfl fun j _ ↦
            Int.toNat_of_nonneg (by linarith [(hb (eH.symm j).1).2]),
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← hsum_H z, show ∑ i ∈ Hfin, z i = (t * r : ℤ) - (m : ℤ) by
            linarith [hsum_split z, htot, hm_eq], Nat.cast_add, Nat.cast_mul, Nat.cast_sub hrs]
        ring
      · apply Nat.cast_injective (R := ℤ)
        rw [Nat.cast_sum,
          Finset.sum_congr rfl fun k _ ↦ Int.toNat_of_nonneg (hb (eHc.symm k).1).1,
          ← hsum_Hc z, hm_eq]
    · rintro z₁ z₂ ⟨hb₁, _, _⟩ ⟨hb₂, _, _⟩ hEq
      have hEqp := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      ext i; by_cases hi : i ∈ H
      · have hj := congr_fun (Prod.mk.inj hEqp).1 (eH ⟨i, Finset.mem_filter.mpr ⟨by simp, hi⟩⟩)
        simp only [Equiv.symm_apply_apply] at hj; have := hb₁ i; have := hb₂ i; omega
      · have hk := congr_fun (Prod.mk.inj hEqp).2 (eHc ⟨i, Finset.mem_filter.mpr ⟨by simp, hi⟩⟩)
        simp only [Equiv.symm_apply_apply] at hk; have := (hb₁ i).1; have := (hb₂ i).1; omega
    · rintro ⟨m, y, w⟩ hmem
      simp only [Finset.mem_coe, Target, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
        Bbox, Finset.mem_filter, Fintype.mem_piFinset, mem_finWeakCompositions_iff] at hmem
      rcases hmem with ⟨hmu, ⟨hy_lt, hy_sum⟩, hw_sum⟩
      let z : Fin n → ℤ := fun i ↦
        if hi : i ∈ H then
          (t : ℤ) - (y (eH ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) : ℤ)
        else (w (eHc ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) : ℤ)
      have hzHc : ∑ i ∈ Hcfin, z i = (m : ℤ) := by
        rw [hsum_Hc z, Finset.sum_congr rfl (g := fun k ↦ (w k : ℤ)) fun k _ ↦ by
          simp [z, (Finset.mem_filter.mp (eHc.symm k).2).2], ← Nat.cast_sum, hw_sum]
      have hzH : ∑ i ∈ Hfin, z i = (s : ℤ) * (t : ℤ) - ((t * (s - r) + m : ℕ) : ℤ) := by
        rw [hsum_H z, Finset.sum_congr rfl (g := fun j ↦ (t : ℤ) - (y j : ℤ)) fun j _ ↦ by
            simp [z, (Finset.mem_filter.mp (eH.symm j).2).2],
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Nat.cast_sum, hy_sum]
      refine ⟨z, ⟨fun i ↦ ?_, ?_, by rw [hzHc]; exact_mod_cast hmu⟩, ?_⟩
      · by_cases hi : i ∈ H
        · simp only [z, hi, ↓reduceDIte]
          have := hy_lt (eH ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩); omega
        · simp only [z, hi, ↓reduceDIte]
          set k₀ := eHc ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          have := hw_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀)
          omega
      · rw [← hsum_split z, hzH, hzHc, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hrs]; ring
      · refine Sigma.ext (by rw [hzHc, Int.toNat_natCast]) (heq_of_eq (Prod.ext ?_ ?_))
        · ext j; have hyj := Nat.lt_succ_iff.mp (hy_lt j)
          simp only [z, (Finset.mem_filter.mp (eH.symm j).2).2, ↓reduceDIte, eH.apply_symm_apply]
          omega
        · ext k; simp [z, (Finset.mem_filter.mp (eHc.symm k).2).2]
  change ((S.ncard : ℕ) : ℝ) = _; rw [hncard, Finset.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmu : m < u := Finset.mem_range.mp hm
  rw [Finset.card_product, Nat.cast_mul, mul_comm,
    card_finWeakCompositions (Nat.sub_pos_of_lt hsn) m,
    show m + (n - s) - 1 = m + n - s - 1 by omega,
    card_boxBoundedWeakCompositions hr hrs (by omega)]

/-! ### 3. Ehrhart Polynomial of Panhandle Matroids -/

/-- Explicit Ehrhart polynomial candidate of the panhandle matroid `Matroid.panhandle r s n`. -/
noncomputable def panhandleEhrhartPoly (r s n : ℕ) : Polynomial ℝ :=
  Polynomial.C (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) *
    Ring.choose (Polynomial.X + Polynomial.C ((n - s : ℕ) : ℝ)) (n - s) *
    varphiPoly r s n

/-- Definitional unfolding of `panhandleEhrhartPoly`. -/
theorem panhandleEhrhartPoly_def (r s n : ℕ) :
    panhandleEhrhartPoly r s n =
      Polynomial.C (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) *
        Ring.choose (Polynomial.X + Polynomial.C ((n - s : ℕ) : ℝ)) (n - s) *
        varphiPoly r s n := by rfl

/-- Evaluation of `panhandleEhrhartPoly r s n` at `t : ℝ`. -/
theorem eval_panhandleEhrhartPoly (r s n : ℕ) (t : ℝ) :
    (panhandleEhrhartPoly r s n).eval t =
      (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) *
        Ring.choose (t + ((n - s : ℕ) : ℝ)) (n - s) * (varphiPoly r s n).eval t := by
  rw [panhandleEhrhartPoly_def]; change (Polynomial.evalRingHom t) _ = _
  simp only [map_mul, map_add, Ring.map_choose, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma natDegree_ringChoose_X_add_C_le (c : ℝ) (d : ℕ) :
    (Ring.choose (Polynomial.X + Polynomial.C c) d).natDegree ≤ d := by
  have hlin : ∀ m : ℕ,
      ((_root_.descPochhammer ℤ m).smeval (Polynomial.X + Polynomial.C c)).natDegree ≤ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [_root_.descPochhammer_succ_right, Polynomial.smeval_mul]
      have h1 : ((Polynomial.X - (m : Polynomial ℤ)).smeval
          (Polynomial.X + Polynomial.C c)).natDegree ≤ 1 := by
        simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
          pow_one, pow_zero, nsmul_one]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih h1)
  have hne : ((d.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hsmul : Polynomial.C ((d.factorial : ℕ) : ℝ) *
      Ring.choose (Polynomial.X + Polynomial.C c) d =
      (_root_.descPochhammer ℤ d).smeval (Polynomial.X + Polynomial.C c) := by
    rw [Polynomial.C_eq_natCast, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  rw [← Polynomial.natDegree_C_mul hne, hsmul]; exact hlin d

/-- For `1 ≤ s < n`, `panhandleEhrhartPoly r s n` has degree at most `n - 1`. -/
theorem panhandleEhrhartPoly_natDegree_le {r s n : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    (panhandleEhrhartPoly r s n).natDegree ≤ n - 1 := by
  rw [panhandleEhrhartPoly_def]; refine Polynomial.natDegree_mul_le.trans ?_
  have h1 := (Polynomial.natDegree_C_mul_le
    (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) _).trans
    (natDegree_ringChoose_X_add_C_le ((n - s : ℕ) : ℝ) (n - s))
  exact (Nat.add_le_add h1 (varphiPoly_natDegree_le r s n)).trans (by omega)

/-- Factored formula for the Ehrhart counting function of `Matroid.panhandle r s n` when
`1 ≤ r ≤ s < n`. -/
theorem panhandle_ehrhartCount_eq {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) (t : ℕ) :
    ((Matroid.panhandle r s n).ehrhartCount t : ℝ) =
      (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) *
        Ring.choose ((t : ℝ) + ((n - s : ℕ) : ℝ)) (n - s) * (varphiPoly r s n).eval (t : ℝ) := by
  classical
  rw [Matroid.ehrhartCount_panhandle_eq_card hr hrs hsn t]
  set H : Set (Fin n) := {i : Fin n | i.1 < s}
  have hs : H.ncard = s := Matroid.ncard_panhandleHead hsn.le
  have hset_eq :
      {z : Fin n → ℤ | (∀ i, 0 ≤ z i ∧ z i ≤ (t : ℤ)) ∧ (∑ i, z i = (t * r : ℤ)) ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.1), z i ≤ (t : ℤ))} =
      {z : Fin n → ℤ | (∀ i, 0 ≤ z i ∧ z i ≤ (t : ℤ)) ∧ (∑ i, z i = (t * r : ℤ)) ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ H), z i < ((t + 1 : ℕ) : ℤ))} := by
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ s ≤ i.1) =
        Finset.univ.filter (fun i : Fin n ↦ i ∉ H) := by ext i; simp [H]
    ext z; simp only [Set.mem_ofPred_eq, hfilt, Nat.cast_add, Nat.cast_one]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩⟩
  rw [hset_eq, ncard_latticeSlice_eq hr hrs hsn hs t (t + 1) le_rfl,
    sum_panhandle_eq_eval_varphiPoly hr hrs hsn t, Nat.cast_sub hsn.le]

/-- For `1 ≤ r ≤ s < n`, `panhandleEhrhartPoly r s n` is the Ehrhart polynomial of
`Matroid.panhandle r s n`. -/
theorem isEhrhartPoly_panhandle {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    (Matroid.panhandle r s n).IsEhrhartPoly (panhandleEhrhartPoly r s n) := by
  rw [Matroid.isEhrhartPoly_iff]
  intro t; rw [eval_panhandleEhrhartPoly, panhandle_ehrhartCount_eq hr hrs hsn t]

/-! ### 4. Ehrhart Polynomial Formula for Stressed-Hyperplane Relaxations -/

/-- Polynomial excess `(n - s) / (n - 1)! * binom(X - 1 + n - s, n - s) * psiPoly r s n` added to
the Ehrhart polynomial under relaxing a stressed hyperplane of size `s` in a rank-`r` matroid on
`Fin n`. -/
noncomputable def relaxExcessPoly (r s n : ℕ) : Polynomial ℝ :=
  Polynomial.C (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) *
    Ring.choose (Polynomial.X - 1 + Polynomial.C ((n - s : ℕ) : ℝ)) (n - s) * psiPoly r s n

/-- Definitional unfolding of `relaxExcessPoly`. -/
theorem relaxExcessPoly_def (r s n : ℕ) :
    relaxExcessPoly r s n =
      Polynomial.C (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) *
        Ring.choose (Polynomial.X - 1 + Polynomial.C ((n - s : ℕ) : ℝ)) (n - s) *
        psiPoly r s n := by rfl

/-- Evaluation of `relaxExcessPoly r s n` at `t : ℝ`. -/
theorem eval_relaxExcessPoly (r s n : ℕ) (t : ℝ) :
    (relaxExcessPoly r s n).eval t =
      (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) *
        Ring.choose (t - 1 + ((n - s : ℕ) : ℝ)) (n - s) * (psiPoly r s n).eval t := by
  rw [relaxExcessPoly_def]; change (Polynomial.evalRingHom t) _ = _
  simp only [map_mul, map_add, map_sub, map_one, Ring.map_choose, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X]

/-- For `1 ≤ s < n`, `relaxExcessPoly r s n` has degree at most `n - 1`. -/
theorem relaxExcessPoly_natDegree_le {r s n : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    (relaxExcessPoly r s n).natDegree ≤ n - 1 := by
  rw [relaxExcessPoly_def]
  have harg : Polynomial.X - (1 : Polynomial ℝ) + Polynomial.C ((n - s : ℕ) : ℝ) =
      Polynomial.X + Polynomial.C (((n - s : ℕ) : ℝ) - 1) := by
    rw [← Polynomial.C_1, sub_eq_add_neg, ← Polynomial.C_neg, add_assoc, ← Polynomial.C_add]
    congr 2; ring
  rw [harg]; refine Polynomial.natDegree_mul_le.trans ?_
  have h1 := (Polynomial.natDegree_C_mul_le
    (((n - s : ℕ) : ℝ) / (((n - 1).factorial : ℕ) : ℝ)) _).trans
    (natDegree_ringChoose_X_add_C_le (((n - s : ℕ) : ℝ) - 1) (n - s))
  exact (Nat.add_le_add h1 (psiPoly_natDegree_le r s n)).trans (by omega)

private def rankIneqLatticeSet {n : ℕ} (N : Matroid (Fin n)) (t : ℕ) : Set (Fin n → ℤ) :=
  {z : Fin n → ℤ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i = (t * N.rank : ℤ)) ∧
    ∀ S : Finset (Fin n), ∑ i ∈ S, z i ≤ (t * N.rk (S : Set (Fin n)) : ℤ)}

private lemma rk_le_ncard_fin {n : ℕ} (N : Matroid (Fin n)) (S : Set (Fin n)) :
    N.rk S ≤ S.ncard := by
  obtain ⟨I, hI⟩ := N.exists_isBasis (S ∩ N.E) Set.inter_subset_right
  rw [← N.rk_inter_ground, hI.rk_eq_ncard]
  exact Set.ncard_le_ncard (hI.subset.trans Set.inter_subset_left) (Set.toFinite S)

private lemma coord_le_of_mem_rankIneqLatticeSet {n : ℕ} {N : Matroid (Fin n)} {t : ℕ}
    {z : Fin n → ℤ} (hz : z ∈ rankIneqLatticeSet N t) (i : Fin n) : z i ≤ (t : ℤ) := by
  have hi := hz.2.2 {i}; rw [Finset.sum_singleton, Finset.coe_singleton] at hi
  have := Nat.mul_le_mul_left t (Set.ncard_singleton i ▸ rk_le_ncard_fin N {i}); omega

private lemma finite_rankIneqLatticeSet {n : ℕ} (N : Matroid (Fin n)) (t : ℕ) :
    (rankIneqLatticeSet N t).Finite :=
  (Set.Finite.pi fun _ ↦ Set.finite_Icc 0 (t : ℤ)).subset fun _ hz i _ ↦
    ⟨hz.1 i, coord_le_of_mem_rankIneqLatticeSet hz i⟩

private lemma stressed_subset_indep_of_lt {n : ℕ} {M : Matroid (Fin n)} {H A : Set (Fin n)}
    (hH : M.IsStressedHyperplane H) (hcard : M.rank ≤ H.ncard) (hAH : A ⊆ H)
    (hlt : A.ncard < M.rank) : M.Indep A :=
  (hH.relaxSet_indep_iff.mp
    ((hH.relaxSet_indep_iff_of_le_ncard hcard).mpr (Or.inr ⟨hAH, hlt.le⟩))).resolve_right
    fun h ↦ hlt.ne h.2.2

private lemma stressed_subset_rk_of_ge {n : ℕ} {M : Matroid (Fin n)} {H A : Set (Fin n)}
    (hH : M.IsStressedHyperplane H) (hAH : A ⊆ H) (hge : M.rank ≤ A.ncard) :
    ∃ I ⊆ A, M.Indep I ∧ I.ncard = M.rank - 1 ∧ M.closure I = H ∧ M.rk A = M.rank - 1 := by
  have hrkH : M.rk H + 1 = M.rank :=
    (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2
  obtain ⟨C, hCA, hCenc⟩ := Set.exists_subset_encard_eq (s := A) (k := M.rank)
    (by rw [← (Set.toFinite A).cast_ncard_eq]; exact Nat.cast_le.mpr hge)
  have hCcard : C.ncard = M.rank := by
    rw [← (Set.toFinite C).cast_ncard_eq, Nat.cast_inj] at hCenc; exact hCenc
  obtain ⟨y, hyC⟩ : C.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hC : M.IsCircuit C := hH.isCircuit_of_subset (hCA.trans hAH) (Set.toFinite C) hCcard
  have hIind : M.Indep (C \ {y}) := hC.sdiff_singleton_indep hyC
  have hIcard_add : (C \ {y}).ncard + 1 = M.rank := by
    rw [← hCcard]; exact Set.ncard_sdiff_singleton_add_one hyC (Set.toFinite C)
  have hcl_sub : M.closure (C \ {y}) ⊆ H :=
    (M.closure_mono (Set.sdiff_subset.trans (hCA.trans hAH))).trans_eq
      hH.isHyperplane.isFlat.closure
  have hcl_eq : M.closure (C \ {y}) = H := by
    refine Set.Subset.antisymm hcl_sub fun w hwH ↦ ?_; by_contra hwnot
    have hins : M.Indep (insert w (C \ {y})) :=
      hIind.insert_indep_iff.mpr (Or.inl ⟨hH.subset_ground hwH, hwnot⟩)
    have hwI : w ∉ C \ {y} := fun hwI' ↦ hwnot (M.subset_closure _ hIind.subset_ground hwI')
    have hins_card : (insert w (C \ {y})).ncard = M.rank := by
      rw [Set.ncard_insert_of_notMem hwI (Set.toFinite _), hIcard_add]
    have := hins_card ▸ hins.rk_eq_ncard ▸
      M.rk_mono (Set.insert_subset hwH (Set.sdiff_subset.trans (hCA.trans hAH)))
    omega
  have hrkA : M.rk A = M.rank - 1 := by
    refine le_antisymm (by have := M.rk_mono hAH; omega) ?_
    rw [← (show (C \ {y}).ncard = M.rank - 1 by omega), ← hIind.rk_eq_ncard]
    exact M.rk_mono (Set.sdiff_subset.trans hCA)
  exact ⟨C \ {y}, Set.sdiff_subset.trans hCA, hIind, by omega, hcl_eq, hrkA⟩

private lemma rankIneqLatticeSet_subset_relaxSet {n : ℕ} {M : Matroid (Fin n)} {H : Set (Fin n)}
    (hE : M.E = Set.univ) (hH : M.IsStressedHyperplane H) (hcard : M.rank ≤ H.ncard) (t : ℕ) :
    rankIneqLatticeSet M t ⊆ rankIneqLatticeSet (M.relaxSet H) t := by
  rintro z ⟨hnonneg, hsum, hrk⟩
  refine ⟨hnonneg, by rwa [hH.relaxSet_rank], fun S ↦ (hrk S).trans ?_⟩
  have hrk_le : M.rk (S : Set (Fin n)) ≤ (M.relaxSet H).rk (S : Set (Fin n)) := by
    rw [hH.relaxSet_rk_eq hcard (hE ▸ Set.subset_univ _)]
    split_ifs; · exact le_min (rk_le_ncard_fin M _) (M.rk_le_rank _)
    · exact le_rfl
  exact_mod_cast Nat.mul_le_mul_left t hrk_le

private lemma rankIneqLatticeSet_relaxSet_sdiff_eq {r s n : ℕ} {M : Matroid (Fin n)}
    {H : Set (Fin n)} [DecidablePred (· ∈ H)] (hE : M.E = Set.univ) (hrk : M.rank = r)
    (hH : M.IsStressedHyperplane H) (hs : H.ncard = s) (hrs : r ≤ s) (t : ℕ) :
    rankIneqLatticeSet (M.relaxSet H) t \ rankIneqLatticeSet M t =
      {z : Fin n → ℤ | (∀ i, 0 ≤ z i ∧ z i ≤ (t : ℤ)) ∧ (∑ i, z i = (t * r : ℤ)) ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ H), z i < (t : ℤ))} := by
  have hrkH : M.rk H + 1 = M.rank :=
    (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2
  have hr : 1 ≤ r := by omega
  have hcard : M.rank ≤ H.ncard := by rw [hrk, hs]; exact hrs
  set Hfin : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i ∈ H)
  set Hcfin : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i ∉ H)
  have hsum_split : ∀ z : Fin n → ℤ, ∑ i ∈ Hfin, z i + ∑ i ∈ Hcfin, z i = ∑ i : Fin n, z i :=
    fun z ↦ Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i ∈ H) z
  ext z; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨hz', hznot⟩
    have hbounds : ∀ i, 0 ≤ z i ∧ z i ≤ (t : ℤ) :=
      fun i ↦ ⟨hz'.1 i, coord_le_of_mem_rankIneqLatticeSet hz' i⟩
    have htot : ∑ i, z i = (t * r : ℤ) := by have h := hz'.2.1; rwa [hH.relaxSet_rank, hrk] at h
    refine ⟨hbounds, htot, ?_⟩
    obtain ⟨S, hSlt⟩ : ∃ S : Finset (Fin n), (t * M.rk (S : Set (Fin n)) : ℤ) < ∑ i ∈ S, z i := by
      by_contra! hall; exact hznot ⟨hz'.1, by rw [hrk]; exact htot, hall⟩
    have hrk_lt : (t * M.rk (S : Set (Fin n)) : ℤ) <
        (t * (M.relaxSet H).rk (S : Set (Fin n)) : ℤ) := hSlt.trans_le (hz'.2.2 S)
    have hSH : (S : Set (Fin n)) ⊆ H := by
      by_contra hnotSH; rw [hH.relaxSet_rk_eq hcard (hE ▸ Set.subset_univ _)] at hrk_lt
      split_ifs at hrk_lt; exact lt_irrefl _ hrk_lt
    have hSge : M.rank ≤ (S : Set (Fin n)).ncard := by
      by_contra! hlt_rk; have hind := stressed_subset_indep_of_lt hH hcard hSH hlt_rk
      rw [hH.relaxSet_rk_eq hcard (hE ▸ Set.subset_univ _)] at hrk_lt; split_ifs at hrk_lt
      rw [min_eq_left hlt_rk.le, hind.rk_eq_ncard] at hrk_lt; exact lt_irrefl _ hrk_lt
    obtain ⟨_, _, _, _, _, hrkS⟩ := stressed_subset_rk_of_ge hH hSH hSge
    rw [hrkS, hrk, Nat.cast_sub hr, Nat.cast_one] at hSlt
    have hSH_sum : ∑ i ∈ S, z i ≤ ∑ i ∈ Hfin, z i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSH hi⟩) fun i _ _ ↦ (hbounds i).1
    linarith [hsum_split z]
  · rintro ⟨hbounds, htot, htail⟩
    refine ⟨⟨fun i ↦ (hbounds i).1, by rw [hH.relaxSet_rank, hrk]; exact htot, fun S ↦ ?_⟩,
      fun hzM ↦ ?_⟩
    · rw [hH.relaxSet_rk_eq hcard (hE ▸ Set.subset_univ _)]
      split_ifs with hSH
      · rw [hrk]; rcases le_total (S : Set (Fin n)).ncard r with hle | hge
        · rw [min_eq_left hle]
          simpa [Set.ncard_coe_finset, mul_comm] using
            Finset.sum_le_sum (s := S) fun i _ ↦ (hbounds i).2
        · rw [min_eq_right hge, ← htot]
          exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hbounds i).1
      · obtain ⟨x, hxS, hxH⟩ := Set.not_subset.mp hSH
        set A : Set (Fin n) := (S : Set (Fin n)) ∩ H
        rcases lt_or_ge A.ncard M.rank with hAlt | hAge
        · have hAind : M.Indep A :=
            stressed_subset_indep_of_lt hH hcard Set.inter_subset_right hAlt
          have hclA : M.closure A ⊆ H :=
            (M.closure_mono (Set.inter_subset_right : A ⊆ H)).trans_eq
              hH.isHyperplane.isFlat.closure
          have hins : M.Indep (insert x A) :=
            hAind.insert_indep_iff.mpr (Or.inl ⟨hE ▸ Set.mem_univ x, fun hm ↦ hxH (hclA hm)⟩)
          have hrk_ge : A.ncard + 1 ≤ M.rk (S : Set (Fin n)) := by
            have hxA : x ∉ A := fun hm ↦ hxH hm.2
            rw [← Set.ncard_insert_of_notMem hxA (Set.toFinite A), ← hins.rk_eq_ncard]
            exact M.rk_mono (Set.insert_subset hxS Set.inter_subset_left)
          rw [← Finset.sum_filter_add_sum_filter_not S (fun i : Fin n ↦ i ∈ H)]
          have hAeq : ((S.filter fun i : Fin n ↦ i ∈ H : Finset (Fin n)) : Set (Fin n)) = A := by
            ext i; simp [A]
          have hhead : ∑ i ∈ S.filter (fun i : Fin n ↦ i ∈ H), z i ≤ (t * A.ncard : ℤ) := by
            simpa [← Set.ncard_coe_finset, hAeq, mul_comm] using
              Finset.sum_le_sum (s := S.filter (fun i : Fin n ↦ i ∈ H)) fun i _ ↦ (hbounds i).2
          have htailS : ∑ i ∈ S.filter (fun i : Fin n ↦ i ∉ H), z i < (t : ℤ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg
              (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩)
              fun i _ _ ↦ (hbounds i).1).trans_lt htail
          have hmul_le : (t * (A.ncard + 1) : ℤ) ≤ (t * M.rk (S : Set (Fin n)) : ℤ) := by
            exact_mod_cast Nat.mul_le_mul_left t hrk_ge
          linarith
        · obtain ⟨I, hIA, hIind, hIcard, hclI, _⟩ :=
            stressed_subset_rk_of_ge hH Set.inter_subset_right hAge
          have hins : M.Indep (insert x I) :=
            hIind.insert_indep_iff.mpr (Or.inl ⟨hE ▸ Set.mem_univ x, hclI ▸ hxH⟩)
          have hrkS : M.rk (S : Set (Fin n)) = r := by
            refine le_antisymm (hrk ▸ M.rk_le_rank _) ?_
            have hcard_ins : (insert x I).ncard = r := by
              rw [Set.ncard_insert_of_notMem (fun hm ↦ hxH (hIA hm).2) (Set.toFinite I), hIcard,
                hrk]; omega
            rw [← hcard_ins, ← hins.rk_eq_ncard]
            exact M.rk_mono (Set.insert_subset hxS (hIA.trans Set.inter_subset_left))
          rw [hrkS, ← htot]; exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hbounds i).1
    · have hH_ineq := hzM.2.2 Hfin
      have hHcoe : (Hfin : Set (Fin n)) = H := by ext i; simp [Hfin]
      rw [hHcoe, show M.rk H = r - 1 by omega, Nat.cast_sub hr, Nat.cast_one] at hH_ineq
      linarith [hsum_split z]

/-- Ehrhart counting formula for relaxing a stressed hyperplane `H` of cardinality `s ≥ r` in a
rank-`r` matroid `M` with ground set `Set.univ : Set (Fin n)`. -/
theorem relaxSet_ehrhartCount_eq {r s n : ℕ} {M : Matroid (Fin n)} {H : Set (Fin n)}
    (hE : M.E = Set.univ) (hrk : M.rank = r) (hH : M.IsStressedHyperplane H)
    (hs : H.ncard = s) (hrs : r ≤ s) (t : ℕ) :
    ((M.relaxSet H).ehrhartCount t : ℝ) =
      (M.ehrhartCount t : ℝ) + (relaxExcessPoly r s n).eval (t : ℝ) := by
  classical
  have hrkH : M.rk H + 1 = M.rank :=
    (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH.isHyperplane).2
  have hr : 1 ≤ r := by omega
  have hsn : s < n := by
    have hlt := Set.ncard_lt_ncard (hE ▸ hH.ssubset_ground) (Set.toFinite Set.univ)
    rwa [hs, Set.ncard_univ, Nat.card_fin] at hlt
  have hsub := rankIneqLatticeSet_subset_relaxSet hE hH (by rw [hrk, hs]; exact hrs) t
  have hfin' := finite_rankIneqLatticeSet (M.relaxSet H) t
  have hncard : (M.relaxSet H).ehrhartCount t = M.ehrhartCount t +
      (rankIneqLatticeSet (M.relaxSet H) t \ rankIneqLatticeSet M t).ncard := by
    rw [Matroid.ehrhartCount_eq_card_rankIneq, Matroid.ehrhartCount_eq_card_rankIneq]
    change (rankIneqLatticeSet (M.relaxSet H) t).ncard = (rankIneqLatticeSet M t).ncard + _
    conv_lhs => rw [(Set.union_sdiff_cancel hsub).symm]
    exact Set.ncard_union_eq disjoint_sdiff_self_right (hfin'.subset hsub) hfin'.sdiff
  rw [hncard, Nat.cast_add, rankIneqLatticeSet_relaxSet_sdiff_eq hE hrk hH hs hrs t,
    ncard_latticeSlice_eq hr hrs hsn hs t t (Nat.le_succ t),
    sum_excess_eq_eval_psiPoly hr hrs hsn t, eval_relaxExcessPoly, Nat.cast_sub hsn.le]

/-- Polynomial-level stressed-hyperplane relaxation formula: if `p` is the Ehrhart polynomial of a
rank-`r` matroid `M` on `Fin n` (`M.E = Set.univ`) and `H` is a stressed hyperplane of size
`s ≥ r`, then `p + relaxExcessPoly r s n` is the Ehrhart polynomial of `M.relaxSet H`. -/
theorem isEhrhartPoly_relaxSet {r s n : ℕ} {M : Matroid (Fin n)} {H : Set (Fin n)}
    {p : Polynomial ℝ} (hE : M.E = Set.univ) (hrk : M.rank = r)
    (hH : M.IsStressedHyperplane H) (hs : H.ncard = s) (hrs : r ≤ s) (hp : M.IsEhrhartPoly p) :
    (M.relaxSet H).IsEhrhartPoly (p + relaxExcessPoly r s n) := by
  rw [Matroid.isEhrhartPoly_iff] at hp ⊢
  intro t; rw [Polynomial.eval_add, hp t, relaxSet_ehrhartCount_eq hE hrk hH hs hrs t]

/-! ### 5. Direct-Sum and Hypersimplex-Product Ehrhart Difference Identities -/

private noncomputable def isoUnifOnOfNcardEq {α : Type*} [Finite α] {E : Set α} {m : ℕ}
    (hm : E.ncard = m) (k : ℕ) : (Matroid.unifOn E k).Iso (Matroid.unif k m) := by
  classical
  let _ : Fintype E := (Set.toFinite E).fintype
  have hcard : Fintype.card E = m := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hm]
  let e₁ : (Matroid.unifOn E k).E ≃ E :=
    ⟨fun x ↦ ⟨x.1, by simpa [Matroid.unifOn_ground] using x.2⟩,
     fun x ↦ ⟨x.1, by simp [Matroid.unifOn_ground]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : Fin m ≃ (Matroid.unif k m).E :=
    ⟨fun j ↦ ⟨j, by simp [Matroid.unif_ground]⟩, fun y ↦ y.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let f : (Matroid.unifOn E k).E ≃ (Matroid.unif k m).E :=
    e₁.trans ((Fintype.equivFinOfCardEq hcard).trans e₂)
  refine Matroid.Iso.ofForallIndep f fun I ↦ ?_
  have hsubE : ((↑) '' I : Set α) ⊆ E := by rintro _ ⟨x, _, rfl⟩; exact (e₁ x).2
  rw [Matroid.unifOn_indep_iff, and_iff_right hsubE, Matroid.unif_indep_iff,
    Subtype.val_injective.encard_image, Subtype.val_injective.encard_image,
    f.injective.encard_image]

private lemma disjointSum_panhandleHead_ground (r s n : ℕ) :
    ((Matroid.unifOn {i : Fin n | i.1 < s} (r - 1)).disjointSum
      (Matroid.unifOn {i : Fin n | i.1 < s}ᶜ 1) disjoint_compl_right).E = Set.univ := by
  let H : Set (Fin n) := {i : Fin n | i.1 < s}
  have hdj : Disjoint (Matroid.unifOn H (r - 1)).E (Matroid.unifOn Hᶜ 1).E := by
    rw [Matroid.unifOn_ground, Matroid.unifOn_ground]; exact disjoint_compl_right
  change ((Matroid.unifOn H (r - 1)).disjointSum (Matroid.unifOn Hᶜ 1) hdj).E = Set.univ
  rw [Matroid.disjointSum_ground_eq, Matroid.unifOn_ground, Matroid.unifOn_ground,
    Set.union_compl_self]

/-- For `1 ≤ r ≤ s < n`, the difference between the Ehrhart counts of `Matroid.panhandle r s n`
and `(unifOn H_s (r - 1)).disjointSum (unifOn H_sᶜ 1)` equals `(relaxExcessPoly r s n).eval t`. -/
theorem panhandle_ehrhartCount_sub_disjointSum_eq {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hsn : s < n) (t : ℕ) :
    ((Matroid.panhandle r s n).ehrhartCount t : ℝ) -
      ((((Matroid.unifOn {i : Fin n | i.1 < s} (r - 1)).disjointSum
        (Matroid.unifOn {i : Fin n | i.1 < s}ᶜ 1) disjoint_compl_right).ehrhartCount t : ℕ) :
          ℝ) = (relaxExcessPoly r s n).eval (t : ℝ) := by
  rw [Matroid.panhandle_eq_relaxSet_disjointSum hr hrs hsn,
    relaxSet_ehrhartCount_eq (disjointSum_panhandleHead_ground r s n)
      (Matroid.rank_disjointSum_unifOn hr hrs hsn)
      (Matroid.isStressedHyperplane_disjointSum_unifOn hr hrs hsn)
      (Matroid.ncard_panhandleHead hsn.le) hrs t, add_sub_cancel_left]

/-- Across the panhandle head `H_s = {i : Fin n | i.1 < s}`, the Ehrhart counting function of
`(unifOn H_s (r - 1)).disjointSum (unifOn H_sᶜ 1)` factors as the product of the Ehrhart counts of
`Matroid.unif (r - 1) s` and `Matroid.unif 1 (n - s)`. -/
theorem disjointSum_unifOn_ehrhartCount_eq_mul {r s n : ℕ} (hsn : s ≤ n) (t : ℕ) :
    ((Matroid.unifOn {i : Fin n | i.1 < s} (r - 1)).disjointSum
        (Matroid.unifOn {i : Fin n | i.1 < s}ᶜ 1) disjoint_compl_right).ehrhartCount t =
      (Matroid.unif (r - 1) s).ehrhartCount t * (Matroid.unif 1 (n - s)).ehrhartCount t := by
  let H : Set (Fin n) := {i : Fin n | i.1 < s}
  let M₀ : Matroid (Fin n) :=
    (Matroid.unifOn H (r - 1)).disjointSum (Matroid.unifOn Hᶜ 1) disjoint_compl_right
  have hsep : M₀.IsSeparator H := by
    simpa [Matroid.unifOn_ground] using Matroid.disjointSum_isSeparator_left
      (Matroid.unifOn H (r - 1)) (Matroid.unifOn Hᶜ 1) disjoint_compl_right
  have hL : M₀.restrict H = Matroid.unifOn H (r - 1) := by
    simpa [Matroid.unifOn_ground] using Matroid.disjointSum_restrict_left
      (Matroid.unifOn H (r - 1)) (Matroid.unifOn Hᶜ 1) disjoint_compl_right
  have hR : M₀.restrict (M₀.E \ H) = Matroid.unifOn Hᶜ 1 := by
    have hE₀ : M₀.E = Set.univ := disjointSum_panhandleHead_ground r s n
    rw [show M₀.E \ H = Hᶜ by rw [hE₀, Set.compl_eq_univ_sdiff]]
    simpa [Matroid.unifOn_ground] using Matroid.disjointSum_restrict_right
      (Matroid.unifOn H (r - 1)) (Matroid.unifOn Hᶜ 1) disjoint_compl_right
  have hs : H.ncard = s := Matroid.ncard_panhandleHead hsn
  have hsc : Hᶜ.ncard = n - s := by
    have hsum : H.ncard + Hᶜ.ncard = (Set.univ : Set (Fin n)).ncard := by
      rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite H) (Set.toFinite Hᶜ),
        Set.union_compl_self]
    rw [Set.ncard_univ, Nat.card_fin, hs] at hsum; omega
  rw [Matroid.ehrhartCount_of_isSeparator hsep t, hL, hR,
    (isoUnifOnOfNcardEq hs (r - 1)).ehrhartCount_eq t,
    (isoUnifOnOfNcardEq hsc 1).ehrhartCount_eq t]

/-- Identification of the Ehrhart count of `(unifOn H_s (r - 1)).disjointSum (unifOn H_sᶜ 1)` with
that of the Cartesian product polytope `Δ(r - 1, Fin s) × Δ(1, Fin (n - s))`. -/
theorem disjointSum_unifOn_ehrhartCount_eq_prod_hypersimplex {r s n : ℕ} (hrs : r ≤ s)
    (hsn : s < n) (t : ℕ) :
    ((Matroid.unifOn {i : Fin n | i.1 < s} (r - 1)).disjointSum
        (Matroid.unifOn {i : Fin n | i.1 < s}ᶜ 1) disjoint_compl_right).ehrhartCount t =
      LatticePolytope.ehrCount (LatticePolytope.prodPolytope
        (Matroid.hypersimplex (Fin s) (r - 1)) (Matroid.hypersimplex (Fin (n - s)) 1)) t := by
  have hb₁ : Bornology.IsBounded (Matroid.hypersimplex (Fin s) (r - 1)) :=
    Matroid.basePolytope_unif_eq_hypersimplex (r := r - 1) (n := s) (by omega) ▸
      Matroid.isBounded_basePolytope _
  have hb₂ : Bornology.IsBounded (Matroid.hypersimplex (Fin (n - s)) 1) :=
    Matroid.basePolytope_unif_eq_hypersimplex (r := 1) (n := n - s) (by omega) ▸
      Matroid.isBounded_basePolytope _
  rw [disjointSum_unifOn_ehrhartCount_eq_mul hsn.le t, Matroid.ehrhartCount_eq_ehrCount,
    Matroid.ehrhartCount_eq_ehrCount, Matroid.basePolytope_unif_eq_hypersimplex (by omega),
    Matroid.basePolytope_unif_eq_hypersimplex (by omega),
    LatticePolytope.ehrCount_prodPolytope hb₁ hb₂ t]

/-- For `1 ≤ r ≤ s < n`, subtracting the Ehrhart count of `Δ(r - 1, Fin s) × Δ(1, Fin (n - s))`
from that of `Matroid.panhandle r s n` equals `(relaxExcessPoly r s n).eval t`. -/
theorem panhandle_ehrhartCount_sub_prod_hypersimplex_eq {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hsn : s < n) (t : ℕ) :
    ((Matroid.panhandle r s n).ehrhartCount t : ℝ) -
      (LatticePolytope.ehrCount (LatticePolytope.prodPolytope
        (Matroid.hypersimplex (Fin s) (r - 1)) (Matroid.hypersimplex (Fin (n - s)) 1)) t : ℝ) =
      (relaxExcessPoly r s n).eval (t : ℝ) := by
  rw [← disjointSum_unifOn_ehrhartCount_eq_prod_hypersimplex hrs hsn t]
  exact panhandle_ehrhartCount_sub_disjointSum_eq hr hrs hsn t

/-- Exact polynomial identity equating `panhandleEhrhartPoly r s n - p₁ * p₂` to
`relaxExcessPoly r s n` whenever `p₁` and `p₂` are the Ehrhart polynomials of
`Matroid.unif (r - 1) s` and `Matroid.unif 1 (n - s)`. -/
theorem panhandleEhrhartPoly_sub_eq_relaxExcessPoly {r s n : ℕ} {p₁ p₂ : Polynomial ℝ}
    (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (hp₁ : (Matroid.unif (r - 1) s).IsEhrhartPoly p₁)
    (hp₂ : (Matroid.unif 1 (n - s)).IsEhrhartPoly p₂) :
    panhandleEhrhartPoly r s n - p₁ * p₂ = relaxExcessPoly r s n := by
  have hpM₀ :
      ((Matroid.unifOn {i : Fin n | i.1 < s} (r - 1)).disjointSum
        (Matroid.unifOn {i : Fin n | i.1 < s}ᶜ 1) disjoint_compl_right).IsEhrhartPoly
        (p₁ * p₂) := by
    rw [Matroid.isEhrhartPoly_iff] at hp₁ hp₂ ⊢
    intro t; rw [Polynomial.eval_mul, hp₁ t, hp₂ t, ← Nat.cast_mul,
      ← disjointSum_unifOn_ehrhartCount_eq_mul hsn.le t]
  have hpRel : (Matroid.panhandle r s n).IsEhrhartPoly (p₁ * p₂ + relaxExcessPoly r s n) := by
    rw [Matroid.panhandle_eq_relaxSet_disjointSum hr hrs hsn]
    exact isEhrhartPoly_relaxSet (disjointSum_panhandleHead_ground r s n)
      (Matroid.rank_disjointSum_unifOn hr hrs hsn)
      (Matroid.isStressedHyperplane_disjointSum_unifOn hr hrs hsn)
      (Matroid.ncard_panhandleHead hsn.le) hrs hpM₀
  rw [(isEhrhartPoly_panhandle hr hrs hsn).unique hpRel, add_sub_cancel_left]

end Papers.arxiv_2311_01640
