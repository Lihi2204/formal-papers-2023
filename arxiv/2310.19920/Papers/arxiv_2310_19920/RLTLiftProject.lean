module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Rajabalizadeh, Danial Davarnia,
   "Solving a Class of Cut-Generating Linear Programs via Machine Learning", arXiv:2310.19920,
   https://arxiv.org/abs/2310.19920v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19920.ConsistencyDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LP-Consistency Hierarchy and Rank-`r` RLT Lift-and-Project Theory

Formalization under standard Lean axioms of the LP-consistency and partial LP-consistency hierarchy,
together with the rank-`r` reformulation-linearization technique (RLT) multilinearization, Möbius
sum identities, Sherali–Adams disjunctive binary extension, and implied lifted-variable
nonnegativity for Atefeh Rajabalizadeh and Danial Davarnia, *Solving a Class of Cut-Generating
Linear Programs via Machine Learning* (`arXiv:2310.19920`, INFORMS Journal on Computing, 2023).

## Main declarations

- **LP-Consistency & Partial LP-Consistency Hierarchy**:
  `IsLPConsistent.hasPartialLPConsistency`, `HasPartialLPConsistency.mono_rank`,
  `isLPConsistent_of_forall_rank_one`.
- **Rank-`r` RLT Multilinearization & Lift-and-Project**:
  `mem_rltLinearSet_iff_forall_row`, `mem_rltProjSet_of_mem_zeroOneSolSet`,
  `sum_rltFactor_filter_subset`, `sum_rltVarFactor_filter_subset`, `sum_rltFactor_powerset`,
  `sum_rltVarFactor_powerset`, `rltVarFactor_of_mem`, `rltVarFactor_of_mem_sdiff`,
  `exists_binary_extension_of_mem_rltProjSet`, `nonneg_of_mem_rltLinearSet`.

## Source correspondence

- `CGLP.tex` lines 611--623 (Definitions 1--2):
  `IsLPConsistent.hasPartialLPConsistency`, `HasPartialLPConsistency.mono_rank`,
  `isLPConsistent_of_forall_rank_one`.
- `CGLP.tex` lines 628--639 and 701--703 (`\label{alg:partialLP-consistency}` and RLT bounds):
  `mem_rltLinearSet_iff_forall_row`, `mem_rltProjSet_of_mem_zeroOneSolSet`,
  `exists_binary_extension_of_mem_rltProjSet`, `nonneg_of_mem_rltLinearSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_19920

open Matrix Optimization

/-! ### Part 1: LP-Consistency and Partial LP-Consistency Hierarchy -/

section Hierarchy

/-- Full LP-consistency of `A α ≤ b` implies partial LP-consistency of every valid rank `r`
(`0 < r ≤ n - |I|`) over any subset `I`. -/
theorem IsLPConsistent.hasPartialLPConsistency {m : Type*} {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    (hr0 : 0 < r) (hr : r ≤ n - I.card) (hLP : IsLPConsistent A b) :
    HasPartialLPConsistency A b I r := by
  rw [isLPConsistent_def] at hLP
  rw [hasPartialLPConsistency_def]
  refine ⟨hr0, hr, fun vI hvI hne J _ _ ↦ ?_⟩
  obtain ⟨α, hαS, hαI⟩ := hLP I vI hvI hne
  refine ⟨fun j ↦ α j.1, ?_, α, ⟨zeroOneSolSet_subset_lpRelaxSet A b hαS, hαI⟩,
    mem_partialAssignSlice_iff.mpr fun _ ↦ rfl⟩
  rw [isBinaryAssign_iff]
  exact fun j ↦ isBinaryVec_iff.mp (mem_zeroOneSolSet_iff.mp hαS).2 j.1

/-- Partial LP-consistency over `I` is monotone downward in the rank: rank `r'` implies rank `r`
whenever `0 < r ≤ r'`. -/
theorem HasPartialLPConsistency.mono_rank {m : Type*} {n r r' : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    (hr0 : 0 < r) (hrr' : r ≤ r') (h : HasPartialLPConsistency A b I r') :
    HasPartialLPConsistency A b I r := by
  rw [hasPartialLPConsistency_def] at h ⊢
  refine ⟨hr0, hrr'.trans h.2.1, fun vI hvI hne J hJI hJcard ↦ ?_⟩
  have hIU : I.card + r ≤ n := by
    have hle := Finset.card_le_univ (I ∪ J)
    rw [Finset.card_union_of_disjoint hJI.symm, hJcard, Fintype.card_fin] at hle
    exact hle
  have hscard : r' - r ≤ (Finset.univ \ (I ∪ J)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_union_of_disjoint hJI.symm, hJcard, Finset.card_univ, Fintype.card_fin]
    have hr' := h.2.1
    omega
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hscard
  have hJK : Disjoint J K := Finset.disjoint_left.mpr fun x hxJ hxK ↦
    (Finset.mem_sdiff.mp (hKsub hxK)).2 (Finset.mem_union_right I hxJ)
  have hKI : Disjoint K I := Finset.disjoint_left.mpr fun x hxK hxI ↦
    (Finset.mem_sdiff.mp (hKsub hxK)).2 (Finset.mem_union_left J hxI)
  have hJ'card : (J ∪ K).card = r' := by
    rw [Finset.card_union_of_disjoint hJK, hJcard, hKcard]
    omega
  obtain ⟨vJ', hvJ', α, ⟨hαLP, hαI⟩, hαJ'⟩ :=
    h.2.2 vI hvI hne (J ∪ K) (Finset.disjoint_union_left.mpr ⟨hJI, hKI⟩) hJ'card
  refine ⟨fun j ↦ vJ' ⟨j.1, Finset.mem_union_left K j.2⟩,
    isBinaryAssign_iff.mpr fun j ↦ isBinaryAssign_iff.mp hvJ' _,
    α, ⟨hαLP, hαI⟩, mem_partialAssignSlice_iff.mpr fun j ↦
      mem_partialAssignSlice_iff.mp hαJ' ⟨j.1, Finset.mem_union_left K j.2⟩⟩

private lemma exists_zeroOne_ext_of_rank_one {m : Type*} {n : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ}
    (h1 : ∀ I : Finset (Fin n), I.card < n → HasPartialLPConsistency A b I 1) :
    ∀ (k : ℕ) (J : Finset (Fin n)) (v : J → ℝ), n - J.card = k → IsBinaryAssign v →
      (lpRelaxSet A b ∩ partialAssignSlice J v).Nonempty →
      (zeroOneSolSet A b ∩ partialAssignSlice J v).Nonempty
  | 0, J, v, hk, hv, ⟨α, hαLP, hαJ⟩ => by
      have hcard : J.card = n := by
        have hle : J.card ≤ n := by simpa using Finset.card_le_univ J
        omega
      have hJ : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hcard)
      refine ⟨α, mem_zeroOneSolSet_iff.mpr ⟨(mem_lpRelaxSet_iff.mp hαLP).1, ?_⟩, hαJ⟩
      rw [isBinaryVec_iff]
      intro i
      have hi : i ∈ J := hJ ▸ Finset.mem_univ i
      rw [mem_partialAssignSlice_iff.mp hαJ ⟨i, hi⟩]
      exact isBinaryAssign_iff.mp hv ⟨i, hi⟩
  | k + 1, J, v, hk, hv, hne => by
      have hlt : J.card < n := by omega
      have hsdiff : (Finset.univ \ J).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ J),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j₀, hj₀s⟩ := hsdiff
      have hj₀ : j₀ ∉ J := (Finset.mem_sdiff.mp hj₀s).2
      have hJ1 := h1 J hlt
      rw [hasPartialLPConsistency_def] at hJ1
      obtain ⟨v₀, hv₀, α, ⟨hαLP, hαJ⟩, hα₀⟩ :=
        hJ1.2.2 v hv hne {j₀} (Finset.disjoint_singleton_left.mpr hj₀) (Finset.card_singleton j₀)
      let J' : Finset (Fin n) := insert j₀ J
      let v' : J' → ℝ := fun j ↦ α j.1
      have hv' : IsBinaryAssign v' := by
        rw [isBinaryAssign_iff]
        rintro ⟨x, hx⟩
        rcases Finset.mem_insert.mp hx with rfl | hxJ
        · change IsBinary (α x)
          rw [mem_partialAssignSlice_iff.mp hα₀ ⟨x, Finset.mem_singleton_self x⟩]
          exact isBinaryAssign_iff.mp hv₀ _
        · change IsBinary (α x)
          rw [mem_partialAssignSlice_iff.mp hαJ ⟨x, hxJ⟩]
          exact isBinaryAssign_iff.mp hv ⟨x, hxJ⟩
      have hcard' : n - J'.card = k := by
        have hc : J'.card = J.card + 1 := Finset.card_insert_of_notMem hj₀
        omega
      obtain ⟨αStar, hαStarS, hαStarJ'⟩ := exists_zeroOne_ext_of_rank_one h1 k J' v' hcard' hv'
        ⟨α, hαLP, mem_partialAssignSlice_iff.mpr fun _ ↦ rfl⟩
      refine ⟨αStar, hαStarS, mem_partialAssignSlice_iff.mpr fun j ↦ ?_⟩
      have h1' := mem_partialAssignSlice_iff.mp hαStarJ' ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      exact h1'.trans (mem_partialAssignSlice_iff.mp hαJ j)

/-- Rank-1 partial LP-consistency over every proper subset `I` implies full LP-consistency. -/
theorem isLPConsistent_of_forall_rank_one {m : Type*} {n : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ}
    (h1 : ∀ I : Finset (Fin n), I.card < n → HasPartialLPConsistency A b I 1) :
    IsLPConsistent A b := by
  rw [isLPConsistent_def]
  intro J v hv hne
  exact exists_zeroOne_ext_of_rank_one h1 (n - J.card) J v rfl hv hne

end Hierarchy

/-! ### Part 2: RLT Multilinearization Identities and Lift-and-Project -/

section RLTIdentities

private lemma rltRowForm_congr {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ)
    (i₀ : m) {J J₁ : Finset (Fin n)} (hJ₁ : J₁ ⊆ J)
    {μ₁ μ₂ : Finset (Fin n) → ℝ} (hμ : ∀ S, S.card ≤ J.card + 1 → μ₁ S = μ₂ S) :
    rltRowForm A b i₀ J J₁ μ₁ = rltRowForm A b i₀ J J₁ μ₂ := by
  simp only [rltRowForm_def, rltVarFactor_def, rltFactor_def]
  have hsub : ∀ {T}, T ∈ (J \ J₁).powerset → (J₁ ∪ T).card ≤ J.card := fun hT ↦
    Finset.card_le_card (Finset.union_subset hJ₁
      ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset))
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg (A i₀ k * ·)
      (Finset.sum_congr rfl fun T hT ↦ congrArg _ (hμ _ ?_))
    exact (Finset.card_insert_le k _).trans (Nat.add_le_add_right (hsub hT) 1)
  · exact congrArg (b i₀ * ·) (Finset.sum_congr rfl fun T hT ↦
      congrArg _ (hμ _ ((hsub hT).trans (Nat.le_succ _))))

private lemma rltRowForm_add {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ)
    (i₀ : m) (J J₁ : Finset (Fin n)) (μ₁ μ₂ : Finset (Fin n) → ℝ) :
    rltRowForm A b i₀ J J₁ (fun S ↦ μ₁ S + μ₂ S) =
      rltRowForm A b i₀ J J₁ μ₁ + rltRowForm A b i₀ J J₁ μ₂ := by
  simp only [rltRowForm_def, rltVarFactor_def, rltFactor_def, mul_add, Finset.sum_add_distrib]
  ring

private lemma rltRowForm_smul {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ)
    (i₀ : m) (J J₁ : Finset (Fin n)) (c : ℝ) (μ : Finset (Fin n) → ℝ) :
    rltRowForm A b i₀ J J₁ (fun S ↦ c * μ S) = c * rltRowForm A b i₀ J J₁ μ := by
  simp only [rltRowForm_def, rltVarFactor_def, rltFactor_def]
  simp_rw [mul_left_comm ((-1 : ℝ) ^ _) c _, ← Finset.mul_sum, mul_left_comm _ c _,
    ← Finset.mul_sum]
  ring

private lemma rltRowForm_sum {m ι : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) (b : m → ℝ)
    (i₀ : m) (J J₁ : Finset (Fin n)) (s : Finset ι) (f : ι → Finset (Fin n) → ℝ) :
    rltRowForm A b i₀ J J₁ (fun S ↦ ∑ x ∈ s, f x S) =
      ∑ x ∈ s, rltRowForm A b i₀ J J₁ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, rltRowForm_def, rltVarFactor_def, rltFactor_def, mul_zero,
        Finset.sum_const_zero, sub_self]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [rltRowForm_add, ih]

private lemma rltMonomialEval_eq_basis_sum {n r : ℕ} (I : Finset (Fin n))
    (αI : I → ℝ) (αU : {k : Fin n // k ∉ I} → ℝ) (β : RLTProdIdx n r → ℝ)
    {S : Finset (Fin n)} (hS : S.card ≤ r + 1) :
    rltMonomialEval I αI αU β S =
      (if S = ∅ then 1 else 0) +
      (∑ i : I, αI i * (if S = {i.1} then 1 else 0)) +
      (∑ k : {k : Fin n // k ∉ I}, αU k * (if S = {k.1} then 1 else 0)) +
      (∑ K₀ : RLTProdIdx n r, β K₀ * (if S = K₀.1 then 1 else 0)) := by
  classical
  rcases eq_or_ne S.card 0 with h0 | h0
  · obtain rfl := Finset.card_eq_zero.mp h0
    have hK : ∀ K₀ : RLTProdIdx n r, ∅ ≠ K₀.1 := fun K₀ heq ↦ by
      have hc := K₀.2.1; rw [← heq] at hc; simp at hc
    simp [Ne.symm (Finset.singleton_ne_empty _), hK]
  · rcases eq_or_ne S.card 1 with h1 | h1
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1
      have hK : ∀ K₀ : RLTProdIdx n r, ({s} : Finset (Fin n)) ≠ K₀.1 := fun K₀ heq ↦ by
        have hc := K₀.2.1; rw [← heq, Finset.card_singleton] at hc; omega
      by_cases hs : s ∈ I
      · rw [rltMonomialEval_singleton_of_mem αI αU β hs]
        have hnotU : ∀ k : {k : Fin n // k ∉ I}, ({s} : Finset (Fin n)) ≠ {k.1} :=
          fun k heq ↦ k.2 (Finset.singleton_injective heq ▸ hs)
        have hI : ∀ i : I, (({s} : Finset (Fin n)) = {i.1}) ↔ i = ⟨s, hs⟩ := fun i ↦ by
          rw [Finset.singleton_inj, Subtype.ext_iff, eq_comm]
        simp [Finset.singleton_ne_empty, hK, hnotU, hI]
      · rw [rltMonomialEval_singleton_of_notMem αI αU β hs]
        have hnotI : ∀ i : I, ({s} : Finset (Fin n)) ≠ {i.1} :=
          fun i heq ↦ hs (Finset.singleton_injective heq ▸ i.2)
        have hU : ∀ k : {k : Fin n // k ∉ I},
            (({s} : Finset (Fin n)) = {k.1}) ↔ k = ⟨s, hs⟩ := fun k ↦ by
          rw [Finset.singleton_inj, Subtype.ext_iff, eq_comm]
        simp [Finset.singleton_ne_empty, hK, hnotI, hU]
    · let Kstar : RLTProdIdx n r := ⟨S, ⟨by omega, hS⟩⟩
      have hne0 : S ≠ ∅ := (Finset.card_ne_zero.mp h0).ne_empty
      have hne1 : ∀ x : Fin n, S ≠ {x} := fun x heq ↦ h1 (heq ▸ Finset.card_singleton x)
      have hK : ∀ K₀ : RLTProdIdx n r, (S = K₀.1) ↔ K₀ = Kstar := fun K₀ ↦ by
        rw [Subtype.ext_iff, eq_comm]
      rw [rltMonomialEval_of_two_le I αI αU β Kstar]
      simp [hne0, hne1, hK]

/-- Membership in `rltLinearSet` holds if and only if every linearized RLT row form is
nonpositive on `rltMonomialEval I αI αU β`. -/
theorem mem_rltLinearSet_iff_forall_row {m : Type*} {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    {αI : I → ℝ} {αU : {k : Fin n // k ∉ I} → ℝ} {β : RLTProdIdx n r → ℝ} :
    (αI, αU, β) ∈ rltLinearSet (r := r) A b I ↔
      ∀ row : RLTRowIdx m n r,
        rltRowForm A b row.1 row.2.1.1 row.2.2.1 (rltMonomialEval I αI αU β) ≤ 0 := by
  classical
  rw [mem_rltLinearSet_iff, Pi.le_def]
  refine forall_congr' fun row ↦ ?_
  have hcongr := rltRowForm_congr A b row.1 row.2.2.2
    (μ₁ := rltMonomialEval I αI αU β)
    (fun S hS ↦ rltMonomialEval_eq_basis_sum I αI αU β (row.2.1.2 ▸ hS))
  rw [hcongr, rltRowForm_add, rltRowForm_add, rltRowForm_add,
    rltRowForm_sum, rltRowForm_sum, rltRowForm_sum]
  simp only [rltRowForm_smul, Pi.add_apply, mulVec, dotProduct, rltMatI_apply,
    rltMatUnfixed_apply, rltMatBeta_apply, rltRhs_apply]
  simp_rw [mul_comm (rltRowForm A b row.1 row.2.1.1 row.2.2.1 _) _]
  constructor <;> intro h <;> linarith

private lemma sum_powerset_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (ha : a ∉ s) (f : Finset α → ℝ) :
    (∑ T ∈ (insert a s).powerset, f T) =
      (∑ T ∈ s.powerset, f T) + ∑ T ∈ s.powerset, f (insert a T) := by
  have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
    Finset.disjoint_left.mpr fun T hT himg ↦ by
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp himg
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))
  have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := fun U₁ hU₁ U₂ hU₂ heq ↦ by
    have ha₁ : a ∉ U₁ := fun h ↦ ha (Finset.mem_powerset.mp hU₁ h)
    have ha₂ : a ∉ U₂ := fun h ↦ ha (Finset.mem_powerset.mp hU₂ h)
    simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congrArg (Finset.erase · a) heq
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]

private lemma sum_powerset_neg_one_mul_prod {n : ℕ} (s : Finset (Fin n)) (α : Fin n → ℝ) :
    (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ j ∈ T, α j) = ∏ j ∈ s, (1 - α j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [sum_powerset_insert ha, Finset.prod_insert ha, ← ih]
      have hstep : (∑ T ∈ s.powerset, (-1 : ℝ) ^ (insert a T).card * ∏ j ∈ insert a T, α j) =
          -α a * ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ j ∈ T, α j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, Finset.prod_insert haT, pow_succ]
        ring
      rw [hstep]
      ring

private lemma rltFactor_prod_binary {n : ℕ} (J J₁ : Finset (Fin n)) (α : Fin n → ℝ) :
    rltFactor J J₁ (fun S ↦ ∏ k ∈ S, α k) =
      (∏ j ∈ J₁, α j) * ∏ j ∈ J \ J₁, (1 - α j) := by
  rw [rltFactor_def, ← sum_powerset_neg_one_mul_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.prod_union (Disjoint.mono_right (Finset.mem_powerset.mp hT) disjoint_sdiff_self_right)]
  ring

private lemma prod_insert_of_isBinaryVec {n : ℕ} {α : Fin n → ℝ} (hα : IsBinaryVec α)
    (k : Fin n) (S : Finset (Fin n)) :
    (∏ s ∈ insert k S, α s) = α k * ∏ s ∈ S, α s := by
  by_cases hk : k ∈ S
  · rw [Finset.insert_eq_of_mem hk]
    conv_rhs => rw [← Finset.insert_erase hk, Finset.prod_insert (Finset.notMem_erase k S)]
    rw [← mul_assoc, (isBinaryVec_iff.mp hα k).mul_self,
      ← Finset.prod_insert (Finset.notMem_erase k S), Finset.insert_erase hk]
  · exact Finset.prod_insert hk

/-- Every feasible 0--1 vector `α ∈ zeroOneSolSet A b` projects into `rltProjSet A b I` for any
subset `I` and rank `r`. -/
theorem mem_rltProjSet_of_mem_zeroOneSolSet {m : Type*} {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    {α : Fin n → ℝ} (hα : α ∈ zeroOneSolSet A b) :
    (fun i : I ↦ α i.1) ∈ rltProjSet (r := r) A b I := by
  obtain ⟨hA, hbin⟩ := mem_zeroOneSolSet_iff.mp hα
  rw [mem_rltProjSet_iff]
  refine ⟨fun k ↦ α k.1, fun K ↦ ∏ k ∈ K.1, α k, ?_⟩
  rw [mem_rltLinearSet_iff_forall_row]
  intro row
  have hμ : ∀ S : Finset (Fin n), S.card ≤ row.2.1.1.card + 1 →
      rltMonomialEval (r := r) I (fun i : I ↦ α i.1) (fun k ↦ α k.1)
        (fun K ↦ ∏ k ∈ K.1, α k) S = ∏ k ∈ S, α k := by
    intro S hS
    rw [row.2.1.2] at hS
    rcases eq_or_ne S.card 0 with h0 | h0
    · obtain rfl := Finset.card_eq_zero.mp h0; simp
    · rcases eq_or_ne S.card 1 with h1 | h1
      · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
        by_cases hk : k ∈ I
        · rw [rltMonomialEval_singleton_of_mem (r := r) _ _ _ hk, Finset.prod_singleton]
        · rw [rltMonomialEval_singleton_of_notMem (r := r) _ _ _ hk, Finset.prod_singleton]
      · exact rltMonomialEval_of_two_le I _ _ _ ⟨S, ⟨by omega, hS⟩⟩
  rw [rltRowForm_congr A b row.1 row.2.2.2 hμ, rltRowForm_def]
  have hvar : ∀ k : Fin n,
      rltVarFactor k row.2.1.1 row.2.2.1 (fun S ↦ ∏ s ∈ S, α s) =
        α k * rltFactor row.2.1.1 row.2.2.1 (fun S ↦ ∏ s ∈ S, α s) := fun k ↦ by
    rw [rltVarFactor_def, rltFactor_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [prod_insert_of_isBinaryVec hbin]; ring
  simp_rw [hvar, ← mul_assoc, ← Finset.sum_mul, ← sub_mul, rltFactor_prod_binary]
  have hunit := isUnitIntervalVec_iff.mp hbin.isUnitIntervalVec
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hA row.1))
    (mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hunit j).1)
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hunit j).2))

private lemma sum_powerset_neg_one_pow {n : ℕ} (S : Finset (Fin n)) :
    (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card) = if S = ∅ then 1 else 0 := by
  have h := sum_powerset_neg_one_mul_prod S (fun _ ↦ 1)
  simp only [Finset.prod_const_one, mul_one, sub_self] at h
  rw [h]
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [ite_eq_right hS]
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    exact Finset.prod_eq_zero hx rfl

/-- Sherali--Adams Möbius inversion identity for `rltFactor`: summing `rltFactor J J₁ μ` over all
`J₁ ⊆ J` containing `K'` (`K' ⊆ J`) recovers `μ K'`. -/
theorem sum_rltFactor_filter_subset {n : ℕ} {J K' : Finset (Fin n)} (hK' : K' ⊆ J)
    (μ : Finset (Fin n) → ℝ) :
    (∑ J₁ ∈ J.powerset with K' ⊆ J₁, rltFactor J J₁ μ) = μ K' := by
  simp_rw [rltFactor_def]
  rw [(Finset.sum_sigma (J.powerset.filter (K' ⊆ ·)) (fun J₁ ↦ (J \ J₁).powerset)
    (fun p ↦ (-1 : ℝ) ^ p.2.card * μ (p.1 ∪ p.2))).symm]
  have hbij : (∑ p ∈ (J.powerset.filter (K' ⊆ ·)).sigma (fun J₁ ↦ (J \ J₁).powerset),
      (-1 : ℝ) ^ p.2.card * μ (p.1 ∪ p.2)) =
      ∑ q ∈ (J.powerset.filter (K' ⊆ ·)).sigma (fun S ↦ (S \ K').powerset),
        (-1 : ℝ) ^ q.2.card * μ q.1 := by
    refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 ∪ p.2, p.2⟩) (fun q _ ↦ ⟨q.1 \ q.2, q.2⟩)
      ?hi ?hj ?hleft ?hright fun _ _ ↦ rfl
    · rintro ⟨J₁, T⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
      refine ⟨⟨Finset.union_subset hp.1.1 (hp.2.trans Finset.sdiff_subset),
        hp.1.2.trans Finset.subset_union_left⟩, fun x hx ↦ Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_right J₁ hx, fun hxK ↦ (Finset.mem_sdiff.mp (hp.2 hx)).2 (hp.1.2 hxK)⟩⟩
    · rintro ⟨S, T⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hq ⊢
      refine ⟨⟨Finset.sdiff_subset.trans hq.1.1, fun x hxK ↦ Finset.mem_sdiff.mpr
        ⟨hq.1.2 hxK, fun hxT ↦ (Finset.mem_sdiff.mp (hq.2 hxT)).2 hxK⟩⟩,
        fun x hxT ↦ Finset.mem_sdiff.mpr ⟨hq.1.1 (Finset.sdiff_subset (hq.2 hxT)),
          fun hxST ↦ (Finset.mem_sdiff.mp hxST).2 hxT⟩⟩
    · rintro ⟨J₁, T⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp
      refine congrArg (fun X ↦ (⟨X, T⟩ : Σ _ : Finset (Fin n), Finset (Fin n))) ?_
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun hx ↦ hx.1.elim id fun hxT ↦ absurd hxT hx.2,
        fun hxJ₁ ↦ ⟨Or.inl hxJ₁, fun hxT ↦ (Finset.mem_sdiff.mp (hp.2 hxT)).2 hxJ₁⟩⟩
    · rintro ⟨S, T⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hq
      exact congrArg (fun X ↦ (⟨X, T⟩ : Σ _ : Finset (Fin n), Finset (Fin n)))
        (Finset.sdiff_union_of_subset (hq.2.trans Finset.sdiff_subset))
  rw [hbij, Finset.sum_sigma]
  have hinner : ∀ S ∈ J.powerset.filter (K' ⊆ ·),
      (∑ T ∈ (S \ K').powerset, (-1 : ℝ) ^ T.card * μ S) = if S = K' then μ K' else 0 := by
    intro S hS
    have hKS : K' ⊆ S := (Finset.mem_filter.mp hS).2
    rw [← Finset.sum_mul, sum_powerset_neg_one_pow]
    simp only [Finset.sdiff_eq_empty_iff_subset]
    by_cases heq : S ⊆ K'
    · simp [Finset.Subset.antisymm heq hKS]
    · have hne : S ≠ K' := fun h ↦ heq (h ▸ Finset.Subset.rfl)
      simp [heq, hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [hK']

/-- Sherali--Adams Möbius inversion identity for `rltVarFactor`: summing `rltVarFactor k₀ J J₁ μ`
over all `J₁ ⊆ J` containing `K'` (`K' ⊆ J`) recovers `μ (insert k₀ K')`. -/
theorem sum_rltVarFactor_filter_subset {n : ℕ} (k₀ : Fin n) {J K' : Finset (Fin n)}
    (hK' : K' ⊆ J) (μ : Finset (Fin n) → ℝ) :
    (∑ J₁ ∈ J.powerset with K' ⊆ J₁, rltVarFactor k₀ J J₁ μ) = μ (insert k₀ K') := by
  have h : ∀ J₁, rltVarFactor k₀ J J₁ μ = rltFactor J J₁ (fun S ↦ μ (insert k₀ S)) :=
    fun _ ↦ by rw [rltVarFactor_def, rltFactor_def]
  simp_rw [h]
  exact sum_rltFactor_filter_subset hK' (fun S ↦ μ (insert k₀ S))

/-- Partition-of-unity identity `∑_{J₁ ⊆ J} rltFactor J J₁ μ = μ ∅`. -/
theorem sum_rltFactor_powerset {n : ℕ} (J : Finset (Fin n)) (μ : Finset (Fin n) → ℝ) :
    (∑ J₁ ∈ J.powerset, rltFactor J J₁ μ) = μ ∅ := by
  have h := sum_rltFactor_filter_subset (Finset.empty_subset J) μ
  rwa [Finset.filter_true_of_mem (fun _ _ ↦ Finset.empty_subset _)] at h

/-- Single-variable partition identity `∑_{J₁ ⊆ J} rltVarFactor k J J₁ μ = μ {k}`. -/
theorem sum_rltVarFactor_powerset {n : ℕ} (k : Fin n) (J : Finset (Fin n))
    (μ : Finset (Fin n) → ℝ) :
    (∑ J₁ ∈ J.powerset, rltVarFactor k J J₁ μ) = μ {k} := by
  have h := sum_rltVarFactor_filter_subset k (Finset.empty_subset J) μ
  have hins : insert k (∅ : Finset (Fin n)) = {k} :=
    Finset.ext fun x ↦ by rw [Finset.mem_insert, Finset.mem_singleton, or_iff_left (by simp)]
  rwa [Finset.filter_true_of_mem (fun _ _ ↦ Finset.empty_subset _), hins] at h

/-- Idempotence identity: when `j ∈ J₁`, multiplying by `α_j` fixes `rltVarFactor j J J₁ μ` equal
to `rltFactor J J₁ μ`. -/
theorem rltVarFactor_of_mem {n : ℕ} {j : Fin n} {J J₁ : Finset (Fin n)} (hj : j ∈ J₁)
    (μ : Finset (Fin n) → ℝ) :
    rltVarFactor j J J₁ μ = rltFactor J J₁ μ := by
  rw [rltVarFactor_def, rltFactor_def]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [Finset.insert_eq_of_mem (Finset.mem_union_left T hj)]

/-- Complement cancellation identity: when `j ∈ J \ J₁`, multiplying `1 - α_j` by `α_j` yields
`rltVarFactor j J J₁ μ = 0`. -/
theorem rltVarFactor_of_mem_sdiff {n : ℕ} {j : Fin n} {J J₁ : Finset (Fin n)}
    (hj : j ∈ J \ J₁) (μ : Finset (Fin n) → ℝ) :
    rltVarFactor j J J₁ μ = 0 := by
  rw [rltVarFactor_def, ← Finset.insert_erase hj, sum_powerset_insert (Finset.notMem_erase j _)]
  have hcancel : (∑ T ∈ ((J \ J₁).erase j).powerset,
      (-1 : ℝ) ^ (insert j T).card * μ (insert j (J₁ ∪ insert j T))) =
      -(∑ T ∈ ((J \ J₁).erase j).powerset, (-1 : ℝ) ^ T.card * μ (insert j (J₁ ∪ T))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hjT : j ∉ T := fun h ↦ Finset.notMem_erase j _ (Finset.mem_powerset.mp hT h)
    have hset : insert j (J₁ ∪ insert j T) = insert j (J₁ ∪ T) := by ext x; simp
    rw [Finset.card_insert_of_notMem hjT, hset, pow_succ]
    ring
  rw [hcancel, add_neg_cancel]

private lemma rltVarFactor_bounds_of_hasUnitBounds {m : Type*} {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    (hbnd : HasUnitBounds A b)
    {αI : I → ℝ} {αU : {k : Fin n // k ∉ I} → ℝ} {β : RLTProdIdx n r → ℝ}
    (hmem : (αI, αU, β) ∈ rltLinearSet (r := r) A b I)
    {J J₁ : Finset (Fin n)} (hJcard : J.card = r) (hJ₁ : J₁ ⊆ J) (k : Fin n) :
    0 ≤ rltVarFactor k J J₁ (rltMonomialEval I αI αU β) ∧
      rltVarFactor k J J₁ (rltMonomialEval I αI αU β) ≤
        rltFactor J J₁ (rltMonomialEval I αI αU β) := by
  rw [hasUnitBounds_def] at hbnd
  have hrows := mem_rltLinearSet_iff_forall_row.mp hmem
  obtain ⟨i₀, hi₀A, hi₀b⟩ := hbnd.1 k
  obtain ⟨i₁, hi₁A, hi₁b⟩ := hbnd.2 k
  have h0 := hrows ⟨i₀, ⟨⟨J, hJcard⟩, ⟨J₁, hJ₁⟩⟩⟩
  have h1 := hrows ⟨i₁, ⟨⟨J, hJcard⟩, ⟨J₁, hJ₁⟩⟩⟩
  dsimp only at h0 h1
  rw [rltRowForm_def, hi₀b] at h0
  have h0' : (∑ k' : Fin n, A i₀ k' *
      rltVarFactor k' J J₁ (rltMonomialEval I αI αU β)) =
      -rltVarFactor k J J₁ (rltMonomialEval I αI αU β) := by
    change A i₀ ⬝ᵥ (fun k' ↦ rltVarFactor k' J J₁ (rltMonomialEval I αI αU β)) = _
    rw [hi₀A, neg_dotProduct, single_dotProduct, one_mul]
  rw [h0'] at h0
  rw [rltRowForm_def, hi₁b] at h1
  have h1' : (∑ k' : Fin n, A i₁ k' *
      rltVarFactor k' J J₁ (rltMonomialEval I αI αU β)) =
      rltVarFactor k J J₁ (rltMonomialEval I αI αU β) := by
    change A i₁ ⬝ᵥ (fun k' ↦ rltVarFactor k' J J₁ (rltMonomialEval I αI αU β)) = _
    rw [hi₁A, single_dotProduct, one_mul]
  rw [h1'] at h1
  exact ⟨by linarith, by linarith⟩

/-- Sherali--Adams disjunctive lift-and-project theorem: if a binary partial assignment `vI` lies
in the rank-`r` RLT projection `rltProjSet A b I` (`0 < r`, under explicit `[0, 1]` variable
bounds), then for every subset `J` of cardinality `r`, `vI` extends to an LP-feasible vector `α`
whose restriction to `J` is a binary assignment `vJ`. -/
theorem exists_binary_extension_of_mem_rltProjSet {m : Type*} {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    (hbnd : HasUnitBounds A b) (hr0 : 0 < r)
    {vI : I → ℝ} (hvI : IsBinaryAssign vI) (hmem : vI ∈ rltProjSet (r := r) A b I)
    {J : Finset (Fin n)} (hJcard : J.card = r) :
    ∃ (vJ : J → ℝ) (α : Fin n → ℝ),
      IsBinaryAssign vJ ∧ α ∈ lpRelaxSet A b ∧
        α ∈ partialAssignSlice I vI ∧ α ∈ partialAssignSlice J vJ := by
  classical
  obtain ⟨αU, β, hlin⟩ := mem_rltProjSet_iff.mp hmem
  set μ := rltMonomialEval I vI αU β
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (hJcard ▸ hr0)
  have hlam_nonneg : ∀ J₁ ∈ J.powerset, 0 ≤ rltFactor J J₁ μ := fun J₁ hJ₁ ↦ by
    have hb := rltVarFactor_bounds_of_hasUnitBounds hbnd hlin hJcard
      (Finset.mem_powerset.mp hJ₁) j₀
    exact hb.1.trans hb.2
  have hsum_one : (∑ J₁ ∈ J.powerset, rltFactor J J₁ μ) = 1 := by
    rw [sum_rltFactor_powerset]
    exact rltMonomialEval_empty I vI αU β
  have hex_pos : ∃ J₁ ∈ J.powerset, 0 < rltFactor J J₁ μ := by
    by_contra! hle
    have hzero : (∑ J₁ ∈ J.powerset, rltFactor J J₁ μ) = 0 :=
      Finset.sum_eq_zero fun J₁ hJ₁ ↦ le_antisymm (hle J₁ hJ₁) (hlam_nonneg J₁ hJ₁)
    linarith
  obtain ⟨J₁Star, hJ₁Star_mem, hpos⟩ := hex_pos
  have hJ₁Star : J₁Star ⊆ J := Finset.mem_powerset.mp hJ₁Star_mem
  let cand : Finset (Fin n) → Fin n → ℝ := fun J₁ k ↦
    rltVarFactor k J J₁ μ / rltFactor J J₁ μ
  have hcand_bdd : ∀ J₁ ∈ J.powerset, ∀ k : Fin n,
      0 ≤ cand J₁ k ∧ cand J₁ k ≤ 1 ∧
        rltFactor J J₁ μ * cand J₁ k = rltVarFactor k J J₁ μ := by
    intro J₁ hJ₁ k
    have hb := rltVarFactor_bounds_of_hasUnitBounds hbnd hlin hJcard
      (Finset.mem_powerset.mp hJ₁) k
    have hlam := hlam_nonneg J₁ hJ₁
    rcases eq_or_lt_of_le hlam with h0 | hgt
    · have hv0 : rltVarFactor k J J₁ μ = 0 := le_antisymm (hb.2.trans h0.symm.le) hb.1
      simp [cand, ← h0, hv0]
    · exact ⟨div_nonneg hb.1 hgt.le, (div_le_one hgt).mpr hb.2, mul_div_cancel₀ _ hgt.ne'⟩
  refine ⟨fun j ↦ if j.1 ∈ J₁Star then 1 else 0, cand J₁Star, ?_, ?_, ?_, ?_⟩
  · exact isBinaryAssign_iff.mpr fun j ↦ isBinary_ite _
  · rw [hbnd.lpRelaxSet_eq_halfspacePolyhedron, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    intro i₀
    have hrow := mem_rltLinearSet_iff_forall_row.mp hlin ⟨i₀, ⟨⟨J, hJcard⟩, ⟨J₁Star, hJ₁Star⟩⟩⟩
    dsimp only at hrow
    rw [rltRowForm_def] at hrow
    simp only [mulVec, dotProduct, cand]
    have hdiv : (∑ k : Fin n, A i₀ k * (rltVarFactor k J J₁Star μ / rltFactor J J₁Star μ)) =
        (∑ k : Fin n, A i₀ k * rltVarFactor k J J₁Star μ) / rltFactor J J₁Star μ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ (mul_div_assoc _ _ _).symm
    rw [hdiv, div_le_iff₀ hpos]
    linarith
  · rw [mem_partialAssignSlice_iff]
    intro i
    have hsum_i : (∑ J₁ ∈ J.powerset, rltFactor J J₁ μ * cand J₁ i.1) = vI i := by
      calc (∑ J₁ ∈ J.powerset, rltFactor J J₁ μ * cand J₁ i.1)
          = ∑ J₁ ∈ J.powerset, rltVarFactor i.1 J J₁ μ :=
            Finset.sum_congr rfl fun J₁ hJ₁ ↦ (hcand_bdd J₁ hJ₁ i.1).2.2
        _ = μ {i.1} := sum_rltVarFactor_powerset i.1 J μ
        _ = vI i := rltMonomialEval_singleton_of_mem vI αU β i.2
    rcases isBinary_iff _ |>.mp (isBinaryAssign_iff.mp hvI i) with hv0 | hv1
    · rw [hv0] at hsum_i ⊢
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun J₁ hJ₁ ↦
        mul_nonneg (hlam_nonneg J₁ hJ₁) (hcand_bdd J₁ hJ₁ i.1).1).mp hsum_i J₁Star hJ₁Star_mem
      exact (mul_eq_zero.mp hterm0).resolve_left hpos.ne'
    · rw [hv1] at hsum_i ⊢
      have hdiff : (∑ J₁ ∈ J.powerset, rltFactor J J₁ μ * (1 - cand J₁ i.1)) = 0 := by
        have hexp : (∑ J₁ ∈ J.powerset, rltFactor J J₁ μ * (1 - cand J₁ i.1)) =
            (∑ J₁ ∈ J.powerset, rltFactor J J₁ μ) -
              ∑ J₁ ∈ J.powerset, rltFactor J J₁ μ * cand J₁ i.1 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hexp, hsum_one, hsum_i, sub_self]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun J₁ hJ₁ ↦
        mul_nonneg (hlam_nonneg J₁ hJ₁) (sub_nonneg.mpr (hcand_bdd J₁ hJ₁ i.1).2.1)).mp
          hdiff J₁Star hJ₁Star_mem
      linarith [(mul_eq_zero.mp hterm0).resolve_left hpos.ne']
  · rw [mem_partialAssignSlice_iff]
    intro j
    by_cases hj : j.1 ∈ J₁Star
    · simp only [cand, rltVarFactor_of_mem hj, div_self hpos.ne', hj, ↓reduceIte]
    · have hjs : j.1 ∈ J \ J₁Star := Finset.mem_sdiff.mpr ⟨j.2, hj⟩
      simp only [cand, rltVarFactor_of_mem_sdiff hjs, zero_div, hj, ↓reduceIte]

/-- Under explicit `[0, 1]` variable bounds and `r ≤ n - |I|`, every vector `(αI, αU, β)` in the
rank-`r` RLT linear system `rltLinearSet A b I` satisfies `αU ≥ 0` and `β ≥ 0`. -/
theorem nonneg_of_mem_rltLinearSet {m : Type*} {n r : ℕ}
    {A : Matrix m (Fin n) ℝ} {b : m → ℝ} {I : Finset (Fin n)}
    (hbnd : HasUnitBounds A b) (hr : r ≤ n - I.card)
    {αI : I → ℝ} {αU : {k : Fin n // k ∉ I} → ℝ} {β : RLTProdIdx n r → ℝ}
    (hmem : (αI, αU, β) ∈ rltLinearSet (r := r) A b I) :
    (∀ k : {k : Fin n // k ∉ I}, 0 ≤ αU k) ∧ (∀ K : RLTProdIdx n r, 0 ≤ β K) := by
  have hrn : r ≤ n := hr.trans (Nat.sub_le n I.card)
  refine ⟨fun k ↦ ?_, fun K ↦ ?_⟩
  · obtain ⟨J, _, hJcard⟩ := Finset.exists_subset_card_eq (n := r)
      (s := (Finset.univ : Finset (Fin n))) (by rw [Finset.card_univ, Fintype.card_fin]; exact hrn)
    calc (0 : ℝ) ≤ ∑ J₁ ∈ J.powerset,
          rltVarFactor k.1 J J₁ (rltMonomialEval I αI αU β) :=
          Finset.sum_nonneg fun J₁ hJ₁ ↦
            (rltVarFactor_bounds_of_hasUnitBounds hbnd hmem hJcard
              (Finset.mem_powerset.mp hJ₁) k.1).1
      _ = rltMonomialEval I αI αU β {k.1} := sum_rltVarFactor_powerset k.1 J _
      _ = αU k := rltMonomialEval_singleton_of_notMem αI αU β k.2
  · have hposK : 0 < K.1.card := by have := K.2.1; omega
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hposK
    let K' := K.1.erase k₀
    have hK'card : K'.card ≤ r := by
      rw [Finset.card_erase_of_mem hk₀]
      have := K.2.2
      omega
    obtain ⟨J, hK'J, hJcard⟩ :=
      Finset.exists_superset_card_eq hK'card (by rw [Fintype.card_fin]; exact hrn)
    calc (0 : ℝ) ≤ ∑ J₁ ∈ J.powerset with K' ⊆ J₁,
          rltVarFactor k₀ J J₁ (rltMonomialEval I αI αU β) :=
          Finset.sum_nonneg fun J₁ hJ₁ ↦
            (rltVarFactor_bounds_of_hasUnitBounds hbnd hmem hJcard
              (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₁).1) k₀).1
      _ = rltMonomialEval I αI αU β (insert k₀ K') :=
          sum_rltVarFactor_filter_subset k₀ hK'J _
      _ = rltMonomialEval I αI αU β K.1 := by rw [Finset.insert_erase hk₀]
      _ = β K := rltMonomialEval_of_two_le I αI αU β K

end RLTIdentities

end Papers.arxiv_2310_19920
