module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa and Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", lipics-mfcs-2023-85, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.85. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_85.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Communication Matrix Rank Bounds (Section 2.2)

Formalizes Section 2.2 of Kei Uchizawa and Haruki Abe, "Exponential Lower Bounds for Threshold
Circuits of Sub-Linear Depth and Energy" (LIPIcs MFCS 2023, `doi:10.4230/LIPIcs.MFCS.2023.85`):

* **Fact 1(i),(ii)**: subadditivity of rank under addition (`fact1_rank_add_le`, recalling
  `CslibFrontier`'s `Matrix.rank_add_le`) and submultiplicativity under the Hadamard product
  (`fact1_rank_hadamard_le`), together with finite-sum and finite-Hadamard-product extensions.
* **Theorem 4**: exact rank of the `k`-disjointness communication matrix `DISJ_{n, k}` over any
  field `K` (`theorem4_rank_kDisjointnessMatrix`, `theorem4_rank_disjointnessMatrix`), specialized
  to `ZMod 2`.
* **Corollary 5 (repaired + counterexample)**: the communication matrix of `CD_n` has rank
  `2 ^ n - 1` over any field (`cor5_rank_coincidenceDetectionMatrix`) rather than `2 ^ n` because
  the all-zero row is identically zero (`cor5_literal_counterexample`).
* **Equality matrix rank**: `M_{EQ_n}` is the identity matrix and has rank `2 ^ n`
  (`rank_equalityMatrix`).
-/

public section

namespace Papers.lipics_mfcs_2023_85

open Cslib Finset Matrix
open scoped Matrix Kronecker

/-! ### Fact 1: Rank Subadditivity and Hadamard Submultiplicativity -/

section HadamardList

variable {m n : Type*}

/-- Hadamard product of a list of matrices, with the all-ones matrix as identity. -/
def hadamardList {R : Type*} [MulOneClass R] : List (Matrix m n R) → Matrix m n R
  | [] => Matrix.of fun _ _ ↦ 1
  | A :: As => A ⊙ hadamardList As

/-- Pointwise evaluation of `hadamardList`. -/
@[simp]
theorem hadamardList_apply {R : Type*} [CommMonoid R] (As : List (Matrix m n R)) (i : m) (j : n) :
    hadamardList As i j = (As.map fun A ↦ A i j).prod := by
  induction As with
  | nil => simp [hadamardList]
  | cons A As ih => simp [hadamardList, ih]

end HadamardList

section Fact1

variable {m n K : Type*} [Field K] [Fintype n]

/-- **Fact 1(i)**: the rank of a sum of two matrices over a field is at most the sum of their
ranks, directly recalling `Matrix.rank_add_le`. -/
theorem fact1_rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank :=
  Matrix.rank_add_le A B

/-- Iterated **Fact 1(i)**: the rank of a finite sum of matrices is at most the sum of their
ranks. -/
theorem rank_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix m n K) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-- **Fact 1(ii)**: the rank of the Hadamard product `A ⊙ B` over any field is at most
`A.rank * B.rank`, proved by realizing `A ⊙ B` as a principal-diagonal submatrix of the Kronecker
product `A ⊗ₖ B`. -/
theorem fact1_rank_hadamard_le [Finite m] (A B : Matrix m n K) :
    (A ⊙ B).rank ≤ A.rank * B.rank := by
  have hsub : A ⊙ B = (A ⊗ₖ B).submatrix (fun i ↦ (i, i)) (fun j ↦ (j, j)) := by
    ext i j
    rfl
  calc (A ⊙ B).rank
      = ((A ⊗ₖ B).submatrix (fun i ↦ (i, i)) (fun j ↦ (j, j))).rank := congrArg Matrix.rank hsub
    _ ≤ (A ⊗ₖ B).rank := Matrix.rank_submatrix_le _ _ _
    _ = A.rank * B.rank := Matrix.rank_kronecker A B

/-- Iterated **Fact 1(ii)**: the rank of a finite Hadamard product of matrices is at most the
product of their ranks. -/
theorem rank_hadamardList_le [Finite m] (As : List (Matrix m n K)) :
    (hadamardList As).rank ≤ (As.map Matrix.rank).prod := by
  induction As with
  | nil =>
    simp only [hadamardList, List.map_nil, List.prod_nil]
    simpa [Matrix.vecMulVec] using
      Matrix.rank_vecMulVec_le (fun _ : m ↦ (1 : K)) (fun _ : n ↦ (1 : K))
  | cons A As ih =>
    simp only [hadamardList, List.map_cons, List.prod_cons]
    exact (fact1_rank_hadamard_le A (hadamardList As)).trans (Nat.mul_le_mul_left _ ih)

end Fact1

/-! ### Theorem 4: Exact Rank of `DISJ_{n, k}` -/

section DisjointnessRank

/-- Support finset of a bit string `a : BitString n`. -/
private def bitSupport {n : ℕ} (a : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a i = true

private theorem card_bitSupport {n : ℕ} (a : BitString n) :
    (bitSupport a).card = BitString.weight a := by
  rfl

private theorem mem_bitSupport {n : ℕ} {a : BitString n} {i : Fin n} :
    i ∈ bitSupport a ↔ a i = true := by
  simp [bitSupport]

private theorem bitSupport_inj {n : ℕ} : Function.Injective (bitSupport (n := n)) := by
  intro a b h
  funext i
  have hi : i ∈ bitSupport a ↔ i ∈ bitSupport b := by rw [h]
  simp only [mem_bitSupport] at hi
  cases ha : a i <;> cases hb : b i <;> simp_all

/-- Alternating sum of `(-1) ^ |T|` over all subsets `T ⊆ S` is `1` if `S = ∅` and `0` otherwise. -/
private theorem sum_powerset_neg_one_pow {α R : Type*} [DecidableEq α] [CommRing R]
    (S : Finset α) :
    ∑ T ∈ S.powerset, (-1 : R) ^ T.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT hT'
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT'
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : a ∉ T₁ := fun hmem ↦ ha (Finset.mem_powerset.mp hT₁ hmem)
      have h2 : a ∉ T₂ := fun hmem ↦ ha (Finset.mem_powerset.mp hT₂ hmem)
      ext x
      by_cases hxa : x = a
      · subst hxa; exact iff_of_false h1 h2
      · have := Finset.ext_iff.mp heq x
        simpa [hxa] using this
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsum : ∑ T ∈ s.powerset, (-1 : R) ^ (insert a T).card =
        -(∑ T ∈ s.powerset, (-1 : R) ^ T.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.card_insert_of_notMem (fun hmem ↦ ha (Finset.mem_powerset.mp hT hmem)),
        pow_succ, mul_neg_one]
    rw [hsum, add_neg_cancel, ite_eq_right_iff.mpr (fun h ↦ (Finset.insert_ne_empty a s h).elim)]

/-- Lower-triangular zeta matrix `L(a, c) = 1[supp c ⊆ supp a]` on `BoundedWeightBits n k`. -/
private def zetaMatrix (K : Type*) [Zero K] [One K] (n k : ℕ) :
    Matrix (BoundedWeightBits n k) (BoundedWeightBits n k) K :=
  Matrix.of fun a c ↦ if bitSupport c.1 ⊆ bitSupport a.1 then 1 else 0

/-- Möbius inverse matrix `L⁻¹(a, c) = 1[supp c ⊆ supp a] · (-1)^(|supp a| - |supp c|)` on
`BoundedWeightBits n k`. -/
private def mobiusMatrix (K : Type*) [CommRing K] (n k : ℕ) :
    Matrix (BoundedWeightBits n k) (BoundedWeightBits n k) K :=
  Matrix.of fun a c ↦
    if bitSupport c.1 ⊆ bitSupport a.1 then
      (-1 : K) ^ ((bitSupport a.1).card - (bitSupport c.1).card)
    else 0

/-- Diagonal sign matrix `D(c, c) = (-1)^(|supp c|)` on `BoundedWeightBits n k`. -/
private def diagSignMatrix (K : Type*) [CommRing K] (n k : ℕ) :
    Matrix (BoundedWeightBits n k) (BoundedWeightBits n k) K :=
  Matrix.diagonal fun c ↦ (-1 : K) ^ (bitSupport c.1).card

private theorem zetaMatrix_mul_mobiusMatrix (K : Type*) [CommRing K] (n k : ℕ) :
    zetaMatrix K n k * mobiusMatrix K n k = 1 := by
  ext a b
  simp only [Matrix.mul_apply, zetaMatrix, mobiusMatrix, Matrix.of_apply, Matrix.one_apply]
  have hterm : ∀ c : BoundedWeightBits n k,
      (if bitSupport c.1 ⊆ bitSupport a.1 then (1 : K) else 0) *
      (if bitSupport b.1 ⊆ bitSupport c.1 then
        (-1 : K) ^ ((bitSupport c.1).card - (bitSupport b.1).card) else 0) =
      if bitSupport b.1 ⊆ bitSupport c.1 ∧ bitSupport c.1 ⊆ bitSupport a.1 then
        (-1 : K) ^ ((bitSupport c.1).card - (bitSupport b.1).card) else 0 := fun c ↦ by
    split_ifs <;> simp_all
  simp_rw [hterm]
  by_cases hba : bitSupport b.1 ⊆ bitSupport a.1
  · rw [← Finset.sum_filter]
    let S := bitSupport a.1 \ bitSupport b.1
    have hbij :
        ∑ c ∈ Finset.univ.filter (fun c : BoundedWeightBits n k ↦
            bitSupport b.1 ⊆ bitSupport c.1 ∧ bitSupport c.1 ⊆ bitSupport a.1),
          (-1 : K) ^ ((bitSupport c.1).card - (bitSupport b.1).card) =
        ∑ T ∈ S.powerset, (-1 : K) ^ T.card := by
      refine Finset.sum_bij (fun c _ ↦ bitSupport c.1 \ bitSupport b.1) ?_ ?_ ?_ ?_
      · intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨_, hca⟩
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hca Subset.rfl)
      · intro c₁ hc₁ c₂ hc₂ heq
        rcases (Finset.mem_filter.mp hc₁).2 with ⟨hbc₁, _⟩
        rcases (Finset.mem_filter.mp hc₂).2 with ⟨hbc₂, _⟩
        apply Subtype.ext
        apply bitSupport_inj
        rw [← Finset.sdiff_union_of_subset hbc₁, ← Finset.sdiff_union_of_subset hbc₂, heq]
      · intro T hT
        have hTS : T ⊆ S := Finset.mem_powerset.mp hT
        let U := T ∪ bitSupport b.1
        have hUa : U ⊆ bitSupport a.1 :=
          Finset.union_subset (hTS.trans Finset.sdiff_subset) hba
        let u : BitString n := fun i ↦ decide (i ∈ U)
        have hu_supp : bitSupport u = U := by
          ext i; simp [bitSupport, u]
        have hu_wt : BitString.weight u ≤ k := by
          rw [← card_bitSupport, hu_supp]
          exact (Finset.card_le_card hUa).trans (by rw [card_bitSupport]; exact a.2)
        refine ⟨⟨u, hu_wt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu_supp]
          exact ⟨Finset.subset_union_right, hUa⟩
        · rw [hu_supp]
          have hdisj : Disjoint T (bitSupport b.1) :=
            Finset.disjoint_of_subset_left hTS Finset.sdiff_disjoint
          exact Finset.union_sdiff_cancel_right hdisj
      · intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨hbc, _⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbc]
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : S = ∅ ↔ a = b := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro hab
        exact Subtype.ext (bitSupport_inj (Finset.Subset.antisymm hab hba))
      · rintro rfl
        exact Subset.rfl
    simp [hiff]
  · have hne : a ≠ b := by
      rintro rfl; exact hba Subset.rfl
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨hbc, hca⟩
    exact (hba (hbc.trans hca)).elim

private theorem kDisjointnessMatrix_eq_factorization (K : Type*) [CommRing K] (n k : ℕ) :
    kDisjointnessMatrix K n k = zetaMatrix K n k * diagSignMatrix K n k * (zetaMatrix K n k)ᵀ := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [kDisjointnessMatrix_apply, diagSignMatrix, Matrix.mul_diagonal, zetaMatrix,
    Matrix.transpose_apply, Matrix.of_apply]
  have hterm : ∀ c : BoundedWeightBits n k,
      (if bitSupport c.1 ⊆ bitSupport a.1 then (1 : K) else 0) * (-1 : K) ^ (bitSupport c.1).card *
      (if bitSupport c.1 ⊆ bitSupport b.1 then (1 : K) else 0) =
      if bitSupport c.1 ⊆ bitSupport a.1 ∩ bitSupport b.1 then
        (-1 : K) ^ (bitSupport c.1).card else 0 := fun c ↦ by
    by_cases hca : bitSupport c.1 ⊆ bitSupport a.1 <;>
      by_cases hcb : bitSupport c.1 ⊆ bitSupport b.1 <;>
      simp [hca, hcb, Finset.subset_inter_iff]
  simp_rw [hterm, ← Finset.sum_filter]
  let S := bitSupport a.1 ∩ bitSupport b.1
  have hbij :
      ∑ c ∈ Finset.univ.filter (fun c : BoundedWeightBits n k ↦ bitSupport c.1 ⊆ S),
        (-1 : K) ^ (bitSupport c.1).card =
      ∑ T ∈ S.powerset, (-1 : K) ^ T.card := by
    refine Finset.sum_bij (fun c _ ↦ bitSupport c.1) ?_ ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hc).2
    · intro c₁ _ c₂ _ heq
      exact Subtype.ext (bitSupport_inj heq)
    · intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      let u : BitString n := fun i ↦ decide (i ∈ T)
      have hu_supp : bitSupport u = T := by
        ext i; simp [bitSupport, u]
      have hu_wt : BitString.weight u ≤ k := by
        rw [← card_bitSupport, hu_supp]
        exact (Finset.card_le_card (hTS.trans Finset.inter_subset_left)).trans
          (by rw [card_bitSupport]; exact a.2)
      exact ⟨⟨u, hu_wt⟩, by simp [hu_supp, hTS], hu_supp⟩
    · intro _ _; rfl
  rw [hbij, sum_powerset_neg_one_pow]
  have hdisj : Communication.disjointness a.1 b.1 = true ↔ S = ∅ := by
    simp only [Communication.disjointness, decide_eq_true_eq, S, Finset.eq_empty_iff_forall_notMem,
      Finset.mem_inter, mem_bitSupport, not_and]
    constructor
    · intro h i ha hb
      have := h i
      simp [ha, hb] at this
    · intro h i
      cases ha : a.1 i <;> cases hb : b.1 i <;> simp_all
  by_cases hd : Communication.disjointness a.1 b.1 = true
  · simp [hd, hdisj.mp hd]
  · simp [hd, show S ≠ ∅ from fun hs ↦ hd (hdisj.mpr hs)]

/-- `kDisjointnessMatrix K n k` is a unit over any commutative ring `K`. -/
theorem isUnit_kDisjointnessMatrix (K : Type*) [CommRing K] (n k : ℕ) :
    IsUnit (kDisjointnessMatrix K n k) := by
  have hL : IsUnit (zetaMatrix K n k) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (zetaMatrix_mul_mobiusMatrix K n k))
  have hLt : IsUnit (zetaMatrix K n k)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hL
  have hD : IsUnit (diagSignMatrix K n k) := by
    have hD2 : diagSignMatrix K n k * diagSignMatrix K n k = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [diagSignMatrix, ← pow_add, ← two_mul, pow_mul]
      · simp [diagSignMatrix, hab]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hD2)
  rw [kDisjointnessMatrix_eq_factorization]
  exact (hL.mul hD).mul hLt

/-- **Theorem 4**: over any field `K`, the `k`-disjointness communication matrix `M_{DISJ_{n, k}}`
has full rank `∑_{i=0}^k C(n, i)`. -/
theorem theorem4_rank_kDisjointnessMatrix (K : Type*) [Field K] (n k : ℕ) :
    (kDisjointnessMatrix K n k).rank = ∑ i ∈ Finset.range (k + 1), n.choose i := by
  rw [Matrix.rank_of_isUnit _ (isUnit_kDisjointnessMatrix K n k)]
  have hcard : Fintype.card (BoundedWeightBits n k) =
      (Finset.univ.filter fun a : BitString n ↦ BitString.weight a ≤ k).card :=
    Fintype.card_subtype _
  rw [hcard, BitString.card_filter_weight_le, Fintype.card_fin]

/-- **Theorem 4 (full-domain special case `k = n`)**: over any field `K`, the disjointness
communication matrix `M_{DISJ_{n, n}}` on `{0, 1}^n × {0, 1}^n` has rank `2 ^ n`. -/
theorem theorem4_rank_disjointnessMatrix (K : Type*) [Field K] (n : ℕ) :
    (Communication.communicationMatrix K (Communication.disjointness (ι := Fin n))).rank =
      2 ^ n := by
  let e : BitString n ≃ BoundedWeightBits n n :=
    { toFun := fun a ↦ ⟨a, BitString.weight_le_length a⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub :
      Communication.communicationMatrix K (Communication.disjointness (ι := Fin n)) =
        (kDisjointnessMatrix K n n).submatrix e e := by
    ext a b
    simp [Communication.communicationMatrix_apply, kDisjointnessMatrix_apply, e]
  rw [hsub, Matrix.rank_submatrix, theorem4_rank_kDisjointnessMatrix, Nat.sum_range_choose]

/-- **Theorem 4 over `F_2`**: the `F_2`-rank of `M_{DISJ_{n, k}}` is `∑_{i=0}^k C(n, i)`. -/
theorem theorem4_rank_kDisjointnessMatrix_zmod2 (n k : ℕ) :
    (kDisjointnessMatrix (ZMod 2) n k).rank = ∑ i ∈ Finset.range (k + 1), n.choose i :=
  theorem4_rank_kDisjointnessMatrix (ZMod 2) n k

/-- **Theorem 4 over `F_2` (`k = n`)**: the `F_2`-rank of `M_{DISJ_{n, n}}` is `2 ^ n`. -/
theorem theorem4_rank_disjointnessMatrix_zmod2 (n : ℕ) :
    (Communication.communicationMatrix (ZMod 2) (Communication.disjointness (ι := Fin n))).rank =
      2 ^ n :=
  theorem4_rank_disjointnessMatrix (ZMod 2) n

end DisjointnessRank

/-! ### Corollary 5 (Repaired Rank `2^n - 1` and Counterexample to `2^n`) and `EQ_n` Rank -/

section CoincidenceAndEqualityRank

/-- **Corollary 5 (repaired)**: over any field `K`, the communication matrix of `CD_n` has exact
rank `2 ^ n - 1` (since row `0` is identically zero while `M_{DISJ_{n, n}} = J - M_{CD_n}`). -/
theorem cor5_rank_coincidenceDetectionMatrix (K : Type*) [Field K] (n : ℕ) :
    (Communication.communicationMatrix K (coincidenceDetection n)).rank = 2 ^ n - 1 := by
  let M := Communication.communicationMatrix K (coincidenceDetection n)
  let J : Matrix (BitString n) (BitString n) K := Matrix.of fun _ _ ↦ 1
  have hdecomp :
      Communication.communicationMatrix K (Communication.disjointness (ι := Fin n)) = J - M := by
    ext a b
    simp only [Communication.communicationMatrix_apply, Matrix.sub_apply, J, M,
      Matrix.of_apply, coincidenceDetection_eq_not_disjointness]
    cases Communication.disjointness a b <;> simp
  have hJ_rank : J.rank ≤ 1 := by
    simpa [J, Matrix.vecMulVec] using
      Matrix.rank_vecMulVec_le (fun _ : BitString n ↦ (1 : K)) (fun _ : BitString n ↦ (1 : K))
  have hlower : 2 ^ n - 1 ≤ M.rank := by
    have h1 : 2 ^ n ≤ J.rank + M.rank := by
      rw [← theorem4_rank_disjointnessMatrix K n, hdecomp]
      exact Matrix.rank_sub_le J M
    omega
  have hupper : M.rank ≤ 2 ^ n - 1 := by
    let zeroVec : BitString n := fun _ ↦ false
    let ev0 : (BitString n → K) →ₗ[K] K := LinearMap.proj zeroVec
    have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker ev0 := by
      rintro _ ⟨v, rfl⟩
      simp only [LinearMap.mem_ker, ev0, LinearMap.proj_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [M, zeroVec]
    have hsurj : Function.Surjective ev0 := fun c ↦
      ⟨Pi.single zeroVec c, by simp [ev0]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker ev0
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, BitString.card] at hrn
    have hfin := Submodule.finrank_mono hle
    change M.rank ≤ Module.finrank K (LinearMap.ker ev0) at hfin
    omega
  exact le_antisymm hupper hlower

/-- **Corollary 5 over `F_2` (repaired)**: `rk(M_{CD_n}) = 2 ^ n - 1`. -/
theorem cor5_rank_coincidenceDetectionMatrix_zmod2 (n : ℕ) :
    (Communication.communicationMatrix (ZMod 2) (coincidenceDetection n)).rank = 2 ^ n - 1 :=
  cor5_rank_coincidenceDetectionMatrix (ZMod 2) n

/-- **Counterexample to literal Corollary 5 (`rk(M_{CD_n}) = 2^n`)**: for every `n`, the `F_2`-rank
of `M_{CD_n}` is strictly less than `2 ^ n` (specifically `2 ^ n - 1`), because the row indexed
by the all-zero string is identically zero. -/
theorem cor5_literal_counterexample (n : ℕ) :
    (Communication.communicationMatrix (ZMod 2) (coincidenceDetection n)).rank ≠ 2 ^ n := by
  rw [cor5_rank_coincidenceDetectionMatrix_zmod2]
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

/-- Concrete `n = 1` witness for the literal Corollary 5 discrepancy: `rk(M_{CD_1}) = 1 ≠ 2`. -/
theorem cor5_literal_counterexample_one :
    (Communication.communicationMatrix (ZMod 2) (coincidenceDetection 1)).rank = 1 ∧
      (Communication.communicationMatrix (ZMod 2) (coincidenceDetection 1)).rank ≠ 2 ^ 1 := by
  rw [cor5_rank_coincidenceDetectionMatrix_zmod2]
  decide

/-- The communication matrix of `EQ_n` over any field `K` is the identity matrix and has exact
rank `2 ^ n`. -/
theorem rank_equalityMatrix (K : Type*) [Field K] (n : ℕ) :
    (Communication.communicationMatrix K (equalityFun n)).rank = 2 ^ n := by
  have h1 : Communication.communicationMatrix K (equalityFun n) = 1 := by
    ext a b
    rw [Communication.communicationMatrix_apply, equalityFun_eq_decide]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [h1, Matrix.rank_one, BitString.card]

/-- Over `F_2`, the communication matrix of `EQ_n` has rank `2 ^ n`. -/
theorem rank_equalityMatrix_zmod2 (n : ℕ) :
    (Communication.communicationMatrix (ZMod 2) (equalityFun n)).rank = 2 ^ n :=
  rank_equalityMatrix (ZMod 2) n

end CoincidenceAndEqualityRank

end Papers.lipics_mfcs_2023_85
