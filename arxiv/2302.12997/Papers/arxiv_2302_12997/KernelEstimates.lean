module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davit Baramidze, Lars-Erik Persson, George
   Tephnadze, "Some new restricted maximal operators of Fej\'er means of Walsh-Fourier series in
   the space $H_{1/2}$", arXiv:2302.12997, https://arxiv.org/abs/2302.12997. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CantorDyadicGroup.FejerMean
public import Papers.arxiv_2302_12997.BinaryBlocks

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Shell Decomposition and Walsh–Fejér Kernel Estimates

Formalizes the unit coordinate vectors `e_n`, the dyadic shell decomposition of `G \ I_M`, the
endpoint test sets `E_{l_i}` and `E_{t_i}`, Tephnadze's kernel lower bound, Proposition 1,
Corollary 1,
Proposition 2, and its localized `I_M`-integral corollary from
Baramidze–Persson–Tephnadze (`arXiv:2302.12997`).
-/

public section

namespace Papers.arxiv_2302_12997

open CantorDyadicGroup Filter Function MeasureTheory Set
open scoped ENNReal NNReal

private theorem zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

/-! ### 1. Unit Basis Vectors and Dyadic Shell Decomposition -/

/-- The `n`-th canonical basis vector `e_n = (0, …, 0, 1, 0, …)` in `CantorDyadicGroup`. -/
def basisElem (n : ℕ) : CantorDyadicGroup := ofSeq fun i ↦ if i = n then 1 else 0

theorem basisElem_def (n : ℕ) :
    basisElem n = ofSeq fun i ↦ if i = n then 1 else 0 := by rw [basisElem]

@[simp] theorem basisElem_apply (n i : ℕ) :
    basisElem n i = if i = n then 1 else 0 := by rw [basisElem_def, ofSeq_apply]

theorem basisElem_add_basisElem_apply (k l i : ℕ) :
    (basisElem k + basisElem l) i =
      (if i = k then (1 : ZMod 2) else 0) + (if i = l then 1 else 0) := by
  simp [basisElem_apply]

/-- The dyadic coset `I_{l + 1}(e_k + e_l)` of elements whose first two `1`-bits occur at
positions `k < l`. -/
def shellPairCoset (k l : ℕ) : Set CantorDyadicGroup :=
  dyadicCoset (l + 1) (basisElem k + basisElem l)

theorem shellPairCoset_def (k l : ℕ) :
    shellPairCoset k l = dyadicCoset (l + 1) (basisElem k + basisElem l) := by
  rw [shellPairCoset]

/-- The dyadic coset `I_M(e_k)` of elements in `G \ I_M` whose only `1`-bit below `M` occurs at
position `k < M`. -/
def shellSingleCoset (M k : ℕ) : Set CantorDyadicGroup :=
  dyadicCoset M (basisElem k)

theorem shellSingleCoset_def (M k : ℕ) :
    shellSingleCoset M k = dyadicCoset M (basisElem k) := by rw [shellSingleCoset]

theorem mem_shellPairCoset_iff {k l : ℕ} (hkl : k < l) {x : CantorDyadicGroup} :
    x ∈ shellPairCoset k l ↔
      x k = 1 ∧ x l = 1 ∧ ∀ i ≤ l, i ≠ k → i ≠ l → x i = 0 := by
  rw [shellPairCoset_def, mem_dyadicCoset_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, fun i hil hik hil' ↦ ?_⟩, fun ⟨hxk, hxl, hx0⟩ i hi ↦ ?_⟩
  · have := h k (by omega); simpa [hkl.ne] using this
  · have := h l (Nat.lt_succ_self l); simpa [hkl.ne'] using this
  · have := h i (Nat.lt_succ_of_le hil); simpa [hik, hil'] using this
  · by_cases hik : i = k
    · subst hik; simpa [hkl.ne] using hxk
    · by_cases hil : i = l
      · subst hil; simpa [hkl.ne'] using hxl
      · simpa [hik, hil] using hx0 i (Nat.le_of_lt_succ hi) hik hil

theorem mem_shellSingleCoset_iff {M k : ℕ} (hkM : k < M) {x : CantorDyadicGroup} :
    x ∈ shellSingleCoset M k ↔ x k = 1 ∧ ∀ i < M, i ≠ k → x i = 0 := by
  rw [shellSingleCoset_def, mem_dyadicCoset_iff]
  refine ⟨fun h ↦ ⟨by simpa using h k hkM, fun i hi hik ↦ by simpa [hik] using h i hi⟩,
    fun ⟨hxk, hx0⟩ i hi ↦ ?_⟩
  by_cases hik : i = k
  · subst hik; simpa using hxk
  · simpa [hik] using hx0 i hi hik

theorem measurableSet_shellPairCoset (k l : ℕ) : MeasurableSet (shellPairCoset k l) := by
  rw [shellPairCoset_def]; exact measurableSet_dyadicCoset _ _

theorem measurableSet_shellSingleCoset (M k : ℕ) : MeasurableSet (shellSingleCoset M k) := by
  rw [shellSingleCoset_def]; exact measurableSet_dyadicCoset _ _

theorem haar_shellPairCoset (k l : ℕ) :
    haar (shellPairCoset k l) = (2 : ℝ≥0∞)⁻¹ ^ (l + 1) := by
  rw [shellPairCoset_def, haar_dyadicCoset]

theorem haar_shellSingleCoset (M k : ℕ) :
    haar (shellSingleCoset M k) = (2 : ℝ≥0∞)⁻¹ ^ M := by
  rw [shellSingleCoset_def, haar_dyadicCoset]

theorem shellPairCoset_subset_compl_dyadicSubgroup {M k l : ℕ} (hkl : k < l) (hlM : l < M) :
    shellPairCoset k l ⊆ (dyadicSubgroup M : Set CantorDyadicGroup)ᶜ := by
  intro x hx hsub
  have h1 := ((mem_shellPairCoset_iff hkl).mp hx).1
  have h0 := mem_dyadicSubgroup_iff.mp hsub k (hkl.trans hlM)
  exact (by decide : (1 : ZMod 2) ≠ 0) (h1.symm.trans h0)

theorem shellSingleCoset_subset_compl_dyadicSubgroup {M k : ℕ} (hkM : k < M) :
    shellSingleCoset M k ⊆ (dyadicSubgroup M : Set CantorDyadicGroup)ᶜ := by
  intro x hx hsub
  have h1 := ((mem_shellSingleCoset_iff hkM).mp hx).1
  have h0 := mem_dyadicSubgroup_iff.mp hsub k hkM
  exact (by decide : (1 : ZMod 2) ≠ 0) (h1.symm.trans h0)

/-- Dyadic shell decomposition of `G \ I_M` into two-bit cosets `I_{l+1}(e_k + e_l)` and
one-bit cosets `I_M(e_k)`. -/
theorem compl_dyadicSubgroup_eq_union (M : ℕ) :
    (dyadicSubgroup M : Set CantorDyadicGroup)ᶜ =
      (⋃ k ∈ Finset.range M, ⋃ l ∈ Finset.Ico (k + 1) M, shellPairCoset k l) ∪
        (⋃ k ∈ Finset.range M, shellSingleCoset M k) := by
  classical
  ext x
  simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_union, Set.mem_iUnion, Finset.mem_range,
    Finset.mem_Ico, exists_prop]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hx_ne : x ≠ 0 := fun h0 ↦ hx (h0 ▸ (dyadicSubgroup M).zero_mem)
    let k := firstNonzero x
    have hkM : k < M := by
      by_contra hge
      exact hx (mem_dyadicSubgroup_iff.mpr fun i hi ↦
        apply_eq_zero_of_lt_firstNonzero (hi.trans_le (not_lt.mp hge)))
    have hxk : x k = 1 := apply_firstNonzero_eq_one hx_ne
    by_cases hex : ∃ j, k < j ∧ j < M ∧ x j = 1
    · left
      let l := Nat.find hex
      obtain ⟨hkl, hlM, hxl⟩ := Nat.find_spec hex
      refine ⟨k, hkM, l, ⟨by omega, hlM⟩, (mem_shellPairCoset_iff hkl).mpr ⟨hxk, hxl, ?_⟩⟩
      intro i hil hik hil'
      rcases lt_or_gt_of_ne hik with hik_lt | hki_gt
      · exact apply_eq_zero_of_lt_firstNonzero hik_lt
      · have hnot : ¬ (k < i ∧ i < M ∧ x i = 1) :=
          Nat.find_min hex (lt_of_le_of_ne hil hil')
        rcases zmod2_eq_zero_or_one (x i) with h0 | h1
        · exact h0
        · exact absurd ⟨hki_gt, hil.trans_lt hlM, h1⟩ hnot
    · right
      refine ⟨k, hkM, (mem_shellSingleCoset_iff hkM).mpr ⟨hxk, fun i hi hik ↦ ?_⟩⟩
      rcases lt_or_gt_of_ne hik with hik_lt | hki_gt
      · exact apply_eq_zero_of_lt_firstNonzero hik_lt
      · rcases zmod2_eq_zero_or_one (x i) with h0 | h1
        · exact h0
        · exact absurd ⟨i, hki_gt, hi, h1⟩ hex
  · rintro (⟨k, _, l, ⟨hkl, hlM⟩, hxcos⟩ | ⟨k, hkM, hxcos⟩)
    · exact shellPairCoset_subset_compl_dyadicSubgroup (by omega) hlM hxcos
    · exact shellSingleCoset_subset_compl_dyadicSubgroup hkM hxcos

/-! ### 2. Endpoint Test Sets `E_{l_i}` and `E_{t_i}` -/

/-- Lower block-endpoint test set `E_l = I_{l+1}(e_{l-1} + e_l)` for `l ≥ 1`, and
`E_0 = I_2(e_0 + e_1)` at `l = 0`. -/
def lowerTestSet (l : ℕ) : Set CantorDyadicGroup :=
  if l = 0 then shellPairCoset 0 1 else shellPairCoset (l - 1) l

theorem lowerTestSet_def (l : ℕ) :
    lowerTestSet l = if l = 0 then shellPairCoset 0 1 else shellPairCoset (l - 1) l := by
  rw [lowerTestSet]

@[simp] theorem lowerTestSet_zero : lowerTestSet 0 = shellPairCoset 0 1 := by
  simp [lowerTestSet_def]

theorem lowerTestSet_of_pos {l : ℕ} (hl : 1 ≤ l) :
    lowerTestSet l = shellPairCoset (l - 1) l := by
  have hl0 : l ≠ 0 := by omega
  simp [lowerTestSet_def, hl0]

/-- Upper block-endpoint test set `E_t = I_{t+3}(e_{t+1} + e_{t+2})`. -/
def upperTestSet (t : ℕ) : Set CantorDyadicGroup :=
  shellPairCoset (t + 1) (t + 2)

theorem upperTestSet_def (t : ℕ) :
    upperTestSet t = shellPairCoset (t + 1) (t + 2) := by rw [upperTestSet]

theorem measurableSet_lowerTestSet (l : ℕ) : MeasurableSet (lowerTestSet l) := by
  rw [lowerTestSet_def]; split_ifs <;> exact measurableSet_shellPairCoset _ _

theorem measurableSet_upperTestSet (t : ℕ) : MeasurableSet (upperTestSet t) := by
  rw [upperTestSet_def]; exact measurableSet_shellPairCoset _ _

theorem haar_lowerTestSet (l : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ (l + 2) ≤ haar (lowerTestSet l) := by
  rcases eq_or_ne l 0 with rfl | hl0
  · simp [haar_shellPairCoset]
  · rw [lowerTestSet_of_pos (Nat.pos_of_ne_zero hl0), haar_shellPairCoset]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)

theorem haar_upperTestSet (t : ℕ) : haar (upperTestSet t) = (2 : ℝ≥0∞)⁻¹ ^ (t + 3) := by
  rw [upperTestSet_def, haar_shellPairCoset]

/-! ### 3. Rademacher-Product Expansion and Kernel Lower Bounds -/

private theorem sum_two_pow_range (u : ℕ) : (∑ j ∈ Finset.range u, 2 ^ j) + 1 = 2 ^ u := by
  induction u with
  | zero => simp
  | succ k ihk => rw [Finset.sum_range_succ, pow_succ']; omega

private theorem natCast_mul_fejerKernel_eq_sum_bits (S : Finset ℕ) (x : CantorDyadicGroup) :
    ((∑ j ∈ S, 2 ^ j : ℕ) : ℝ) * fejerKernel (∑ j ∈ S, 2 ^ j) x =
      ∑ k ∈ S, (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
        ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
          ((∑ j ∈ S.filter (· < k), 2 ^ j : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · let m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      let S' := S.erase m
      have hS'_ss : S' ⊂ S := Finset.erase_ssubset hm_mem
      have hsum_split : ∑ j ∈ S, 2 ^ j = 2 ^ m + ∑ j ∈ S', 2 ^ j :=
        (Finset.add_sum_erase S (fun j ↦ 2 ^ j) hm_mem).symm
      have hr_lt : ∑ j ∈ S', 2 ^ j < 2 ^ m := by
        have hsub : S' ⊆ Finset.range m := fun j hj ↦ Finset.mem_range.mpr (by
          have hle := Finset.le_max' S j (Finset.mem_of_mem_erase hj)
          have hne' := (Finset.mem_erase.mp hj).1; omega)
        have hle := Finset.sum_le_sum_of_subset (f := fun j ↦ 2 ^ j) hsub
        have hrange := sum_two_pow_range m; omega
      have hsum_rhs : ∑ k ∈ S, (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            ((∑ j ∈ S.filter (· < k), 2 ^ j : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
        (∏ j ∈ S.filter (m < ·), walsh (2 ^ j) x) *
          ((2 : ℝ) ^ m * fejerKernel (2 ^ m) x +
            ((∑ j ∈ S.filter (· < m), 2 ^ j : ℕ) : ℝ) * dirichletKernel (2 ^ m) x) +
        ∑ k ∈ S', (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            ((∑ j ∈ S.filter (· < k), 2 ^ j : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) :=
        (Finset.add_sum_erase S _ hm_mem).symm
      rw [hsum_split, hsum_rhs]
      have hm_hi : S.filter (m < ·) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun hj ↦ Finset.le_max' S j hj
      have hm_lo : S.filter (· < m) = S' := by
        ext j; simp only [S', Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨hj, hjm⟩ ↦ ⟨by omega, hj⟩, fun ⟨hne', hj⟩ ↦ ⟨hj, ?_⟩⟩
        have hle := Finset.le_max' S j hj
        omega
      rw [hm_hi, hm_lo, Finset.prod_empty, one_mul]
      rcases S'.eq_empty_or_nonempty with hS'0 | hS'ne
      · simp [hS'0]
      · have hr_pos : 1 ≤ ∑ j ∈ S', 2 ^ j := by
          obtain ⟨v, hv⟩ := hS'ne
          exact Nat.one_le_two_pow.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv)
        rw [fejerKernel_add_two_pow hr_pos hr_lt x, ih S' hS'_ss, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m := by
          have hle := Finset.le_max' S k (Finset.mem_of_mem_erase hk)
          have hne' := (Finset.mem_erase.mp hk).1
          omega
        have hfilt_hi : S.filter (k < ·) = insert m (S'.filter (k < ·)) := by
          ext j; simp only [S', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          refine ⟨fun ⟨hj, hkj⟩ ↦ ?_, ?_⟩
          · by_cases hjm : j = m
            · exact Or.inl hjm
            · exact Or.inr ⟨⟨hjm, hj⟩, hkj⟩
          · rintro (rfl | ⟨⟨_, hj⟩, hkj⟩)
            · exact ⟨hm_mem, hkm⟩
            · exact ⟨hj, hkj⟩
        have hfilt_lo : S.filter (· < k) = S'.filter (· < k) := by
          ext j; simp only [S', Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨hj, hjk⟩ ↦ ⟨⟨by omega, hj⟩, hjk⟩, fun ⟨⟨_, hj⟩, hjk⟩ ↦ ⟨hj, hjk⟩⟩
        rw [hfilt_hi, Finset.prod_insert (by simp [S']), hfilt_lo]; ring

private theorem dirichletKernel_two_pow_eq_zero_of_shellPairCoset {a b j : ℕ} (hab : a < b)
    (hja : a < j) {x : CantorDyadicGroup} (hx : x ∈ shellPairCoset a b) :
    dirichletKernel (2 ^ j) x = 0 := by
  rw [dirichletKernel_two_pow]
  refine ite_eq_right_iff.mpr fun hsub ↦ ?_
  have h1 := ((mem_shellPairCoset_iff hab).mp hx).1
  have h0 := mem_dyadicSubgroup_iff.mp hsub a hja
  exact absurd (h1.symm.trans h0) (by decide)

private theorem fejerKernel_two_pow_eq_zero_of_shellPairCoset {a b j : ℕ} (hab : a < b)
    (hjb : b < j) {x : CantorDyadicGroup} (hx : x ∈ shellPairCoset a b) :
    fejerKernel (2 ^ j) x = 0 := by
  obtain ⟨hxa, hxb, _⟩ := (mem_shellPairCoset_iff hab).mp hx
  rw [fejerKernel_two_pow]
  split_ifs with hsub hex
  · exfalso
    have h0 := mem_dyadicSubgroup_iff.mp hsub a (hab.trans hjb)
    exact absurd (hxa.symm.trans h0) (by decide)
  · obtain ⟨ht, hxt⟩ := Classical.choose_spec hex
    set t := Classical.choose hex
    exfalso
    by_cases hta : t = a
    · subst hta; have := mem_dyadicCoset_iff.mp hxt b hjb; simp [hxb, hab.ne'] at this
    · have := mem_dyadicCoset_iff.mp hxt a (hab.trans hjb); simp [hxa, Ne.symm hta] at this
  · rfl

private theorem fejerKernel_two_pow_of_shellPairCoset_mid {a b j : ℕ} (hab : a < b)
    (hja : a < j) (hjb : j ≤ b) {x : CantorDyadicGroup} (hx : x ∈ shellPairCoset a b) :
    fejerKernel (2 ^ j) x = (2 : ℝ) ^ a / 2 := by
  obtain ⟨hxa, _, hx0⟩ := (mem_shellPairCoset_iff hab).mp hx
  refine fejerKernel_two_pow_of_mem_dyadicCoset_single hja (mem_dyadicCoset_iff.mpr ?_)
  intro i hij
  by_cases hia : i = a
  · subst hia; simp [hxa]
  · simp [hia, hx0 i (hij.le.trans hjb) hia (by omega)]

private theorem mem_dyadicSubgroup_of_shellPairCoset {a b m : ℕ} (hab : a < b) (hma : m ≤ a)
    {x : CantorDyadicGroup} (hx : x ∈ shellPairCoset a b) :
    x ∈ dyadicSubgroup m := by
  obtain ⟨_, _, hx0⟩ := (mem_shellPairCoset_iff hab).mp hx
  exact mem_dyadicSubgroup_iff.mpr fun i him ↦
    hx0 i ((him.trans_le hma).le.trans hab.le) (by omega) (by omega)

private theorem natCast_mul_fejerKernel_of_mem_dyadicSubgroup {m r : ℕ} (hr : r ≤ 2 ^ m)
    {x : CantorDyadicGroup} (hx : x ∈ dyadicSubgroup m) :
    ((r : ℕ) : ℝ) * fejerKernel r x = (r : ℝ) * ((r : ℝ) + 1) / 2 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [natCast_mul_fejerKernel (Nat.pos_of_ne_zero hr0)]
    have hsum : ∑ k ∈ Finset.range r, dirichletKernel (k + 1) x =
        ∑ k ∈ Finset.range r, ((k + 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k + 1 ≤ 2 ^ m := (Nat.succ_le_of_lt (Finset.mem_range.mp hk)).trans hr
      rw [dirichletKernel_def]
      have hw : ∑ j ∈ Finset.range (k + 1), walsh j x =
          ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦
          walsh_eq_one_of_mem_dyadicFirstCoset ((Finset.mem_range.mp hj).trans_le hlt) hx
      simp [hw]
    rw [hsum]
    have htri_sum : ∀ u : ℕ, ∑ k ∈ Finset.range u, ((k + 1 : ℕ) : ℝ) =
        (u : ℝ) * ((u : ℝ) + 1) / 2 := by
      intro u
      induction u with
      | zero => simp
      | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    exact htri_sum r

private theorem abs_natCast_mul_fejerKernel_eq_mod {a b : ℕ} (hab : a < b)
    {x : CantorDyadicGroup} (hx : x ∈ shellPairCoset a b) (n : ℕ) :
    |((n : ℕ) : ℝ) * fejerKernel n x| =
      |(((n % 2 ^ (b + 1) : ℕ) : ℝ) * fejerKernel (n % 2 ^ (b + 1)) x)| := by
  let N := max (highBit n + 1) (b + 1)
  have hnN : n < 2 ^ N := (lt_two_pow_highBit_succ n).trans_le
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  let S := (Finset.range N).filter (fun j ↦ binDigit n j = 1)
  have hS_sum : ∑ j ∈ S, 2 ^ j = n := by
    calc ∑ j ∈ S, 2 ^ j
        = ∑ j ∈ Finset.range N, if binDigit n j = 1 then 2 ^ j else 0 := Finset.sum_filter _ _
      _ = ∑ j ∈ Finset.range N, binDigit n j * 2 ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rcases binDigit_eq_zero_or_one n j with h | h <;> simp [h]
      _ = n := (eq_sum_binDigit_mul_two_pow n N hnN).symm
  let S_hi := S.filter (b + 1 ≤ ·)
  let S_lo := S.filter (· < b + 1)
  have hS_lo_sum : ∑ j ∈ S_lo, 2 ^ j = n % 2 ^ (b + 1) := by
    have hbN : b + 1 ≤ N := le_max_right _ _
    have hsplit : Finset.range N = Finset.range (b + 1) ∪ Finset.Ico (b + 1) N := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (b + 1)) (Finset.Ico (b + 1) N) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hn_eq : n = (∑ j ∈ Finset.Ico (b + 1) N, binDigit n j * 2 ^ j) +
        ∑ j ∈ Finset.range (b + 1), binDigit n j * 2 ^ j := by
      conv_lhs => rw [eq_sum_binDigit_mul_two_pow n N hnN]
      rw [hsplit, Finset.sum_union hdisj, add_comm]
    have hlo_lt : ∑ j ∈ Finset.range (b + 1), binDigit n j * 2 ^ j < 2 ^ (b + 1) := by
      have hle : ∑ j ∈ Finset.range (b + 1), binDigit n j * 2 ^ j ≤
          ∑ j ∈ Finset.range (b + 1), 2 ^ j :=
        Finset.sum_le_sum fun j _ ↦ by
          rcases binDigit_eq_zero_or_one n j with h | h <;> simp [h]
      have hrange := sum_two_pow_range (b + 1); omega
    have hdvd : 2 ^ (b + 1) ∣ ∑ j ∈ Finset.Ico (b + 1) N, binDigit n j * 2 ^ j :=
      Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right
        (pow_dvd_pow 2 (Finset.mem_Ico.mp hj).1) _
    have hmod_eq : n % 2 ^ (b + 1) = ∑ j ∈ Finset.range (b + 1), binDigit n j * 2 ^ j := by
      obtain ⟨q, hq⟩ := hdvd
      conv_lhs => rw [hn_eq, hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo_lt]
    rw [hmod_eq]
    have hS_lo_eq : S_lo = (Finset.range (b + 1)).filter (fun j ↦ binDigit n j = 1) := by
      ext j; simp only [S_lo, S, Finset.mem_filter, Finset.mem_range]; omega
    rw [hS_lo_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases binDigit_eq_zero_or_one n j with h | h <;> simp [h]
  have hS_split : S = S_lo ∪ S_hi := by
    ext j; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    by_cases hjb : j < b + 1 <;> simp [hjb] <;> omega
  have hS_disj : Disjoint S_lo S_hi :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [S_lo, S_hi, Finset.mem_filter] at h1 h2; omega
  conv_lhs => rw [← hS_sum]
  conv_rhs => rw [← hS_lo_sum]
  rw [natCast_mul_fejerKernel_eq_sum_bits S x,
    natCast_mul_fejerKernel_eq_sum_bits S_lo x, hS_split, Finset.sum_union hS_disj]
  have hhi_zero : ∑ k ∈ S_hi, (∏ j ∈ (S_lo ∪ S_hi).filter (k < ·), walsh (2 ^ j) x) *
      ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
        ((∑ j ∈ (S_lo ∪ S_hi).filter (· < k), 2 ^ j : ℕ) : ℝ) *
          dirichletKernel (2 ^ k) x) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkb : b + 1 ≤ k := (Finset.mem_filter.mp hk).2
      rw [fejerKernel_two_pow_eq_zero_of_shellPairCoset hab (by omega) hx,
        dirichletKernel_two_pow_eq_zero_of_shellPairCoset hab (hab.trans (by omega)) hx]
      ring
  rw [hhi_zero, add_zero]
  have hlo_factor : ∑ k ∈ S_lo, (∏ j ∈ (S_lo ∪ S_hi).filter (k < ·), walsh (2 ^ j) x) *
      ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
        ((∑ j ∈ (S_lo ∪ S_hi).filter (· < k), 2 ^ j : ℕ) : ℝ) *
          dirichletKernel (2 ^ k) x) =
      (∏ j ∈ S_hi, walsh (2 ^ j) x) *
        ∑ k ∈ S_lo, (∏ j ∈ S_lo.filter (k < ·), walsh (2 ^ j) x) *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            ((∑ j ∈ S_lo.filter (· < k), 2 ^ j : ℕ) : ℝ) *
              dirichletKernel (2 ^ k) x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkb : k < b + 1 := (Finset.mem_filter.mp hk).2
    have hf_hi : (S_lo ∪ S_hi).filter (k < ·) = S_hi ∪ S_lo.filter (k < ·) := by
      ext j; dsimp only [S_lo, S_hi]; simp only [Finset.mem_filter, Finset.mem_union]
      by_cases hjS : j ∈ S <;> by_cases hjb : j < b + 1 <;> simp [hjS, hjb] <;> omega
    have hf_disj : Disjoint S_hi (S_lo.filter (k < ·)) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [S_lo, S_hi, Finset.mem_filter] at h1 h2; omega
    have hf_lo : (S_lo ∪ S_hi).filter (· < k) = S_lo.filter (· < k) := by
      ext j; dsimp only [S_lo, S_hi]; simp only [Finset.mem_filter, Finset.mem_union]
      (by_cases hjS : j ∈ S <;> by_cases hjb : j < b + 1 <;> simp [hjS, hjb]); omega
    rw [hf_hi, Finset.prod_union hf_disj, hf_lo]; ring
  rw [hlo_factor, abs_mul, Finset.abs_prod,
    Finset.prod_eq_one (fun j _ ↦ abs_walsh _ _), one_mul]

private theorem mod_two_pow_succ_eq_of_digits {n l : ℕ} (hl : 1 ≤ l) (hnl : binDigit n l = 1)
    (hnl1 : binDigit n (l - 1) = 0) :
    n % 2 ^ (l + 1) = 2 ^ l + n % 2 ^ (l - 1) := by
  have h1 : n % 2 ^ (l + 1) = 2 ^ l * (n % 2 ^ (l + 1) / 2 ^ l) + n % 2 ^ l := by
    have := Nat.mod_add_div (n % 2 ^ (l + 1)) (2 ^ l)
    rw [Nat.mod_mod_of_dvd n (pow_dvd_pow 2 (Nat.le_succ l))] at this; omega
  have hq1 : n % 2 ^ (l + 1) / 2 ^ l = 1 := by
    have hpow : 2 ^ (l + 1) = 2 ^ l * 2 := by rw [pow_succ]
    rw [hpow, Nat.mod_mul_right_div_self]; exact hnl
  have h2 : n % 2 ^ l = 2 ^ (l - 1) * (n % 2 ^ l / 2 ^ (l - 1)) + n % 2 ^ (l - 1) := by
    have := Nat.mod_add_div (n % 2 ^ l) (2 ^ (l - 1))
    rw [Nat.mod_mod_of_dvd n (pow_dvd_pow 2 (Nat.sub_le l 1))] at this; omega
  have hq2 : n % 2 ^ l / 2 ^ (l - 1) = 0 := by
    have hpow : 2 ^ l = 2 ^ (l - 1) * 2 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hl; simp [pow_succ]
    rw [hpow, Nat.mod_mul_right_div_self]; exact hnl1
  rw [hq1, mul_one] at h1
  rw [hq2, mul_zero, zero_add] at h2
  omega

/-- Tephnadze's kernel lower bound on `lowerTestSet l`, valid whenever
`1 ≤ l` or `t = 0` (i.e., excluding `(0, t) ∈ blockPairs n` with `1 ≤ t`, where `n ≡ 3 (mod 4)`). -/
theorem lower_bound_fejerKernel_lowerTestSet {n l t : ℕ} (hp : (l, t) ∈ blockPairs n)
    (hl : 1 ≤ l ∨ t = 0) {x : CantorDyadicGroup} (hx : x ∈ lowerTestSet l) :
    (2 : ℝ) ^ ((2 * l : ℤ) - 4) ≤ (n : ℝ) * |fejerKernel n x| := by
  have hpos_n : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [← abs_of_nonneg hpos_n, ← abs_mul]
  have hp' := mem_blockPairs_iff.mp hp
  rcases hl with hl1 | rfl
  · rw [lowerTestSet_of_pos hl1] at hx
    have hlt_l : l - 1 < l := by omega
    rw [abs_natCast_mul_fejerKernel_eq_mod hlt_l hx n]
    have hnl : binDigit n l = 1 :=
      (binDigit_eq_one_iff_testBit n l).mpr (hp'.2.1 l (Finset.left_mem_Icc.mpr hp'.1))
    have hnl1 : binDigit n (l - 1) = 0 := by
      rcases hp'.2.2.1 with h0 | hf
      · omega
      · exact (binDigit_eq_zero_iff_testBit n (l - 1)).mpr hf
    rw [mod_two_pow_succ_eq_of_digits hl1 hnl hnl1]
    set r := n % 2 ^ (l - 1)
    have hr_lt : r < 2 ^ (l - 1) := Nat.mod_lt n (by positivity)
    have hr_lt_l : r < 2 ^ l := hr_lt.trans (Nat.pow_lt_pow_right (by omega) hlt_l)
    have hmain : (2 : ℝ) ^ l * fejerKernel (2 ^ l) x = (2 : ℝ) ^ (2 * l - 2) := by
      rw [fejerKernel_two_pow_of_shellPairCoset_mid hlt_l hlt_l le_rfl hx]
      have hpow : (2 : ℝ) ^ l * (2 : ℝ) ^ (l - 1) = 2 * (2 : ℝ) ^ (2 * l - 2) := by
        rw [← pow_add, show l + (l - 1) = (2 * l - 2) + 1 by omega, pow_succ']
      linarith
    have hdir0 : dirichletKernel (2 ^ l) x = 0 :=
      dirichletKernel_two_pow_eq_zero_of_shellPairCoset hlt_l hlt_l hx
    have h2l_bound : (2 : ℝ) ^ ((2 * l : ℤ) - 4) ≤ (2 : ℝ) ^ (2 * l - 2) / 2 := by
      have hpow : (2 : ℝ) ^ ((2 * l : ℤ) - 4) ≤ (2 : ℝ) ^ ((2 * l : ℤ) - 3) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have heq : (2 : ℝ) ^ (2 * l - 2) = 2 * (2 : ℝ) ^ ((2 * l : ℤ) - 3) := by
        rw [← zpow_natCast, show ((2 * l - 2 : ℕ) : ℤ) = ((2 * l : ℤ) - 3) + 1 by omega,
          zpow_add₀ (by norm_num), zpow_one]; ring
      linarith
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · rw [hr0, add_zero]
      push_cast; rw [hmain, abs_of_nonneg (by positivity)]
      have : (0 : ℝ) < (2 : ℝ) ^ (2 * l - 2) := by positivity
      linarith
    · rw [fejerKernel_add_two_pow (Nat.pos_of_ne_zero hr_ne) hr_lt_l x, hmain, hdir0,
        mul_zero, add_zero]
      have hx_sub : x ∈ dyadicSubgroup (l - 1) :=
        mem_dyadicSubgroup_of_shellPairCoset hlt_l le_rfl hx
      have hr_val : ((r : ℕ) : ℝ) * fejerKernel r x = (r : ℝ) * ((r : ℝ) + 1) / 2 :=
        natCast_mul_fejerKernel_of_mem_dyadicSubgroup hr_lt.le hx_sub
      have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ (l - 1) - 1 := by
        have : (r : ℝ) + 1 ≤ (2 : ℝ) ^ (l - 1) := by exact_mod_cast hr_lt
        linarith
      have hr_sq : (r : ℝ) * ((r : ℝ) + 1) / 2 ≤ (2 : ℝ) ^ (2 * l - 2) / 2 := by
        have hpos_r : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hpow : (2 : ℝ) ^ (l - 1) * (2 : ℝ) ^ (l - 1) = (2 : ℝ) ^ (2 * l - 2) := by
          rw [← pow_add, show (l - 1) + (l - 1) = 2 * l - 2 by omega]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (l - 1) by positivity]
      have habs_w : |walsh (2 ^ l) x * (((r : ℕ) : ℝ) * fejerKernel r x)| ≤
          (2 : ℝ) ^ (2 * l - 2) / 2 := by
        rw [abs_mul, abs_walsh, one_mul, hr_val, abs_of_nonneg (by positivity)]
        exact hr_sq
      have htri := abs_add_le
        ((2 : ℝ) ^ (2 * l - 2) + walsh (2 ^ l) x * (((r : ℕ) : ℝ) * fejerKernel r x))
        (-(walsh (2 ^ l) x * (((r : ℕ) : ℝ) * fejerKernel r x)))
      rw [add_neg_cancel_right, abs_neg, abs_of_nonneg (by positivity)] at htri
      linarith
  · have hl0 : l = 0 := Nat.eq_zero_of_le_zero hp'.1
    subst hl0
    rw [lowerTestSet_zero] at hx
    rw [abs_natCast_mul_fejerKernel_eq_mod (by decide : 0 < 1) hx n]
    have hn0 : binDigit n 0 = 1 :=
      (binDigit_eq_one_iff_testBit n 0).mpr (hp'.2.1 0 (Finset.left_mem_Icc.mpr hp'.1))
    have hn1 : binDigit n 1 = 0 := (binDigit_eq_zero_iff_testBit n 1).mpr hp'.2.2.2
    have hmod4 : n % 2 ^ (1 + 1) = 1 := by
      have h1 : n % 4 = 2 * (n % 4 / 2) + n % 2 := by
        have := Nat.mod_add_div (n % 4) 2
        omega
      have hq : n % 4 / 2 = 0 := by
        have : n % 4 / 2 = (n / 2) % 2 := by omega
        simpa [binDigit_def, this] using hn1
      have hr : n % 2 = 1 := by simpa [binDigit_def] using hn0
      change n % 4 = 1; omega
    rw [hmod4]; norm_num

/-- Sharpness counterexample for `lowerTestSet 0 = I_2(e_0 + e_1)` when `n = 3`
(`(0, 1) ∈ blockPairs 3`): `3 * |K_3(e_0 + e_1)| = 0 < 2^{-4}, 2^{-5}`. -/
theorem not_lower_bound_fejerKernel_lowerTestSet_three :
    (0, 1) ∈ blockPairs 3 ∧ (basisElem 0 + basisElem 1) ∈ lowerTestSet 0 ∧
      (3 : ℝ) * |fejerKernel 3 (basisElem 0 + basisElem 1)| <
        (2 : ℝ) ^ ((2 * (0 : ℕ) : ℤ) - 4) ∧
      (3 : ℝ) * |fejerKernel 3 (basisElem 0 + basisElem 1)| <
        (2 : ℝ) ^ ((2 * (0 : ℕ) : ℤ) - 5) := by
  refine ⟨mem_blockPairs_iff.mpr ⟨by decide, fun k hk ↦ ?_, Or.inl rfl, rfl⟩, ?_, ?_⟩
  · rcases Finset.mem_Icc.mp hk with ⟨hk0, hk1⟩; interval_cases k <;> decide
  · rw [lowerTestSet_zero, shellPairCoset_def]; exact self_mem_dyadicCoset _ _
  · set x := basisElem 0 + basisElem 1
    have hx0 : x 0 = 1 := by simp [x, basisElem_apply]
    have hx1 : x 1 = 1 := by simp [x, basisElem_apply]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hw0 : walsh 0 x = 1 := walsh_zero x
    have hw1 : walsh 1 x = -1 := by
      have := walsh_two_pow 0 x; rw [pow_zero, hx0, hv1] at this; norm_num at this; exact this
    have hw2 : walsh 2 x = -1 := by
      have := walsh_two_pow 1 x; rw [pow_one, hx1, hv1] at this; norm_num at this; exact this
    have h3 : (3 : ℝ) * fejerKernel 3 x = 0 := by
      have := natCast_mul_fejerKernel (by decide : 1 ≤ 3) x
      push_cast at this; rw [this]
      simp [Finset.sum_range_succ, dirichletKernel_def, hw0, hw1, hw2]
    have habs : (3 : ℝ) * |fejerKernel 3 x| = 0 := by
      rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), ← abs_mul, h3, abs_zero]
    rw [habs]
    constructor <;> norm_num

/-- Proposition 1: lower bound on `n |K_n(x)|` over the upper endpoint test set
`E_{t_i} = I_{t_i + 3}(e_{t_i + 1} + e_{t_i + 2})`. -/
theorem lower_bound_fejerKernel_upperTestSet {n l t : ℕ} (hp : (l, t) ∈ blockPairs n)
    {x : CantorDyadicGroup} (hx : x ∈ upperTestSet t) :
    (2 : ℝ) ^ ((2 * t : ℤ) - 2) ≤ (n : ℝ) * |fejerKernel n x| := by
  classical
  have hp' := mem_blockPairs_iff.mp hp
  by_cases htb2 : n.testBit (t + 2) = true
  · let T := (Finset.Icc (t + 2) (highBit n + t + 2)).filter
      (fun u ↦ ∀ k ∈ Finset.Icc (t + 2) u, n.testBit k = true)
    have ht2_mem : t + 2 ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_rfl, by omega⟩, fun k hk ↦ ?_⟩
      obtain ⟨hk1, hk2⟩ := hk
      obtain rfl := le_antisymm hk2 hk1; exact htb2
    have ht'_mem := Finset.max'_mem T ⟨t + 2, ht2_mem⟩
    set t' := T.max' ⟨t + 2, ht2_mem⟩
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at ht'_mem
    obtain ⟨⟨ht2_le, ht'_le⟩, ht'_all⟩ := ht'_mem
    have ht'_next : n.testBit (t' + 1) = false := by
      by_cases htop : t' = highBit n + t + 2
      · rw [htop]; exact eq_false_of_highBit_lt (by omega)
      · cases hb : n.testBit (t' + 1)
        · rfl
        · exfalso
          have hmem_succ : t' + 1 ∈ T := by
            simp only [T, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, fun k hk ↦ ?_⟩
            obtain ⟨hk1, hk2⟩ := hk
            rcases eq_or_lt_of_le hk2 with rfl | hlt
            · exact hb
            · exact ht'_all k ⟨hk1, by omega⟩
          have := Finset.le_max' T (t' + 1) hmem_succ
          omega
    have hp2 : (t + 2, t') ∈ blockPairs n := mem_blockPairs_iff.mpr
      ⟨ht2_le, fun k hk ↦ ht'_all k (Finset.mem_Icc.mp hk),
        Or.inr (by simpa using hp'.2.2.2), ht'_next⟩
    have hx_lo : x ∈ lowerTestSet (t + 2) := by
      rw [lowerTestSet_of_pos (by omega)]; simpa [upperTestSet_def] using hx
    have hlow := lower_bound_fejerKernel_lowerTestSet hp2 (Or.inl (by omega)) hx_lo
    have hexp : (2 : ℝ) ^ ((2 * t : ℤ) - 2) ≤ (2 : ℝ) ^ ((2 * (t + 2) : ℤ) - 4) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact hexp.trans hlow
  · have htb2_f : n.testBit (t + 2) = false := Bool.eq_false_iff.mpr htb2
    have hpos_n : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [← abs_of_nonneg hpos_n, ← abs_mul]
    rw [upperTestSet_def] at hx
    rw [abs_natCast_mul_fejerKernel_eq_mod (by omega : t + 1 < t + 2) hx n]
    have hbit : ∀ r : ℕ, n % 2 ^ (r + 1) = 2 ^ r * binDigit n r + n % 2 ^ r := fun r ↦ by
      have hd := Nat.mod_add_div (n % 2 ^ (r + 1)) (2 ^ r)
      rw [Nat.mod_mod_of_dvd n (pow_dvd_pow 2 (Nat.le_succ r)),
        show 2 ^ (r + 1) = 2 ^ r * 2 by rw [pow_succ], Nat.mod_mul_right_div_self,
        ← binDigit_def] at hd
      exact hd.symm.trans (Nat.add_comm _ _)
    have hmod_eq : n % 2 ^ (t + 3) = 2 ^ t + n % 2 ^ t := by
      have ha := hbit (t + 2)
      have hb := hbit (t + 1)
      have hc := hbit t
      rw [(binDigit_eq_zero_iff_testBit n (t + 2)).mpr htb2_f, mul_zero, zero_add] at ha
      rw [(binDigit_eq_zero_iff_testBit n (t + 1)).mpr hp'.2.2.2, mul_zero, zero_add] at hb
      rw [(binDigit_eq_one_iff_testBit n t).mpr
        (hp'.2.1 t (Finset.right_mem_Icc.mpr hp'.1)), mul_one] at hc
      rw [ha, hb, hc]
    rw [hmod_eq]
    set m := n % 2 ^ t
    have hm_lt : m < 2 ^ t := Nat.mod_lt n (by positivity)
    have hx_sub : x ∈ dyadicSubgroup t :=
      mem_dyadicSubgroup_of_shellPairCoset (by omega : t + 1 < t + 2) (by omega) hx
    have hmain : (2 : ℝ) ^ t * fejerKernel (2 ^ t) x =
        (2 : ℝ) ^ (2 * t) / 2 + (2 : ℝ) ^ t / 2 := by
      rw [fejerKernel_two_pow_of_mem_dyadicSubgroup hx_sub]
      have hpow : (2 : ℝ) ^ t * (2 : ℝ) ^ t = (2 : ℝ) ^ (2 * t) := by rw [← pow_add]; ring
      linarith
    have hdir : dirichletKernel (2 ^ t) x = (2 : ℝ) ^ t := by
      rw [dirichletKernel_two_pow, ite_eq_left_iff.mpr (fun nh ↦ absurd hx_sub nh)]
    have h2t_bound : (2 : ℝ) ^ ((2 * t : ℤ) - 2) ≤ (2 : ℝ) ^ (2 * t) / 4 := by
      have heq : (2 : ℝ) ^ (2 * t) = 4 * (2 : ℝ) ^ ((2 * t : ℤ) - 2) := by
        rw [← zpow_natCast, show ((2 * t : ℕ) : ℤ) = ((2 * t : ℤ) - 2) + 2 by omega,
          zpow_add₀ (by norm_num)]; norm_num; ring
      linarith
    rcases eq_or_lt_of_le hp'.1 with hlt_eq | hlt_lt
    · obtain rfl : t = l := hlt_eq.symm
      rcases eq_or_ne t 0 with rfl | ht0
      · have hm0 : m = 0 := Nat.mod_one n
        rw [hm0]; norm_num
      · have hm_lt1 : m < 2 ^ (t - 1) := by
          have hmod_t : n % 2 ^ t = n % 2 ^ (t - 1) := by
            have hd : n % 2 ^ t = 2 ^ (t - 1) * (n % 2 ^ t / 2 ^ (t - 1)) + n % 2 ^ (t - 1) := by
              have := Nat.mod_add_div (n % 2 ^ t) (2 ^ (t - 1))
              rw [Nat.mod_mod_of_dvd n (pow_dvd_pow 2 (Nat.sub_le t 1))] at this; omega
            have hqd : n % 2 ^ t / 2 ^ (t - 1) = 0 := by
              have hpow : 2 ^ t = 2 ^ (t - 1) * 2 := by
                obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero ht0)
                simp [pow_succ]
              rw [hpow, Nat.mod_mul_right_div_self]
              rcases hp'.2.2.1 with h0 | hf
              · omega
              · exact (binDigit_eq_zero_iff_testBit n (t - 1)).mpr hf
            rw [hqd, mul_zero, zero_add] at hd; exact hd
          rw [show m = n % 2 ^ (t - 1) from hmod_t]; exact Nat.mod_lt n (by positivity)
        rcases eq_or_ne m 0 with hm0 | hm_ne
        · rw [hm0, add_zero]; push_cast
          rw [hmain, abs_of_nonneg (by positivity)]
          have : (0 : ℝ) < (2 : ℝ) ^ (2 * t) := by positivity
          have : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
          linarith
        · rw [fejerKernel_add_two_pow (Nat.pos_of_ne_zero hm_ne) hm_lt x, hmain, hdir]
          have hm_val : ((m : ℕ) : ℝ) * fejerKernel m x = (m : ℝ) * ((m : ℝ) + 1) / 2 :=
            natCast_mul_fejerKernel_of_mem_dyadicSubgroup hm_lt.le hx_sub
          have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (t - 1) - 1 := by
            have : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (t - 1) := by exact_mod_cast hm_lt1
            linarith
          have hm_sq : (m : ℝ) * ((m : ℝ) + 1) / 2 ≤ (2 : ℝ) ^ (2 * t) / 8 := by
            have hpow1 : (2 : ℝ) ^ (t - 1) * (2 : ℝ) ^ (t - 1) = (2 : ℝ) ^ (2 * t - 2) := by
              rw [← pow_add, show (t - 1) + (t - 1) = 2 * t - 2 by omega]
            have hpow2 : (2 : ℝ) ^ (2 * t) = 4 * (2 : ℝ) ^ (2 * t - 2) := by
              have : 2 * t = (2 * t - 2) + 2 := by omega
              rw [this, pow_add]; norm_num; ring
            have hpos_m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (t - 1) by positivity]
          have habs_w : |walsh (2 ^ t) x * (((m : ℕ) : ℝ) * fejerKernel m x)| ≤
              (2 : ℝ) ^ (2 * t) / 8 := by
            rw [abs_mul, abs_walsh, one_mul, hm_val, abs_of_nonneg (by positivity)]
            exact hm_sq
          have htri := abs_add_le
            ((2 : ℝ) ^ (2 * t) / 2 + (2 : ℝ) ^ t / 2 + (m : ℝ) * (2 : ℝ) ^ t +
              walsh (2 ^ t) x * (((m : ℕ) : ℝ) * fejerKernel m x))
            (-(walsh (2 ^ t) x * (((m : ℕ) : ℝ) * fejerKernel m x)))
          rw [add_neg_cancel_right, abs_neg, abs_of_nonneg (by positivity)] at htri
          have : (0 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ t := by positivity
          have : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
          have : (0 : ℝ) < (2 : ℝ) ^ (2 * t) := by positivity
          linarith
    · have ht1 : 1 ≤ t := by omega
      have htb_t1 : binDigit n (t - 1) = 1 :=
        (binDigit_eq_one_iff_testBit n (t - 1)).mpr
          (hp'.2.1 (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      have hm_ge : 2 ^ (t - 1) ≤ m := by
        have hd : m = 2 ^ (t - 1) * (m / 2 ^ (t - 1)) + m % 2 ^ (t - 1) :=
          (Nat.mod_add_div m (2 ^ (t - 1))).symm.trans (by ring)
        have hqd : m / 2 ^ (t - 1) = 1 := by
          have hpow : 2 ^ t = 2 ^ (t - 1) * 2 := by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht1; simp [pow_succ]
          dsimp only [m]; rw [hpow, Nat.mod_mul_right_div_self]; exact htb_t1
        rw [hqd, mul_one] at hd; omega
      rw [fejerKernel_add_two_pow (Nat.one_le_two_pow.trans hm_ge) hm_lt x, hmain, hdir]
      have hm_val : ((m : ℕ) : ℝ) * fejerKernel m x = (m : ℝ) * ((m : ℝ) + 1) / 2 :=
        natCast_mul_fejerKernel_of_mem_dyadicSubgroup hm_lt.le hx_sub
      have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ t - 1 := by
        have : (m : ℝ) + 1 ≤ (2 : ℝ) ^ t := by exact_mod_cast hm_lt
        linarith
      have hm_sq : (m : ℝ) * ((m : ℝ) + 1) / 2 ≤ (2 : ℝ) ^ (2 * t) / 2 := by
        have hpow : (2 : ℝ) ^ t * (2 : ℝ) ^ t = (2 : ℝ) ^ (2 * t) := by rw [← pow_add]; ring
        have hpos_m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ t by positivity]
      have hm_ge_r : (2 : ℝ) ^ (2 * t) / 2 ≤ (m : ℝ) * (2 : ℝ) ^ t := by
        have h1 : (2 : ℝ) ^ (t - 1) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        have h2 : (2 : ℝ) ^ (t - 1) * (2 : ℝ) ^ t = (2 : ℝ) ^ (2 * t) / 2 := by
          rw [← pow_add, show (t - 1) + t = (2 * t - 1) by omega]
          have h2t1 : 2 * t = (2 * t - 1) + 1 := by omega
          have : (2 : ℝ) ^ (2 * t) = 2 * (2 : ℝ) ^ (2 * t - 1) := by
            conv_lhs => rw [h2t1, pow_succ']
          linarith
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ t by positivity]
      have habs_w : |walsh (2 ^ t) x * (((m : ℕ) : ℝ) * fejerKernel m x)| ≤
          (2 : ℝ) ^ (2 * t) / 2 := by
        rw [abs_mul, abs_walsh, one_mul, hm_val, abs_of_nonneg (by positivity)]
        exact hm_sq
      have htri := abs_add_le
        ((2 : ℝ) ^ (2 * t) / 2 + (2 : ℝ) ^ t / 2 + (m : ℝ) * (2 : ℝ) ^ t +
          walsh (2 ^ t) x * (((m : ℕ) : ℝ) * fejerKernel m x))
        (-(walsh (2 ^ t) x * (((m : ℕ) : ℝ) * fejerKernel m x)))
      rw [add_neg_cancel_right, abs_neg, abs_of_nonneg (by positivity)] at htri
      have : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have : (0 : ℝ) < (2 : ℝ) ^ (2 * t) := by positivity
      linarith

/-- Corollary 1: uniform lower bound `2^{2t_i - 5}` on `E_{t_i}` and
`2^{2l_i - 5}` on `E_{l_i}`. -/
theorem lower_bound_fejerKernel_endpoints {n l t : ℕ} (hp : (l, t) ∈ blockPairs n)
    (hl : 1 ≤ l ∨ t = 0) :
    (∀ x ∈ upperTestSet t, (2 : ℝ) ^ ((2 * t : ℤ) - 5) ≤ (n : ℝ) * |fejerKernel n x|) ∧
      (∀ x ∈ lowerTestSet l, (2 : ℝ) ^ ((2 * l : ℤ) - 5) ≤ (n : ℝ) * |fejerKernel n x|) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans
      (lower_bound_fejerKernel_upperTestSet hp hx)
  · exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans
      (lower_bound_fejerKernel_lowerTestSet hp hl hx)

/-! ### 4. Proposition 2 and Localized `I_M`-Integral Corollary -/

private theorem fejerKernel_two_pow_sub_one_eq_zero_of_two_ones_local {n k l : ℕ} (hkl : k < l)
    (hln : l < n) {x : CantorDyadicGroup} (hxk : x k = 1) (hxl : x l = 1)
    (hx0 : ∀ i ≤ l, i ≠ k → i ≠ l → x i = 0) :
    ((2 ^ n - 1 : ℕ) : ℝ) * fejerKernel (2 ^ n - 1) x = 0 := by
  let y : CantorDyadicGroup := basisElem k + basisElem l
  have hxy : ∀ i ≤ l, x i = y i := fun i hil ↦ by
    by_cases hik : i = k
    · subst hik; simp [y, hxk, hkl.ne]
    · by_cases hil' : i = l
      · subst hil'; simp [y, hxl, hkl.ne']
      · simp [y, hik, hil', hx0 i hil hik hil']
  have hker_eq : ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * fejerKernel (2 ^ (l + 1) - 1) x =
      ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * fejerKernel (2 ^ (l + 1) - 1) y := by
    have hlt : 2 ^ (l + 1) - 1 ≤ 2 ^ (l + 1) := Nat.sub_le _ _
    have hpos : 1 ≤ 2 ^ (l + 1) - 1 := by
      have : 2 ^ 1 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    rw [natCast_mul_fejerKernel hpos, natCast_mul_fejerKernel hpos]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m + 1 < 2 ^ (l + 1) := by have := Finset.mem_range.mp hm; omega
    simp only [dirichletKernel_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < 2 ^ (l + 1) := (Finset.mem_range.mp hj).trans hm_lt
    rw [walsh_eq_prod_of_lt_two_pow hj_lt x, walsh_eq_prod_of_lt_two_pow hj_lt y]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hxy i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have hy_zero : fejerKernel (2 ^ (l + 1)) y = 0 := by
    rw [fejerKernel_two_pow]
    split_ifs with hsub hex
    · exfalso
      have h0 := mem_dyadicSubgroup_iff.mp hsub k (Nat.lt_succ_of_lt hkl)
      simp [y, hkl.ne] at h0
    · obtain ⟨ht, hyt⟩ := Classical.choose_spec hex
      set s := Classical.choose hex
      exfalso
      by_cases hsk : s = k
      · rw [hsk] at hyt; have := mem_dyadicCoset_iff.mp hyt l (Nat.lt_succ_self l)
        simp [y, hkl.ne'] at this
      · have := mem_dyadicCoset_iff.mp hyt k (Nat.lt_succ_of_lt hkl)
        simp [y, hkl.ne, Ne.symm hsk] at this
    · rfl
  have hsub_zero : ((2 ^ (l + 1) - 1 : ℕ) : ℝ) * fejerKernel (2 ^ (l + 1) - 1) x = 0 := by
    have hle_y := abs_mul_fejerKernel_two_pow_sub_one_le (l + 1) y
    rw [hy_zero, mul_zero, mul_zero] at hle_y
    rw [hker_eq]; exact abs_nonpos_iff.mp hle_y
  rw [fejerKernel_two_pow_sub_one (by omega) x]
  have htrunc : ∑ m ∈ Finset.range n,
      (∏ j ∈ Finset.Ico (m + 1) n, walsh (2 ^ j) x) *
        ((2 : ℝ) ^ m * fejerKernel (2 ^ m) x +
          ((2 ^ m - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ m) x) =
      ∑ m ∈ Finset.range (l + 1),
        (∏ j ∈ Finset.Ico (m + 1) n, walsh (2 ^ j) x) *
          ((2 : ℝ) ^ m * fejerKernel (2 ^ m) x +
            ((2 ^ m - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ m) x) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hln)) fun m _ hm ↦ ?_
    have hlm : l < m := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hm))
    have hf0 : fejerKernel (2 ^ m) x = 0 := by
      rw [fejerKernel_two_pow]
      split_ifs with hsub hex
      · exfalso
        have h0 := mem_dyadicSubgroup_iff.mp hsub k (hkl.trans hlm)
        exact absurd (hxk.symm.trans h0) (by decide)
      · obtain ⟨ht, hxs⟩ := Classical.choose_spec hex
        set s := Classical.choose hex
        exfalso
        by_cases hsk : s = k
        · rw [hsk] at hxs; have := mem_dyadicCoset_iff.mp hxs l hlm; simp [hxl, hkl.ne'] at this
        · have := mem_dyadicCoset_iff.mp hxs k (hkl.trans hlm); simp [hxk, Ne.symm hsk] at this
      · rfl
    have hd0 : dirichletKernel (2 ^ m) x = 0 := by
      rw [dirichletKernel_two_pow]
      exact ite_eq_right_iff.mpr fun hsub ↦ by
        have := mem_dyadicSubgroup_iff.mp hsub k (hkl.trans hlm); simp [hxk] at this
    simp [hf0, hd0]
  rw [htrunc]
  have hfactor : ∑ m ∈ Finset.range (l + 1),
      (∏ j ∈ Finset.Ico (m + 1) n, walsh (2 ^ j) x) *
        ((2 : ℝ) ^ m * fejerKernel (2 ^ m) x +
          ((2 ^ m - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ m) x) =
      (∏ j ∈ Finset.Ico (l + 1) n, walsh (2 ^ j) x) *
        (((2 ^ (l + 1) - 1 : ℕ) : ℝ) * fejerKernel (2 ^ (l + 1) - 1) x) := by
    rw [fejerKernel_two_pow_sub_one (by omega : 1 ≤ l + 1) x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hml : m + 1 ≤ l + 1 := Finset.mem_range.mp hm
    rw [← mul_assoc, mul_comm (∏ j ∈ Finset.Ico (l + 1) n, walsh (2 ^ j) x),
      Finset.prod_Ico_consecutive _ hml hln]
  rw [hfactor, hsub_zero, mul_zero]

private theorem sum_three_four_pow_sub_two_pow (u : ℕ) :
    ∑ k ∈ Finset.range u, ((3 * (4 : ℝ) ^ k - (2 : ℝ) ^ k) / 2) =
      ((4 : ℝ) ^ u - (2 : ℝ) ^ u) / 2 := by
  induction u with
  | zero => simp
  | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ, pow_succ]; ring

private theorem abs_mul_fejerKernel_two_pow_succ_sub_one_le (t : ℕ)
    (x : CantorDyadicGroup) :
    |((2 ^ (t + 1) - 1 : ℕ) : ℝ) * fejerKernel (2 ^ (t + 1) - 1) x| ≤
      4 * ((2 : ℝ) ^ t * fejerKernel (2 ^ t) x) := by
  by_cases hxsub : x ∈ dyadicSubgroup (t + 1)
  · have hxsub_t : x ∈ dyadicSubgroup t := dyadicSubgroup_antitone (Nat.le_succ t) hxsub
    rw [natCast_mul_fejerKernel_of_mem_dyadicSubgroup (Nat.sub_le _ _) hxsub,
      fejerKernel_two_pow_of_mem_dyadicSubgroup hxsub_t,
      Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rw [abs_of_nonneg (by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := one_le_pow₀ (by norm_num)
      positivity)]
    have h2t1 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ']
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ t by positivity]
  · by_cases hex_t : x ∈ dyadicCoset (t + 1) (basisElem t)
    · have hxsub_t : x ∈ dyadicSubgroup t := mem_dyadicSubgroup_iff.mpr fun i hi ↦ by
        have := mem_dyadicCoset_iff.mp hex_t i (Nat.lt_succ_of_lt hi)
        simpa [hi.ne] using this
      rw [fejerKernel_two_pow_of_mem_dyadicSubgroup hxsub_t,
        fejerKernel_two_pow_sub_one (Nat.succ_pos t) x, Finset.sum_range_succ]
      have hxt_val : x t = 1 := by simpa using mem_dyadicCoset_iff.mp hex_t t (Nat.lt_succ_self t)
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      have hwt : walsh (2 ^ t) x = -1 := by rw [walsh_two_pow, hxt_val, hv1]; norm_num
      have hterm_lo : ∀ k ∈ Finset.range t,
          (∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x) *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
          -((3 * (4 : ℝ) ^ k - (2 : ℝ) ^ k) / 2) := fun k hk ↦ by
        have hkt : k < t := Finset.mem_range.mp hk
        have hxsub_k : x ∈ dyadicSubgroup k := dyadicSubgroup_antitone hkt.le hxsub_t
        have hprod : ∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x = -1 := by
          rw [← Finset.prod_Ico_consecutive _ (Nat.succ_le_of_lt hkt) (Nat.le_succ t),
            Finset.prod_Ico_succ_top (le_refl t), Finset.Ico_self, Finset.prod_empty, one_mul,
            hwt, Finset.prod_eq_one fun j hj ↦ by
              have hjt : j < t := (Finset.mem_Ico.mp hj).2
              exact walsh_eq_one_of_mem_dyadicFirstCoset (Nat.pow_lt_pow_right (by norm_num) hjt)
                hxsub_t]
          ring
        rw [hprod, fejerKernel_two_pow_of_mem_dyadicSubgroup hxsub_k,
          dirichletKernel_two_pow, ite_eq_left_iff.mpr (fun nh ↦ absurd hxsub_k nh),
          Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        linarith
      have hsum_lo : ∑ k ∈ Finset.range t,
          (∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x) *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
          -(((4 : ℝ) ^ t - (2 : ℝ) ^ t) / 2) := by
        rw [Finset.sum_congr rfl hterm_lo, Finset.sum_neg_distrib, sum_three_four_pow_sub_two_pow]
      have hterm_t : (∏ j ∈ Finset.Ico (t + 1) (t + 1), walsh (2 ^ j) x) *
          ((2 : ℝ) ^ t * fejerKernel (2 ^ t) x +
            ((2 ^ t - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ t) x) =
          (3 * (4 : ℝ) ^ t - (2 : ℝ) ^ t) / 2 := by
        rw [Finset.Ico_self, Finset.prod_empty, one_mul,
          fejerKernel_two_pow_of_mem_dyadicSubgroup hxsub_t,
          dirichletKernel_two_pow, ite_eq_left_iff.mpr (fun nh ↦ absurd hxsub_t nh),
          Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        have h4 : (4 : ℝ) ^ t = (2 : ℝ) ^ t * (2 : ℝ) ^ t := by rw [← mul_pow]; norm_num
        linarith
      have h4t : (4 : ℝ) ^ t = (2 : ℝ) ^ t * (2 : ℝ) ^ t := by rw [← mul_pow]; norm_num
      rw [hsum_lo, hterm_t]
      have hval : -(((4 : ℝ) ^ t - (2 : ℝ) ^ t) / 2) + (3 * (4 : ℝ) ^ t - (2 : ℝ) ^ t) / 2 =
          (2 : ℝ) ^ t * (2 : ℝ) ^ t := by rw [h4t]; ring
      rw [hval, abs_of_nonneg (by positivity)]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ t by positivity]
    · by_cases hex_s : ∃ s < t, x ∈ dyadicCoset (t + 1) (basisElem s)
      · obtain ⟨s, hst, hxs⟩ := hex_s
        have hxs_t : x ∈ dyadicCoset t (basisElem s) := mem_dyadicCoset_iff.mpr fun i hi ↦
          mem_dyadicCoset_iff.mp hxs i (Nat.lt_succ_of_lt hi)
        rw [fejerKernel_two_pow_of_mem_dyadicCoset_single hst hxs_t,
          fejerKernel_two_pow_sub_one (by omega) x]
        have hxs_val : x s = 1 := by
          simpa using mem_dyadicCoset_iff.mp hxs s (hst.trans (Nat.lt_succ_self t))
        have hx_lt_s : ∀ i < s, x i = 0 := fun i hi ↦ by
          have := mem_dyadicCoset_iff.mp hxs i (hi.trans (hst.trans (Nat.lt_succ_self t)))
          simpa [hi.ne] using this
        have hx_mid : ∀ i, s < i → i ≤ t → x i = 0 := fun i hsi hit ↦ by
          have := mem_dyadicCoset_iff.mp hxs i (Nat.lt_succ_of_le hit); simpa [hsi.ne'] using this
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        have hv0 : (0 : ZMod 2).val = 0 := rfl
        have hws : walsh (2 ^ s) x = -1 := by rw [walsh_two_pow, hxs_val, hv1]; norm_num
        have hprod_hi : ∀ k, s ≤ k → k < t + 1 →
            ∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x = 1 := fun k hsk hkt ↦
          Finset.prod_eq_one fun j hj ↦ by
            obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
            rw [walsh_two_pow, hx_mid j (by omega) (by omega), hv0, pow_zero]
        have hprod_lo : ∀ k < s,
            ∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x = -1 := fun k hks ↦ by
          rw [← Finset.prod_Ico_consecutive _ (by omega : k + 1 ≤ s) (by omega : s ≤ t + 1),
            ← Finset.prod_Ico_consecutive _ (by omega : s ≤ s + 1) (by omega : s + 1 ≤ t + 1),
            Finset.prod_Ico_succ_top (le_refl s), Finset.Ico_self, Finset.prod_empty, one_mul,
            hws,
            Finset.prod_eq_one fun j hj ↦ by
              obtain ⟨_, hj2⟩ := Finset.mem_Ico.mp hj
              rw [walsh_two_pow, hx_lt_s j hj2, hv0, pow_zero]]
          rw [hprod_hi s le_rfl (Nat.lt_succ_of_lt hst)]; ring
        have hrange_split : Finset.range (t + 1) =
            Finset.range (s + 1) ∪ Finset.Ico (s + 1) (t + 1) := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Ico (s + 1) (t + 1)) :=
          Finset.disjoint_left.mpr fun m h1 h2 ↦ by
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hrange_split, Finset.sum_union hdisj]
        have hs1 : ∑ k ∈ Finset.range (s + 1),
            (∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x) *
              ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
                ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
            (2 : ℝ) ^ s * (2 : ℝ) ^ s := by
          rw [Finset.sum_range_succ]
          have hterm_lo : ∀ k ∈ Finset.range s,
              (∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x) *
                ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
                  ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
              -((3 * (4 : ℝ) ^ k - (2 : ℝ) ^ k) / 2) := fun k hk ↦ by
            have hks : k < s := Finset.mem_range.mp hk
            have hxsub_k : x ∈ dyadicSubgroup k :=
              mem_dyadicSubgroup_iff.mpr fun i hi ↦ hx_lt_s i (hi.trans hks)
            rw [hprod_lo k hks, fejerKernel_two_pow_of_mem_dyadicSubgroup hxsub_k,
              dirichletKernel_two_pow, ite_eq_left_iff.mpr (fun nh ↦ absurd hxsub_k nh),
              Nat.cast_sub Nat.one_le_two_pow]
            push_cast
            have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
            linarith
          have hsum_lo : ∑ k ∈ Finset.range s,
              (∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x) *
                ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
                  ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
              -(((4 : ℝ) ^ s - (2 : ℝ) ^ s) / 2) := by
            rw [Finset.sum_congr rfl hterm_lo, Finset.sum_neg_distrib,
              sum_three_four_pow_sub_two_pow]
          have hxsub_s : x ∈ dyadicSubgroup s := mem_dyadicSubgroup_iff.mpr hx_lt_s
          have hterm_s : (∏ j ∈ Finset.Ico (s + 1) (t + 1), walsh (2 ^ j) x) *
              ((2 : ℝ) ^ s * fejerKernel (2 ^ s) x +
                ((2 ^ s - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ s) x) =
              (3 * (4 : ℝ) ^ s - (2 : ℝ) ^ s) / 2 := by
            rw [hprod_hi s le_rfl (Nat.lt_succ_of_lt hst), one_mul,
              fejerKernel_two_pow_of_mem_dyadicSubgroup hxsub_s,
              dirichletKernel_two_pow, ite_eq_left_iff.mpr (fun nh ↦ absurd hxsub_s nh),
              Nat.cast_sub Nat.one_le_two_pow]
            push_cast
            have h4 : (4 : ℝ) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by rw [← mul_pow]; norm_num
            linarith
          have h4s : (4 : ℝ) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by rw [← mul_pow]; norm_num
          rw [hsum_lo, hterm_s, h4s]; ring
        have hs2 : ∑ k ∈ Finset.Ico (s + 1) (t + 1),
            (∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x) *
              ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
                ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
            ((2 : ℝ) ^ t - (2 : ℝ) ^ s) * (2 : ℝ) ^ s := by
          have hterm : ∀ k ∈ Finset.Ico (s + 1) (t + 1),
              (∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x) *
                ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
                  ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
              ((2 : ℝ) ^ k - (2 : ℝ) ^ (k - 1)) * (2 : ℝ) ^ s := fun k hk ↦ by
            obtain ⟨hsk, hkt⟩ := Finset.mem_Ico.mp hk
            have hxk : x ∈ dyadicCoset k (basisElem s) := mem_dyadicCoset_iff.mpr fun i hi ↦
              mem_dyadicCoset_iff.mp hxs i (hi.trans hkt)
            have hdir0 : dirichletKernel (2 ^ k) x = 0 := by
              rw [dirichletKernel_two_pow]
              exact ite_eq_right_iff.mpr fun h ↦ by
                have := mem_dyadicSubgroup_iff.mp h s hsk; simp [hxs_val] at this
            rw [hprod_hi k (by omega) hkt, one_mul,
              fejerKernel_two_pow_of_mem_dyadicCoset_single hsk hxk, hdir0, mul_zero,
              add_zero]
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
            rw [Nat.add_succ, Nat.succ_sub_one, pow_succ']; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
          congr 1
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (by omega : s + 1 ≤ t + 1)
          have hsum_d : ∀ u : ℕ,
              ∑ i ∈ Finset.Ico (s + 1) (u + (s + 1)), ((2 : ℝ) ^ i - (2 : ℝ) ^ (i - 1)) =
                (2 : ℝ) ^ (u + s) - (2 : ℝ) ^ s := by
            intro u
            induction u with
            | zero => simp
            | succ u ihu =>
              have h1 : s + 1 ≤ u + (s + 1) := Nat.le_add_left _ _
              have hsub1 : u + (s + 1) - 1 = u + s := by omega
              have hadd1 : u + 1 + s = (u + s) + 1 := by omega
              rw [show u + 1 + (s + 1) = (u + (s + 1)) + 1 by omega, Finset.sum_Ico_succ_top h1,
                hsub1, ihu, hadd1, pow_succ']; ring
          have hds : d + s = t := by omega
          rw [hd, hsum_d d, hds]
        rw [hs1, hs2]
        have hsum_eq : (2 : ℝ) ^ s * (2 : ℝ) ^ s + ((2 : ℝ) ^ t - (2 : ℝ) ^ s) * (2 : ℝ) ^ s =
            (2 : ℝ) ^ t * (2 : ℝ) ^ s := by ring
        rw [hsum_eq, abs_of_nonneg (by positivity)]
        have hpos_ts : (0 : ℝ) < (2 : ℝ) ^ t * (2 : ℝ) ^ s := by positivity
        linarith
      · classical
        have hx_ne : x ≠ 0 := fun h0 ↦ hxsub (h0 ▸ (dyadicSubgroup (t + 1)).zero_mem)
        let k := firstNonzero x
        have hkt1 : k < t + 1 := by
          by_contra hge
          exact hxsub (mem_dyadicSubgroup_iff.mpr fun i hi ↦
            apply_eq_zero_of_lt_firstNonzero (hi.trans_le (not_lt.mp hge)))
        have hxk : x k = 1 := apply_firstNonzero_eq_one hx_ne
        have hex_second : ∃ j < t + 1, k < j ∧ x j = 1 := by
          by_contra hall; push Not at hall
          have hcos : x ∈ dyadicCoset (t + 1) (basisElem k) := mem_dyadicCoset_iff.mpr fun i hi ↦ by
            rcases lt_trichotomy i k with hik | rfl | hki
            · simp [hik.ne, apply_eq_zero_of_lt_firstNonzero hik]
            · simp [hxk]
            · rcases zmod2_eq_zero_or_one (x i) with h0 | h1
              · simp [hki.ne', h0]
              · exact absurd h1 (hall i hi hki)
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkt1) with rfl | hkt
          · exact hex_t hcos
          · exact hex_s ⟨k, hkt, hcos⟩
        let l := Nat.find hex_second
        obtain ⟨hlt1, hkl, hxl⟩ := Nat.find_spec hex_second
        have hx0 : ∀ i ≤ l, i ≠ k → i ≠ l → x i = 0 := by
          intro i hil hik hil'
          rcases lt_or_gt_of_ne hik with hik_lt | hki_gt
          · exact apply_eq_zero_of_lt_firstNonzero hik_lt
          · have hnot : ¬ (i < t + 1 ∧ k < i ∧ x i = 1) :=
              Nat.find_min hex_second (lt_of_le_of_ne hil hil')
            rcases zmod2_eq_zero_or_one (x i) with h0 | h1
            · exact h0
            · exact absurd ⟨hil.trans_lt hlt1, hki_gt, h1⟩ hnot
        rw [fejerKernel_two_pow_sub_one_eq_zero_of_two_ones_local hkl hlt1 hxk hxl hx0,
          abs_zero]
        exact mul_nonneg (by norm_num)
          (mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg t x))

/-- Proposition 2: pointwise upper bound on `|n K_n(x)|` in terms of dyadic
Fejér and Dirichlet kernels at the block endpoints `(l_A, t_A)`. -/
theorem abs_mul_fejerKernel_le_sum_blockPairs (n : ℕ) (x : CantorDyadicGroup) :
    |(n : ℝ) * fejerKernel n x| ≤
      4 * ∑ p ∈ blockPairs n,
        ((2 : ℝ) ^ p.1 * fejerKernel (2 ^ p.1) x +
          (2 : ℝ) ^ p.2 * fejerKernel (2 ^ p.2) x +
          (2 : ℝ) ^ p.1 * ∑ k ∈ Finset.Icc p.1 p.2, dirichletKernel (2 ^ k) x) := by
  classical
  let S := (blockPairs n).biUnion (fun p ↦ Finset.Icc p.1 p.2)
  have hdisj_S : (blockPairs n : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ Finset.Icc p.1 p.2) := by
    rintro ⟨l₁, t₁⟩ h₁ ⟨l₂, t₂⟩ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]; intro k hk₁ hk₂
    obtain ⟨hl₁, ht₁⟩ := Finset.mem_Icc.mp hk₁; obtain ⟨hl₂, ht₂⟩ := Finset.mem_Icc.mp hk₂
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have := blockPairs_separation h₂ h₁ hlt; omega
    · have h_eq : l₁ = l₂ := by
        by_contra hne_l
        rcases lt_or_gt_of_ne hne_l with hlt' | hgt'
        · have htb := (mem_blockPairs_iff.mp h₁).2.1 (l₂ - 1)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rcases (mem_blockPairs_iff.mp h₂).2.2.1 with h0 | hf
          · omega
          · rw [htb] at hf; cases hf
        · have htb := (mem_blockPairs_iff.mp h₂).2.1 (l₁ - 1)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rcases (mem_blockPairs_iff.mp h₁).2.2.1 with h0 | hf
          · omega
          · rw [htb] at hf; cases hf
      exact hne (Prod.ext h_eq rfl)
    · have := blockPairs_separation h₁ h₂ hgt; omega
  have hS_sum : ∑ j ∈ S, 2 ^ j = n := by
    rw [Finset.sum_biUnion hdisj_S, sum_blockPairs_eq]
  have hS_tb : ∀ k, k ∈ S ↔ n.testBit k = true := by
    intro k; simp only [S, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun ⟨p, hp, hk1, hk2⟩ ↦ (mem_blockPairs_iff.mp hp).2.1 k
      (Finset.mem_Icc.mpr ⟨hk1, hk2⟩), fun htb ↦ ?_⟩
    have hk_le : k ≤ highBit n := by
      by_contra hgt; push Not at hgt; rw [eq_false_of_highBit_lt hgt] at htb; cases htb
    let L := (Finset.Icc 0 k).filter (fun l ↦ ∀ m ∈ Finset.Icc l k, n.testBit m = true)
    have hkL : k ∈ L := Finset.mem_filter.mpr (And.intro
      (Finset.right_mem_Icc.mpr (Nat.zero_le k))
      (fun m hm ↦ by
        obtain rfl := le_antisymm (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hm).1; exact htb))
    let l := L.min' ⟨k, hkL⟩
    have hl_spec := Finset.mem_filter.mp (Finset.min'_mem L ⟨k, hkL⟩)
    let T := (Finset.Icc k (highBit n)).filter (fun t ↦ ∀ m ∈ Finset.Icc k t, n.testBit m = true)
    have hkT : k ∈ T := Finset.mem_filter.mpr (And.intro
      (Finset.left_mem_Icc.mpr hk_le)
      (fun m hm ↦ by
        obtain rfl := le_antisymm (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hm).1; exact htb))
    let t := T.max' ⟨k, hkT⟩
    have ht_spec := Finset.mem_filter.mp (Finset.max'_mem T ⟨k, hkT⟩)
    refine ⟨(l, t), mem_blockPairs_iff.mpr ⟨(Finset.mem_Icc.mp hl_spec.1).2.trans
      (Finset.mem_Icc.mp ht_spec.1).1, fun m hm ↦ ?_, ?_, ?_⟩,
      (Finset.mem_Icc.mp hl_spec.1).2, (Finset.mem_Icc.mp ht_spec.1).1⟩
    · rcases le_or_gt m k with hmk | hkm
      · exact hl_spec.2 m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, hmk⟩)
      · exact ht_spec.2 m (Finset.mem_Icc.mpr ⟨hkm.le, (Finset.mem_Icc.mp hm).2⟩)
    · by_cases hl0 : l = 0
      · exact Or.inl hl0
      · right; cases hb : n.testBit (l - 1)
        · rfl
        · exfalso
          have hl_le_k : l ≤ k := (Finset.mem_Icc.mp hl_spec.1).2
          have := Finset.min'_le L (l - 1) (Finset.mem_filter.mpr (And.intro
            (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
            (fun m hm ↦ by
              obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
              rcases eq_or_lt_of_le hm1 with rfl | _
              · exact hb
              · exact hl_spec.2 m (Finset.mem_Icc.mpr ⟨by omega, hm2⟩))))
          omega
    · by_cases hthi : t = highBit n
      · rw [hthi]; exact eq_false_of_highBit_lt (Nat.lt_succ_self _)
      · cases hb : n.testBit (t + 1)
        · rfl
        · exfalso
          have hk_le_t : k ≤ t := (Finset.mem_Icc.mp ht_spec.1).1
          have ht_le_hi : t + 1 ≤ highBit n :=
            Nat.succ_le_of_lt (lt_of_le_of_ne (Finset.mem_Icc.mp ht_spec.1).2 hthi)
          have := Finset.le_max' T (t + 1) (Finset.mem_filter.mpr (And.intro
            (Finset.mem_Icc.mpr ⟨by omega, ht_le_hi⟩)
            (fun m hm ↦ by
              obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
              rcases eq_or_lt_of_le hm2 with rfl | _
              · exact hb
              · exact ht_spec.2 m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩))))
          omega
  have hexp : ((n : ℕ) : ℝ) * fejerKernel n x =
      ∑ p ∈ blockPairs n, ∑ k ∈ Finset.Icc p.1 p.2,
        (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            ((∑ j ∈ S.filter (· < k), 2 ^ j : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) := by
    conv_lhs => rw [← hS_sum]
    rw [natCast_mul_fejerKernel_eq_sum_bits S x, Finset.sum_biUnion hdisj_S]
  rw [hexp, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  obtain ⟨l, t⟩ := p
  have hp' := mem_blockPairs_iff.mp hp
  have hlt_block : l ≤ t := hp'.1
  let rem (k : ℕ) : ℕ := ∑ j ∈ S.filter (· < k), 2 ^ j
  have hrem_le : ∀ k : ℕ, rem k ≤ 2 ^ k - 1 := fun k ↦ by
    have hsub : S.filter (· < k) ⊆ Finset.range k := fun j hj ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hle := Finset.sum_le_sum_of_subset (f := fun j ↦ 2 ^ j) hsub
    have hrange := sum_two_pow_range k
    dsimp only [rem]; omega
  have hsplit_block : ∑ k ∈ Finset.Icc l t,
      (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
        ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
          ((rem k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
      (∑ k ∈ Finset.Icc l t,
        (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)) -
      (∑ k ∈ Finset.Icc l t,
        (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
          (((2 ^ k - 1 - rem k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcast : ((rem k : ℕ) : ℝ) = ((2 ^ k - 1 : ℕ) : ℝ) - ((2 ^ k - 1 - rem k : ℕ) : ℝ) := by
      have : (rem k : ℝ) + ((2 ^ k - 1 - rem k : ℕ) : ℝ) = ((2 ^ k - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le (hrem_le k)
      linarith
    rw [hcast]; ring
  rw [hsplit_block]
  have hI1 : |∑ k ∈ Finset.Icc l t,
      (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
        ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
          ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)| ≤
      4 * ((2 : ℝ) ^ l * fejerKernel (2 ^ l) x +
        (2 : ℝ) ^ t * fejerKernel (2 ^ t) x) := by
    have hprod_split : ∀ k ∈ Finset.Icc l t,
        S.filter (k < ·) = S.filter (t < ·) ∪ Finset.Ico (k + 1) (t + 1) := fun k hk ↦ by
      obtain ⟨hkl, hkt⟩ := Finset.mem_Icc.mp hk
      ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]
      refine ⟨fun ⟨hjS, hkj⟩ ↦ ?_, ?_⟩
      · by_cases hjt : t < j
        · exact Or.inl ⟨hjS, hjt⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · rintro (⟨hjS, hjt⟩ | ⟨hkj, hjt⟩)
        · exact ⟨hjS, by omega⟩
        · exact ⟨(hS_tb j).mpr (hp'.2.1 j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)), hkj⟩
    have hdisj_prod : ∀ k ∈ Finset.Icc l t,
        Disjoint (S.filter (t < ·)) (Finset.Ico (k + 1) (t + 1)) := fun _ _ ↦
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega
    have hfactor_I1 : ∑ k ∈ Finset.Icc l t,
        (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
        (∏ j ∈ S.filter (t < ·), walsh (2 ^ j) x) *
          (((2 ^ (t + 1) - 1 : ℕ) : ℝ) * fejerKernel (2 ^ (t + 1) - 1) x -
            (∏ j ∈ Finset.Ico l (t + 1), walsh (2 ^ j) x) *
              (((2 ^ l - 1 : ℕ) : ℝ) * fejerKernel (2 ^ l - 1) x)) := by
      have hrewrite : ∑ k ∈ Finset.Icc l t,
          (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
          (∏ j ∈ S.filter (t < ·), walsh (2 ^ j) x) *
            ∑ k ∈ Finset.Icc l t,
              (∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x) *
                ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
                  ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hprod_split k hk, Finset.prod_union (hdisj_prod k hk), mul_assoc]
      rw [hrewrite]; congr 1
      have hrange_eq : Finset.range (t + 1) = Finset.range l ∪ Finset.Icc l t := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj_r : Disjoint (Finset.range l) (Finset.Icc l t) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
      have hfull := fejerKernel_two_pow_sub_one (by omega : 1 ≤ t + 1) x
      rw [hrange_eq, Finset.sum_union hdisj_r] at hfull
      have hlow_sum : ∑ k ∈ Finset.range l,
          (∏ j ∈ Finset.Ico (k + 1) (t + 1), walsh (2 ^ j) x) *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) =
          (∏ j ∈ Finset.Ico l (t + 1), walsh (2 ^ j) x) *
            (((2 ^ l - 1 : ℕ) : ℝ) * fejerKernel (2 ^ l - 1) x) := by
        rcases eq_or_ne l 0 with rfl | hl0
        · simp
        · rw [fejerKernel_two_pow_sub_one (Nat.pos_of_ne_zero hl0) x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkl : k + 1 ≤ l := Finset.mem_range.mp hk
          rw [← mul_assoc, mul_comm (∏ j ∈ Finset.Ico l (t + 1), walsh (2 ^ j) x),
            Finset.prod_Ico_consecutive _ hkl (Nat.le_succ_of_le hlt_block)]
      linarith
    rw [hfactor_I1, abs_mul,
      Finset.abs_prod, Finset.prod_eq_one (fun j _ ↦ abs_walsh _ _), one_mul]
    have htri := abs_sub
      (((2 ^ (t + 1) - 1 : ℕ) : ℝ) * fejerKernel (2 ^ (t + 1) - 1) x)
      ((∏ j ∈ Finset.Ico l (t + 1), walsh (2 ^ j) x) *
        (((2 ^ l - 1 : ℕ) : ℝ) * fejerKernel (2 ^ l - 1) x))
    have habs2 : |(∏ j ∈ Finset.Ico l (t + 1), walsh (2 ^ j) x) *
        (((2 ^ l - 1 : ℕ) : ℝ) * fejerKernel (2 ^ l - 1) x)| =
        |((2 ^ l - 1 : ℕ) : ℝ) * fejerKernel (2 ^ l - 1) x| := by
      rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun j _ ↦ abs_walsh _ _), one_mul]
    rw [habs2] at htri
    have hb_t := abs_mul_fejerKernel_two_pow_succ_sub_one_le t x
    have hb_l := abs_mul_fejerKernel_two_pow_sub_one_le l x
    have hf_l_nn : 0 ≤ (2 : ℝ) ^ l * fejerKernel (2 ^ l) x :=
      mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg l x)
    linarith
  have hI2 : |∑ k ∈ Finset.Icc l t,
      (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
        (((2 ^ k - 1 - rem k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)| ≤
      4 * ((2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x) := by
    have hdef_le : ∀ k ∈ Finset.Icc l t, ((2 ^ k - 1 - rem k : ℕ) : ℝ) ≤ (2 : ℝ) ^ l := by
      intro k hk
      obtain ⟨hlk, hkt⟩ := Finset.mem_Icc.mp hk
      rcases eq_or_lt_of_le hlk with rfl | hlt
      · exact_mod_cast (Nat.sub_le (2 ^ l - 1) (rem l)).trans (Nat.sub_le (2 ^ l) 1)
      · have hsub_ico : Finset.Ico l k ⊆ S.filter (· < k) := fun v hv ↦ by
          obtain ⟨hlv, hvk⟩ := Finset.mem_Ico.mp hv
          exact Finset.mem_filter.mpr
            ⟨(hS_tb v).mpr (hp'.2.1 v (Finset.mem_Icc.mpr ⟨hlv, by omega⟩)), hvk⟩
        have hrem_ge : ∑ v ∈ Finset.Ico l k, 2 ^ v ≤ rem k :=
          Finset.sum_le_sum_of_subset hsub_ico
        have hico_sum : (∑ v ∈ Finset.Ico l k, 2 ^ v) + 2 ^ l = 2 ^ k := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hlk
          clear hk hlk hkt hsub_ico hrem_ge hlt
          induction d with
          | zero => simp
          | succ d ihd =>
            have h1 : l ≤ d + l := Nat.le_add_left l d
            rw [show d + 1 + l = (d + l) + 1 by omega, Finset.sum_Ico_succ_top h1, pow_succ']
            linarith
        have hpos_l : 1 ≤ 2 ^ l := Nat.one_le_two_pow
        have hle : 2 ^ k - 1 - rem k ≤ 2 ^ l := by omega
        exact_mod_cast hle
    calc |∑ k ∈ Finset.Icc l t,
            (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
              (((2 ^ k - 1 - rem k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)|
        ≤ ∑ k ∈ Finset.Icc l t,
            |(∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
              (((2 ^ k - 1 - rem k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc l t, (2 : ℝ) ^ l * dirichletKernel (2 ^ k) x := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun j _ ↦ abs_walsh _ _), one_mul,
            abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (dirichletKernel_two_pow_nonneg k x)]
          exact mul_le_mul_of_nonneg_right (hdef_le k hk)
            (dirichletKernel_two_pow_nonneg k x)
      _ = (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * ((2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x) := by
          have hnn : 0 ≤ (2 : ℝ) ^ l * ∑ k ∈ Finset.Icc l t, dirichletKernel (2 ^ k) x :=
            mul_nonneg (by positivity)
              (Finset.sum_nonneg fun k _ ↦ dirichletKernel_two_pow_nonneg k x)
          linarith
  have htri_block := abs_sub
    (∑ k ∈ Finset.Icc l t,
      (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
        ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
          ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x))
    (∑ k ∈ Finset.Icc l t,
      (∏ j ∈ S.filter (k < ·), walsh (2 ^ j) x) *
        (((2 ^ k - 1 - rem k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x))
  linarith

private theorem integrable_dirichletKernel_two_pow_add_left (k : ℕ)
    (x : CantorDyadicGroup) :
    Integrable (fun t ↦ dirichletKernel (2 ^ k) (x + t)) haar := by
  have hcos : IsCosetConst k (fun t ↦ dirichletKernel (2 ^ k) (x + t)) :=
    isCosetConst_iff_add_dyadicSubgroup.mpr fun t h hh ↦ by
      rw [← add_assoc]
      exact isCosetConst_iff_add_dyadicSubgroup.mp
        (isCosetConst_dirichletKernel le_rfl) (x + t) hh
  exact hcos.integrable

private theorem integrable_fejerKernel_two_pow_add_left (k : ℕ)
    (x : CantorDyadicGroup) :
    Integrable (fun t ↦ fejerKernel (2 ^ k) (x + t)) haar := by
  have hcos : IsCosetConst k (fun t ↦ fejerKernel (2 ^ k) (x + t)) :=
    isCosetConst_iff_add_dyadicSubgroup.mpr fun t h hh ↦ by
      rw [← add_assoc]
      exact isCosetConst_iff_add_dyadicSubgroup.mp (isCosetConst_fejerKernel le_rfl) (x + t) hh
  exact hcos.integrable

private theorem integrable_abs_fejerKernel_add_left (n : ℕ) (x : CantorDyadicGroup) :
    Integrable (fun t ↦ |fejerKernel n (x + t)|) haar := by
  let m := highBit n + 1
  have hnm : n ≤ 2 ^ m := (lt_two_pow_highBit_succ n).le
  have hcos : IsCosetConst m (fun t ↦ fejerKernel n (x + t)) :=
    isCosetConst_iff_add_dyadicSubgroup.mpr fun t h hh ↦ by
      rw [← add_assoc]
      exact isCosetConst_iff_add_dyadicSubgroup.mp (isCosetConst_fejerKernel hnm) (x + t) hh
  exact hcos.integrable.abs

/-- Localized `I_M`-integral corollary of Proposition 2. -/
theorem setIntegral_dyadicSubgroup_abs_fejerKernel_le_sum_blockPairs {n M : ℕ}
    (hn : 1 ≤ n) (x : CantorDyadicGroup) :
    ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup), |fejerKernel n (x + t)| ∂haar ≤
      4 * (n : ℝ)⁻¹ * ∑ p ∈ blockPairs n,
        ((∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            (2 : ℝ) ^ p.1 * fejerKernel (2 ^ p.1) (x + t) ∂haar) +
          (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            (2 : ℝ) ^ p.2 * fejerKernel (2 ^ p.2) (x + t) ∂haar) +
          (∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
            (2 : ℝ) ^ p.1 * ∑ k ∈ Finset.Icc p.1 p.2,
              dirichletKernel (2 ^ k) (x + t) ∂haar)) := by
  let S : Set CantorDyadicGroup := (dyadicSubgroup M : Set CantorDyadicGroup)
  have hS : MeasurableSet S := measurableSet_dyadicSubgroup M
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let term (p : ℕ × ℕ) (t : CantorDyadicGroup) : ℝ :=
    (2 : ℝ) ^ p.1 * fejerKernel (2 ^ p.1) (x + t) +
      (2 : ℝ) ^ p.2 * fejerKernel (2 ^ p.2) (x + t) +
      (2 : ℝ) ^ p.1 * ∑ k ∈ Finset.Icc p.1 p.2, dirichletKernel (2 ^ k) (x + t)
  have h1 : ∀ p : ℕ × ℕ,
      Integrable (fun t ↦ (2 : ℝ) ^ p.1 * fejerKernel (2 ^ p.1) (x + t)) haar := fun p ↦
    (integrable_fejerKernel_two_pow_add_left p.1 x).const_mul _
  have h2 : ∀ p : ℕ × ℕ,
      Integrable (fun t ↦ (2 : ℝ) ^ p.2 * fejerKernel (2 ^ p.2) (x + t)) haar := fun p ↦
    (integrable_fejerKernel_two_pow_add_left p.2 x).const_mul _
  have h3 : ∀ p : ℕ × ℕ, Integrable (fun t ↦ (2 : ℝ) ^ p.1 *
      ∑ k ∈ Finset.Icc p.1 p.2, dirichletKernel (2 ^ k) (x + t)) haar := fun p ↦
    (integrable_finsetSum _ fun k _ ↦
      integrable_dirichletKernel_two_pow_add_left k x).const_mul _
  have hint_term : ∀ p ∈ blockPairs n, Integrable (term p) haar := fun p _ ↦
    ((h1 p).add (h2 p)).add (h3 p)
  have hint_rhs : Integrable (fun t ↦ 4 * (n : ℝ)⁻¹ * ∑ p ∈ blockPairs n, term p t) haar :=
    (integrable_finsetSum _ hint_term).const_mul _
  have hpt : ∀ t ∈ S, |fejerKernel n (x + t)| ≤
      4 * (n : ℝ)⁻¹ * ∑ p ∈ blockPairs n, term p t := fun t _ ↦ by
    have hprop := abs_mul_fejerKernel_le_sum_blockPairs n (x + t)
    rw [abs_mul, abs_of_pos hn_pos] at hprop
    calc |fejerKernel n (x + t)|
        = (n : ℝ)⁻¹ * ((n : ℝ) * |fejerKernel n (x + t)|) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      _ ≤ (n : ℝ)⁻¹ * (4 * ∑ p ∈ blockPairs n, term p t) :=
          mul_le_mul_of_nonneg_left hprop (by positivity)
      _ = 4 * (n : ℝ)⁻¹ * ∑ p ∈ blockPairs n, term p t := by ring
  calc ∫ t in S, |fejerKernel n (x + t)| ∂haar
      ≤ ∫ t in S, 4 * (n : ℝ)⁻¹ * ∑ p ∈ blockPairs n, term p t ∂haar :=
        setIntegral_mono_on (integrable_abs_fejerKernel_add_left n x).integrableOn
          hint_rhs.integrableOn hS hpt
    _ = 4 * (n : ℝ)⁻¹ * ∫ t in S, ∑ p ∈ blockPairs n, term p t ∂haar :=
        integral_const_mul _ _
    _ = 4 * (n : ℝ)⁻¹ * ∑ p ∈ blockPairs n, ∫ t in S, term p t ∂haar := by
        congr 1
        exact integral_finsetSum (blockPairs n) fun p hp ↦ (hint_term p hp).integrableOn
    _ = 4 * (n : ℝ)⁻¹ * ∑ p ∈ blockPairs n,
          ((∫ t in S, (2 : ℝ) ^ p.1 * fejerKernel (2 ^ p.1) (x + t) ∂haar) +
            (∫ t in S, (2 : ℝ) ^ p.2 * fejerKernel (2 ^ p.2) (x + t) ∂haar) +
            (∫ t in S, (2 : ℝ) ^ p.1 * ∑ k ∈ Finset.Icc p.1 p.2,
              dirichletKernel (2 ^ k) (x + t) ∂haar)) := by
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hadd1 := integral_add
          ((h1 p).integrableOn (s := S) |>.add ((h2 p).integrableOn (s := S)))
          ((h3 p).integrableOn (s := S))
        have hadd2 := integral_add ((h1 p).integrableOn (s := S)) ((h2 p).integrableOn (s := S))
        simp only [Pi.add_apply] at hadd1; dsimp only [term]; rw [hadd1, hadd2]

/-- Joint non-vacuity witness for `lower_bound_fejerKernel_endpoints` and
`lower_bound_fejerKernel_upperTestSet`: `n = 2`, `(1, 1) ∈ blockPairs 2`, with explicit
elements in `lowerTestSet 1` and `upperTestSet 1`. -/
theorem nonvacuity_lower_bound_fejerKernel_endpoints :
    ∃ (n l t : ℕ) (xL xU : CantorDyadicGroup),
      (l, t) ∈ blockPairs n ∧ (1 ≤ l ∨ t = 0) ∧
        xL ∈ lowerTestSet l ∧ xU ∈ upperTestSet t :=
  ⟨2, 1, 1, basisElem 0 + basisElem 1, basisElem 2 + basisElem 3,
    mem_blockPairs_iff.mpr ⟨le_rfl, fun k hk ↦ by
      obtain rfl : k = 1 := by have := Finset.mem_Icc.mp hk; omega
      decide, Or.inr (by decide), by decide⟩,
    Or.inl le_rfl,
    by rw [lowerTestSet_of_pos le_rfl, shellPairCoset_def]; exact self_mem_dyadicCoset _ _,
    by rw [upperTestSet_def, shellPairCoset_def]; exact self_mem_dyadicCoset _ _⟩

end Papers.arxiv_2302_12997
