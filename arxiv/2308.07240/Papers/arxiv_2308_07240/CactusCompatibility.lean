module
/- Source paper attribution (adapted work):
   Original source: Son Nguyen, "The Cactus Group Property for Ordinal Sums of Disjoint Unions
   of Chains", arXiv:2308.07240 (v1), https://arxiv.org/abs/2308.07240v1.
   Copyright © 2023 Son Nguyen, licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without
   warranties per Section 5 of CC BY 4.0).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source
   preprint; nothing herein implies endorsement by the original author or licensor. -/

public import Papers.arxiv_2308_07240.ChainUnion
public import Papers.arxiv_2308_07240.PermutationCriterion

/-!
# Cactus-Compatibility Classifications and Disjoint-Union Necessity

This module completes Section 4 (apart from the multi-summand ordinal-sum characterization) and
`\label{prop:checking}` (Section 5) of Son Nguyen, *"The Cactus Group Property for Ordinal Sums of
Disjoint Unions of Chains"* (`arXiv:2308.07240v1`), inside `namespace Papers.arxiv_2308_07240`:

1. **Ordered set partition equivariance on `(P ⊕ₗ (Σ a, C a)) ⊕ₗ Q`**: single-step and word-level
   equivariance of `sigmaBlockLabels` on finite indexed disjoint unions `Σ a, C a`, lifted through
   `inducedMidLE` to explicit action formulas for `benderKnuth`, `evacuation`,
   `intervalEvacuation`, and `(benderKnuth i * intervalEvacuation j k) ^ 2`.
2. **Disjoint-union shuffle witness, ordered set partition criterion, and disconnected necessity**:
   existence of a linear extension separating any two distinct positions across a binary disjoint
   union `A ⊕ B` of nonempty finite posets, necessity of `(t_i q_{j,k})^2 = 1` in `Equiv.Perm
   (Fin n)` for disconnected middle summands `D`, the exact equivalence between middle-summand label
   fixation on `D ∈ 𝔇_n` and the permutation identity, equivalence of
   `IsCactusCompatible` with `IsPermCactusCompatible`, and the necessary condition for
   `(P ⊕ₗ D) ⊕ₗ Q` to be LE-cactus when `D` is disconnected.
3. **Complete poset-level cactus-compatibility classifications**: explicit poset-level criteria for
   all regimes `n ≤ 2`, `n = 3` (`\label{prop:D3}`, together with the sharp
   repaired corollary for `p < q - 1` and a counterexample `(1, 3, 2)` to `p ≤ q - 1`), and
   `3 < n`.

## Main declarations

- `mem_sigmaBlockLabels_benderKnuth_stdAdjPerm`, `mem_sigmaBlockLabels_inducedMidLE_benderKnuth`,
  `mem_sigmaBlockLabels_inducedMidLE_evacuation`,
  `sigmaBlockLabels_inducedMidLE_evacuation_of_le`,
  `mem_sigmaBlockLabels_inducedMidLE_evacuation_of_lt`,
  `mem_sigmaBlockLabels_inducedMidLE_evacuation_of_ge`,
  `mem_sigmaBlockLabels_inducedMidLE_intervalEvacuation`,
  `mem_sigmaBlockLabels_inducedMidLE_intervalEvacuation_cyclicFlip`,
  `mem_sigmaBlockLabels_inducedMidLE_cactusSq`
- `exists_mem_notMem_inlLabelSet_of_ne`, `cactusSq_perm_eq_one_of_isSumDecomposable`,
  `fixes_labels_tripleMidInl_iff_perm`, `isCactusCompatible_iff_perm`,
  `isCactusCompatible_iff_for_posets`, `isCactusCompatible_of_isSumDecomposable`,
  `disconnected_three_cond_of_isLECactus`, `disconnected_gt_three_cond_of_isLECactus`
- `isCactusCompatible_of_gt`, `fixes_labels_tripleMidInl_of_gt`,
  `isCactusCompatible_iff_of_eq_sub_four`, `fixes_labels_tripleMidInl_iff_of_eq_sub_four`,
  `isCactusCompatible_iff_of_eq_sub_gt_four`, `fixes_labels_tripleMidInl_iff_of_eq_sub_gt_four`,
  `isCactusCompatible_of_three_lt_iff`, `not_isCactusCompatible_of_le_sub_one`,
  `isCactusCompatible_three_iff`, `not_isCactusCompatible_three_of_lt_sub_one`,
  `isCactusCompatible_one_three_two`, `exists_le_sub_one_and_isCactusCompatible_three`,
  `isCactusCompatible_of_le_two`, `isCactusCompatible_one`, `isCactusCompatible_two`

## Source correspondence

Citing `main.tex` (`arXiv:2308.07240v1`):
- `\label{lem:q_k-neck}`: `mem_sigmaBlockLabels_inducedMidLE_evacuation`,
  `sigmaBlockLabels_inducedMidLE_evacuation_of_le`,
  `mem_sigmaBlockLabels_inducedMidLE_evacuation_of_lt`,
  `mem_sigmaBlockLabels_inducedMidLE_evacuation_of_ge`
- `\label{cor:q_jk-neck}`: `mem_sigmaBlockLabels_inducedMidLE_intervalEvacuation`,
  `mem_sigmaBlockLabels_inducedMidLE_intervalEvacuation_cyclicFlip`
- `\label{lem:neck-iff}`: `fixes_labels_tripleMidInl_iff_perm`, `isCactusCompatible_iff_perm`,
  `isCactusCompatible_iff_for_posets`
- `\label{cor:cond1}`: `isCactusCompatible_of_gt`, `fixes_labels_tripleMidInl_of_gt`
- `\label{lem:cond2}`: `isCactusCompatible_iff_of_eq_sub_four`,
  `fixes_labels_tripleMidInl_iff_of_eq_sub_four`
- `\label{lem:cond3}`: `isCactusCompatible_iff_of_eq_sub_gt_four`,
  `fixes_labels_tripleMidInl_iff_of_eq_sub_gt_four`
- `\label{thm:main-thm}`: `isCactusCompatible_of_three_lt_iff`,
  `not_isCactusCompatible_of_le_sub_one`
- `\label{prop:D3}`: `isCactusCompatible_three_iff`,
  `not_isCactusCompatible_three_of_lt_sub_one`, `isCactusCompatible_one_three_two`,
  `exists_le_sub_one_and_isCactusCompatible_three`
- `\label{prop:D1,2}`: `isCactusCompatible_of_le_two`, `isCactusCompatible_one`,
  `isCactusCompatible_two`
- `\label{prop:checking}`: `isCactusCompatible_of_isSumDecomposable`,
  `disconnected_three_cond_of_isLECactus`, `disconnected_gt_three_cond_of_isLECactus`

## Formalization Notes

In `arXiv:2308.07240v1`, Proposition `\label{prop:D3}` (and its restated version in Section 1)
states as a concluding remark that if $p \le q - 1$, then $(p, 3, q)$ is not cactus-compatible.
When $p = q - 1$ and $q \equiv 2 \pmod{3}$ (so `posMod q 3 = 2`), condition (2) of the same
proposition holds and $(p, 3, q)$ is in fact cactus-compatible; this is witnessed at
$(p, n, q) = (1, 3, 2)$ by `isCactusCompatible_one_three_two` and
`exists_le_sub_one_and_isCactusCompatible_three`, while the repaired strict-inequality corollary
$p < q - 1 \implies \neg\,\mathrm{IsCactusCompatible}(p, 3, q)$ is established in
`not_isCactusCompatible_three_of_lt_sub_one`.
-/

@[expose] public section

namespace Papers.arxiv_2308_07240

open PaperLib PaperLib.Order

/-! ### 1. Ordered Set Partition Equivariance on `(P ⊕ₗ (Σ a, C a)) ⊕ₗ Q` -/

section SigmaLinearExt

open LinearExtension

section SigmaEquivariance

variable {ι : Type*} [Finite ι] {C : ι → Type*} [∀ a, PartialOrder (C a)] [∀ a, Finite (C a)]

/-- Single-step equivariance of `sigmaBlockLabels` on a finite indexed disjoint union `Σ a, C a`:
for every `m : ℕ`, `benderKnuth m` acts on $1$-indexed block membership via `stdAdjPerm n m`. -/
theorem mem_sigmaBlockLabels_benderKnuth_stdAdjPerm {n : ℕ} (hn : Nat.card (Σ a, C a) = n)
    (m : ℕ) (g : LinearExtension (Σ a, C a)) (a : ι) (u : Fin n) :
    (stdAdjPerm n m u).val + 1 ∈ sigmaBlockLabels (benderKnuth m g) a ↔
      u.val + 1 ∈ sigmaBlockLabels g a := by
  subst hn
  rcases eq_zero_or_pos m with rfl | hm1
  · rw [stdAdjPerm_zero, benderKnuth_of_zero]; rfl
  · by_cases hmn : m < Nat.card (Σ a, C a)
    · have hu1 : 1 ≤ (stdAdjPerm (Nat.card (Σ a, C a)) m u).val + 1 := by omega
      have hu2 : (stdAdjPerm (Nat.card (Σ a, C a)) m u).val + 1 ≤ Nat.card (Σ b, C b) := by
        have := (stdAdjPerm (Nat.card (Σ a, C a)) m u).isLt; omega
      have hv1 : 1 ≤ u.val + 1 := by omega
      have hv2 : u.val + 1 ≤ Nat.card (Σ b, C b) := by have := u.isLt; omega
      rw [mem_sigmaBlockLabels_iff_compWord _ a hu1 hu2,
        mem_sigmaBlockLabels_iff_compWord _ a hv1 hv2,
        compWord_benderKnuth hm1 hmn g, Function.comp_apply]
      have harg :
          (⟨(stdAdjPerm (Nat.card (Σ a, C a)) m u).val + 1 - 1, by omega⟩ :
            Fin (Nat.card (Σ b, C b))) = stdAdjPerm (Nat.card (Σ a, C a)) m u :=
        Fin.ext (Nat.add_sub_cancel _ 1)
      have hrhs :
          (⟨u.val + 1 - 1, by omega⟩ : Fin (Nat.card (Σ b, C b))) = u :=
        Fin.ext (Nat.add_sub_cancel _ 1)
      rw [harg, hrhs, stdAdjPerm_of_bounds hm1 hmn, Equiv.swap_apply_self]
    · have hge : Nat.card (Σ a, C a) ≤ m := Nat.le_of_not_lt hmn
      rw [stdAdjPerm_of_ge hge, benderKnuth_of_card_le hge]
      rfl

private lemma mem_sigmaBlockLabels_bkDescProd_stdAdjPerm {n : ℕ} (hn : Nat.card (Σ a, C a) = n)
    (m : ℕ) (g : LinearExtension (Σ a, C a)) (a : ι) (u : Fin n) :
    (CactusGroup.bkDescProd (stdAdjPerm n) m u).val + 1 ∈
      sigmaBlockLabels (promotion (m + 1) g) a ↔ u.val + 1 ∈ sigmaBlockLabels g a := by
  induction m generalizing g u with
  | zero =>
    rw [CactusGroup.bkDescProd_zero, promotion_one]; rfl
  | succ r ih =>
    rw [CactusGroup.bkDescProd_succ, promotion_succ_of_one_le (by omega),
      Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul, Function.comp_apply,
      mem_sigmaBlockLabels_benderKnuth_stdAdjPerm hn (r + 1) (promotion (r + 1) g) a _,
      ih g u]

private lemma mem_sigmaBlockLabels_bkPromWord_stdAdjPerm {n : ℕ} (hn : Nat.card (Σ a, C a) = n)
    (k : ℕ) (g : LinearExtension (Σ a, C a)) (a : ι) (u : Fin n) :
    (CactusGroup.bkPromWord (stdAdjPerm n) k u).val + 1 ∈
      sigmaBlockLabels (promotion k g) a ↔ u.val + 1 ∈ sigmaBlockLabels g a := by
  rcases k with _ | m
  · rw [CactusGroup.bkPromWord_zero, promotion_zero]; rfl
  · rw [CactusGroup.bkPromWord_def, Nat.add_sub_cancel]
    exact mem_sigmaBlockLabels_bkDescProd_stdAdjPerm hn m g a u

private lemma mem_sigmaBlockLabels_bkPromWord_stdAdjPerm_pow {n : ℕ}
    (hn : Nat.card (Σ a, C a) = n) (k r : ℕ) (g : LinearExtension (Σ a, C a)) (a : ι)
    (u : Fin n) :
    (((CactusGroup.bkPromWord (stdAdjPerm n) k) ^ r) u).val + 1 ∈
      sigmaBlockLabels (((promotion k) ^ r) g) a ↔ u.val + 1 ∈ sigmaBlockLabels g a := by
  induction r generalizing g u with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.Perm.coe_mul, Function.comp_apply,
      mem_sigmaBlockLabels_bkPromWord_stdAdjPerm hn k _ a _, ih g u]

private lemma mem_sigmaBlockLabels_bkEvacWord_stdAdjPerm {n : ℕ} (hn : Nat.card (Σ a, C a) = n)
    (m : ℕ) (g : LinearExtension (Σ a, C a)) (a : ι) (u : Fin n) :
    (CactusGroup.bkEvacWord (stdAdjPerm n) m u).val + 1 ∈
      sigmaBlockLabels (evacuation m g) a ↔ u.val + 1 ∈ sigmaBlockLabels g a := by
  induction m generalizing g u with
  | zero =>
    rw [CactusGroup.bkEvacWord_zero, evacuation_zero]; rfl
  | succ r ih =>
    rw [CactusGroup.bkEvacWord_succ, evacuation_succ,
      Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul, Function.comp_apply,
      ih (promotion (r + 2) g) _, mem_sigmaBlockLabels_bkDescProd_stdAdjPerm hn (r + 1) g a u]

end SigmaEquivariance

section TripleSigmaEquivariance

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
  {ι : Type*} [Finite ι] {C : ι → Type*} [∀ a, PartialOrder (C a)] [∀ a, Finite (C a)]

/-- Equivariance of `sigmaBlockLabels ∘ inducedMidLE` under `benderKnuth i` on a triple ordinal sum
`(P ⊕ₗ (Σ a, C a)) ⊕ₗ Q`, acting on `Fin n` via `shiftedAdjPerm n p i`. -/
theorem mem_sigmaBlockLabels_inducedMidLE_benderKnuth {p n : ℕ}
    (hp : Nat.card P = p) (hn : Nat.card (Σ a, C a) = n)
    (i : ℕ) (f : LinearExtension ((P ⊕ₗ (Σ a, C a)) ⊕ₗ Q)) (a : ι) (u : Fin n) :
    (shiftedAdjPerm n p i u).val + 1 ∈ sigmaBlockLabels (inducedMidLE (benderKnuth i f)) a ↔
      u.val + 1 ∈ sigmaBlockLabels (inducedMidLE f) a := by
  rcases le_or_gt i p with hle | hgt
  · rw [shiftedAdjPerm_of_le hle, inducedMidLE_benderKnuth_of_le (hp.symm ▸ hle)]; rfl
  · by_cases hlt : i < p + n
    · rw [shiftedAdjPerm_of_gt hgt,
        inducedMidLE_benderKnuth_of_mem (hp.symm ▸ hgt) (by rw [hp, hn]; exact hlt), hp]
      exact mem_sigmaBlockLabels_benderKnuth_stdAdjPerm hn (i - p) (inducedMidLE f) a u
    · have hge : p + n ≤ i := Nat.le_of_not_lt hlt
      rw [shiftedAdjPerm_of_ge hge, inducedMidLE_benderKnuth_of_ge (by rw [hp, hn]; exact hge)]
      rfl

/-- If `k - 1 ≤ p`, then `evacuation (k - 1)` leaves the ordered set partition
`sigmaBlockLabels (inducedMidLE f)` unchanged. -/
theorem sigmaBlockLabels_inducedMidLE_evacuation_of_le {p : ℕ} (hp : Nat.card P = p)
    {k : ℕ} (hk : k - 1 ≤ p) (f : LinearExtension ((P ⊕ₗ (Σ a, C a)) ⊕ₗ Q)) (a : ι) :
    sigmaBlockLabels (inducedMidLE (evacuation (k - 1) f)) a =
      sigmaBlockLabels (inducedMidLE f) a := by
  rw [inducedMidLE_evacuation_of_le (hp.symm ▸ hk)]

/-- If `p < k - 1 < p + n`, then `evacuation (k - 1)` acts on the ordered set partition
`sigmaBlockLabels (inducedMidLE f)` via `CactusGroup.bkEvacWord (stdAdjPerm n) (k - 1 - p)`. -/
theorem mem_sigmaBlockLabels_inducedMidLE_evacuation_of_lt {p n : ℕ}
    (hp : Nat.card P = p) (hn : Nat.card (Σ a, C a) = n)
    {k : ℕ} (h1 : p < k - 1) (h2 : k - 1 < p + n)
    (f : LinearExtension ((P ⊕ₗ (Σ a, C a)) ⊕ₗ Q)) (a : ι) (u : Fin n) :
    (CactusGroup.bkEvacWord (stdAdjPerm n) (k - 1 - p) u).val + 1 ∈
      sigmaBlockLabels (inducedMidLE (evacuation (k - 1) f)) a ↔
      u.val + 1 ∈ sigmaBlockLabels (inducedMidLE f) a := by
  rw [inducedMidLE_evacuation_of_lt (hp.symm ▸ h1) (by rw [hp, hn]; exact h2), hp]
  exact mem_sigmaBlockLabels_bkEvacWord_stdAdjPerm hn (k - 1 - p) (inducedMidLE f) a u

/-- If `0 < n` and `p + n ≤ k - 1`, then `evacuation (k - 1)` acts on the ordered set partition
`sigmaBlockLabels (inducedMidLE f)` via
`CactusGroup.bkEvacWord (stdAdjPerm n) (n - 1) *
  (CactusGroup.bkPromWord (stdAdjPerm n) n) ^ (k - p - n)`. -/
theorem mem_sigmaBlockLabels_inducedMidLE_evacuation_of_ge {p n : ℕ}
    (hp : Nat.card P = p) (hn : Nat.card (Σ a, C a) = n)
    (hn_pos : 0 < n) {k : ℕ} (hk : p + n ≤ k - 1)
    (f : LinearExtension ((P ⊕ₗ (Σ a, C a)) ⊕ₗ Q)) (a : ι) (u : Fin n) :
    ((CactusGroup.bkEvacWord (stdAdjPerm n) (n - 1) *
      (CactusGroup.bkPromWord (stdAdjPerm n) n) ^ (k - p - n)) u).val + 1 ∈
      sigmaBlockLabels (inducedMidLE (evacuation (k - 1) f)) a ↔
      u.val + 1 ∈ sigmaBlockLabels (inducedMidLE f) a := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  rw [inducedMidLE_evacuation_of_ge (by rw [hp, hn]; exact hk), hp, hn,
    Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_mul, Function.comp_apply,
    mem_sigmaBlockLabels_bkEvacWord_stdAdjPerm hn (n - 1) _ a _,
    mem_sigmaBlockLabels_bkPromWord_stdAdjPerm_pow hn n (k - p - n) (inducedMidLE f) a u]

/-- Unified equivariance of `sigmaBlockLabels ∘ inducedMidLE` under `evacuation (k - 1)`, acting on
`Fin n` via `CactusGroup.bkEvacWord (shiftedAdjPerm n p) (k - 1)`. -/
theorem mem_sigmaBlockLabels_inducedMidLE_evacuation {p n : ℕ}
    (hp : Nat.card P = p) (hn : Nat.card (Σ a, C a) = n)
    (k : ℕ) (f : LinearExtension ((P ⊕ₗ (Σ a, C a)) ⊕ₗ Q)) (a : ι) (u : Fin n) :
    (CactusGroup.bkEvacWord (shiftedAdjPerm n p) (k - 1) u).val + 1 ∈
      sigmaBlockLabels (inducedMidLE (evacuation (k - 1) f)) a ↔
      u.val + 1 ∈ sigmaBlockLabels (inducedMidLE f) a := by
  have hn_pos : 0 < n := u.pos
  rcases le_or_gt (k - 1) p with hle | hgt
  · rw [bkEvacWord_shiftedAdjPerm_of_le hle,
      sigmaBlockLabels_inducedMidLE_evacuation_of_le hp hle]; rfl
  · by_cases hlt : k - 1 < p + n
    · rw [bkEvacWord_shiftedAdjPerm_of_lt hgt hlt]
      exact mem_sigmaBlockLabels_inducedMidLE_evacuation_of_lt hp hn hgt hlt f a u
    · have hge : p + n ≤ k - 1 := Nat.le_of_not_lt hlt
      rw [bkEvacWord_shiftedAdjPerm_of_ge hn_pos hge]
      exact mem_sigmaBlockLabels_inducedMidLE_evacuation_of_ge hp hn hn_pos hge f a u

private lemma mem_sigmaBlockLabels_inducedMidLE_evacuation_step {p n : ℕ}
    (hp : Nat.card P = p) (hn : Nat.card (Σ a, C a) = n)
    (m : ℕ) (f : LinearExtension ((P ⊕ₗ (Σ a, C a)) ⊕ₗ Q)) (a : ι) (u : Fin n) :
    (CactusGroup.bkEvacWord (shiftedAdjPerm n p) m u).val + 1 ∈
      sigmaBlockLabels (inducedMidLE (evacuation m f)) a ↔
      u.val + 1 ∈ sigmaBlockLabels (inducedMidLE f) a := by
  simpa only [Nat.add_sub_cancel] using
    mem_sigmaBlockLabels_inducedMidLE_evacuation hp hn (m + 1) f a u

/-- Equivariance of `sigmaBlockLabels ∘ inducedMidLE` under `intervalEvacuation j k`, acting on
`Fin n` via `CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k`. -/
theorem mem_sigmaBlockLabels_inducedMidLE_intervalEvacuation {p n : ℕ}
    (hp : Nat.card P = p) (hn : Nat.card (Σ a, C a) = n)
    (j k : ℕ) (f : LinearExtension ((P ⊕ₗ (Σ a, C a)) ⊕ₗ Q)) (a : ι) (u : Fin n) :
    (CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k u).val + 1 ∈
      sigmaBlockLabels (inducedMidLE (intervalEvacuation j k f)) a ↔
      u.val + 1 ∈ sigmaBlockLabels (inducedMidLE f) a := by
  rw [CactusGroup.bkIntervalWord_def, intervalEvacuation_def,
    Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
    Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
    mem_sigmaBlockLabels_inducedMidLE_evacuation_step hp hn (k - 1) _ a _,
    mem_sigmaBlockLabels_inducedMidLE_evacuation_step hp hn (k - j) _ a _,
    mem_sigmaBlockLabels_inducedMidLE_evacuation_step hp hn (k - 1) f a u]

/-- When `0 < n`, `k = p + n + r`, and `p < k - j < p + n`, `intervalEvacuation j k` acts on the
ordered set partition `sigmaBlockLabels (inducedMidLE f)` via the cyclic interval reversal
`cyclicFlipPerm n (posMod r n) (k - j - p)`. -/
theorem mem_sigmaBlockLabels_inducedMidLE_intervalEvacuation_cyclicFlip {p n j k r : ℕ}
    (hp : Nat.card P = p) (hn : Nat.card (Σ a, C a) = n)
    (hn_pos : 0 < n) (hk : k = p + n + r) (hlo : p < k - j) (hhi : k - j < p + n)
    (f : LinearExtension ((P ⊕ₗ (Σ a, C a)) ⊕ₗ Q)) (a : ι) (u : Fin n) :
    (cyclicFlipPerm n (posMod r n) (k - j - p) u).val + 1 ∈
      sigmaBlockLabels (inducedMidLE (intervalEvacuation j k f)) a ↔
      u.val + 1 ∈ sigmaBlockLabels (inducedMidLE f) a := by
  rw [← bkIntervalWord_shiftedAdjPerm_eq_cyclicFlipPerm hn_pos hk hlo hhi]
  exact mem_sigmaBlockLabels_inducedMidLE_intervalEvacuation hp hn j k f a u

/-- Equivariance of `sigmaBlockLabels ∘ inducedMidLE` under the squared cactus element
`(benderKnuth i * intervalEvacuation j k) ^ 2`. -/
theorem mem_sigmaBlockLabels_inducedMidLE_cactusSq {p n : ℕ}
    (hp : Nat.card P = p) (hn : Nat.card (Σ a, C a) = n)
    (i j k : ℕ) (f : LinearExtension ((P ⊕ₗ (Σ a, C a)) ⊕ₗ Q)) (a : ι) (u : Fin n) :
    (((shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) ^ 2) u).val + 1 ∈
      sigmaBlockLabels
        (inducedMidLE ((((benderKnuth i * intervalEvacuation j k) ^ 2 :
          Equiv.Perm (LinearExtension ((P ⊕ₗ (Σ a, C a)) ⊕ₗ Q))) f))) a ↔
      u.val + 1 ∈ sigmaBlockLabels (inducedMidLE f) a := by
  rw [sq, sq]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rw [mem_sigmaBlockLabels_inducedMidLE_benderKnuth hp hn i _ a _,
    mem_sigmaBlockLabels_inducedMidLE_intervalEvacuation hp hn j k _ a _,
    mem_sigmaBlockLabels_inducedMidLE_benderKnuth hp hn i _ a _,
    mem_sigmaBlockLabels_inducedMidLE_intervalEvacuation hp hn j k f a u]

end TripleSigmaEquivariance

/-! ### 2. Disjoint-Union Shuffle Witness, Ordered Set Partition Criterion, and Necessity -/

section ShuffleWitness

/-- **Binary Disjoint-Union Shuffle Witness**: for any two nonempty finite posets `A` and `B`,
`Nat.card (A ⊕ B) = n`, and distinct indices `u ≠ v` in `Fin n`, there exists a linear extension
`g : LinearExtension (A ⊕ B)` placing `u.val + 1` in `inlLabelSet g` and `v.val + 1` outside
`inlLabelSet g`. -/
theorem exists_mem_notMem_inlLabelSet_of_ne {A B : Type*} [PartialOrder A] [PartialOrder B]
    [Finite A] [Finite B] [Nonempty A] [Nonempty B] {n : ℕ} (hn : Nat.card (A ⊕ B) = n)
    {u v : Fin n} (huv : u ≠ v) :
    ∃ g : LinearExtension (A ⊕ B),
      u.val + 1 ∈ inlLabelSet g ∧ v.val + 1 ∉ inlLabelSet g := by
  have hcardAB : Nat.card A + Nat.card B = n := Nat.card_sum.symm.trans hn
  have hA_pos : 0 < Nat.card A := Nat.card_pos
  have hB_pos : 0 < Nat.card B := Nat.card_pos
  let U : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase v).erase u
  have hU_card : U.card = n - 2 := by
    have huv' : u ∈ (Finset.univ : Finset (Fin n)).erase v :=
      Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
    rw [Finset.card_erase_of_mem huv', Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ :=
    Finset.exists_subset_card_eq (s := U) (n := Nat.card A - 1) (by omega)
  have hu_not_S₀ : u ∉ S₀ := fun h ↦ (Finset.mem_erase.mp (hS₀_sub h)).1 rfl
  have hv_not_S₀ : v ∉ S₀ := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hS₀_sub h)).2).1 rfl
  let T : Finset (Fin n) := insert u S₀
  have hu_T : u ∈ T := Finset.mem_insert_self u S₀
  have hv_not_T : v ∉ T := fun h ↦
    (Finset.mem_insert.mp h).elim (fun hvu ↦ huv hvu.symm) hv_not_S₀
  have hT_card : T.card = Nat.card A := by
    rw [Finset.card_insert_of_notMem hu_not_S₀, hS₀_card]; omega
  have hTc_card : Tᶜ.card = Nat.card B := by
    rw [Finset.card_compl, Fintype.card_fin, hT_card]; omega
  obtain ⟨gA⟩ := (inferInstance : Nonempty (LinearExtension A))
  obtain ⟨gB⟩ := (inferInstance : Nonempty (LinearExtension B))
  let embA : Fin (Nat.card A) ↪o Fin n :=
    (T.orderIsoOfFin hT_card).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let embB : Fin (Nat.card B) ↪o Fin n :=
    (Tᶜ.orderIsoOfFin hTc_card).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let lbl : A ⊕ B → ℕ := fun x ↦
    match x with
    | Sum.inl a => (embA (gA.rank a)).val + 1
    | Sum.inr b => (embB (gB.rank b)).val + 1
  have hmemA : ∀ a : A, (⟨lbl (Sum.inl a) - 1, by dsimp [lbl]; omega⟩ : Fin n) ∈ T := fun a ↦ by
    have hfin : (⟨lbl (Sum.inl a) - 1, by dsimp [lbl]; omega⟩ : Fin n) = embA (gA.rank a) :=
      Fin.ext (by dsimp [lbl])
    rw [hfin]; exact (T.orderIsoOfFin hT_card (gA.rank a)).2
  have hmemB : ∀ b : B, (⟨lbl (Sum.inr b) - 1, by dsimp [lbl]; omega⟩ : Fin n) ∈ Tᶜ := fun b ↦ by
    have hfin : (⟨lbl (Sum.inr b) - 1, by dsimp [lbl]; omega⟩ : Fin n) = embB (gB.rank b) :=
      Fin.ext (by dsimp [lbl])
    rw [hfin]; exact (Tᶜ.orderIsoOfFin hTc_card (gB.rank b)).2
  have hbij : Set.BijOn lbl Set.univ (Set.Icc 1 (Nat.card (A ⊕ B))) := by
    rw [hn]
    refine ⟨fun x _ ↦ ?_, fun x₁ _ x₂ _ h ↦ ?_, ?_⟩
    · rcases x with a | b <;> dsimp only [lbl]
      · have := (embA (gA.rank a)).isLt; exact ⟨by omega, by omega⟩
      · have := (embB (gB.rank b)).isLt; exact ⟨by omega, by omega⟩
    · rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂
      · dsimp only [lbl] at h
        exact congr_arg Sum.inl (gA.rank.injective (embA.injective (Fin.ext (by omega))))
      · exfalso
        have h1 := hmemA a₁
        have h2 := Finset.mem_compl.mp (hmemB b₂)
        have hfin : (⟨lbl (Sum.inl a₁) - 1, by dsimp [lbl]; omega⟩ : Fin n) =
            ⟨lbl (Sum.inr b₂) - 1, by dsimp [lbl]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at h1; exact h2 h1
      · exfalso
        have h1 := Finset.mem_compl.mp (hmemB b₁)
        have h2 := hmemA a₂
        have hfin : (⟨lbl (Sum.inr b₁) - 1, by dsimp [lbl]; omega⟩ : Fin n) =
            ⟨lbl (Sum.inl a₂) - 1, by dsimp [lbl]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at h1; exact h1 h2
      · dsimp only [lbl] at h
        exact congr_arg Sum.inr (gB.rank.injective (embB.injective (Fin.ext (by omega))))
    · rintro k ⟨hk1, hkn⟩
      let w : Fin n := ⟨k - 1, by omega⟩
      by_cases hw : w ∈ T
      · let idx := (T.orderIsoOfFin hT_card).symm ⟨w, hw⟩
        refine ⟨Sum.inl (gA.toEquiv idx), Set.mem_univ _, ?_⟩
        dsimp only [lbl]
        rw [rank_toEquiv]
        have hval : (embA idx).val = w.val := by
          change ((T.orderIsoOfFin hT_card idx : ↥T) : Fin n).val = w.val
          rw [(T.orderIsoOfFin hT_card).apply_symm_apply]
        rw [hval]; dsimp only [w]; omega
      · have hwc : w ∈ Tᶜ := Finset.mem_compl.mpr hw
        let idx := (Tᶜ.orderIsoOfFin hTc_card).symm ⟨w, hwc⟩
        refine ⟨Sum.inr (gB.toEquiv idx), Set.mem_univ _, ?_⟩
        dsimp only [lbl]
        rw [rank_toEquiv]
        have hval : (embB idx).val = w.val := by
          change ((Tᶜ.orderIsoOfFin hTc_card idx : ↥(Tᶜ)) : Fin n).val = w.val
          rw [(Tᶜ.orderIsoOfFin hTc_card).apply_symm_apply]
        rw [hval]; dsimp only [w]; omega
  have hmono : ∀ ⦃x y : A ⊕ B⦄, x < y → lbl x < lbl y := by
    rintro (a₁ | b₁) (a₂ | b₂) hlt
    · have ha : a₁ < a₂ := Sum.inl_lt_inl_iff.mp hlt
      have hr : embA (gA.rank a₁) < embA (gA.rank a₂) :=
        embA.strictMono (gA.rank_strictMono ha)
      dsimp only [lbl]; exact Nat.add_lt_add_right (Fin.lt_def.mp hr) 1
    · exact (Sum.not_inl_le_inr hlt.le).elim
    · exact (Sum.not_inr_le_inl hlt.le).elim
    · have hb : b₁ < b₂ := Sum.inr_lt_inr_iff.mp hlt
      have hr : embB (gB.rank b₁) < embB (gB.rank b₂) :=
        embB.strictMono (gB.rank_strictMono hb)
      dsimp only [lbl]; exact Nat.add_lt_add_right (Fin.lt_def.mp hr) 1
  let g : LinearExtension (A ⊕ B) := ofLabeling lbl hbij hmono
  refine ⟨g, ?_, ?_⟩
  · let idx_u := (T.orderIsoOfFin hT_card).symm ⟨u, hu_T⟩
    refine (mem_inlLabelSet_iff g).mpr ⟨gA.toEquiv idx_u, ?_⟩
    rw [label_ofLabeling]
    dsimp only [lbl]
    rw [rank_toEquiv]
    have hval : (embA idx_u).val = u.val := by
      change ((T.orderIsoOfFin hT_card idx_u : ↥T) : Fin n).val = u.val
      rw [(T.orderIsoOfFin hT_card).apply_symm_apply]
    rw [hval]
  · intro hv_in
    obtain ⟨a, ha⟩ := (mem_inlLabelSet_iff g).mp hv_in
    rw [label_ofLabeling] at ha
    have hm := hmemA a
    have hfin : (⟨lbl (Sum.inl a) - 1, by dsimp [lbl]; omega⟩ : Fin n) = v :=
      Fin.ext (by dsimp; omega)
    rw [hfin] at hm
    exact hv_not_T hm

end ShuffleWitness

end SigmaLinearExt

section CompatibilityBridge

private def BoolSigmaCarrier.{u} (A B : Type u) : Bool → Type u
  | true => A
  | false => B

private instance instPartialOrderBoolSigmaCarrier.{u} {A B : Type u} [PartialOrder A]
    [PartialOrder B] : ∀ b : Bool, PartialOrder (BoolSigmaCarrier A B b)
  | true => inferInstanceAs (PartialOrder A)
  | false => inferInstanceAs (PartialOrder B)

private instance instFiniteBoolSigmaCarrier.{u} {A B : Type u} [Finite A] [Finite B] :
    ∀ b : Bool, Finite (BoolSigmaCarrier A B b)
  | true => inferInstanceAs (Finite A)
  | false => inferInstanceAs (Finite B)

private def sumToBoolSigma.{u} (A B : Type u) [PartialOrder A] [PartialOrder B] :
    A ⊕ B ≃o (Σ b : Bool, BoolSigmaCarrier A B b) where
  toFun
    | Sum.inl a => ⟨true, a⟩
    | Sum.inr b => ⟨false, b⟩
  invFun
    | ⟨true, a⟩ => Sum.inl a
    | ⟨false, b⟩ => Sum.inr b
  left_inv x := by rcases x with _ | _ <;> rfl
  right_inv y := by rcases y with ⟨_ | _, _⟩ <;> rfl
  map_rel_iff' := by
    rintro (a₁ | b₁) (a₂ | b₂)
    · rw [Sigma.le_def, Sum.inl_le_inl_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
    · simp [Sigma.le_def]
    · simp [Sigma.le_def]
    · rw [Sigma.le_def, Sum.inr_le_inr_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

private lemma sigmaBlockLabels_sumToBoolSigma_true.{u} {A B : Type u} [PartialOrder A]
    [PartialOrder B] [Finite A] [Finite B] (g : LinearExtension (A ⊕ B)) :
    sigmaBlockLabels ((sumToBoolSigma A B).linearExtensionCongr g) true =
      LinearExtension.inlLabelSet g := by
  ext u
  rw [mem_sigmaBlockLabels_iff, LinearExtension.mem_inlLabelSet_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  · simpa [sumToBoolSigma] using ha
  · simpa [sumToBoolSigma] using ha

private def sumLexCongrIso {A A' B B' : Type*} [PartialOrder A] [PartialOrder A']
    [PartialOrder B] [PartialOrder B'] (eA : A ≃o A') (eB : B ≃o B') :
    A ⊕ₗ B ≃o A' ⊕ₗ B' where
  toEquiv := toLex.symm.trans ((Equiv.sumCongr eA.toEquiv eB.toEquiv).trans toLex)
  map_rel_iff' := by
    intro x y
    obtain ⟨a₁ | b₁, rfl⟩ := toLex.surjective x <;>
      obtain ⟨a₂ | b₂, rfl⟩ := toLex.surjective y <;>
      simp

private lemma inducedMidLE_tripleMidCongr {P D D' Q : Type*} [PartialOrder P] [PartialOrder D]
    [PartialOrder D'] [PartialOrder Q] [Finite P] [Finite D] [Finite D'] [Finite Q]
    (eD : D ≃o D') (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) :
    let eR : (P ⊕ₗ D) ⊕ₗ Q ≃o (P ⊕ₗ D') ⊕ₗ Q :=
      sumLexCongrIso (sumLexCongrIso (OrderIso.refl P) eD) (OrderIso.refl Q)
    inducedMidLE (eR.linearExtensionCongr f) = eD.linearExtensionCongr (inducedMidLE f) := by
  intro eR
  refine LinearExtension.ext_label fun y ↦ ?_
  have hsymm : eR.symm (tripleMidInl y) = tripleMidInl (eD.symm y) := rfl
  rw [label_inducedMidLE, OrderIso.linearExtensionCongr_label, hsymm,
    OrderIso.linearExtensionCongr_label, label_inducedMidLE]

private lemma cactusSq_linearExtensionCongr {R R' : Type*} [PartialOrder R] [PartialOrder R']
    [Finite R] [Finite R'] (eR : R ≃o R') (i j k : ℕ) (f : LinearExtension R) :
    eR.linearExtensionCongr
      ((((LinearExtension.benderKnuth (P := R) i *
        LinearExtension.intervalEvacuation j k) ^ 2 : Equiv.Perm (LinearExtension R)) f)) =
      (((LinearExtension.benderKnuth (P := R') i *
        LinearExtension.intervalEvacuation j k) ^ 2 : Equiv.Perm (LinearExtension R'))
        (eR.linearExtensionCongr f)) := by
  rw [sq, sq]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply,
    LinearExtension.linearExtensionCongr_benderKnuth,
    LinearExtension.linearExtensionCongr_intervalEvacuation]

/-- **Disconnected-Poset Necessity**: for any finite posets `P`, `D`, `Q` with `Nat.card P = p` and
`Nat.card D = n` such that `D` is disjoint-union decomposable (`IsSumDecomposable D`), if
`(benderKnuth i * intervalEvacuation j k) ^ 2` fixes `inducedMidLE f` for all
`f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)`, then
`(shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) ^ 2 = 1` in
`Equiv.Perm (Fin n)`. -/
theorem cactusSq_perm_eq_one_of_isSumDecomposable {P D Q : Type*}
    [PartialOrder P] [PartialOrder D] [PartialOrder Q] [Finite P] [Finite D] [Finite Q]
    {p n : ℕ} (hP : Nat.card P = p) (hD : Nat.card D = n)
    (hdec : IsSumDecomposable D) {i j k : ℕ}
    (hfix : ∀ f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q),
      inducedMidLE
        ((((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
          LinearExtension.intervalEvacuation j k) ^ 2 :
            Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)) =
        inducedMidLE f) :
    (shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) ^ 2 = 1 := by
  obtain ⟨s, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hcl⟩ := hdec
  have _ : Nonempty s := ⟨⟨a₀, ha₀⟩⟩
  have _ : Nonempty (sᶜ : Set D) := ⟨⟨b₀, hb₀⟩⟩
  let C : Bool → Type _ := BoolSigmaCarrier (↥s) (↥(sᶜ : Set D))
  let eSum : D ≃o ↥s ⊕ ↥(sᶜ : Set D) := orderIsoSumOfClopen s hcl
  let eSig : D ≃o Σ b : Bool, C b := eSum.trans (sumToBoolSigma (↥s) (↥(sᶜ : Set D)))
  let eR : (P ⊕ₗ D) ⊕ₗ Q ≃o (P ⊕ₗ (Σ b : Bool, C b)) ⊕ₗ Q :=
    sumLexCongrIso (sumLexCongrIso (OrderIso.refl P) eSig) (OrderIso.refl Q)
  have hn_sum : Nat.card (↥s ⊕ ↥(sᶜ : Set D)) = n :=
    (Nat.card_congr eSum.symm.toEquiv).trans hD
  have hn_sig : Nat.card (Σ b : Bool, C b) = n :=
    (Nat.card_congr eSig.symm.toEquiv).trans hD
  set w := (shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) ^ 2
  by_contra hw
  have hex : ∃ u : Fin n, w u ≠ u := by
    by_contra hall; push Not at hall
    exact hw (Equiv.ext hall)
  obtain ⟨u, huv⟩ := hex
  obtain ⟨gSum, hu_in, hwu_out⟩ :=
    exists_mem_notMem_inlLabelSet_of_ne hn_sum huv.symm
  let gSig : LinearExtension (Σ b : Bool, C b) :=
    (sumToBoolSigma (↥s) (↥(sᶜ : Set D))).linearExtensionCongr gSum
  have hblk_eq : sigmaBlockLabels gSig true = LinearExtension.inlLabelSet gSum :=
    sigmaBlockLabels_sumToBoolSigma_true gSum
  obtain ⟨fP⟩ := (inferInstance : Nonempty (LinearExtension P))
  obtain ⟨fQ⟩ := (inferInstance : Nonempty (LinearExtension Q))
  let fSig : LinearExtension ((P ⊕ₗ (Σ b : Bool, C b)) ⊕ₗ Q) :=
    tripleLexSumEquiv.symm (fP, gSig, fQ)
  have hmid_fSig : inducedMidLE fSig = gSig :=
    inducedMidLE_tripleLexSumEquiv_symm (fP, gSig, fQ)
  let f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q) := eR.symm.linearExtensionCongr fSig
  have hfSig_eq : eR.linearExtensionCongr f = fSig := by
    change (eR.symm.linearExtensionCongr.trans eR.linearExtensionCongr) fSig = fSig
    rw [← OrderIso.linearExtensionCongr_trans, OrderIso.symm_trans_self,
      OrderIso.linearExtensionCongr_refl]; rfl
  have hmid_fix_sig :
      inducedMidLE
        ((((LinearExtension.benderKnuth (P := (P ⊕ₗ (Σ b : Bool, C b)) ⊕ₗ Q) i *
          LinearExtension.intervalEvacuation j k) ^ 2 :
            Equiv.Perm (LinearExtension ((P ⊕ₗ (Σ b : Bool, C b)) ⊕ₗ Q))) fSig)) =
        inducedMidLE fSig := by
    rw [← hfSig_eq, ← cactusSq_linearExtensionCongr eR i j k f,
      inducedMidLE_tripleMidCongr eSig, inducedMidLE_tripleMidCongr eSig, hfix f]
  have hequiv :=
    mem_sigmaBlockLabels_inducedMidLE_cactusSq hP hn_sig i j k fSig true u
  rw [hmid_fix_sig, hmid_fSig, hblk_eq] at hequiv
  exact hwu_out (hequiv.mpr hu_in)

/-- **Ordered Set Partition Equivalence for `(P ⊕ₗ D) ⊕ₗ Q`**: for any finite posets `P`, `D`, `Q`
with `Nat.card P = p` and `D ∈ 𝔇_n`, and any `i, j, k : ℕ`, the squared cactus element
`(benderKnuth i * intervalEvacuation j k) ^ 2` fixes the labels of all elements in `D` across all
linear extensions `f` of `(P ⊕ₗ D) ⊕ₗ Q` if and only if
`(shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) ^ 2 = 1` in
`Equiv.Perm (Fin n)`. -/
theorem fixes_labels_tripleMidInl_iff_perm {P D Q : Type*}
    [PartialOrder P] [PartialOrder D] [PartialOrder Q] [Finite P] [Finite D] [Finite Q]
    {p n : ℕ} (hP : Nat.card P = p) (hD : IsDisjointChainUnion n D)
    (i j k : ℕ) :
    (∀ f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q), ∀ x : D,
      ((((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
        LinearExtension.intervalEvacuation j k) ^ 2 :
          Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)).label (tripleMidInl x) =
        f.label (tripleMidInl x)) ↔
      (shiftedAdjPerm n p i * CactusGroup.bkIntervalWord (shiftedAdjPerm n p) j k) ^ 2 = 1 := by
  simp_rw [forall_label_tripleMidInl_eq_iff]
  have hn_ge1 : 1 ≤ n := hD.one_le
  rcases eq_or_lt_of_le hn_ge1 with rfl | hn_gt1
  · constructor
    · intro _
      exact Subsingleton.elim _ _
    · intro _ f
      have hcard1 : Nat.card D ≤ 1 := hD.natCard_eq.le
      have _ : Subsingleton D := Finite.card_le_one_iff_subsingleton.mp hcard1
      exact Subsingleton.elim _ _
  · constructor
    · intro hfix
      exact cactusSq_perm_eq_one_of_isSumDecomposable hP hD.natCard_eq
        (hD.isSumDecomposable hn_gt1) hfix
    · intro hperm f
      rw [isDisjointChainUnion_def] at hD
      rcases hD.2.2 with ⟨h1, _⟩ | ⟨_, ℓ, μ, _, _, hsum, ⟨eD⟩⟩
      · omega
      · let eR : (P ⊕ₗ D) ⊕ₗ Q ≃o (P ⊕ₗ ChainUnionPoset μ) ⊕ₗ Q :=
          sumLexCongrIso (sumLexCongrIso (OrderIso.refl P) eD) (OrderIso.refl Q)
        apply eD.linearExtensionCongr.injective
        rw [← inducedMidLE_tripleMidCongr eD, ← inducedMidLE_tripleMidCongr eD f,
          cactusSq_linearExtensionCongr eR i j k f]
        have hn_cu : Nat.card (ChainUnionPoset μ) = n := (natCard_chainUnionPoset μ).trans hsum
        refine sigmaBlockLabels_injective fun r ↦ ?_
        ext m
        by_cases hm : 1 ≤ m ∧ m ≤ n
        · let u : Fin n := ⟨m - 1, by omega⟩
          have hu_val : u.val + 1 = m := by dsimp [u]; omega
          have heq := mem_sigmaBlockLabels_inducedMidLE_cactusSq hP hn_cu
            i j k (eR.linearExtensionCongr f) r u
          rw [hperm, Equiv.Perm.one_apply, hu_val] at heq
          exact heq
        · refine iff_of_false (fun h ↦ hm ?_) (fun h ↦ hm ?_)
          · have hb := bounds_of_mem_sigmaBlockLabels h
            rwa [hn_cu] at hb
          · have hb := bounds_of_mem_sigmaBlockLabels h
            rwa [hn_cu] at hb

/-- Equivalence of poset-level cactus-compatibility `IsCactusCompatible p n q` and symmetric-group
permutation cactus-compatibility `IsPermCactusCompatible p n q` for all `p, n, q : ℕ`. -/
theorem isCactusCompatible_iff_perm (p n q : ℕ) :
    IsCactusCompatible p n q ↔ IsPermCactusCompatible p n q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨fun _ ↦ isPermCactusCompatible_of_le_two (by omega), fun _ ↦ ?_⟩
    rw [isCactusCompatible_def]
    intro _ _ _ _ _ _ _ _ _ _ hD
    exact absurd hD.one_le (by omega)
  · constructor
    · intro h
      rw [isPermCactusCompatible_def]
      intro i j k hi hij hjk hk
      let P0 := Fin p
      let D0 := AntichainPoset (Fin n)
      let Q0 := Fin q
      have hP0 : Nat.card P0 = p := Nat.card_fin p
      have hD0 : IsDisjointChainUnion n D0 := isDisjointChainUnion_antichainPoset hn_pos
      have hQ0 : Nat.card Q0 = q := Nat.card_fin q
      exact (fixes_labels_tripleMidInl_iff_perm hP0 hD0 i j k).mp fun f x ↦
        h P0 D0 Q0 hP0 hD0 hQ0 f hi hij hjk hk x
    · intro hperm
      rw [isCactusCompatible_def]
      intro P D Q _ _ _ _ _ _ hP hD _ f i j k hi hij hjk hk x
      exact (fixes_labels_tripleMidInl_iff_perm hP hD i j k).mpr
        (hperm hi hij hjk hk) f x

/-- Independence of `IsCactusCompatible p n q` from the choice of finite posets `P`, `D ∈ 𝔇_n`,
and `Q` of cardinalities `p`, `n`, `q`: fixing middle-summand labels on a single triple
`(P ⊕ₗ D) ⊕ₗ Q` is equivalent to `IsCactusCompatible p n q`. -/
theorem isCactusCompatible_iff_for_posets {P D Q : Type*}
    [PartialOrder P] [PartialOrder D] [PartialOrder Q] [Finite P] [Finite D] [Finite Q]
    {p n q : ℕ} (hP : Nat.card P = p) (hD : IsDisjointChainUnion n D) (hQ : Nat.card Q = q) :
    (∀ (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) ⦃i j k : ℕ⦄,
      1 ≤ i → i + 1 < j → j < k → k ≤ p + n + q →
      ∀ x : D,
        ((((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
          LinearExtension.intervalEvacuation j k) ^ 2 :
            Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)).label (tripleMidInl x) =
          f.label (tripleMidInl x)) ↔
      IsCactusCompatible p n q := by
  refine ⟨fun h ↦ ?_, fun h f i j k hi hij hjk hk x ↦
    h.fixes_labels_univ hP hD hQ f hi hij hjk hk x⟩
  rw [isCactusCompatible_iff_perm, isPermCactusCompatible_def]
  intro i j k hi hij hjk hk
  exact (fixes_labels_tripleMidInl_iff_perm hP hD i j k).mp fun f x ↦ h f hi hij hjk hk x

/-- **Disconnected-Poset Necessity for LE-Cactus Triple Sums**: if `D` is a disconnected
(`IsSumDecomposable`) finite poset of cardinality `n` and `(P ⊕ₗ D) ⊕ₗ Q` is LE-cactus with
`Nat.card P = p` and `Nat.card Q = q`, then `(p, n, q)` is cactus-compatible. -/
theorem isCactusCompatible_of_isSumDecomposable {P D Q : Type*}
    [PartialOrder P] [PartialOrder D] [PartialOrder Q] [Finite P] [Finite D] [Finite Q]
    {p n q : ℕ} (hcac : IsLECactus ((P ⊕ₗ D) ⊕ₗ Q))
    (hP : Nat.card P = p) (hD : Nat.card D = n) (hQ : Nat.card Q = q)
    (hdec : IsSumDecomposable D) :
    IsCactusCompatible p n q := by
  rw [isCactusCompatible_iff_perm, isPermCactusCompatible_def]
  intro i j k hi hij hjk hk
  have hcardR : Nat.card ((P ⊕ₗ D) ⊕ₗ Q) = p + n + q := by
    rw [LinearExtension.natCard_lexSum, LinearExtension.natCard_lexSum, hP, hD, hQ]
  have hsq := hcac hi hij hjk (hcardR.symm ▸ hk)
  exact cactusSq_perm_eq_one_of_isSumDecomposable hP hD hdec fun f ↦ by
    rw [hsq, Equiv.Perm.one_apply]

/-- Necessary numerical condition for `(P ⊕ₗ D) ⊕ₗ Q` to be LE-cactus when `D` is a disconnected
poset of size `3`. -/
theorem disconnected_three_cond_of_isLECactus {P D Q : Type*}
    [PartialOrder P] [PartialOrder D] [PartialOrder Q] [Finite P] [Finite D] [Finite Q]
    {p q : ℕ} (hcac : IsLECactus ((P ⊕ₗ D) ⊕ₗ Q))
    (hP : Nat.card P = p) (hD : Nat.card D = 3) (hQ : Nat.card Q = q)
    (hdec : IsSumDecomposable D) :
    (q : ℤ) - 1 < p ∨ ((p : ℤ) = (q : ℤ) - 1 ∧ posMod q 3 ≠ 1 ∧ posMod q 3 ≠ 3) := by
  rw [← isPermCactusCompatible_three_iff, ← isCactusCompatible_iff_perm]
  exact isCactusCompatible_of_isSumDecomposable hcac hP hD hQ hdec

/-- Necessary numerical condition for `(P ⊕ₗ D) ⊕ₗ Q` to be LE-cactus when `D` is a disconnected
poset of size `n > 3`. -/
theorem disconnected_gt_three_cond_of_isLECactus {P D Q : Type*}
    [PartialOrder P] [PartialOrder D] [PartialOrder Q] [Finite P] [Finite D] [Finite Q]
    {p n q : ℕ} (hcac : IsLECactus ((P ⊕ₗ D) ⊕ₗ Q))
    (hn : 3 < n) (hP : Nat.card P = p) (hD : Nat.card D = n) (hQ : Nat.card Q = q)
    (hdec : IsSumDecomposable D) :
    (q : ℤ) + n - 4 < p ∨
      ((p : ℤ) = (q : ℤ) + n - 4 ∧ posMod q n ≠ 1 ∧ posMod q n ≠ 3) ∨
      ∃ r : ℕ, 4 < r ∧ (p : ℤ) = (q : ℤ) + n - r ∧ r - 1 < posMod q n := by
  rw [← isPermCactusCompatible_of_three_lt_iff hn, ← isCactusCompatible_iff_perm]
  exact isCactusCompatible_of_isSumDecomposable hcac hP hD hQ hdec

end CompatibilityBridge

/-! ### 3. Poset-Level Cactus-Compatibility Classifications and Counterexample -/

section PosetClassifications

/-- If `q + n - 4 < p`, then `(p, n, q)` is cactus-compatible. -/
theorem isCactusCompatible_of_gt {p n q : ℕ} (h : (q : ℤ) + n - 4 < p) :
    IsCactusCompatible p n q :=
  (isCactusCompatible_iff_perm p n q).mpr (isPermCactusCompatible_of_gt h)

/-- If `q + n - 4 < p`, then `(benderKnuth i * intervalEvacuation j k) ^ 2` fixes all labels in
`D ∈ 𝔇_n` for every linear extension `f` of `(P ⊕ₗ D) ⊕ₗ Q` and all `1 ≤ i`,
`i + 1 < j < k ≤ p + n + q`. -/
theorem fixes_labels_tripleMidInl_of_gt {P D Q : Type*}
    [PartialOrder P] [PartialOrder D] [PartialOrder Q] [Finite P] [Finite D] [Finite Q]
    {p n q : ℕ} (hP : Nat.card P = p) (hD : IsDisjointChainUnion n D) (hQ : Nat.card Q = q)
    (hgt : (q : ℤ) + n - 4 < p) (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) {i j k : ℕ}
    (hi : 1 ≤ i) (hij : i + 1 < j) (hjk : j < k) (hk : k ≤ p + n + q) (x : D) :
    ((((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
      LinearExtension.intervalEvacuation j k) ^ 2 :
        Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)).label (tripleMidInl x) =
      f.label (tripleMidInl x) :=
  (isCactusCompatible_of_gt hgt).fixes_labels_univ hP hD hQ f hi hij hjk hk x

/-- For `3 ≤ n` and `p = q + n - 4`, `(p, n, q)` is cactus-compatible if and only if
`posMod q n ≠ 1 ∧ posMod q n ≠ 3`. -/
theorem isCactusCompatible_iff_of_eq_sub_four {p n q : ℕ} (hn : 3 ≤ n)
    (hp : (p : ℤ) = (q : ℤ) + n - 4) :
    IsCactusCompatible p n q ↔ posMod q n ≠ 1 ∧ posMod q n ≠ 3 :=
  (isCactusCompatible_iff_perm p n q).trans (isPermCactusCompatible_iff_of_eq_sub_four hn hp)

/-- Fixed-poset characterization for `3 ≤ n` and `p = q + n - 4`: `(t_i * q_{j,k}) ^ 2` fixes all
labels in `D ∈ 𝔇_n` across `LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)` if and only if
`posMod q n ≠ 1 ∧ posMod q n ≠ 3`. -/
theorem fixes_labels_tripleMidInl_iff_of_eq_sub_four {P D Q : Type*}
    [PartialOrder P] [PartialOrder D] [PartialOrder Q] [Finite P] [Finite D] [Finite Q]
    {p n q : ℕ} (hP : Nat.card P = p) (hD : IsDisjointChainUnion n D) (hQ : Nat.card Q = q)
    (hn : 3 ≤ n) (hp : (p : ℤ) = (q : ℤ) + n - 4) :
    (∀ (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) ⦃i j k : ℕ⦄,
      1 ≤ i → i + 1 < j → j < k → k ≤ p + n + q →
      ∀ x : D,
        ((((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
          LinearExtension.intervalEvacuation j k) ^ 2 :
            Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)).label (tripleMidInl x) =
          f.label (tripleMidInl x)) ↔
      posMod q n ≠ 1 ∧ posMod q n ≠ 3 :=
  (isCactusCompatible_iff_for_posets hP hD hQ).trans
    (isCactusCompatible_iff_of_eq_sub_four hn hp)

/-- For `3 < n`, `4 < r`, and `p = q + n - r`, `(p, n, q)` is cactus-compatible if and only if
`r - 1 < posMod q n`. -/
theorem isCactusCompatible_iff_of_eq_sub_gt_four {p n q r : ℕ} (hn : 3 < n) (hr : 4 < r)
    (hp : (p : ℤ) = (q : ℤ) + n - r) :
    IsCactusCompatible p n q ↔ r - 1 < posMod q n :=
  (isCactusCompatible_iff_perm p n q).trans (isPermCactusCompatible_iff_of_eq_sub_gt_four hn hr hp)

/-- Fixed-poset characterization for `3 < n`, `4 < r`, and `p = q + n - r`: `(t_i * q_{j,k}) ^ 2`
fixes all labels in `D ∈ 𝔇_n` across `LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)` if and only if
`r - 1 < posMod q n`. -/
theorem fixes_labels_tripleMidInl_iff_of_eq_sub_gt_four {P D Q : Type*}
    [PartialOrder P] [PartialOrder D] [PartialOrder Q] [Finite P] [Finite D] [Finite Q]
    {p n q r : ℕ} (hP : Nat.card P = p) (hD : IsDisjointChainUnion n D) (hQ : Nat.card Q = q)
    (hn : 3 < n) (hr : 4 < r) (hp : (p : ℤ) = (q : ℤ) + n - r) :
    (∀ (f : LinearExtension ((P ⊕ₗ D) ⊕ₗ Q)) ⦃i j k : ℕ⦄,
      1 ≤ i → i + 1 < j → j < k → k ≤ p + n + q →
      ∀ x : D,
        ((((LinearExtension.benderKnuth (P := (P ⊕ₗ D) ⊕ₗ Q) i *
          LinearExtension.intervalEvacuation j k) ^ 2 :
            Equiv.Perm (LinearExtension ((P ⊕ₗ D) ⊕ₗ Q))) f)).label (tripleMidInl x) =
          f.label (tripleMidInl x)) ↔
      r - 1 < posMod q n :=
  (isCactusCompatible_iff_for_posets hP hD hQ).trans
    (isCactusCompatible_iff_of_eq_sub_gt_four hn hr hp)

/-- **Cactus-Compatibility Classification for `3 < n`**: `(p, n, q)` is cactus-compatible if and
only if:
1. `q + n - 4 < p`, or
2. `p = q + n - 4` and `posMod q n ≠ 1 ∧ posMod q n ≠ 3`, or
3. `p = q + n - r` for some `r > 4` with `r - 1 < posMod q n`. -/
theorem isCactusCompatible_of_three_lt_iff {n : ℕ} (hn : 3 < n) (p q : ℕ) :
    IsCactusCompatible p n q ↔
      (q : ℤ) + n - 4 < p ∨
      ((p : ℤ) = (q : ℤ) + n - 4 ∧ posMod q n ≠ 1 ∧ posMod q n ≠ 3) ∨
      ∃ r : ℕ, 4 < r ∧ (p : ℤ) = (q : ℤ) + n - r ∧ r - 1 < posMod q n :=
  (isCactusCompatible_iff_perm p n q).trans (isPermCactusCompatible_of_three_lt_iff hn p q)

/-- For `3 < n`, if `p ≤ q - 1`, then `(p, n, q)` is not cactus-compatible. -/
theorem not_isCactusCompatible_of_le_sub_one {p n q : ℕ} (hn : 3 < n)
    (hpq : (p : ℤ) ≤ (q : ℤ) - 1) : ¬ IsCactusCompatible p n q := by
  rw [isCactusCompatible_of_three_lt_iff hn]
  rintro (hgt | ⟨heq, _⟩ | ⟨r, _, hpr, hmod⟩)
  · omega
  · omega
  · have hm_le : posMod q n ≤ n := posMod_le q (by omega)
    omega

/-- **Cactus-Compatibility Classification for `n = 3`**: `(p, 3, q)` is cactus-compatible if and
only if `q - 1 < p` or `p = q - 1` with `posMod q 3 ≠ 1 ∧ posMod q 3 ≠ 3` (equivalently
`posMod q 3 = 2`). -/
theorem isCactusCompatible_three_iff (p q : ℕ) :
    IsCactusCompatible p 3 q ↔
      (q : ℤ) - 1 < p ∨ ((p : ℤ) = (q : ℤ) - 1 ∧ posMod q 3 ≠ 1 ∧ posMod q 3 ≠ 3) :=
  (isCactusCompatible_iff_perm p 3 q).trans (isPermCactusCompatible_three_iff p q)

/-- Sharp strict-inequality corollary for `n = 3`: if `p < q - 1`, then `(p, 3, q)` is not
cactus-compatible. -/
theorem not_isCactusCompatible_three_of_lt_sub_one {p q : ℕ} (hpq : (p : ℤ) < (q : ℤ) - 1) :
    ¬ IsCactusCompatible p 3 q := by
  rw [isCactusCompatible_three_iff]
  rintro (hgt | ⟨heq, _⟩) <;> omega

/-- Concrete positive witness `(p, n, q) = (1, 3, 2)`: `(1, 3, 2)` is cactus-compatible despite
satisfying `p = q - 1` (`p ≤ q - 1`), since `posMod 2 3 = 2 ∉ {1, 3}`. -/
theorem isCactusCompatible_one_three_two : IsCactusCompatible 1 3 2 := by
  rw [isCactusCompatible_three_iff]
  refine Or.inr ⟨by norm_num, ?_, ?_⟩
  · rw [Nat.cast_ofNat, posMod_two_three]; decide
  · rw [Nat.cast_ofNat, posMod_two_three]; decide

/-- Counterexample to the `p ≤ q - 1` sentence for `n = 3`: there exist positive integers `p, q`
satisfying `p ≤ q - 1` for which `(p, 3, q)` is cactus-compatible. -/
theorem exists_le_sub_one_and_isCactusCompatible_three :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (p : ℤ) ≤ (q : ℤ) - 1 ∧ IsCactusCompatible p 3 q :=
  ⟨1, 2, by decide, by decide, by norm_num, isCactusCompatible_one_three_two⟩

/-- Every triple `(p, n, q)` with `n ≤ 2` is cactus-compatible. -/
theorem isCactusCompatible_of_le_two {p n q : ℕ} (hn : n ≤ 2) :
    IsCactusCompatible p n q :=
  (isCactusCompatible_iff_perm p n q).mpr (isPermCactusCompatible_of_le_two hn)

/-- For all `p, q : ℕ`, `(p, 1, q)` is cactus-compatible. -/
theorem isCactusCompatible_one (p q : ℕ) : IsCactusCompatible p 1 q :=
  isCactusCompatible_of_le_two (by decide)

/-- For all `p, q : ℕ`, `(p, 2, q)` is cactus-compatible. -/
theorem isCactusCompatible_two (p q : ℕ) : IsCactusCompatible p 2 q :=
  isCactusCompatible_of_le_two (by decide)

end PosetClassifications

end Papers.arxiv_2308_07240
