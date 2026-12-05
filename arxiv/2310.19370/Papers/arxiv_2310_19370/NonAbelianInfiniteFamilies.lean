module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19370.ConnectedCriteria
public import Papers.arxiv_2310_19370.NonAbelianSmallPositive

/-!
# Disconnected Cubic Generalized Cayley Graphs on Dicyclic, Dihedral, and Direct-Product Families

This module formalizes the infinite non-abelian family constructions and direct-product
constructions of disconnected cubic generalized Cayley graphs:

1. **Dicyclic groups $T_{4n}$ (`QuaternionGroup n`)**: at $n = 2$ ($T_8 \cong Q_8$), the candidate
   subset $\{b, a^2 b, a^4 b\}$ collapses to size $2$ and no disconnected cubic generalized Cayley
   graph exists; for every $n \ge 3$, `QuaternionGroup n` admits a disconnected cubic generalized
   Cayley graph.
2. **Even dihedral groups $D_{4n}$ (`DihedralGroup (2 * n)`)**: for every $n \ge 3$,
   `DihedralGroup (2 * n)` admits a disconnected cubic generalized Cayley graph, and for $n \ge 2$
   all cubic generalized Cayley graphs of `DihedralGroup (2 * n)` are connected and integral if and
   only if $n = 2$.
3. **Direct-product families**: each of `DihedralGroup 6 × Multiplicative (ZMod 2)`
   ($D_{12} \times \mathbb{Z}_2$), `QuaternionGroup 3 × Multiplicative (ZMod 2)`
   ($T_{12} \times \mathbb{Z}_2$), and `DihedralGroup 3 × Multiplicative (ZMod 4)`
   ($D_6 \times \mathbb{Z}_4$) admits a disconnected cubic generalized Cayley graph.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2310.19370»`:

* **Dicyclic groups $T_{4n}$ ($n = 2$ counterexample and sharp $n \ge 3$ theorem)**:
  `quaternionGroupTwo_card_xa_zero_two_four_eq_two`,
  `not_exists_disconnected_cubic_genCayleyGraph_quaternionGroup_two`,
  `not_lemma_4_7_literal`,
  `exists_disconnected_cubic_genCayleyGraph_quaternionGroup`,
  `exists_disconnected_cubic_genCayleyGraph_set_quaternionGroup`.
* **Dihedral groups $D_{4n}$ ($n \ge 2$)**:
  `exists_disconnected_cubic_genCayleyGraph_dihedralGroup_two_mul`,
  `exists_disconnected_cubic_genCayleyGraph_set_dihedralGroup_two_mul`,
  `forall_cubic_genCayleyGraph_dihedralGroup_two_mul_connected_and_isIntegral_iff`.
* **Direct-product families $D_{12} \times \mathbb{Z}_2$, $T_{12} \times \mathbb{Z}_2$, and
  $D_6 \times \mathbb{Z}_4$**:
  `exists_disconnected_cubic_genCayleyGraph_dihedralGroup_six_prod_zmod_two`,
  `exists_disconnected_cubic_genCayleyGraph_quaternionGroup_three_prod_zmod_two`,
  `exists_disconnected_cubic_genCayleyGraph_dihedralGroup_three_prod_zmod_four`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 4:

* Section 4, Lemma 4.7 (`\label{lem4.13}`):
  `quaternionGroupTwo_card_xa_zero_two_four_eq_two`,
  `not_exists_disconnected_cubic_genCayleyGraph_quaternionGroup_two`,
  `exists_disconnected_cubic_genCayleyGraph_quaternionGroup`.
* Section 4, Lemma 4.8 (`\label{lem4.14}`):
  `exists_disconnected_cubic_genCayleyGraph_dihedralGroup_two_mul`,
  `forall_cubic_genCayleyGraph_dihedralGroup_two_mul_connected_and_isIntegral_iff`.
* Section 4, Proposition 4.9 (`\label{cor4.15}`):
  `exists_disconnected_cubic_genCayleyGraph_dihedralGroup_six_prod_zmod_two`,
  `exists_disconnected_cubic_genCayleyGraph_quaternionGroup_three_prod_zmod_two`,
  `exists_disconnected_cubic_genCayleyGraph_dihedralGroup_three_prod_zmod_four`.
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph
open scoped Pointwise

/-! ### 1. Shared Index-Bound Obstruction for Disconnectedness -/

section Helpers

private lemma zmod_zero_two_four_distinct {m : ℕ} (hm : 6 ≤ m) :
    (0 : ZMod m) ≠ 2 ∧ (0 : ZMod m) ≠ 4 ∧ (2 : ZMod m) ≠ 4 := by
  have : NeZero m := ⟨by omega⟩
  have hv2 : ((2 : ℕ) : ZMod m).val = 2 := ZMod.val_natCast_of_lt (by omega)
  have hv4 : ((4 : ℕ) : ZMod m).val = 4 := ZMod.val_natCast_of_lt (by omega)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg ZMod.val h; simp only [ZMod.val_zero] at hv
    exact (by omega : 0 ≠ 2) (hv.trans hv2)
  · have hv := congrArg ZMod.val h; simp only [ZMod.val_zero] at hv
    exact (by omega : 0 ≠ 4) (hv.trans hv4)
  · exact (by omega : 2 ≠ 4) (hv2.symm.trans ((congrArg ZMod.val h).trans hv4))

private lemma not_connected_of_closure_le_zpowers {G : Type*} [Group G] [Finite G]
    {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) {g : G} {n : ℕ} (hn : 3 ≤ n)
    (hcardG : Nat.card G = 4 * n) (hpow : g ^ n = 1)
    (hle : Subgroup.closure (S * S⁻¹) ≤ Subgroup.zpowers g) :
    ¬ (genCayleyGraph α S).Connected := by
  intro hConn
  obtain ⟨_, hK_idx, _⟩ := hS.connected_genCayleyGraph_iff.mp hConn
  have hH_card : Nat.card (Subgroup.zpowers g) ≤ n := by
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
  have hK_card : Nat.card (Subgroup.closure (S * S⁻¹)) ≤ n :=
    (Subgroup.card_le_of_le hle).trans hH_card
  have hmul := (Subgroup.closure (S * S⁻¹)).index_mul_card
  rw [hcardG] at hmul
  nlinarith

end Helpers

/-! ### 2. Dicyclic Groups $T_{4n}$ (`QuaternionGroup n`): $n = 2$ Counterexample and $n \ge 3$ -/

section DicyclicDisconnected

/-- In `QuaternionGroup 2`, `xa 4 = xa 0` because `(4 : ZMod 4) = 0`, so the subset
`{xa 0, xa 2, xa 4}` collapses to cardinality `2`. -/
theorem quaternionGroupTwo_card_xa_zero_two_four_eq_two :
    ({QuaternionGroup.xa 0, QuaternionGroup.xa 2, QuaternionGroup.xa 4} :
      Finset (QuaternionGroup 2)).card = 2 := by
  decide

/-- In `QuaternionGroup 2` ($T_8 \cong Q_8$), every cubic generalized Cayley graph is connected;
no disconnected cubic generalized Cayley graph exists at $n = 2$. -/
theorem not_exists_disconnected_cubic_genCayleyGraph_quaternionGroup_two :
    ¬ ∃ (α : MulAut (QuaternionGroup 2)) (S : Finset (QuaternionGroup 2)),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (QuaternionGroup 2)) ∧
        (genCayleyGraph α (S : Set (QuaternionGroup 2))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set (QuaternionGroup 2))).Connected := by
  rintro ⟨α, S, hα, hS, hReg, hNotConn⟩
  exact hNotConn
    (connected_and_isIntegral_of_cubic_genCayleyGraph_quaternionGroup_two α S hα hS hReg).1

/-- Literal refutation of Lemma 4.7 (`arXiv:2310.19370v1`, `\label{lem4.13}`): the universal
claim over all `n ≥ 2` fails at `n = 2`. -/
theorem not_lemma_4_7_literal :
    ¬ ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      ∃ (α : MulAut (QuaternionGroup n)) (S : Finset (QuaternionGroup n)),
        IsInvolutory α ∧ IsGenCayleySet α (S : Set (QuaternionGroup n)) ∧
          (genCayleyGraph α (S : Set (QuaternionGroup n))).IsRegularOfDegree 3 ∧
          ¬ (genCayleyGraph α (S : Set (QuaternionGroup n))).Connected :=
  fun h ↦ not_exists_disconnected_cubic_genCayleyGraph_quaternionGroup_two (h 2 (le_refl 2))

private def dicyclicShiftFun (n : ℕ) : QuaternionGroup n → QuaternionGroup n
  | .a i => .a i
  | .xa i => .xa ((n : ZMod (2 * n)) + i)

private lemma dicyclicShiftFun_involutive (n : ℕ) :
    Function.Involutive (dicyclicShiftFun n) := by
  have h2n : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
    rw [show (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = ((2 * n : ℕ) : ZMod (2 * n)) by
      push_cast; ring, ZMod.natCast_self]
  rintro (i | i)
  · rfl
  · simp only [dicyclicShiftFun]; rw [← add_assoc, h2n, zero_add]

private def dicyclicShiftAut (n : ℕ) : MulAut (QuaternionGroup n) where
  toFun := dicyclicShiftFun n
  invFun := dicyclicShiftFun n
  left_inv := dicyclicShiftFun_involutive n
  right_inv := dicyclicShiftFun_involutive n
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [dicyclicShiftFun, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa,
        QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa] <;>
      congr 1 <;> ring

private lemma quaternion_a_pow {n : ℕ} (i : ZMod (2 * n)) (k : ℕ) :
    (QuaternionGroup.a i : QuaternionGroup n) ^ k = .a (i * (k : ZMod (2 * n))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- For every integer `n ≥ 3`, the dicyclic group `QuaternionGroup n` ($T_{4n}$, order `4 * n`)
admits a cubic generalized Cayley graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_quaternionGroup {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∃ (α : MulAut (QuaternionGroup n)) (S : Finset (QuaternionGroup n)),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (QuaternionGroup n)) ∧
        (genCayleyGraph α (S : Set (QuaternionGroup n))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set (QuaternionGroup n))).Connected := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let α := dicyclicShiftAut n
  let S : Finset (QuaternionGroup n) := {.xa 0, .xa 2, .xa 4}
  have h2n : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
    rw [show (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = ((2 * n : ℕ) : ZMod (2 * n)) by
      push_cast; ring, ZMod.natCast_self]
  have hα_sq : α * α = 1 := MulEquiv.ext (dicyclicShiftFun_involutive n)
  have hα : IsInvolutory α := by
    refine isInvolutory_iff.mpr ⟨hα_sq, fun h1 ↦ ?_⟩
    have h := DFunLike.congr_fun h1 (.xa 0)
    change QuaternionGroup.xa ((n : ZMod (2 * n)) + 0) = .xa 0 at h
    rw [add_zero, QuaternionGroup.xa.injEq] at h
    have hv : (n : ZMod (2 * n)).val = n := ZMod.val_natCast_of_lt (by omega)
    have hv0 := congrArg ZMod.val h; simp only [ZMod.val_zero] at hv0; omega
  have hxa_inv (i : ZMod (2 * n)) :
      (QuaternionGroup.xa i : QuaternionGroup n)⁻¹ = .xa ((n : ZMod (2 * n)) + i) :=
    inv_eq_of_mul_eq_one_right (by
      rw [QuaternionGroup.xa_mul_xa, show (n : ZMod (2 * n)) + (n + i) - i =
        (n : ZMod (2 * n)) + (n : ZMod (2 * n)) by ring, h2n, QuaternionGroup.a_zero])
  have hS : IsGenCayleySet α (S : Set (QuaternionGroup n)) := by
    refine (isGenCayleySet_iff_disjoint_and_image_inv hα_sq).mpr ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro x hx ⟨g, rfl⟩
      rw [omegaElem_def] at hx
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases g with i | i
      · have hom : α (.a i)⁻¹ * .a i = .a 0 := by
          change QuaternionGroup.a (-i) * .a i = .a 0; rw [QuaternionGroup.a_mul_a, neg_add_cancel]
        rw [hom] at hx; rcases hx with h | h | h <;> nomatch h
      · have hom : α (.xa i)⁻¹ * .xa i = .a (n : ZMod (2 * n)) := by
          rw [hxa_inv]
          change QuaternionGroup.xa ((n : ZMod (2 * n)) + ((n : ZMod (2 * n)) + i)) * .xa i = _
          rw [← add_assoc, h2n, zero_add, QuaternionGroup.xa_mul_xa, add_sub_cancel_right]
        rw [hom] at hx; rcases hx with h | h | h <;> nomatch h
    · have hfix (k : ZMod (2 * n)) : α (.xa k)⁻¹ = .xa k := by
        rw [hxa_inv]
        change QuaternionGroup.xa ((n : ZMod (2 * n)) + ((n : ZMod (2 * n)) + k)) = .xa k
        rw [← add_assoc, h2n, zero_add]
      ext x
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_inv,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [show y = (y⁻¹)⁻¹ from (inv_inv y).symm]
        rcases hy with h | h | h <;> rw [h, hfix] <;> simp
      · rintro (rfl | rfl | rfl)
        exacts [⟨(.xa 0)⁻¹, by simp, hfix 0⟩, ⟨(.xa 2)⁻¹, by simp, hfix 2⟩,
          ⟨(.xa 4)⁻¹, by simp, hfix 4⟩]
  obtain ⟨h02, h04, h24⟩ := zmod_zero_two_four_distinct (m := 2 * n) (by omega)
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [QuaternionGroup.xa.injEq, h24]
    · simp [QuaternionGroup.xa.injEq, h02, h04]
  refine ⟨α, S, hα, hS, hS.isRegularOfDegree_coe_iff.mpr hScard,
    not_connected_of_closure_le_zpowers (g := .a 2) hS hn (QuaternionGroup.nat_card n) ?_ ?_⟩
  · rw [quaternion_a_pow, show (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) =
      ((2 * n : ℕ) : ZMod (2 * n)) by push_cast; ring, ZMod.natCast_self, QuaternionGroup.a_zero]
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hv' : v⁻¹ ∈ (S : Set (QuaternionGroup n)) := Set.mem_inv.mp hv
    have hmem_a2 (k : ℤ) : QuaternionGroup.a (2 * (k : ZMod (2 * n))) ∈ Subgroup.zpowers (.a 2) :=
      ⟨k, by
        have hzpow (m : ℕ) : (QuaternionGroup.a 2 : QuaternionGroup n) ^ m =
            .a (2 * (m : ZMod (2 * n))) := quaternion_a_pow 2 m
        cases k with
        | ofNat m =>
          dsimp only
          rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
          exact hzpow m
        | negSucc m =>
          change (QuaternionGroup.a 2 : QuaternionGroup n) ^ (Int.negSucc m) = _
          rw [zpow_negSucc, hzpow]
          have hinv : (QuaternionGroup.a (2 * ((m + 1 : ℕ) : ZMod (2 * n))) :
              QuaternionGroup n)⁻¹ = .a (-(2 * ((m + 1 : ℕ) : ZMod (2 * n)))) :=
            inv_eq_of_mul_eq_one_right
              (by rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero])
          rw [hinv]; congr 1; push_cast; ring⟩
    have hprod (i j : ZMod (2 * n)) :
        (QuaternionGroup.xa i : QuaternionGroup n) * (.xa j)⁻¹ = .a (j - i) := by
      rw [hxa_inv, QuaternionGroup.xa_mul_xa,
        show (n : ZMod (2 * n)) + ((n : ZMod (2 * n)) + j) - i =
          ((n : ZMod (2 * n)) + (n : ZMod (2 * n))) + (j - i) by ring, h2n, zero_add]
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv'
    have hv_eq : v = (.xa 0)⁻¹ ∨ v = (.xa 2)⁻¹ ∨ v = (.xa 4)⁻¹ := by
      rcases hv' with h | h | h
      exacts [Or.inl (inv_inv v ▸ congrArg Inv.inv h),
        Or.inr (Or.inl (inv_inv v ▸ congrArg Inv.inv h)),
        Or.inr (Or.inr (inv_inv v ▸ congrArg Inv.inv h))]
    dsimp only
    rcases hu with rfl | rfl | rfl <;> rcases hv_eq with rfl | rfl | rfl <;> rw [hprod]
    · simp
    · simp [show (2 : ZMod (2 * n)) - 0 = 2 by ring]
    · simpa [show (4 : ZMod (2 * n)) - 0 = 2 * (2 : ℤ) by push_cast; ring] using hmem_a2 2
    · simp [show (0 : ZMod (2 * n)) - 2 = -(2 : ZMod (2 * n)) by ring,
        show (QuaternionGroup.a (-(2 : ZMod (2 * n))) : QuaternionGroup n) = (.a 2)⁻¹ from
          (inv_eq_of_mul_eq_one_right
            (by rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero])).symm]
    · simp
    · simp [show (4 : ZMod (2 * n)) - 2 = 2 by ring]
    · simpa [show (0 : ZMod (2 * n)) - 4 = 2 * (-2 : ℤ) by push_cast; ring] using hmem_a2 (-2)
    · simp [show (2 : ZMod (2 * n)) - 4 = -(2 : ZMod (2 * n)) by ring,
        show (QuaternionGroup.a (-(2 : ZMod (2 * n))) : QuaternionGroup n) = (.a 2)⁻¹ from
          (inv_eq_of_mul_eq_one_right
            (by rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero])).symm]
    · simp

/-- `Set`-based formulation of `exists_disconnected_cubic_genCayleyGraph_quaternionGroup`. -/
theorem exists_disconnected_cubic_genCayleyGraph_set_quaternionGroup {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) :
    ∃ (α : MulAut (QuaternionGroup n)) (S : Set (QuaternionGroup n))
      (_ : DecidablePred (· ∈ S)),
      IsInvolutory α ∧ IsGenCayleySet α S ∧
        (genCayleyGraph α S).IsRegularOfDegree 3 ∧ ¬ (genCayleyGraph α S).Connected := by
  obtain ⟨α, S, hα, hS, hReg, hNotConn⟩ :=
    exists_disconnected_cubic_genCayleyGraph_quaternionGroup hn
  exact ⟨α, (S : Set (QuaternionGroup n)), inferInstance, hα, hS, hReg, hNotConn⟩

end DicyclicDisconnected

/-! ### 3. Even Dihedral Groups $D_{4n}$ (`DihedralGroup (2 * n)`, $n \ge 2$) -/

section DihedralTwoMul

private lemma dihedral_r_pow {m : ℕ} (i : ZMod m) (k : ℕ) :
    (DihedralGroup.r i : DihedralGroup m) ^ k = .r (i * (k : ZMod m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, DihedralGroup.r_mul_r, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- For every integer `n ≥ 3`, the even dihedral group `DihedralGroup (2 * n)` ($D_{4n}$, order
`4 * n`) admits a cubic generalized Cayley graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_dihedralGroup_two_mul {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) :
    ∃ (α : MulAut (DihedralGroup (2 * n))) (S : Finset (DihedralGroup (2 * n))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup (2 * n))) ∧
        (genCayleyGraph α (S : Set (DihedralGroup (2 * n)))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set (DihedralGroup (2 * n)))).Connected := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let α : MulAut (DihedralGroup (2 * n)) :=
    DihedralGroup.autOfAffine (2 * n) ⟨Multiplicative.ofAdd (-2 : ZMod (2 * n)), -1⟩
  let S : Finset (DihedralGroup (2 * n)) := {.sr (-3), .sr 1, .sr (-1)}
  obtain ⟨h02, h04, _⟩ := zmod_zero_two_four_distinct (m := 2 * n) (by omega)
  have hα_r (i : ZMod (2 * n)) : α (.r i) = .r (-i) := by simp [α]
  have hα_sr (i : ZMod (2 * n)) : α (.sr i) = .sr (-i + (-2)) := by simp [α]
  have hα_sq : α * α = 1 := by
    ext (i | i)
    · simp only [MulAut.mul_apply, MulAut.one_apply, hα_r, neg_neg]
    · simp only [MulAut.mul_apply, MulAut.one_apply, hα_sr]; congr 1; ring
  have hα : IsInvolutory α := by
    refine isInvolutory_iff.mpr ⟨hα_sq, fun h1 ↦ ?_⟩
    have h := DFunLike.congr_fun h1 (.sr 0)
    rw [hα_sr, MulAut.one_apply, neg_zero, zero_add, DihedralGroup.sr.injEq, neg_eq_zero] at h
    exact h02 h.symm
  have hS : IsGenCayleySet α (S : Set (DihedralGroup (2 * n))) := by
    refine (isGenCayleySet_iff_disjoint_and_image_inv hα_sq).mpr ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro x hx ⟨g, rfl⟩
      rw [omegaElem_def] at hx
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases g with i | i
      · rw [DihedralGroup.inv_r, hα_r, neg_neg, DihedralGroup.r_mul_r] at hx
        rcases hx with h | h | h <;> nomatch h
      · rw [DihedralGroup.inv_sr, hα_sr, DihedralGroup.sr_mul_sr] at hx
        rcases hx with h | h | h <;> nomatch h
    · have himg_neg3 : α (.sr (-3 : ZMod (2 * n))) = .sr 1 := by rw [hα_sr]; congr 1; ring
      have himg_1 : α (.sr (1 : ZMod (2 * n))) = .sr (-3) := by rw [hα_sr]; congr 1; ring
      have himg_neg1 : α (.sr (-1 : ZMod (2 * n))) = .sr (-1) := by rw [hα_sr]; congr 1; ring
      ext x
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_inv,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [show y = (y⁻¹)⁻¹ from (inv_inv y).symm]
        rcases hy with h | h | h <;> rw [h, DihedralGroup.inv_sr] <;>
          simp [himg_neg3, himg_1, himg_neg1]
      · rintro (rfl | rfl | rfl)
        exacts [⟨.sr 1, by simp, himg_1⟩, ⟨.sr (-3), by simp, himg_neg3⟩,
          ⟨.sr (-1), by simp, himg_neg1⟩]
  have hScard : S.card = 3 := by
    have hne1 : (-3 : ZMod (2 * n)) ≠ 1 := fun h ↦ h04 (by linear_combination h)
    have hne2 : (-3 : ZMod (2 * n)) ≠ -1 := fun h ↦ h02 (by linear_combination h)
    have hne3 : (1 : ZMod (2 * n)) ≠ -1 := fun h ↦ h02 (by linear_combination -h)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [DihedralGroup.sr.injEq, hne3]
    · simp [DihedralGroup.sr.injEq, hne1, hne2]
  refine ⟨α, S, hα, hS, hS.isRegularOfDegree_coe_iff.mpr hScard,
    not_connected_of_closure_le_zpowers (g := .r 2) hS hn
      (DihedralGroup.nat_card.trans (by ring)) ?_ ?_⟩
  · rw [dihedral_r_pow, show (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) =
      ((2 * n : ℕ) : ZMod (2 * n)) by push_cast; ring, ZMod.natCast_self, DihedralGroup.r_zero]
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hv' : v⁻¹ ∈ (S : Set (DihedralGroup (2 * n))) := Set.mem_inv.mp hv
    have hmem_r2 (k : ℤ) : DihedralGroup.r (2 * (k : ZMod (2 * n))) ∈ Subgroup.zpowers (.r 2) :=
      ⟨k, by
        have hzpow (m : ℕ) : (DihedralGroup.r 2 : DihedralGroup (2 * n)) ^ m =
            .r (2 * (m : ZMod (2 * n))) := dihedral_r_pow 2 m
        cases k with
        | ofNat m =>
          dsimp only
          rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
          exact hzpow m
        | negSucc m =>
          change (DihedralGroup.r 2 : DihedralGroup (2 * n)) ^ (Int.negSucc m) = _
          rw [zpow_negSucc, hzpow, DihedralGroup.inv_r]
          congr 1; push_cast; ring⟩
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv'
    have hv_eq : v = .sr (-3) ∨ v = .sr 1 ∨ v = .sr (-1) := by
      rcases hv' with h | h | h
      · exact Or.inl (inv_inv v ▸
          (DihedralGroup.inv_sr (-3 : ZMod (2 * n)) ▸ congrArg Inv.inv h))
      · exact Or.inr (Or.inl (inv_inv v ▸
          (DihedralGroup.inv_sr (1 : ZMod (2 * n)) ▸ congrArg Inv.inv h)))
      · exact Or.inr (Or.inr (inv_inv v ▸
          (DihedralGroup.inv_sr (-1 : ZMod (2 * n)) ▸ congrArg Inv.inv h)))
    dsimp only
    rcases hu with rfl | rfl | rfl <;> rcases hv_eq with rfl | rfl | rfl <;>
      rw [DihedralGroup.sr_mul_sr]
    · simp
    · simpa [show (1 : ZMod (2 * n)) - (-3) = 2 * (2 : ZMod (2 * n)) by ring] using hmem_r2 2
    · simp [show (-1 : ZMod (2 * n)) - (-3) = 2 by ring]
    · simpa [show (-3 : ZMod (2 * n)) - 1 = 2 * ((-2 : ℤ) : ZMod (2 * n)) by push_cast; ring]
        using hmem_r2 (-2)
    · simp
    · simpa [show (-1 : ZMod (2 * n)) - 1 = 2 * ((-1 : ℤ) : ZMod (2 * n)) by push_cast; ring]
        using hmem_r2 (-1)
    · simpa [show (-3 : ZMod (2 * n)) - (-1) = 2 * ((-1 : ℤ) : ZMod (2 * n)) by push_cast; ring]
        using hmem_r2 (-1)
    · simp [show (1 : ZMod (2 * n)) - (-1) = 2 by ring]
    · simp

/-- `Set`-based formulation of
`exists_disconnected_cubic_genCayleyGraph_dihedralGroup_two_mul`. -/
theorem exists_disconnected_cubic_genCayleyGraph_set_dihedralGroup_two_mul {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) :
    ∃ (α : MulAut (DihedralGroup (2 * n))) (S : Set (DihedralGroup (2 * n)))
      (_ : DecidablePred (· ∈ S)),
      IsInvolutory α ∧ IsGenCayleySet α S ∧
        (genCayleyGraph α S).IsRegularOfDegree 3 ∧ ¬ (genCayleyGraph α S).Connected := by
  obtain ⟨α, S, hα, hS, hReg, hNotConn⟩ :=
    exists_disconnected_cubic_genCayleyGraph_dihedralGroup_two_mul hn
  exact ⟨α, (S : Set (DihedralGroup (2 * n))), inferInstance, hα, hS, hReg, hNotConn⟩

/-- For every integer `n ≥ 2`, all cubic generalized Cayley graphs of `DihedralGroup (2 * n)`
($D_{4n}$) are connected and integral if and only if `n = 2`. -/
theorem forall_cubic_genCayleyGraph_dihedralGroup_two_mul_connected_and_isIntegral_iff {n : ℕ}
    [NeZero n] (hn : 2 ≤ n) :
    (∀ (α : MulAut (DihedralGroup (2 * n))) (S : Finset (DihedralGroup (2 * n))),
        IsInvolutory α → IsGenCayleySet α (S : Set (DihedralGroup (2 * n))) →
          (genCayleyGraph α (S : Set (DihedralGroup (2 * n)))).IsRegularOfDegree 3 →
          (genCayleyGraph α (S : Set (DihedralGroup (2 * n)))).Connected ∧
            (genCayleyGraph α (S : Set (DihedralGroup (2 * n)))).IsIntegral) ↔
      n = 2 := by
  refine ⟨fun hall ↦ ?_, ?_⟩
  · by_contra hne2
    obtain ⟨α, S, hα, hS, hReg, hNotConn⟩ :=
      exists_disconnected_cubic_genCayleyGraph_dihedralGroup_two_mul (n := n) (by omega)
    exact hNotConn (hall α S hα hS hReg).1
  · rintro rfl
    exact connected_and_isIntegral_of_cubic_genCayleyGraph_dihedralGroup_four

end DihedralTwoMul

/-! ### 4. Disconnected Direct-Product Families ($D_{12} \times \mathbb{Z}_2$,
$T_{12} \times \mathbb{Z}_2$, $D_6 \times \mathbb{Z}_4$) -/

section DirectProducts

private lemma exists_disconnected_cubic_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂]
    {α₁ : MulAut G₁} {S₁ : Finset G₁} {α₂ : MulAut G₂} {S₂ : Finset G₂}
    (hα₁ : IsInvolutory α₁) (hS₁ : IsGenCayleySet α₁ (S₁ : Set G₁))
    (hReg₁ : (genCayleyGraph α₁ (S₁ : Set G₁)).IsRegularOfDegree 3)
    (hα₂ : α₂ * α₂ = 1) (hS₂ : IsGenCayleySet α₂ (S₂ : Set G₂)) (hCard₂ : S₂.card = 1)
    (hDisconn : ¬ (genCayleyGraph α₁ (S₁ : Set G₁)).Connected ∨
      ¬ (genCayleyGraph α₂ (S₂ : Set G₂)).Connected) :
    ∃ (α : MulAut (G₁ × G₂)) (S : Finset (G₁ × G₂)),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (G₁ × G₂)) ∧
        (genCayleyGraph α (S : Set (G₁ × G₂))).IsRegularOfDegree 3 ∧
        ¬ (genCayleyGraph α (S : Set (G₁ × G₂))).Connected := by
  let α := prodCongr α₁ α₂
  let S : Finset (G₁ × G₂) := S₁ ×ˢ S₂
  have hS_gen : IsGenCayleySet α (S : Set (G₁ × G₂)) := by
    rw [Finset.coe_product]; exact hS₁.prod hS₂
  have hS_card : S.card = 3 := by
    rw [Finset.card_product, hS₁.isRegularOfDegree_coe_iff.mp hReg₁, hCard₂, mul_one]
  refine ⟨α, S, hα₁.prodCongr_left hα₂, hS_gen, hS_gen.isRegularOfDegree_coe_iff.mpr hS_card, ?_⟩
  intro hConn
  rw [Finset.coe_product, ← hS₁.tensorProd_genCayleyGraph_eq hS₂] at hConn
  obtain ⟨hC₁, hC₂⟩ := connected_of_tensorProd hConn
  exact hDisconn.elim (fun h ↦ h hC₁) (fun h ↦ h hC₂)

private lemma isGenCayleySet_zmod_two_singleton :
    IsGenCayleySet (1 : MulAut (Multiplicative (ZMod 2)))
      (({Multiplicative.ofAdd 1} : Finset (Multiplicative (ZMod 2))) :
        Set (Multiplicative (ZMod 2))) := by
  refine ⟨mul_one 1, ?_, ?_⟩
  · intro g; fin_cases g <;> decide
  · intro g h; fin_cases g <;> fin_cases h <;> decide

/-- The direct product `DihedralGroup 6 × Multiplicative (ZMod 2)` ($D_{12} \times \mathbb{Z}_2$)
admits a cubic generalized Cayley graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_dihedralGroup_six_prod_zmod_two :
    ∃ (α : MulAut (DihedralGroup 6 × Multiplicative (ZMod 2)))
      (S : Finset (DihedralGroup 6 × Multiplicative (ZMod 2))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup 6 × Multiplicative (ZMod 2))) ∧
        (genCayleyGraph α (S : Set (DihedralGroup 6 × Multiplicative (ZMod 2)))).IsRegularOfDegree
          3 ∧
        ¬ (genCayleyGraph α (S : Set (DihedralGroup 6 × Multiplicative (ZMod 2)))).Connected := by
  obtain ⟨α₁, S₁, hα₁, hS₁, hReg₁, hNotConn₁⟩ :=
    exists_disconnected_cubic_genCayleyGraph_dihedralGroup_two_mul (n := 3) (by decide)
  exact exists_disconnected_cubic_prod hα₁ hS₁ hReg₁ (mul_one 1)
    isGenCayleySet_zmod_two_singleton rfl (Or.inl hNotConn₁)

/-- The direct product `QuaternionGroup 3 × Multiplicative (ZMod 2)` ($T_{12} \times \mathbb{Z}_2$)
admits a cubic generalized Cayley graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_quaternionGroup_three_prod_zmod_two :
    ∃ (α : MulAut (QuaternionGroup 3 × Multiplicative (ZMod 2)))
      (S : Finset (QuaternionGroup 3 × Multiplicative (ZMod 2))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (QuaternionGroup 3 × Multiplicative (ZMod 2))) ∧
        (genCayleyGraph α (S : Set (QuaternionGroup 3 × Multiplicative (ZMod 2)))).IsRegularOfDegree
          3 ∧
        ¬ (genCayleyGraph α (S : Set (QuaternionGroup 3 × Multiplicative (ZMod 2)))).Connected := by
  obtain ⟨α₁, S₁, hα₁, hS₁, hReg₁, hNotConn₁⟩ :=
    exists_disconnected_cubic_genCayleyGraph_quaternionGroup (n := 3) (by decide)
  exact exists_disconnected_cubic_prod hα₁ hS₁ hReg₁ (mul_one 1)
    isGenCayleySet_zmod_two_singleton rfl (Or.inl hNotConn₁)

/-- The direct product `DihedralGroup 3 × Multiplicative (ZMod 4)` ($D_6 \times \mathbb{Z}_4$)
admits a cubic generalized Cayley graph that is not connected. -/
theorem exists_disconnected_cubic_genCayleyGraph_dihedralGroup_three_prod_zmod_four :
    ∃ (α : MulAut (DihedralGroup 3 × Multiplicative (ZMod 4)))
      (S : Finset (DihedralGroup 3 × Multiplicative (ZMod 4))),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup 3 × Multiplicative (ZMod 4))) ∧
        (genCayleyGraph α (S : Set (DihedralGroup 3 × Multiplicative (ZMod 4)))).IsRegularOfDegree
          3 ∧
        ¬ (genCayleyGraph α (S : Set (DihedralGroup 3 × Multiplicative (ZMod 4)))).Connected := by
  obtain ⟨α₁, S₁, hα₁, hS₁, hReg₁⟩ := exists_cubic_genCayleyGraph_dihedralGroup_three
  let S₂ : Finset (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 1}
  have hS₂ : IsGenCayleySet (invAut (Multiplicative (ZMod 4)))
      (S₂ : Set (Multiplicative (ZMod 4))) := by
    rw [isGenCayleySet_invAut_iff, isSquareFreeSet_iff]
    intro x hx
    simp only [S₂, Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    rintro ⟨g, hg⟩
    fin_cases g <;> revert hg <;> decide
  have hNotConn₂ :
      ¬ (genCayleyGraph (invAut (Multiplicative (ZMod 4)))
          (S₂ : Set (Multiplicative (ZMod 4)))).Connected := by
    intro hConn₂
    obtain ⟨_, hIdx₂⟩ := hS₂.connected_genCayleyGraph_comm_iff.mp hConn₂
    have hprod_one : (S₂ : Set (Multiplicative (ZMod 4))) * (S₂ : Set _)⁻¹ = {1} := by
      ext x
      simp only [S₂, Finset.coe_singleton, Set.inv_singleton, Set.singleton_mul_singleton,
        mul_inv_cancel]
    rw [hprod_one, Subgroup.closure_singleton_one, Subgroup.index_bot,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hIdx₂
    omega
  exact exists_disconnected_cubic_prod hα₁ hS₁ hReg₁
    (invAut_mul_self (Multiplicative (ZMod 4))) hS₂ rfl (Or.inr hNotConn₂)

end DirectProducts

end Papers.arxiv_2310_19370
