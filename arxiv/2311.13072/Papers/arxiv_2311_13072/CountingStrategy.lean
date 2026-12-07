module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kagey, William Keehn, "Counting
   tilings of the $n \times m$ grid, cylinder, and torus", arXiv:2311.13072 (v2),
   https://arxiv.org/abs/2311.13072v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2311_13072.SemidirectActions

import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Burnside Counting Strategy and Orbit-Product Fixed-Point Formula

This module formalizes Section 1.7 of Peter Kagey and William Keehn,
*Counting tilings of the $n \times m$ grid, cylinder, and torus* (`arXiv:2311.13072v2`), under
standard Lean axioms:

1. **Burnside's lemma** (`burnside_nat`, `burnside_rat`, Theorem 1.7.1) for finite right $G$-sets.
2. **Tile fixed-point sets and counts** $T^g$ (`tileFixedSet`) and $t_g = |T^g|$ (`tileFixedCard`),
   together with conjugacy and inversion invariance (`tileFixedCard_conj`, `tileFixedCard_inv`).
3. **The orbit-product fixed-point formula** (Theorem 1.7.3, `card_tiling_fixedBy_eq_prod_orbits`):
   for any symmetry $s \in G$ projecting to $g = \pi(s) \in R$, the number of tilings of
   `Cell n m` fixed by $s$ equals $\prod_{\vartheta \in \Theta_s} t_{g^{|\vartheta|}}$ over the
   orbits $\Theta_s$ of $\langle s \rangle$ on `Cell n m`.
4. **Reusable orbit-size reduction combinators** for uniform-order elements
   (`card_tiling_fixedBy_of_const_orbit_card`), involutions
   (`card_tiling_fixedBy_of_involution`), and order-4 elements
   (`card_tiling_fixedBy_of_order_four`).

## Main declarations

- `Papers.arxiv_2311_13072.burnside_nat`, `Papers.arxiv_2311_13072.burnside_rat`: Burnside's
  lemma for finite right $G$-sets.
- `Papers.arxiv_2311_13072.tileFixedSet`, `Papers.arxiv_2311_13072.tileFixedCard`: $T^g$ and
  $t_g$.
- `Papers.arxiv_2311_13072.card_tiling_fixedBy_eq_prod_orbits`: the orbit-product fixed-point
  formula.
- `Papers.arxiv_2311_13072.card_tiling_fixedBy_of_const_orbit_card`,
  `Papers.arxiv_2311_13072.card_tiling_fixedBy_of_involution`,
  `Papers.arxiv_2311_13072.card_tiling_fixedBy_of_order_four`: orbit-size reductions.

## Source correspondence

- `main.tex` (`arXiv:2311.13072v2`):
  - Section 1.7, Theorem 1.7.1 (`main.tex:692-697`): `burnside_nat`, `burnside_rat`.
  - Section 1.7 (`main.tex:700-709`): `tileFixedSet`, `tileFixedCard`, `tileFixedCard_conj`,
    `tileFixedCard_inv`.
  - Section 1.7, Theorem 1.7.3 (`main.tex:719-750`): `card_tiling_fixedBy_eq_prod_orbits`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

/-! ### 1.7 Burnside's Lemma and Tile Fixed-Point Counts -/

/-- Integer form of Burnside's lemma: for a finite right $G$-set $X$, the number of $G$-orbits
multiplied by $|G|$ equals $\sum_{g \in G} |X^g|$. -/
theorem burnside_nat (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction Gᵐᵒᵖ X]
    [DecidableEq X] :
    Nat.card (MulAction.orbitRel.Quotient Gᵐᵒᵖ X) * Fintype.card G =
      ∑ g : G, Fintype.card (MulAction.fixedBy X (MulOpposite.op g)) := by
  classical
  let _ : Fintype Gᵐᵒᵖ := Fintype.ofEquiv G MulOpposite.opEquiv
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Gᵐᵒᵖ X
  have hcardG : Fintype.card Gᵐᵒᵖ = Fintype.card G :=
    Fintype.card_congr MulOpposite.opEquiv.symm
  rw [hcardG] at h
  rw [Nat.card_eq_fintype_card, ← h]
  refine (Fintype.sum_equiv MulOpposite.opEquiv _ _ fun g ↦ ?_).symm
  exact Fintype.card_congr (Equiv.refl _)

/-- Rational form of Burnside's lemma: $|X/G| = \frac{1}{|G|} \sum_{g \in G} |X^g|$ in
$\mathbb{Q}$. -/
theorem burnside_rat (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction Gᵐᵒᵖ X]
    [DecidableEq X] :
    (Nat.card (MulAction.orbitRel.Quotient Gᵐᵒᵖ X) : ℚ) =
      (∑ g : G, (Fintype.card (MulAction.fixedBy X (MulOpposite.op g)) : ℚ)) /
        (Fintype.card G : ℚ) := by
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnat := burnside_nat G X
  have hq : (Nat.card (MulAction.orbitRel.Quotient Gᵐᵒᵖ X) : ℚ) * (Fintype.card G : ℚ) =
      ∑ g : G, (Fintype.card (MulAction.fixedBy X (MulOpposite.op g)) : ℚ) := by
    exact_mod_cast hnat
  exact eq_div_of_mul_eq hG hq

/-- The set $T^g = \{d \in T \mid d \cdot g = d\}$ of tile designs fixed by $g \in R$. -/
def tileFixedSet {R : Type*} [Group R] (T : Type*) [MulAction Rᵐᵒᵖ T] (g : R) : Set T :=
  MulAction.fixedBy T (MulOpposite.op g)

theorem tileFixedSet_def {R : Type*} [Group R] (T : Type*) [MulAction Rᵐᵒᵖ T] (g : R) :
    tileFixedSet T g = MulAction.fixedBy T (MulOpposite.op g) := rfl

/-- The number $t_g = |T^g|$ of tile designs in a right $R$-set $T$ fixed by $g \in R$. -/
noncomputable def tileFixedCard {R : Type*} [Group R] (T : Type*) [MulAction Rᵐᵒᵖ T] (g : R) : ℕ :=
  Nat.card (MulAction.fixedBy T (MulOpposite.op g))

theorem tileFixedCard_def {R : Type*} [Group R] (T : Type*) [MulAction Rᵐᵒᵖ T] (g : R) :
    tileFixedCard T g = Nat.card (MulAction.fixedBy T (MulOpposite.op g)) := rfl

@[simp]
theorem tileFixedCard_one {R : Type*} [Group R] (T : Type*) [Fintype T] [MulAction Rᵐᵒᵖ T] :
    tileFixedCard T (1 : R) = Fintype.card T := by
  unfold tileFixedCard
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := Subtype.val
      invFun := fun d ↦ ⟨d, by rw [MulAction.mem_fixedBy, MulOpposite.op_one, one_smul]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Conjugate group elements fix the same number of tile designs: $t_{h^{-1} g h} = t_g$. -/
theorem tileFixedCard_conj {R : Type*} [Group R] (T : Type*) [MulAction Rᵐᵒᵖ T] (g h : R) :
    tileFixedCard T (h⁻¹ * g * h) = tileFixedCard T g := by
  unfold tileFixedCard
  refine Nat.card_congr
    { toFun := fun ⟨d, hd⟩ ↦ ⟨MulOpposite.op h⁻¹ • d, by
        rw [MulAction.mem_fixedBy] at hd ⊢
        calc
          MulOpposite.op g • (MulOpposite.op h⁻¹ • d)
              = (MulOpposite.op g * MulOpposite.op h⁻¹) • d := (mul_smul _ _ _).symm
          _ = MulOpposite.op h⁻¹ • (MulOpposite.op (h⁻¹ * g * h) • d) := by
                rw [← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
                congr 2; group
          _ = MulOpposite.op h⁻¹ • d := by rw [hd]⟩
      invFun := fun ⟨d, hd⟩ ↦ ⟨MulOpposite.op h • d, by
        rw [MulAction.mem_fixedBy] at hd ⊢
        calc
          MulOpposite.op (h⁻¹ * g * h) • (MulOpposite.op h • d)
              = MulOpposite.op h • (MulOpposite.op g • d) := by
                rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
                congr 2; group
          _ = MulOpposite.op h • d := by rw [hd]⟩
      left_inv := fun ⟨d, _⟩ ↦ Subtype.ext <| by
        dsimp only
        rw [← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul]
      right_inv := fun ⟨d, _⟩ ↦ Subtype.ext <| by
        dsimp only
        rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul] }

/-- An element $g$ and its inverse $g^{-1}$ fix the same tile designs: $t_{g^{-1}} = t_g$. -/
theorem tileFixedCard_inv {R : Type*} [Group R] (T : Type*) [MulAction Rᵐᵒᵖ T] (g : R) :
    tileFixedCard T g⁻¹ = tileFixedCard T g := by
  unfold tileFixedCard
  refine Nat.card_congr
    { toFun := fun ⟨d, hd⟩ ↦ ⟨d, by
        rw [MulAction.mem_fixedBy] at hd ⊢
        have := congrArg (MulOpposite.op g • ·) hd
        rw [← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul] at this
        exact this.symm⟩
      invFun := fun ⟨d, hd⟩ ↦ ⟨d, by
        rw [MulAction.mem_fixedBy] at hd ⊢
        have := congrArg (MulOpposite.op g⁻¹ • ·) hd
        rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul] at this
        exact this.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Restrict a right `G`-action (`MulAction Gᵐᵒᵖ α`) to any subgroup `H ≤ G`. -/
@[instance_reducible]
scoped instance instSubgroupOpMulAction {G α : Type*} [Group G] [MulAction Gᵐᵒᵖ α]
    (H : Subgroup G) : MulAction Hᵐᵒᵖ α :=
  MulAction.compHom α H.subtype.op

/-- Fixed-point characterization on a tiling `F : Cell n m → T` under `mkTilingRightMulAction π`:
`F` is fixed by `s` iff `F (c · s) = F c · π(s)` for every cell `c`. -/
theorem mem_fixedBy_tiling_iff {n m : ℕ} {G R T : Type*} [Group G] [Group R]
    [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T] (π : G →* R)
    (s : G) (F : Tiling n m T) :
    F ∈ @MulAction.fixedBy Gᵐᵒᵖ (Tiling n m T) _ (mkTilingRightMulAction π)
        (MulOpposite.op s) ↔
      ∀ c : Cell n m, F (MulOpposite.op s • c) = MulOpposite.op (π s) • F c := by
  let _ : MulAction Gᵐᵒᵖ (Tiling n m T) := mkTilingRightMulAction π
  constructor
  · intro hF c
    have hc := congrFun hF (MulOpposite.op s • c)
    change MulOpposite.op (π s) • F (MulOpposite.op s⁻¹ • (MulOpposite.op s • c)) =
      F (MulOpposite.op s • c) at hc
    rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul] at hc
    exact hc.symm
  · intro hF
    funext c
    change MulOpposite.op (π s) • F (MulOpposite.op s⁻¹ • c) = F c
    have hc := hF (MulOpposite.op s⁻¹ • c)
    rw [← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul] at hc
    exact hc.symm

/-- Iterated equivariance along powers of `s`: if `F` is fixed by `s`, then
`F (c · s^k) = F c · π(s)^k` for all `k : ℤ`. -/
theorem tiling_fixedBy_zpow {n m : ℕ} {G R T : Type*} [Group G] [Group R]
    [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T] (π : G →* R)
    {s : G} {F : Tiling n m T}
    (hF : ∀ c : Cell n m, F (MulOpposite.op s • c) = MulOpposite.op (π s) • F c)
    (c : Cell n m) (k : ℤ) :
    F (MulOpposite.op (s ^ k) • c) = MulOpposite.op (π s ^ k) • F c := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, MulOpposite.op_mul, mul_smul, hF, ih, zpow_add_one, MulOpposite.op_mul,
      mul_smul]
  | pred k ih =>
    have hinv : ∀ p : Cell n m, F (MulOpposite.op s⁻¹ • p) = MulOpposite.op (π s)⁻¹ • F p := by
      intro p
      have hp := hF (MulOpposite.op s⁻¹ • p)
      rw [← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul] at hp
      have hp' := congrArg (MulOpposite.op (π s)⁻¹ • ·) hp
      rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul] at hp'
      exact hp'.symm
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulOpposite.op_mul, mul_smul, hinv, ih,
      zpow_add, zpow_neg_one, MulOpposite.op_mul, mul_smul]

/-- For a finite cyclic action of `Subgroup.zpowers s` on `Cell n m`, the cardinality `d` of an
orbit `ϑ` is the smallest positive period of any cell `c ∈ ϑ`: `(c · s^k) = c` iff `d ∣ k`. -/
theorem zpow_smul_eq_self_iff_orbit_card_dvd {n m : ℕ} [NeZero n] [NeZero m] {G : Type*}
    [Group G] [MulAction Gᵐᵒᵖ (Cell n m)] (s : G) (c : Cell n m) (k : ℤ) :
    MulOpposite.op (s ^ k) • c = c ↔
      (Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) : ℤ) ∣ k := by
  classical
  let H : Subgroup G := Subgroup.zpowers s
  let stabZ : AddSubgroup ℤ :=
    { carrier := {j : ℤ | MulOpposite.op (s ^ j) • c = c}
      add_mem' := fun {a b} ha hb ↦ by
        change MulOpposite.op (s ^ (a + b)) • c = c
        rw [zpow_add, MulOpposite.op_mul, mul_smul, ha, hb]
      zero_mem' := by change MulOpposite.op (s ^ (0 : ℤ)) • c = c; simp
      neg_mem' := fun {a} ha ↦ by
        change MulOpposite.op (s ^ (-a)) • c = c
        have := congrArg (MulOpposite.op (s ^ (-a)) • ·) ha
        rw [← mul_smul, ← MulOpposite.op_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          MulOpposite.op_one, one_smul] at this
        exact this.symm }
  let orbEquiv : (ℤ ⧸ stabZ) ≃ MulAction.orbit Hᵐᵒᵖ c :=
    { toFun := Quotient.lift
        (fun j : ℤ ↦ (⟨MulOpposite.op (s ^ j) • c,
          ⟨MulOpposite.op ⟨s ^ j, ⟨j, rfl⟩⟩, rfl⟩⟩ : MulAction.orbit Hᵐᵒᵖ c))
        (fun a b hab ↦ Subtype.ext <| by
          change MulOpposite.op (s ^ a) • c = MulOpposite.op (s ^ b) • c
          have hsub : -a + b ∈ stabZ := (QuotientAddGroup.leftRel_apply).mp hab
          change MulOpposite.op (s ^ (-a + b)) • c = c at hsub
          calc
            MulOpposite.op (s ^ a) • c =
                MulOpposite.op (s ^ a) • (MulOpposite.op (s ^ (-a + b)) • c) := by rw [hsub]
            _ = MulOpposite.op (s ^ b) • c := by
              rw [← mul_smul, ← MulOpposite.op_mul, ← zpow_add]
              congr 3; omega)
      invFun := fun p ↦ QuotientAddGroup.mk (Classical.choose p.2).unop.2.choose
      left_inv := fun q ↦ QuotientAddGroup.induction_on q fun j ↦ by
        apply QuotientAddGroup.eq.mpr
        let p : MulAction.orbit Hᵐᵒᵖ c :=
          ⟨MulOpposite.op (s ^ j) • c, ⟨MulOpposite.op ⟨s ^ j, ⟨j, rfl⟩⟩, rfl⟩⟩
        let h := Classical.choose p.2
        have hh : h • c = p.1 := Classical.choose_spec p.2
        let i := h.unop.2.choose
        have hi : s ^ i = h.unop.1 := h.unop.2.choose_spec
        change MulOpposite.op (s ^ (-i + j)) • c = c
        have hstep : MulOpposite.op (s ^ i) • c = MulOpposite.op (s ^ j) • c := by
          rw [hi]; exact hh
        calc
          MulOpposite.op (s ^ (-i + j)) • c =
              MulOpposite.op (s ^ (-i)) • (MulOpposite.op (s ^ j) • c) := by
            rw [add_comm, zpow_add, MulOpposite.op_mul, mul_smul]
          _ = MulOpposite.op (s ^ (-i)) • (MulOpposite.op (s ^ i) • c) := by rw [hstep]
          _ = c := by
            rw [← mul_smul, ← MulOpposite.op_mul, ← zpow_add, add_neg_cancel, zpow_zero,
              MulOpposite.op_one, one_smul]
      right_inv := fun p ↦ Subtype.ext <| by
        set h := Classical.choose p.2
        have hh : h • c = p.1 := Classical.choose_spec p.2
        set i := h.unop.2.choose
        have hi : s ^ i = h.unop.1 := h.unop.2.choose_spec
        change MulOpposite.op (s ^ i) • c = p.1
        rw [hi]; exact hh }
  have hfin : Finite (ℤ ⧸ stabZ) := Finite.of_equiv _ orbEquiv.symm
  have hcard : Nat.card (ℤ ⧸ stabZ) = Nat.card (MulAction.orbit Hᵐᵒᵖ c) := Nat.card_congr orbEquiv
  have hne : stabZ ≠ ⊥ := by
    intro hbot
    rw [hbot] at hfin
    have hZfin : Finite ℤ := Finite.of_equiv _ QuotientAddGroup.quotientBot.toEquiv
    exact not_finite ℤ
  have hex : ∃ d : ℕ, 0 < d ∧ stabZ = AddSubgroup.zmultiples (d : ℤ) := by
    have : IsAddCyclic stabZ := AddSubgroup.isAddCyclic stabZ
    rcases IsAddCyclic.exists_generator (α := stabZ) with ⟨a, ha⟩
    have ha0 : (a : ℤ) ≠ 0 := by
      intro h0
      apply hne
      ext x
      simp only [AddSubgroup.mem_bot]
      constructor
      · intro hx
        rcases ha ⟨x, hx⟩ with ⟨m, hm⟩
        have hm' : m • (a : ℤ) = x := congrArg Subtype.val hm
        rw [h0, smul_zero] at hm'
        exact hm'.symm
      · rintro rfl; exact stabZ.zero_mem
    refine ⟨(a : ℤ).natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
    ext x
    simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
    constructor
    · intro hx
      rcases ha ⟨x, hx⟩ with ⟨m, hm⟩
      have hm' : m * (a : ℤ) = x := by simpa [zsmul_eq_mul] using congrArg Subtype.val hm
      rcases Int.natAbs_eq (a : ℤ) with hpos | hneg
      · exact ⟨m, by rw [← hpos]; exact hm'⟩
      · exact ⟨-m, by rw [← hm']; calc
          (-m) * ((a : ℤ).natAbs : ℤ) = m * -((a : ℤ).natAbs : ℤ) := by ring
          _ = m * (a : ℤ) := by rw [← hneg]⟩
    · rintro ⟨m, rfl⟩
      rcases Int.natAbs_eq (a : ℤ) with hpos | hneg
      · have hmem : m • (a : ℤ) ∈ stabZ := stabZ.zsmul_mem a.2 m
        have h1 : m • (a : ℤ) = m * ((a : ℤ).natAbs : ℤ) := by
          rw [zsmul_eq_mul, Int.cast_id, ← hpos]
        rwa [h1] at hmem
      · have hmem : (-m) • (a : ℤ) ∈ stabZ := stabZ.zsmul_mem a.2 (-m)
        have h1 : (-m) • (a : ℤ) = m * ((a : ℤ).natAbs : ℤ) := by
          calc (-m) • (a : ℤ) = (-m) * (a : ℤ) := by rw [zsmul_eq_mul, Int.cast_id]
            _ = (-m) * -((a : ℤ).natAbs : ℤ) := congrArg (fun t ↦ (-m) * t) hneg
            _ = m * ((a : ℤ).natAbs : ℤ) := by ring
        rwa [h1] at hmem
  rcases hex with ⟨d, hdpos, hstab⟩
  have hd_eq : Nat.card (ℤ ⧸ stabZ) = d := by
    rw [hstab]
    let e : ℤ ⧸ AddSubgroup.zmultiples (d : ℤ) ≃ ZMod d :=
      (Int.quotientZMultiplesNatEquivZMod d).toEquiv
    have : NeZero d := ⟨hdpos.ne'⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card d]
  have hd_orb : Nat.card (MulAction.orbit Hᵐᵒᵖ c) = d := hcard.symm.trans hd_eq
  rw [hd_orb]
  change k ∈ stabZ ↔ (d : ℤ) ∣ k
  rw [hstab, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, dvd_def]
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m, mul_comm _ _⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, mul_comm _ _⟩

/-- For any symmetry $s \in G$ acting on `Cell n m` with projection $g = \pi(s) \in R$ onto the
finite tile-design $R$-set $T$, the number of tilings of `Cell n m` fixed by $s$ equals
$$|X^s| = \prod_{\vartheta \in \Theta_s} t_{g^{|\vartheta|}},$$
where $\Theta_s$ is the set of orbits of the cyclic subgroup $\langle s \rangle$ on `Cell n m`. -/
theorem card_tiling_fixedBy_eq_prod_orbits
    {n m : ℕ} [NeZero n] [NeZero m] {G R T : Type*} [Group G] [Group R] [Finite T]
    [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T] (π : G →* R) (s : G) :
    Nat.card (@MulAction.fixedBy Gᵐᵒᵖ (Tiling n m T) _ (mkTilingRightMulAction π)
        (MulOpposite.op s)) =
      finprod fun ϑ : MulAction.orbitRel.Quotient (Subgroup.zpowers s)ᵐᵒᵖ (Cell n m) ↦
        tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ ϑ.out)) := by
  classical
  let _ : MulAction Gᵐᵒᵖ (Tiling n m T) := mkTilingRightMulAction π
  let H : Subgroup G := Subgroup.zpowers s
  let Θ := MulAction.orbitRel.Quotient Hᵐᵒᵖ (Cell n m)
  let _ : Fintype Θ := Fintype.ofFinite Θ
  let _ : Fintype T := Fintype.ofFinite T
  have hexStep : ∀ c : Cell n m, ∃ k : ℤ,
      MulOpposite.op (s ^ k) • (Quotient.mk'' c : Θ).out = c := fun c ↦ by
    have hrel : (MulAction.orbitRel Hᵐᵒᵖ (Cell n m)) c (Quotient.mk'' c : Θ).out :=
      Quotient.exact (Quotient.out_eq' (Quotient.mk'' c)).symm
    rcases hrel with ⟨h, hh⟩
    rcases h.unop.2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    change MulOpposite.op h.unop.1 • (Quotient.mk'' c : Θ).out = c at hh
    rwa [← hk] at hh
  let stepExp (c : Cell n m) : ℤ := Classical.choose (hexStep c)
  have hstepExp : ∀ c : Cell n m,
      MulOpposite.op (s ^ stepExp c) • (Quotient.mk'' c : Θ).out = c :=
    fun c ↦ Classical.choose_spec (hexStep c)
  have hfix_zpow_mul : ∀ {r : R} {d : T}, MulOpposite.op r • d = d →
      ∀ q : ℤ, MulOpposite.op (r ^ q) • d = d := by
    intro r d hr q
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih => rw [zpow_add_one, MulOpposite.op_mul, mul_smul, ih, hr]
    | pred q ih =>
      have hinv : MulOpposite.op r⁻¹ • d = d := by
        have := congrArg (MulOpposite.op r⁻¹ • ·) hr
        rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul] at this
        exact this.symm
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulOpposite.op_mul, mul_smul, ih, hinv]
  let e : MulAction.fixedBy (Tiling n m T) (MulOpposite.op s) ≃
      ((ϑ : Θ) →
        MulAction.fixedBy T (MulOpposite.op ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out)))) :=
    { toFun := fun ⟨F, hF⟩ ϑ ↦ ⟨F ϑ.out, by
        rw [MulAction.mem_fixedBy]
        have hF' := (mem_fixedBy_tiling_iff π s F).mp hF
        set d := Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out)
        have hfix : MulOpposite.op (s ^ (d : ℤ)) • ϑ.out = ϑ.out :=
          (zpow_smul_eq_self_iff_orbit_card_dvd s ϑ.out d).mpr dvd_rfl
        have hstep := tiling_fixedBy_zpow π hF' ϑ.out d
        rw [hfix, zpow_natCast] at hstep
        exact hstep.symm⟩
      invFun := fun f ↦ ⟨fun c ↦ MulOpposite.op ((π s) ^ stepExp c) • (f (Quotient.mk'' c)).1, by
        rw [mem_fixedBy_tiling_iff]
        intro c
        have hq : (Quotient.mk'' (MulOpposite.op s • c) : Θ) = Quotient.mk'' c :=
          Quotient.sound ⟨MulOpposite.op ⟨s, Subgroup.mem_zpowers s⟩, rfl⟩
        have hk1 : MulOpposite.op (s ^ stepExp c) • (Quotient.mk'' c : Θ).out = c := hstepExp c
        have hk2 : MulOpposite.op (s ^ stepExp (MulOpposite.op s • c)) •
            (Quotient.mk'' c : Θ).out = MulOpposite.op s • c := by
          have := hstepExp (MulOpposite.op s • c)
          rwa [hq] at this
        have hdiff : MulOpposite.op (s ^ (stepExp (MulOpposite.op s • c) - (stepExp c + 1))) •
            (Quotient.mk'' c : Θ).out = (Quotient.mk'' c : Θ).out := by
          calc
            MulOpposite.op (s ^ (stepExp (MulOpposite.op s • c) - (stepExp c + 1))) •
                (Quotient.mk'' c : Θ).out
                = MulOpposite.op (s ^ (-(stepExp c + 1))) •
                    (MulOpposite.op (s ^ stepExp (MulOpposite.op s • c)) •
                      (Quotient.mk'' c : Θ).out) := by
                  rw [sub_eq_add_neg, zpow_add, MulOpposite.op_mul, mul_smul]
            _ = MulOpposite.op (s ^ (-(stepExp c + 1))) • (MulOpposite.op s • c) := by rw [hk2]
            _ = MulOpposite.op (s ^ (-(stepExp c + 1))) •
                  (MulOpposite.op (s ^ (stepExp c + 1)) • (Quotient.mk'' c : Θ).out) := by
                  rw [zpow_add_one, MulOpposite.op_mul, mul_smul, hk1]
            _ = (Quotient.mk'' c : Θ).out := by
                  rw [← mul_smul, ← MulOpposite.op_mul, ← zpow_add, add_neg_cancel, zpow_zero,
                    MulOpposite.op_one, one_smul]
        have hdvd : (Nat.card (MulAction.orbit Hᵐᵒᵖ (Quotient.mk'' c : Θ).out) : ℤ) ∣
            (stepExp (MulOpposite.op s • c) - (stepExp c + 1)) :=
          (zpow_smul_eq_self_iff_orbit_card_dvd s _ _).mp hdiff
        rcases hdvd with ⟨q, hqeq⟩
        have hkeq : stepExp (MulOpposite.op s • c) =
            (stepExp c + 1) +
              (Nat.card (MulAction.orbit Hᵐᵒᵖ (Quotient.mk'' c : Θ).out) : ℤ) * q := by
          linarith
        rw [hq, hkeq, add_comm, zpow_add, MulOpposite.op_mul, mul_smul, zpow_mul, zpow_natCast,
          hfix_zpow_mul (f (Quotient.mk'' c)).2 q, zpow_add_one, MulOpposite.op_mul, mul_smul]⟩
      left_inv := fun ⟨F, hF⟩ ↦ Subtype.ext <| funext fun c ↦ by
        have hF' := (mem_fixedBy_tiling_iff π s F).mp hF
        dsimp only
        rw [← tiling_fixedBy_zpow π hF' _ (stepExp c), hstepExp c]
      right_inv := fun f ↦ funext fun ϑ ↦ Subtype.ext <| by
        have hq : (Quotient.mk'' ϑ.out : Θ) = ϑ := Quotient.out_eq' ϑ
        have hfix : MulOpposite.op (s ^ stepExp ϑ.out) • ϑ.out = ϑ.out := by
          have := hstepExp ϑ.out
          rwa [hq] at this
        have hdvd : (Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) : ℤ) ∣ stepExp ϑ.out :=
          (zpow_smul_eq_self_iff_orbit_card_dvd s ϑ.out _).mp hfix
        rcases hdvd with ⟨q, hqeq⟩
        dsimp only
        rw [hq, hqeq, zpow_mul, zpow_natCast, hfix_zpow_mul (f ϑ).2 q] }
  change Nat.card (MulAction.fixedBy (Tiling n m T) (MulOpposite.op s)) = _
  rw [Nat.card_congr e, Nat.card_pi, finprod_eq_prod_of_fintype]
  rfl

/-! ### Reusable Orbit-Size Reduction Combinators -/

private lemma sum_card_orbit_eq_card_cell {n m : ℕ} [NeZero n] [NeZero m] {H : Type*}
    [Group H] [MulAction Hᵐᵒᵖ (Cell n m)]
    [Fintype (MulAction.orbitRel.Quotient Hᵐᵒᵖ (Cell n m))] :
    ∑ ϑ : MulAction.orbitRel.Quotient Hᵐᵒᵖ (Cell n m),
      Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = n * m := by
  classical
  let Θ := MulAction.orbitRel.Quotient Hᵐᵒᵖ (Cell n m)
  have hmemOut : ∀ c : Cell n m, c ∈ MulAction.orbit Hᵐᵒᵖ (Quotient.mk'' c : Θ).out := fun c ↦
    (MulAction.orbitRel_apply (G := Hᵐᵒᵖ) (α := Cell n m)).mp
      (Quotient.exact (Quotient.out_eq' (Quotient.mk'' c)).symm)
  have hdecomp : Cell n m ≃ (ϑ : Θ) × MulAction.orbit Hᵐᵒᵖ ϑ.out :=
    { toFun := fun c ↦ ⟨Quotient.mk'' c, ⟨c, hmemOut c⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨ϑ, ⟨c, hc⟩⟩ ↦ by
        have hq : (Quotient.mk'' c : Θ) = ϑ := by
          rw [← Quotient.out_eq' ϑ]; exact Quotient.sound hc
        subst hq; rfl }
  have hc := Fintype.card_congr hdecomp
  rw [card_cell, Fintype.card_sigma] at hc
  simpa [Nat.card_eq_fintype_card] using hc.symm

/-- If every cell orbit of $\langle s \rangle$ on `Cell n m` has the same cardinality $d$, then the
number of tilings fixed by $s$ is $t_{\pi(s)^d}^{nm/d}$. -/
theorem card_tiling_fixedBy_of_const_orbit_card
    {n m : ℕ} [NeZero n] [NeZero m] {G R T : Type*} [Group G] [Group R] [Finite T]
    [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T] (π : G →* R) (s : G)
    (d : ℕ) (hd : 0 < d)
    (horb : ∀ c : Cell n m, Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) = d) :
    Nat.card (@MulAction.fixedBy Gᵐᵒᵖ (Tiling n m T) _ (mkTilingRightMulAction π)
        (MulOpposite.op s)) =
      tileFixedCard T ((π s) ^ d) ^ (n * m / d) := by
  classical
  let H : Subgroup G := Subgroup.zpowers s
  let Θ := MulAction.orbitRel.Quotient Hᵐᵒᵖ (Cell n m)
  let _ : Fintype Θ := Fintype.ofFinite Θ
  rw [card_tiling_fixedBy_eq_prod_orbits π s, finprod_eq_prod_of_fintype]
  have hprod : (∏ ϑ : Θ, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
      tileFixedCard T ((π s) ^ d) ^ Fintype.card Θ := by
    calc
      (∏ ϑ : Θ, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out)))
          = ∏ _ϑ : Θ, tileFixedCard T ((π s) ^ d) :=
            Finset.prod_congr rfl fun ϑ _ ↦ by rw [horb ϑ.out]
      _ = tileFixedCard T ((π s) ^ d) ^ Fintype.card Θ := by simp
  rw [hprod]
  congr 1
  have hmul : Fintype.card Θ * d = n * m := by
    calc
      Fintype.card Θ * d = ∑ _ϑ : Θ, d := by simp
      _ = ∑ ϑ : Θ, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) :=
        Finset.sum_congr rfl fun ϑ _ ↦ (horb ϑ.out).symm
      _ = n * m := sum_card_orbit_eq_card_cell
  exact Nat.eq_div_of_mul_eq_left hd.ne' hmul

/-- **Involution reduction**: if $s$ acts as an involution on `Cell n m` ($c \cdot s^2 = c$ for all
$c$) and $\pi(s)^2 = 1$, and $F_{\mathrm{cell}} = |\{c \mid c \cdot s = c\}|$ is the number of
fixed cells, then
$|X^s| = t_{\mathrm{id}}^{(nm - F_{\mathrm{cell}})/2} \cdot t_{\pi(s)}^{F_{\mathrm{cell}}}$. -/
theorem card_tiling_fixedBy_of_involution
    {n m : ℕ} [NeZero n] [NeZero m] {G R T : Type*} [Group G] [Group R] [Finite T]
    [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T] (π : G →* R) (s : G)
    (hs2 : ∀ c : Cell n m, MulOpposite.op (s ^ 2) • c = c)
    (hg2 : (π s) ^ 2 = 1) :
    let fcells := Nat.card {c : Cell n m // MulOpposite.op s • c = c}
    Nat.card (@MulAction.fixedBy Gᵐᵒᵖ (Tiling n m T) _ (mkTilingRightMulAction π)
        (MulOpposite.op s)) =
      tileFixedCard T (1 : R) ^ ((n * m - fcells) / 2) *
        tileFixedCard T (π s) ^ fcells := by
  classical
  dsimp only
  let H : Subgroup G := Subgroup.zpowers s
  let Θ := MulAction.orbitRel.Quotient Hᵐᵒᵖ (Cell n m)
  let _ : Fintype Θ := Fintype.ofFinite Θ
  rw [card_tiling_fixedBy_eq_prod_orbits π s, finprod_eq_prod_of_fintype]
  have hdvd2 : ∀ c : Cell n m, Nat.card (MulAction.orbit Hᵐᵒᵖ c) ∣ 2 := fun c ↦ by
    have h2 := (zpow_smul_eq_self_iff_orbit_card_dvd s c 2).mp (by simpa using hs2 c)
    exact Int.ofNat_dvd.mp h2
  have hcase : ∀ c : Cell n m,
      (MulOpposite.op s • c = c → Nat.card (MulAction.orbit Hᵐᵒᵖ c) = 1) ∧
      (MulOpposite.op s • c ≠ c → Nat.card (MulAction.orbit Hᵐᵒᵖ c) = 2) := fun c ↦ by
    have h1_iff : MulOpposite.op s • c = c ↔ Nat.card (MulAction.orbit Hᵐᵒᵖ c) = 1 := by
      have h := zpow_smul_eq_self_iff_orbit_card_dvd s c 1
      rw [zpow_one, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Int.ofNat_dvd, Nat.dvd_one] at h
      exact h
    refine ⟨h1_iff.mp, fun hne ↦ ?_⟩
    have h1 : Nat.card (MulAction.orbit Hᵐᵒᵖ c) ≠ 1 := mt h1_iff.mpr hne
    have h2 := hdvd2 c
    have hle : Nat.card (MulAction.orbit Hᵐᵒᵖ c) ≤ 2 := Nat.le_of_dvd (by decide) h2
    have : Nonempty (MulAction.orbit Hᵐᵒᵖ c) := ⟨⟨c, MulAction.mem_orbit_self c⟩⟩
    have hpos : 0 < Nat.card (MulAction.orbit Hᵐᵒᵖ c) := Nat.card_pos
    omega
  let fixedΘ : Finset Θ := Finset.univ.filter fun ϑ ↦ MulOpposite.op s • ϑ.out = ϑ.out
  let pairΘ : Finset Θ := Finset.univ.filter fun ϑ ↦ MulOpposite.op s • ϑ.out ≠ ϑ.out
  have hpart : (∏ ϑ : Θ, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
      (∏ ϑ ∈ pairΘ, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) *
      (∏ ϑ ∈ fixedΘ, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) := by
    rw [mul_comm, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun ϑ : Θ ↦ MulOpposite.op s • ϑ.out = ϑ.out)]
  rw [hpart]
  have hfixProd : (∏ ϑ ∈ fixedΘ, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
      tileFixedCard T (π s) ^ fixedΘ.card := by
    calc
      (∏ ϑ ∈ fixedΘ, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out)))
          = ∏ _ϑ ∈ fixedΘ, tileFixedCard T (π s) :=
            Finset.prod_congr rfl fun ϑ hϑ ↦ by
              rw [(hcase ϑ.out).1 (Finset.mem_filter.mp hϑ).2, pow_one]
      _ = tileFixedCard T (π s) ^ fixedΘ.card := by simp
  have hpairProd : (∏ ϑ ∈ pairΘ, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
      tileFixedCard T (1 : R) ^ pairΘ.card := by
    calc
      (∏ ϑ ∈ pairΘ, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out)))
          = ∏ _ϑ ∈ pairΘ, tileFixedCard T (1 : R) :=
            Finset.prod_congr rfl fun ϑ hϑ ↦ by
              rw [(hcase ϑ.out).2 (Finset.mem_filter.mp hϑ).2, hg2]
      _ = tileFixedCard T (1 : R) ^ pairΘ.card := by simp
  have hout_eq : ∀ {c : Cell n m}, MulOpposite.op s • c = c →
      (Quotient.mk'' c : Θ).out = c := fun {c} hc ↦ by
    have hrel : (MulAction.orbitRel Hᵐᵒᵖ (Cell n m)) c (Quotient.mk'' c : Θ).out :=
      Quotient.exact (Quotient.out_eq' _).symm
    rcases hrel with ⟨h, hh⟩
    rcases h.unop.2 with ⟨k, hk⟩
    have hfixed_all : ∀ j : ℤ, MulOpposite.op (s ^ j) • c = c := fun j ↦
      (zpow_smul_eq_self_iff_orbit_card_dvd s c j).mpr
        (by rw [(hcase c).1 hc]; exact one_dvd _)
    have := congrArg (MulOpposite.op (s ^ (-k)) • ·) hh
    change MulOpposite.op (s ^ (-k)) •
        (MulOpposite.op h.unop.1 • (Quotient.mk'' c : Θ).out) =
      MulOpposite.op (s ^ (-k)) • c at this
    rw [← hk, ← mul_smul, ← MulOpposite.op_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      MulOpposite.op_one, one_smul, hfixed_all] at this
    exact this
  have hfixCard : fixedΘ.card = Nat.card {c : Cell n m // MulOpposite.op s • c = c} := by
    rw [Nat.card_eq_fintype_card]
    let eFix : {ϑ : Θ // ϑ ∈ fixedΘ} ≃ {c : Cell n m // MulOpposite.op s • c = c} :=
      { toFun := fun ⟨ϑ, hϑ⟩ ↦ ⟨ϑ.out, (Finset.mem_filter.mp hϑ).2⟩
        invFun := fun ⟨c, hc⟩ ↦ ⟨Quotient.mk'' c, by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hout_eq hc]; exact hc⟩
        left_inv := fun ⟨ϑ, _⟩ ↦ Subtype.ext (Quotient.out_eq' ϑ)
        right_inv := fun ⟨c, hc⟩ ↦ Subtype.ext (hout_eq hc) }
    simpa [Fintype.card_coe] using Fintype.card_congr eFix
  have hsumSplit : 2 * pairΘ.card + fixedΘ.card = n * m := by
    have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ϑ : Θ ↦ MulOpposite.op s • ϑ.out = ϑ.out)
      (fun ϑ : Θ ↦ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))
    rw [sum_card_orbit_eq_card_cell] at hsp
    have h1 : ∑ ϑ ∈ fixedΘ, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = fixedΘ.card := by
      calc
        ∑ ϑ ∈ fixedΘ, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = ∑ _ϑ ∈ fixedΘ, 1 :=
          Finset.sum_congr rfl fun ϑ hϑ ↦ (hcase ϑ.out).1 (Finset.mem_filter.mp hϑ).2
        _ = fixedΘ.card := by simp
    have h2 : ∑ ϑ ∈ pairΘ, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = 2 * pairΘ.card := by
      calc
        ∑ ϑ ∈ pairΘ, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = ∑ _ϑ ∈ pairΘ, 2 :=
          Finset.sum_congr rfl fun ϑ hϑ ↦ (hcase ϑ.out).2 (Finset.mem_filter.mp hϑ).2
        _ = 2 * pairΘ.card := by simp [mul_comm]
    change (∑ ϑ ∈ fixedΘ, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out)) +
      (∑ ϑ ∈ pairΘ, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out)) = n * m at hsp
    rw [h1, h2] at hsp
    omega
  rw [hfixProd, hpairProd, hfixCard]
  have hpairEq :
      pairΘ.card = (n * m - Nat.card {c : Cell n m // MulOpposite.op s • c = c}) / 2 := by
    omega
  rw [hpairEq]

/-- **Order-4 reduction**: if $s^4$ acts trivially on `Cell n m`, $\pi(s)^4 = 1$, and
$F_1 = |\{c \mid c \cdot s = c\}|$, $F_2 = |\{c \mid c \cdot s^2 = c\}|$, then
$|X^s| = t_{\mathrm{id}}^{(nm - F_2)/4} \cdot t_{\pi(s)^2}^{(F_2 - F_1)/2}
\cdot t_{\pi(s)}^{F_1}$. -/
theorem card_tiling_fixedBy_of_order_four
    {n m : ℕ} [NeZero n] [NeZero m] {G R T : Type*} [Group G] [Group R] [Finite T]
    [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T] (π : G →* R) (s : G)
    (hs4 : ∀ c : Cell n m, MulOpposite.op (s ^ 4) • c = c)
    (hg4 : (π s) ^ 4 = 1) :
    let f1 := Nat.card {c : Cell n m // MulOpposite.op s • c = c}
    let f2 := Nat.card {c : Cell n m // MulOpposite.op (s ^ 2) • c = c}
    Nat.card (@MulAction.fixedBy Gᵐᵒᵖ (Tiling n m T) _ (mkTilingRightMulAction π)
        (MulOpposite.op s)) =
      tileFixedCard T (1 : R) ^ ((n * m - f2) / 4) *
        tileFixedCard T ((π s) ^ 2) ^ ((f2 - f1) / 2) *
        tileFixedCard T (π s) ^ f1 := by
  classical
  dsimp only
  let H : Subgroup G := Subgroup.zpowers s
  let Θ := MulAction.orbitRel.Quotient Hᵐᵒᵖ (Cell n m)
  let _ : Fintype Θ := Fintype.ofFinite Θ
  rw [card_tiling_fixedBy_eq_prod_orbits π s, finprod_eq_prod_of_fintype]
  have hdvd4 : ∀ c : Cell n m, Nat.card (MulAction.orbit Hᵐᵒᵖ c) ∣ 4 := fun c ↦
    Int.ofNat_dvd.mp ((zpow_smul_eq_self_iff_orbit_card_dvd s c 4).mp (by simpa using hs4 c))
  have h1_iff : ∀ c : Cell n m,
      MulOpposite.op s • c = c ↔ Nat.card (MulAction.orbit Hᵐᵒᵖ c) = 1 := fun c ↦ by
    have h := zpow_smul_eq_self_iff_orbit_card_dvd s c 1
    rw [zpow_one, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Int.ofNat_dvd, Nat.dvd_one] at h
    exact h
  have h2_iff : ∀ c : Cell n m,
      MulOpposite.op (s ^ 2) • c = c ↔ Nat.card (MulAction.orbit Hᵐᵒᵖ c) ∣ 2 := fun c ↦ by
    have h := zpow_smul_eq_self_iff_orbit_card_dvd s c 2
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Int.ofNat_dvd] at h
    exact h
  have hsz : ∀ c : Cell n m,
      Nat.card (MulAction.orbit Hᵐᵒᵖ c) = 1 ∨
      Nat.card (MulAction.orbit Hᵐᵒᵖ c) = 2 ∨
      Nat.card (MulAction.orbit Hᵐᵒᵖ c) = 4 := fun c ↦ by
    have h4 := hdvd4 c
    have hle : Nat.card (MulAction.orbit Hᵐᵒᵖ c) ≤ 4 := Nat.le_of_dvd (by decide) h4
    have : Nonempty (MulAction.orbit Hᵐᵒᵖ c) := ⟨⟨c, MulAction.mem_orbit_self c⟩⟩
    have hpos : 0 < Nat.card (MulAction.orbit Hᵐᵒᵖ c) := Nat.card_pos
    interval_cases h : Nat.card (MulAction.orbit Hᵐᵒᵖ c) <;> simp_all
  let θ1 : Finset Θ := Finset.univ.filter fun ϑ ↦ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = 1
  let θ2 : Finset Θ := Finset.univ.filter fun ϑ ↦ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = 2
  let θ4 : Finset Θ := Finset.univ.filter fun ϑ ↦ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = 4
  have hdisj12 : Disjoint θ1 θ2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdisj124 : Disjoint (θ1 ∪ θ2) θ4 :=
    Finset.disjoint_left.mpr fun ϑ h12 h4 ↦ by
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h4).2; omega
      · have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h4).2; omega
  have hunion : (θ1 ∪ θ2) ∪ θ4 = Finset.univ := by
    ext ϑ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, θ1, θ2, θ4]
    rcases hsz ϑ.out with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hprodSplit : (∏ ϑ : Θ, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
      tileFixedCard T (1 : R) ^ θ4.card *
        tileFixedCard T ((π s) ^ 2) ^ θ2.card *
        tileFixedCard T (π s) ^ θ1.card := by
    rw [← hunion, Finset.prod_union hdisj124, Finset.prod_union hdisj12]
    have hp1 : (∏ ϑ ∈ θ1, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
        tileFixedCard T (π s) ^ θ1.card := by
      calc _ = ∏ _ϑ ∈ θ1, tileFixedCard T (π s) :=
            Finset.prod_congr rfl fun ϑ hϑ ↦ by rw [(Finset.mem_filter.mp hϑ).2, pow_one]
        _ = _ := by simp
    have hp2 : (∏ ϑ ∈ θ2, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
        tileFixedCard T ((π s) ^ 2) ^ θ2.card := by
      calc _ = ∏ _ϑ ∈ θ2, tileFixedCard T ((π s) ^ 2) :=
            Finset.prod_congr rfl fun ϑ hϑ ↦ by rw [(Finset.mem_filter.mp hϑ).2]
        _ = _ := by simp
    have hp4 : (∏ ϑ ∈ θ4, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
        tileFixedCard T (1 : R) ^ θ4.card := by
      calc _ = ∏ _ϑ ∈ θ4, tileFixedCard T (1 : R) :=
            Finset.prod_congr rfl fun ϑ hϑ ↦ by rw [(Finset.mem_filter.mp hϑ).2, hg4]
        _ = _ := by simp
    rw [hp1, hp2, hp4]
    ring
  rw [hprodSplit]
  have horb_const : ∀ (ϑ : Θ) (c : Cell n m), Quotient.mk'' c = ϑ →
      Nat.card (MulAction.orbit Hᵐᵒᵖ c) = Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) := by
    intro ϑ c hq
    have hrel : (MulAction.orbitRel Hᵐᵒᵖ (Cell n m)) c ϑ.out :=
      Quotient.exact (hq.trans (Quotient.out_eq' ϑ).symm)
    rw [MulAction.orbit_eq_iff.mpr hrel]
  have hmemOut : ∀ c : Cell n m, c ∈ MulAction.orbit Hᵐᵒᵖ (Quotient.mk'' c : Θ).out := fun c ↦
    (MulAction.orbitRel_apply (G := Hᵐᵒᵖ) (α := Cell n m)).mp
      (Quotient.exact (Quotient.out_eq' (Quotient.mk'' c)).symm)
  have hcount : ∀ P : ℕ → Prop, [DecidablePred P] →
      Nat.card {c : Cell n m // P (Nat.card (MulAction.orbit Hᵐᵒᵖ c))} =
        ∑ ϑ ∈ Finset.univ.filter (fun ϑ : Θ ↦ P (Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))),
          Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) := by
    intro P _
    rw [Nat.card_eq_fintype_card]
    let eP : {c : Cell n m // P (Nat.card (MulAction.orbit Hᵐᵒᵖ c))} ≃
        (ϑ : {ϑ : Θ // P (Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))}) ×
          MulAction.orbit Hᵐᵒᵖ ϑ.1.out :=
      { toFun := fun ⟨c, hc⟩ ↦
          ⟨⟨Quotient.mk'' c, by rwa [← horb_const (Quotient.mk'' c) c rfl]⟩, ⟨c, hmemOut c⟩⟩
        invFun := fun ⟨⟨ϑ, hϑ⟩, ⟨c, hc⟩⟩ ↦
          ⟨c, by
            have hq : (Quotient.mk'' c : Θ) = ϑ := by
              rw [← Quotient.out_eq' ϑ]; exact Quotient.sound hc
            rwa [horb_const ϑ c hq]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨ϑ, _⟩, ⟨c, hc⟩⟩ ↦ by
          have hq : (Quotient.mk'' c : Θ) = ϑ := by
            rw [← Quotient.out_eq' ϑ]; exact Quotient.sound hc
          subst hq; rfl }
    rw [Fintype.card_congr eP, Fintype.card_sigma]
    simpa [Nat.card_eq_fintype_card, Finset.sum_subtype] using
      (Finset.sum_subtype
        (Finset.univ.filter fun ϑ : Θ ↦ P (Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out)))
        (fun ϑ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ ϑ)))
        (fun ϑ : Θ ↦ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))).symm
  have hf1 : Nat.card {c : Cell n m // MulOpposite.op s • c = c} = θ1.card := by
    have heq : Nat.card {c : Cell n m // MulOpposite.op s • c = c} =
        Nat.card {c : Cell n m // Nat.card (MulAction.orbit Hᵐᵒᵖ c) = 1} :=
      Nat.card_congr (Equiv.subtypeEquivRight h1_iff)
    rw [heq, hcount (· = 1)]
    calc ∑ ϑ ∈ θ1, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = ∑ _ϑ ∈ θ1, 1 :=
          Finset.sum_congr rfl fun ϑ hϑ ↦ (Finset.mem_filter.mp hϑ).2
      _ = θ1.card := by simp
  have hf2 : Nat.card {c : Cell n m // MulOpposite.op (s ^ 2) • c = c} =
      θ1.card + 2 * θ2.card := by
    have heq : Nat.card {c : Cell n m // MulOpposite.op (s ^ 2) • c = c} =
        Nat.card {c : Cell n m // Nat.card (MulAction.orbit Hᵐᵒᵖ c) ∣ 2} :=
      Nat.card_congr (Equiv.subtypeEquivRight h2_iff)
    rw [heq, hcount (· ∣ 2)]
    have hfilt : (Finset.univ.filter fun ϑ : Θ ↦ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) ∣ 2) =
        θ1 ∪ θ2 := by
      ext ϑ
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, θ1, θ2]
      rcases hsz ϑ.out with h | h | h <;> rw [h] <;> decide
    rw [hfilt, Finset.sum_union hdisj12]
    have hs1 : ∑ ϑ ∈ θ1, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = θ1.card := by
      calc _ = ∑ _ϑ ∈ θ1, 1 := Finset.sum_congr rfl fun ϑ hϑ ↦ (Finset.mem_filter.mp hϑ).2
        _ = θ1.card := by simp
    have hs2' : ∑ ϑ ∈ θ2, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = 2 * θ2.card := by
      calc _ = ∑ _ϑ ∈ θ2, 2 := Finset.sum_congr rfl fun ϑ hϑ ↦ (Finset.mem_filter.mp hϑ).2
        _ = 2 * θ2.card := by simp [mul_comm]
    rw [hs1, hs2']
  have htot : n * m = θ1.card + 2 * θ2.card + 4 * θ4.card := by
    have h1 := hcount (fun _ ↦ True)
    have hlhs : Nat.card {c : Cell n m // True} = n * m := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial), Nat.card_eq_fintype_card,
        card_cell]
    rw [hlhs] at h1
    have hfilt : (Finset.univ.filter fun _ : Θ ↦ True) = (θ1 ∪ θ2) ∪ θ4 := by
      rw [hunion]; simp
    rw [hfilt, Finset.sum_union hdisj124, Finset.sum_union hdisj12] at h1
    have hs1 : ∑ ϑ ∈ θ1, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = θ1.card := by
      calc _ = ∑ _ϑ ∈ θ1, 1 := Finset.sum_congr rfl fun ϑ hϑ ↦ (Finset.mem_filter.mp hϑ).2
        _ = θ1.card := by simp
    have hs2' : ∑ ϑ ∈ θ2, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = 2 * θ2.card := by
      calc _ = ∑ _ϑ ∈ θ2, 2 := Finset.sum_congr rfl fun ϑ hϑ ↦ (Finset.mem_filter.mp hϑ).2
        _ = 2 * θ2.card := by simp [mul_comm]
    have hs4' : ∑ ϑ ∈ θ4, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) = 4 * θ4.card := by
      calc _ = ∑ _ϑ ∈ θ4, 4 := Finset.sum_congr rfl fun ϑ hϑ ↦ (Finset.mem_filter.mp hϑ).2
        _ = 4 * θ4.card := by simp [mul_comm]
    rw [hs1, hs2', hs4'] at h1
    exact h1
  rw [hf1, hf2]
  have heq2 : (θ1.card + 2 * θ2.card - θ1.card) / 2 = θ2.card := by omega
  have heq4 : (n * m - (θ1.card + 2 * θ2.card)) / 4 = θ4.card := by omega
  rw [heq2, heq4]

end Papers.arxiv_2311_13072
