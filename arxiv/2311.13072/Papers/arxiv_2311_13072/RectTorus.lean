module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kagey, William Keehn, "Counting
   tilings of the $n \times m$ grid, cylinder, and torus", arXiv:2311.13072 (v1),
   https://arxiv.org/abs/2311.13072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2311_13072.CountingStrategy

import Mathlib.Tactic.Ring

/-!
# Counting Tilings of the $n \times m$ Rectangular Torus

This module formalizes Section 4.1 (together with the modular reflection and Euler totient lemmas of
Section 3) of Peter Kagey and William Keehn, *Counting tilings of the $n \times m$ grid, cylinder,
and torus* (`arXiv:2311.13072v1`), under standard Lean axioms:

1. **Modular reflection solutions and divisor-totient sums** over $\mathbb{Z}/n\mathbb{Z}$
   (`torus_card_flip_sol_odd`, `torus_card_flip_sol_even_even`, `torus_card_flip_sol_even_odd`,
   `torus_addOrderOf_mem_divisors`, `torus_card_addOrderOf_eq_totient`).
2. **Rectangular-torus fixed-point sums** $\mathrm{fxpt}^{\mathrm{RT}}_g(n, m)$ (`fxptRT`) for
   $g = 1$ (`fxptRT_one`), $g = r^2$ (`fxptRT_rectRot180_even_even`, `fxptRT_rectRot180_odd_odd`,
   `fxptRT_rectRot180_mixed`), $g = f$ (`fxptRT_rectFlipH_even`, `fxptRT_rectFlipH_odd`), and
   $g = r^2 f$ (`fxptRT_rectFlipV_even`, `fxptRT_rectFlipV_odd`).
3. **Burnside orbit-counting formula** for $(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z})
   \rtimes R$ with $R \le D_4$ (`rectTorus_orbit_count_mul`, `rectTorus_orbit_count_eq_rat`).

## Main declarations

- `Papers.arxiv_2311_13072.torus_card_tiling_fixedBy_of_two_orbit_cards`: two-orbit-size
  product reduction for fixed tilings.
- `Papers.arxiv_2311_13072.torus_card_flip_sol_odd`,
  `Papers.arxiv_2311_13072.torus_card_flip_sol_even_even`,
  `Papers.arxiv_2311_13072.torus_card_flip_sol_even_odd`: solution counts for
  $-1 - (x + a) = x$ in $\mathbb{Z}/n\mathbb{Z}$.
- `Papers.arxiv_2311_13072.torus_addOrderOf_mem_divisors`,
  `Papers.arxiv_2311_13072.torus_card_addOrderOf_eq_totient`: additive orders and Euler's totient
  function in $\mathbb{Z}/n\mathbb{Z}$.
- `Papers.arxiv_2311_13072.fxptRT`, `Papers.arxiv_2311_13072.fxptRT_one`,
  `Papers.arxiv_2311_13072.fxptRT_rectRot180_even_even`,
  `Papers.arxiv_2311_13072.fxptRT_rectRot180_odd_odd`,
  `Papers.arxiv_2311_13072.fxptRT_rectRot180_mixed`,
  `Papers.arxiv_2311_13072.fxptRT_rectFlipH_even`,
  `Papers.arxiv_2311_13072.fxptRT_rectFlipH_odd`,
  `Papers.arxiv_2311_13072.fxptRT_rectFlipV_even`,
  `Papers.arxiv_2311_13072.fxptRT_rectFlipV_odd`: closed-form rectangular-torus fixed-point sums.
- `Papers.arxiv_2311_13072.rectTorus_orbit_count_mul`,
  `Papers.arxiv_2311_13072.rectTorus_orbit_count_eq_rat`: Burnside formula for distinct tilings
  of the $n \times m$ rectangular torus.

## Source correspondence

- `main.tex` (`arXiv:2311.13072v1`):
  - Section 3, Lemma 3.0.1 (`\label{lem:flip_solution}`, `main.tex:978-998`):
    `torus_card_flip_sol_odd`, `torus_card_flip_sol_even_even`, `torus_card_flip_sol_even_odd`.
  - Section 3, Lemma 3.0.2 (`\label{lem:eulerPhi}`, `main.tex:1018-1034`):
    `torus_addOrderOf_mem_divisors`, `torus_card_addOrderOf_eq_totient`,
    `torus_sum_zmod_by_addOrderOf`.
  - Section 4.1, Definition 4.1.1 (`main.tex:1270-1278`): `fxptRT`.
  - Section 4.1, Theorem 4.1.2 (`\label{thm:fxpt_Rt_id}`, Eq. `\eqref{eq:fxpt_TR_id}`,
    `main.tex:1279-1312`): `fxptRT_one`.
  - Section 4.1, Theorem 4.1.3 (`\label{thm:fxpt_Rt_rr}`, Eqs. `\eqref{eq:fxpt_TR_rr_a}`–
    `\eqref{eq:fxpt_TR_rr_c}`, `main.tex:1314-1405`): `fxptRT_rectRot180_even_even`,
    `fxptRT_rectRot180_even_even_rat`, `fxptRT_rectRot180_odd_odd`, `fxptRT_rectRot180_mixed`,
    `fxptRT_rectRot180_mixed_rat`.
  - Section 4.1, Theorem 4.1.4 (`\label{thm:fxpt_Rt_f}`, Eqs. `\eqref{eq:fxpt_Rt_f_even}`,
    `\eqref{eq:fxpt_Rt_f_odd}`, `\eqref{eq:fxpt_TR_rrf}`, `main.tex:1407-1474`):
    `fxptRT_rectFlipH_even`, `fxptRT_rectFlipH_even_rat`, `fxptRT_rectFlipH_odd`,
    `fxptRT_rectFlipV_even`, `fxptRT_rectFlipV_even_rat`, `fxptRT_rectFlipV_odd`.
  - Section 4.1, Theorem 4.1.5 (`\label{thm:nXmTorusFormula}`, Eq. `\eqref{eq:distinctTilingsTR}`,
    `main.tex:1476-1495`): `rectTorus_orbit_count_mul`, `rectTorus_orbit_count_eq_rat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

/-! ### Subgroup Actions and Two-Orbit-Size Reduction -/

/-- Induced right action of `RectTorusGroup n m R hR` on `Tiling n m T` obtained by restricting a
right `rectDihedral`-action on `T` to `R ≤ rectDihedral`. -/
@[instance_reducible]
scoped instance instMulActionRectTorusTilingOfRectDihedral {n m : ℕ}
    {R : Subgroup (DihedralGroup 4)} {hR : R ≤ rectDihedral} {T : Type*}
    [MulAction rectDihedralᵐᵒᵖ T] : MulAction (RectTorusGroup n m R hR)ᵐᵒᵖ (Tiling n m T) :=
  let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
  instMulActionRectTorusTiling

/-- Natural-exponent form of `zpow_smul_eq_self_iff_orbit_card_dvd`: for positive dimensions
`n, m`, `c · s^k = c` holds if and only if the `⟨s⟩`-orbit cardinality of `c` divides `k`. -/
theorem torus_pow_smul_eq_self_iff_orbit_card_dvd {n m : ℕ} [NeZero n] [NeZero m] {G : Type*}
    [Group G] [MulAction Gᵐᵒᵖ (Cell n m)] (s : G) (c : Cell n m) (k : ℕ) :
    MulOpposite.op (s ^ k) • c = c ↔ Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) ∣ k := by
  simpa only [zpow_natCast, Int.ofNat_dvd] using zpow_smul_eq_self_iff_orbit_card_dvd s c (k : ℤ)

/-- If `c · s^k = c ↔ d ∣ k` for every `k : ℕ`, then the `⟨s⟩`-orbit of `c` in `Cell n m` has
cardinality `d`. -/
theorem torus_orbit_card_eq_of_pow_iff {n m : ℕ} [NeZero n] [NeZero m] {G : Type*} [Group G]
    [MulAction Gᵐᵒᵖ (Cell n m)] (s : G) (c : Cell n m) {d : ℕ}
    (hiff : ∀ k : ℕ, MulOpposite.op (s ^ k) • c = c ↔ d ∣ k) :
    Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) = d :=
  Nat.dvd_antisymm ((torus_pow_smul_eq_self_iff_orbit_card_dvd s c d).mp ((hiff d).mpr dvd_rfl))
    ((hiff _).mp ((torus_pow_smul_eq_self_iff_orbit_card_dvd s c _).mpr dvd_rfl))

/-- Two-orbit-size product reduction: if an `s`-invariant predicate `P` partitions `Cell n m` into
`⟨s⟩`-orbits of positive sizes `d₁` (on `P`, covering `k₁` cells) and `d₂` (on `¬ P`), then the
number of fixed tilings under `s` equals
$t_{\pi(s)^{d_2}}^{(nm - k_1)/d_2} \cdot t_{\pi(s)^{d_1}}^{k_1 / d_1}$. -/
theorem torus_card_tiling_fixedBy_of_two_orbit_cards {n m : ℕ} [NeZero n] [NeZero m]
    {G R T : Type*} [Group G] [Group R] [Finite T] [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T]
    (π : G →* R) (s : G) (P : Cell n m → Prop) (hP_inv : ∀ c, P (MulOpposite.op s • c) ↔ P c)
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (horb₁ : ∀ c, P c → Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) = d₁)
    (horb₂ : ∀ c, ¬ P c → Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) = d₂) :
    Nat.card (@MulAction.fixedBy Gᵐᵒᵖ (Tiling n m T) _ (mkTilingRightMulAction π)
        (MulOpposite.op s)) =
      tileFixedCard T ((π s) ^ d₂) ^ ((n * m - Nat.card {c : Cell n m // P c}) / d₂) *
        tileFixedCard T ((π s) ^ d₁) ^ (Nat.card {c : Cell n m // P c} / d₁) := by
  classical
  let _ : MulAction Gᵐᵒᵖ (Tiling n m T) := mkTilingRightMulAction π
  let H : Subgroup G := Subgroup.zpowers s
  let Θ := MulAction.orbitRel.Quotient Hᵐᵒᵖ (Cell n m)
  let _ : Fintype Θ := Fintype.ofFinite Θ
  have hP_zpow : ∀ (k : ℤ) (c : Cell n m), P (MulOpposite.op (s ^ k) • c) ↔ P c := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro c; simp
    | succ k ih => intro c; rw [zpow_add_one, MulOpposite.op_mul, mul_smul, hP_inv, ih]
    | pred k ih =>
      intro c
      have hinv : ∀ p : Cell n m, P (MulOpposite.op s⁻¹ • p) ↔ P p := fun p ↦ by
        rw [← hP_inv (MulOpposite.op s⁻¹ • p), ← mul_smul, ← MulOpposite.op_mul,
          inv_mul_cancel, MulOpposite.op_one, one_smul]
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulOpposite.op_mul, mul_smul, hinv, ih]
  have hP_orb : ∀ (ϑ : Θ) (c : Cell n m), Quotient.mk'' c = ϑ → (P c ↔ P ϑ.out) := fun ϑ c hq ↦ by
    rcases Quotient.exact (hq.trans (Quotient.out_eq' ϑ).symm) with ⟨h, hh⟩
    rcases h.unop.2 with ⟨k, hk⟩
    change MulOpposite.op h.unop.1 • ϑ.out = c at hh; rw [← hh, ← hk]; exact hP_zpow k ϑ.out
  have hmemOut : ∀ c : Cell n m, c ∈ MulAction.orbit Hᵐᵒᵖ (Quotient.mk'' c : Θ).out := fun c ↦
    (MulAction.orbitRel_apply (G := Hᵐᵒᵖ) (α := Cell n m)).mp
      (Quotient.exact (Quotient.out_eq' (Quotient.mk'' c)).symm)
  have hcount : ∀ Q : Cell n m → Prop, (∀ (ϑ : Θ) (c : Cell n m),
        Quotient.mk'' c = ϑ → (Q c ↔ Q ϑ.out)) →
      Nat.card {c : Cell n m // Q c} = ∑ ϑ ∈ Finset.univ.filter (fun ϑ : Θ ↦ Q ϑ.out),
        Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out) := fun Q hQ ↦ by
    rw [Nat.card_eq_fintype_card]
    let eQ : {c : Cell n m // Q c} ≃ (ϑ : {ϑ : Θ // Q ϑ.out}) × MulAction.orbit Hᵐᵒᵖ ϑ.1.out :=
      { toFun := fun ⟨c, hc⟩ ↦
          ⟨⟨Quotient.mk'' c, (hQ (Quotient.mk'' c) c rfl).mp hc⟩, ⟨c, hmemOut c⟩⟩
        invFun := fun ⟨⟨ϑ, hϑ⟩, ⟨c, hc⟩⟩ ↦
          ⟨c, (hQ ϑ c (by rw [← Quotient.out_eq' ϑ]; exact Quotient.sound hc)).mpr hϑ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨ϑ, _⟩, ⟨c, hc⟩⟩ ↦ by
          have hq : (Quotient.mk'' c : Θ) = ϑ := (Quotient.out_eq' ϑ).symm ▸ Quotient.sound hc
          subst hq; rfl }
    rw [Fintype.card_congr eQ, Fintype.card_sigma]
    simpa [Nat.card_eq_fintype_card, Finset.sum_subtype] using
      (Finset.sum_subtype (Finset.univ.filter fun ϑ : Θ ↦ Q ϑ.out)
        (fun ϑ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ ϑ)))
        (fun ϑ : Θ ↦ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))).symm
  let Θ₁ : Finset Θ := Finset.univ.filter fun ϑ : Θ ↦ P ϑ.out
  let Θ₂ : Finset Θ := Finset.univ.filter fun ϑ : Θ ↦ ¬ P ϑ.out
  rw [card_tiling_fixedBy_eq_prod_orbits (n := n) (m := m) (T := T) π s, finprod_eq_prod_of_fintype,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ϑ : Θ ↦ P ϑ.out), mul_comm]
  have hp₁ : (∏ ϑ ∈ Θ₁, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
      tileFixedCard T ((π s) ^ d₁) ^ Θ₁.card := by
    calc _ = ∏ _ϑ ∈ Θ₁, tileFixedCard T ((π s) ^ d₁) :=
          Finset.prod_congr rfl fun ϑ hϑ ↦ by rw [horb₁ ϑ.out (Finset.mem_filter.mp hϑ).2]
      _ = _ := by simp
  have hp₂ : (∏ ϑ ∈ Θ₂, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
      tileFixedCard T ((π s) ^ d₂) ^ Θ₂.card := by
    calc _ = ∏ _ϑ ∈ Θ₂, tileFixedCard T ((π s) ^ d₂) :=
          Finset.prod_congr rfl fun ϑ hϑ ↦ by rw [horb₂ ϑ.out (Finset.mem_filter.mp hϑ).2]
      _ = _ := by simp
  change (∏ ϑ ∈ Θ₂, _) * (∏ ϑ ∈ Θ₁, _) = _; rw [hp₁, hp₂]
  have hk₁ : Nat.card {c : Cell n m // P c} = Θ₁.card * d₁ := by
    rw [hcount P hP_orb]
    calc _ = ∑ _ϑ ∈ Θ₁, d₁ :=
          Finset.sum_congr rfl fun ϑ hϑ ↦ horb₁ ϑ.out (Finset.mem_filter.mp hϑ).2
      _ = Θ₁.card * d₁ := by rw [Finset.sum_const, smul_eq_mul]
  have hk₂ : Nat.card {c : Cell n m // ¬ P c} = Θ₂.card * d₂ := by
    rw [hcount (fun c ↦ ¬ P c) (fun ϑ c hq ↦ not_congr (hP_orb ϑ c hq))]
    convert (calc (∑ ϑ ∈ Θ₂, Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out)) = ∑ _ϑ ∈ Θ₂, d₂ :=
          Finset.sum_congr rfl fun ϑ hϑ ↦ horb₂ ϑ.out (Finset.mem_filter.mp hϑ).2
      _ = Θ₂.card * d₂ := by rw [Finset.sum_const, smul_eq_mul]) using 2; ext ϑ; simp [Θ₂]
  have hcompl : Nat.card {c : Cell n m // P c} + Nat.card {c : Cell n m // ¬ P c} = n * m := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, card_cell]
    have := card_cell n m ▸ Fintype.card_subtype_le fun c : Cell n m ↦ P c; omega
  rw [show Nat.card {c : Cell n m // P c} / d₁ = Θ₁.card by rw [hk₁, Nat.mul_div_cancel _ hd₁],
    show (n * m - Nat.card {c : Cell n m // P c}) / d₂ = Θ₂.card by
      rw [show n * m - Nat.card {c : Cell n m // P c} = Θ₂.card * d₂ by omega,
        Nat.mul_div_cancel _ hd₂]]

/-! ### Modular Reflection Solutions and Euler's Totient Function -/

private lemma flip_eq_iff_dvd_val {n : ℕ} [NeZero n] (a x : ZMod n) :
    -1 - (x + a) = x ↔ n ∣ (2 * x.val + a.val + 1) := by
  have hring : -1 - (x + a) = x ↔ x + x + a + 1 = 0 :=
    ⟨fun h ↦ (by rw [h, sub_self, sub_zero] :
        x + x + a + 1 = (x + x + a + 1) - (x - (-1 - (x + a)))).trans (by ring),
     fun h ↦ (by rw [h, add_zero] : -1 - (x + a) = -1 - (x + a) + (x + x + a + 1)).trans (by ring)⟩
  have hcast : (x + x + a + 1 : ZMod n) = ((2 * x.val + a.val + 1 : ℕ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  rw [hring, hcast, ZMod.natCast_eq_zero_iff]

/-- For odd `n`, the modular reflection equation `-1 - (x + a) = x` has a unique solution in
`ZMod n` for every shift `a : ZMod n`. -/
theorem torus_card_flip_sol_odd {n : ℕ} [NeZero n] (hn : Odd n) (a : ZMod n) :
    Nat.card {x : ZMod n // -1 - (x + a) = x} = 1 := by
  rcases hn with ⟨k, rfl⟩
  let x₀ : ZMod (2 * k + 1) := ((k + 1 : ℕ) : ZMod (2 * k + 1)) * (-1 - a)
  have htwo : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) = 1 :=
    (by push_cast; ring : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
      ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) + 1).trans (by rw [ZMod.natCast_self, zero_add])
  have hx₀ : -1 - (x₀ + a) = x₀ :=
    (by rw [htwo, one_mul]; ring : -1 - (x₀ + a) =
      ((2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1))) * (-1 - a) - x₀).trans
      (by dsimp only [x₀]; ring)
  have : Unique {x : ZMod (2 * k + 1) // -1 - (x + a) = x} :=
    { default := ⟨x₀, hx₀⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        have hdiff : (2 : ZMod (2 * k + 1)) * (x - x₀) = 0 :=
          (by ring : (2 : ZMod (2 * k + 1)) * (x - x₀) =
            (x - (-1 - (x + a))) - (x₀ - (-1 - (x₀ + a)))).trans (by rw [hx, hx₀]; ring)
        have hmul := congrArg (((k + 1 : ℕ) : ZMod (2 * k + 1)) * ·) hdiff
        rw [← mul_assoc, mul_comm ((k + 1 : ℕ) : ZMod (2 * k + 1)), htwo, one_mul,
          mul_zero] at hmul; exact sub_eq_zero.mp hmul }
  exact Nat.card_unique

/-- For even `n` and a shift `a : ZMod n` of even representative (`a.val % 2 = 0`), the modular
reflection equation `-1 - (x + a) = x` has zero solutions in `ZMod n`. -/
theorem torus_card_flip_sol_even_even {n : ℕ} [NeZero n] (hn : Even n) (a : ZMod n)
    (ha : a.val % 2 = 0) : Nat.card {x : ZMod n // -1 - (x + a) = x} = 0 := by
  have hdvd2 : 2 ∣ n := even_iff_two_dvd.mp hn
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ by
    have := dvd_trans hdvd2 ((flip_eq_iff_dvd_val a x).mp hx); omega⟩)

/-- For even `n` and a shift `a : ZMod n` of odd representative (`a.val % 2 = 1`), the modular
reflection equation `-1 - (x + a) = x` has exactly two solutions in `ZMod n`. -/
theorem torus_card_flip_sol_even_odd {n : ℕ} [NeZero n] (hn : Even n) (a : ZMod n)
    (ha : a.val % 2 = 1) : Nat.card {x : ZMod n // -1 - (x + a) = x} = 2 := by
  classical
  have hn_pos : 0 < n := NeZero.pos n; have ha_lt : a.val < n := ZMod.val_lt a
  rcases hn with ⟨k, hnk⟩
  let x₁ : ZMod n := (((n - 1 - a.val) / 2 : ℕ) : ZMod n)
  let x₂ : ZMod n := (((2 * n - 1 - a.val) / 2 : ℕ) : ZMod n)
  have hx₁_val : x₁.val = (n - 1 - a.val) / 2 := ZMod.val_natCast_of_lt (by omega)
  have hx₂_val : x₂.val = (2 * n - 1 - a.val) / 2 := ZMod.val_natCast_of_lt (by omega)
  have hx₁ : -1 - (x₁ + a) = x₁ := by rw [flip_eq_iff_dvd_val, hx₁_val]; exact ⟨1, by omega⟩
  have hx₂ : -1 - (x₂ + a) = x₂ := by rw [flip_eq_iff_dvd_val, hx₂_val]; exact ⟨2, by omega⟩
  have hiff : ∀ x : ZMod n, -1 - (x + a) = x ↔ x = x₁ ∨ x = x₂ := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
    rw [flip_eq_iff_dvd_val] at hx; have hx_lt : x.val < n := ZMod.val_lt x
    rcases hx with ⟨q, hq⟩; have hq0 : q ≠ 0 := by rintro rfl; omega
    have hq3 : q < 3 := by
      by_contra hge; have := Nat.mul_le_mul_left n (by omega : 3 ≤ q); omega
    rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl
    · left; apply ZMod.val_injective; rw [hx₁_val]; omega
    · right; apply ZMod.val_injective; rw [hx₂_val]; omega
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (Finset.univ.filter (fun x : ZMod n ↦ -1 - (x + a) = x)) (fun _ ↦ by simp)]
  have hset : (Finset.univ.filter (fun x : ZMod n ↦ -1 - (x + a) = x)) = {x₁, x₂} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hiff]
  rw [hset, Finset.card_pair]
  intro h; have hv := congrArg ZMod.val h; rw [hx₁_val, hx₂_val] at hv; omega

/-- Sum over `a : ZMod n` depending on `a.val % 2 = 0` when `n` is even. -/
theorem torus_sum_zmod_even_parity {n : ℕ} [NeZero n] (hn : Even n) (v₀ v₁ : ℕ) :
    (∑ a : ZMod n, if a.val % 2 = 0 then v₀ else v₁) = (n / 2) * v₀ + (n / 2) * v₁ := by
  have hn_pos : 0 < n := NeZero.pos n; rcases hn with ⟨k, hnk⟩
  have hcard0 : (Finset.univ.filter (fun a : ZMod n ↦ a.val % 2 = 0)).card = n / 2 := by
    rw [show n / 2 = k by omega, ← Finset.card_range k]; symm
    refine Finset.card_bij (fun i _ ↦ ((2 * i : ℕ) : ZMod n)) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    · intro a ha; rw [Finset.mem_filter] at ha; have := ZMod.val_lt a
      exact ⟨a.val / 2, Finset.mem_range.mpr (by omega), by
        rw [show 2 * (a.val / 2) = a.val by omega, ZMod.natCast_zmod_val]⟩
  have hcard1 : (Finset.univ.filter (fun a : ZMod n ↦ ¬ a.val % 2 = 0)).card = n / 2 := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod n)))
      (p := fun a : ZMod n ↦ a.val % 2 = 0)
    rw [hcard0, Finset.card_univ, ZMod.card] at hcomp; omega
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ZMod n ↦ a.val % 2 = 0)]
  have hs0 : (∑ a ∈ Finset.univ.filter (fun a : ZMod n ↦ a.val % 2 = 0),
      if a.val % 2 = 0 then v₀ else v₁) = (n / 2) * v₀ := by
    calc _ = ∑ _a ∈ Finset.univ.filter (fun a : ZMod n ↦ a.val % 2 = 0), v₀ :=
          Finset.sum_congr rfl fun a ha ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp ha).2 h
      _ = (n / 2) * v₀ := by rw [Finset.sum_const, smul_eq_mul, hcard0]
  have hs1 : (∑ a ∈ Finset.univ.filter (fun a : ZMod n ↦ ¬ a.val % 2 = 0),
      if a.val % 2 = 0 then v₀ else v₁) = (n / 2) * v₁ := by
    calc _ = ∑ _a ∈ Finset.univ.filter (fun a : ZMod n ↦ ¬ a.val % 2 = 0), v₁ :=
          Finset.sum_congr rfl fun a ha ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp ha).2
      _ = (n / 2) * v₁ := by rw [Finset.sum_const, smul_eq_mul, hcard1]
  rw [hs0, hs1]

/-- Sum over `a : ZMod n` of a function of the reflection fixed-point count when `n` is even. -/
theorem torus_sum_flip_sol_even {n : ℕ} [NeZero n] (hn : Even n) (w : ℕ → ℕ) :
    (∑ a : ZMod n, w (Nat.card {x : ZMod n // -1 - (x + a) = x})) =
      (n / 2) * w 0 + (n / 2) * w 2 := by
  rw [← torus_sum_zmod_even_parity hn (w 0) (w 2)]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha0 : a.val % 2 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha0 h, torus_card_flip_sol_even_even hn a ha0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0, torus_card_flip_sol_even_odd hn a (by omega)]

/-- Sum over `a : ZMod n` of a function of the reflection fixed-point count when `n` is odd. -/
theorem torus_sum_flip_sol_odd {n : ℕ} [NeZero n] (hn : Odd n) (w : ℕ → ℕ) :
    (∑ a : ZMod n, w (Nat.card {x : ZMod n // -1 - (x + a) = x})) = n * w 1 := by
  calc _ = ∑ _a : ZMod n, w 1 := Finset.sum_congr rfl fun a _ ↦ by rw [torus_card_flip_sol_odd hn a]
    _ = n * w 1 := by simp

/-- The additive order of every element `a : ZMod n` (`n > 0`) belongs to `n.divisors`. -/
theorem torus_addOrderOf_mem_divisors {n : ℕ} [NeZero n] (a : ZMod n) :
    addOrderOf a ∈ n.divisors := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have ha_ord : addOrderOf a = n / n.gcd a.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ZMod.addOrderOf_coe a.val hn0]
  rw [ha_ord, Nat.mem_divisors]; exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n a.val), hn0⟩

private lemma card_filter_addOrderOf {n : ℕ} [NeZero n] {d : ℕ} (hd : d ∈ n.divisors)
    [DecidablePred fun a : ZMod n ↦ addOrderOf a = d] :
    (Finset.univ.filter (fun a : ZMod n ↦ addOrderOf a = d)).card = Nat.totient d := by
  have hn0 : n ≠ 0 := NeZero.ne n; have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  rcases Nat.dvd_of_mem_divisors hd with ⟨q, hnq⟩
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [mul_zero] at hnq; exact absurd hnq hn0
    · exact hq
  have hnd_eq : n / q = d := by rw [hnq]; exact Nat.mul_div_left d hq_pos
  have htot := Nat.totient_div_of_dvd (d := q) ⟨d, hnq.trans (mul_comm d q)⟩
  rw [hnd_eq] at htot; rw [htot]
  refine Finset.card_bij (fun (a : ZMod n) _ ↦ a.val) ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_filter] at ha
    have ha_ord : addOrderOf a = n / n.gcd a.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a, ZMod.addOrderOf_coe a.val hn0]
    have hmul : d * n.gcd a.val = d * q := by
      calc d * n.gcd a.val = (n / n.gcd a.val) * n.gcd a.val := by rw [ha_ord.symm.trans ha.2]
        _ = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n a.val)
        _ = d * q := hnq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt a), Nat.eq_of_mul_eq_mul_left hd_pos hmul⟩
  · intro _ _ _ _ hval; exact ZMod.val_injective n hval
  · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨(k : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      ZMod.val_natCast_of_lt hk.1⟩
    rw [ZMod.addOrderOf_coe k hn0, hk.2, hnd_eq]

/-- For every divisor `d ∈ n.divisors` (`n > 0`), the number of elements `a : ZMod n` of additive
order `d` equals Euler's totient `Nat.totient d`. -/
theorem torus_card_addOrderOf_eq_totient {n : ℕ} [NeZero n] {d : ℕ} (hd : d ∈ n.divisors) :
    Nat.card {a : ZMod n // addOrderOf a = d} = Nat.totient d := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (Finset.univ.filter (fun a : ZMod n ↦ addOrderOf a = d)) (fun _ ↦ by simp),
    card_filter_addOrderOf hd]

/-- Reindex a sum over `a : ZMod n` depending on `addOrderOf a` into a totient-weighted sum over
`n.divisors`. -/
theorem torus_sum_zmod_by_addOrderOf {n : ℕ} [NeZero n] (w : ℕ → ℕ) :
    (∑ a : ZMod n, w (addOrderOf a)) = ∑ d ∈ n.divisors, Nat.totient d * w d := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ZMod n ↦ addOrderOf a) (t := n.divisors)
    (fun a _ ↦ torus_addOrderOf_mem_divisors a)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  calc (∑ a ∈ Finset.univ.filter (fun a : ZMod n ↦ addOrderOf a = d), w (addOrderOf a))
      = ∑ _a ∈ Finset.univ.filter (fun a : ZMod n ↦ addOrderOf a = d), w d :=
        Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    _ = Nat.totient d * w d := by rw [Finset.sum_const, smul_eq_mul, card_filter_addOrderOf hd]

/-! ### Rectangular Torus Fixed-Point Sums -/

/-- Sum over all shifts `(a, b) ∈ ℤ/nℤ × ℤ/mℤ` of the number of `n × m` rectangular-torus tilings
fixed by `((a, b), g)` for a dihedral symmetry `g ∈ D_4`. -/
noncomputable def fxptRT (n m : ℕ) [NeZero n] [NeZero m] (T : Type*)
    [MulAction rectDihedralᵐᵒᵖ T] (g : rectDihedral) : ℕ :=
  ∑ ab : Cell n m, Nat.card (MulAction.fixedBy (Tiling n m T)
    (MulOpposite.op (rectTorusElem (hR := le_rfl) ab g)))

theorem fxptRT_def (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [MulAction rectDihedralᵐᵒᵖ T]
    (g : rectDihedral) : fxptRT n m T g = ∑ ab : Cell n m,
      Nat.card (MulAction.fixedBy (Tiling n m T)
        (MulOpposite.op (rectTorusElem (hR := le_rfl) ab g))) := rfl

private lemma rectTorusElem_smul_one {n m : ℕ} (a x : ZMod n) (b y : ZMod m) :
    MulOpposite.op (rectTorusElem (hR := le_rfl) (a, b) (1 : rectDihedral)) •
      ((x, y) : Cell n m) = (x + a, y + b) := by
  change rectCellAct (Subgroup.inclusion le_rfl (1 : rectDihedral))
    (torusShift (a, b) (x, y)) = (x + a, y + b); rw [map_one, torusShift_apply, rectCellAct_one]
private lemma rectTorusElem_smul_rot180 {n m : ℕ} (a x : ZMod n) (b y : ZMod m) :
    MulOpposite.op (rectTorusElem (hR := le_rfl) (a, b) rectRot180) •
      ((x, y) : Cell n m) = (-1 - (x + a), -1 - (y + b)) := by
  change rectCellAct rectRot180 (torusShift (a, b) (x, y)) = _; rw [torusShift_apply]; rfl
private lemma rectTorusElem_smul_flipH {n m : ℕ} (a x : ZMod n) (b y : ZMod m) :
    MulOpposite.op (rectTorusElem (hR := le_rfl) (a, b) rectFlipH) •
      ((x, y) : Cell n m) = (-1 - (x + a), y + b) := by
  change rectCellAct rectFlipH (torusShift (a, b) (x, y)) = _; rw [torusShift_apply]; rfl
private lemma rectTorusElem_smul_flipV {n m : ℕ} (a x : ZMod n) (b y : ZMod m) :
    MulOpposite.op (rectTorusElem (hR := le_rfl) (a, b) rectFlipV) •
      ((x, y) : Cell n m) = (x + a, -1 - (y + b)) := by
  change rectCellAct rectFlipV (torusShift (a, b) (x, y)) = _; rw [torusShift_apply]; rfl

/-- Closed-form rectangular-torus fixed-point sum `fxptRT n m T 1` over pure toroidal shifts:
$\sum_{c \mid m} \sum_{d \mid n} \varphi(c)\varphi(d)\, t_1^{mn / \mathrm{lcm}(c, d)}$. -/
theorem fxptRT_one (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] : fxptRT n m T 1 = ∑ c ∈ m.divisors, ∑ d ∈ n.divisors,
      Nat.totient c * Nat.totient d *
        tileFixedCard T (1 : rectDihedral) ^ (m * n / Nat.lcm c d) := by
  rw [fxptRT_def]
  have hterm : ∀ (a : ZMod n) (b : ZMod m), Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (rectTorusElem (hR := le_rfl) (a, b) (1 : rectDihedral)))) =
      tileFixedCard T (1 : rectDihedral) ^ (m * n / Nat.lcm (addOrderOf b) (addOrderOf a)) := by
    intro a b; let s := rectTorusElem (hR := le_rfl) (a, b) (1 : rectDihedral)
    have hpow : ∀ (k : ℕ) (x : ZMod n) (y : ZMod m),
        MulOpposite.op (s ^ k) • ((x, y) : Cell n m) = (x + k • a, y + k • b) := fun k x y ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, MulOpposite.op_mul, mul_smul, ih, rectTorusElem_smul_one,
          succ_nsmul, succ_nsmul, add_assoc, add_assoc]
    have horb : ∀ p : Cell n m, Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ p) =
        Nat.lcm (addOrderOf b) (addOrderOf a) := fun ⟨x, y⟩ ↦
      torus_orbit_card_eq_of_pow_iff s (x, y) fun k ↦ by
        rw [hpow, Prod.mk.injEq, add_eq_left, add_eq_left, ← addOrderOf_dvd_iff_nsmul_eq_zero,
          ← addOrderOf_dvd_iff_nsmul_eq_zero, and_comm, Nat.lcm_dvd_iff]
    have hlcm_pos : 0 < Nat.lcm (addOrderOf b) (addOrderOf a) :=
      Nat.lcm_pos (Nat.pos_of_mem_divisors (torus_addOrderOf_mem_divisors b))
        (Nat.pos_of_mem_divisors (torus_addOrderOf_mem_divisors a))
    have hcard := card_tiling_fixedBy_of_const_orbit_card (T := T)
      SemidirectProduct.rightHom s (Nat.lcm (addOrderOf b) (addOrderOf a)) hlcm_pos horb
    change Nat.card (MulAction.fixedBy (Tiling n m T) (MulOpposite.op s)) =
      tileFixedCard T ((1 : rectDihedral) ^ Nat.lcm (addOrderOf b) (addOrderOf a)) ^
        (n * m / Nat.lcm (addOrderOf b) (addOrderOf a)) at hcard
    rwa [one_pow, Nat.mul_comm n m] at hcard
  rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [hterm]
  calc (∑ b : ZMod m, ∑ a : ZMod n, tileFixedCard T (1 : rectDihedral) ^
          (m * n / Nat.lcm (addOrderOf b) (addOrderOf a)))
      = ∑ b : ZMod m, ∑ d ∈ n.divisors, Nat.totient d *
          tileFixedCard T (1 : rectDihedral) ^ (m * n / Nat.lcm (addOrderOf b) d) :=
        Finset.sum_congr rfl fun b _ ↦ torus_sum_zmod_by_addOrderOf
          (fun d ↦ tileFixedCard T (1 : rectDihedral) ^ (m * n / Nat.lcm (addOrderOf b) d))
    _ = ∑ c ∈ m.divisors, Nat.totient c * (∑ d ∈ n.divisors,
          Nat.totient d * tileFixedCard T (1 : rectDihedral) ^ (m * n / Nat.lcm c d)) :=
        torus_sum_zmod_by_addOrderOf (fun c ↦ ∑ d ∈ n.divisors,
          Nat.totient d * tileFixedCard T (1 : rectDihedral) ^ (m * n / Nat.lcm c d))
    _ = _ := Finset.sum_congr rfl fun c _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ (mul_assoc _ _ _).symm

private lemma fixedBy_rectRot180_term {n m : ℕ} [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (a : ZMod n) (b : ZMod m) :
    let fa := Nat.card {x : ZMod n // -1 - (x + a) = x}
    let fb := Nat.card {y : ZMod m // -1 - (y + b) = y}
    Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (rectTorusElem (hR := le_rfl) (a, b) rectRot180))) =
      tileFixedCard T (1 : rectDihedral) ^ ((n * m - fa * fb) / 2) *
        tileFixedCard T rectRot180 ^ (fa * fb) := by
  let s := rectTorusElem (hR := le_rfl) (a, b) rectRot180
  have hs2 : ∀ c : Cell n m, MulOpposite.op (s ^ 2) • c = c := fun ⟨x, y⟩ ↦ by
    rw [sq, MulOpposite.op_mul, mul_smul, rectTorusElem_smul_rot180, rectTorusElem_smul_rot180]
    exact Prod.ext (by ring) (by ring)
  have hg2 : rectRot180 ^ 2 = (1 : rectDihedral) := by rw [sq, rectRot180_mul_self]
  have hinv := card_tiling_fixedBy_of_involution (T := T) SemidirectProduct.rightHom s hs2 hg2
  have hfcells : Nat.card {c : Cell n m // MulOpposite.op s • c = c} =
      Nat.card {x : ZMod n // -1 - (x + a) = x} * Nat.card {y : ZMod m // -1 - (y + b) = y} := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ by
          rw [rectTorusElem_smul_rot180, Prod.mk.injEq] at h; exact ⟨⟨x, h.1⟩, ⟨y, h.2⟩⟩
        invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦
          ⟨(x, y), by rw [rectTorusElem_smul_rot180, Prod.mk.injEq]; exact ⟨hx, hy⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  change Nat.card (MulAction.fixedBy (Tiling n m T) (MulOpposite.op s)) =
    tileFixedCard T (1 : rectDihedral) ^
      ((n * m - Nat.card {c : Cell n m // MulOpposite.op s • c = c}) / 2) *
      tileFixedCard T rectRot180 ^ Nat.card {c : Cell n m // MulOpposite.op s • c = c} at hinv
  rwa [hfcells] at hinv

/-- Closed-form integer expression for `fxptRT n m T rectRot180` when both `n` and `m` are even:
$\frac{3nm}{4} t_1^{nm/2} + \frac{nm}{4} t_1^{nm/2 - 2} t_{r^2}^4$. -/
theorem fxptRT_rectRot180_even_even (n m : ℕ) [NeZero n] [NeZero m] (hn : Even n) (hm : Even m)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRT n m T rectRot180 = (3 * (n * m) / 4) * tileFixedCard T (1 : rectDihedral) ^ (n * m / 2) +
      (n * m / 4) * tileFixedCard T (1 : rectDihedral) ^ (n * m / 2 - 2) *
        tileFixedCard T rectRot180 ^ 4 := by
  rw [fxptRT_def, Fintype.sum_prod_type]; simp_rw [fixedBy_rectRot180_term]
  have hinner : ∀ a : ZMod n, (∑ b : ZMod m, tileFixedCard T (1 : rectDihedral) ^
        ((n * m - Nat.card {x : ZMod n // -1 - (x + a) = x} *
          Nat.card {y : ZMod m // -1 - (y + b) = y}) / 2) *
      tileFixedCard T rectRot180 ^ (Nat.card {x : ZMod n // -1 - (x + a) = x} *
        Nat.card {y : ZMod m // -1 - (y + b) = y})) =
      (m / 2) * tileFixedCard T (1 : rectDihedral) ^ (n * m / 2) +
        (m / 2) * (tileFixedCard T (1 : rectDihedral) ^
          ((n * m - Nat.card {x : ZMod n // -1 - (x + a) = x} * 2) / 2) *
          tileFixedCard T rectRot180 ^ (Nat.card {x : ZMod n // -1 - (x + a) = x} * 2)) :=
    fun a ↦ by simpa only [mul_zero, Nat.sub_zero, pow_zero, mul_one] using
      torus_sum_flip_sol_even hm (fun fb ↦ tileFixedCard T (1 : rectDihedral) ^
        ((n * m - Nat.card {x : ZMod n // -1 - (x + a) = x} * fb) / 2) *
        tileFixedCard T rectRot180 ^ (Nat.card {x : ZMod n // -1 - (x + a) = x} * fb))
  simp_rw [hinner]
  rw [torus_sum_flip_sol_even hn (fun fa ↦
    (m / 2) * tileFixedCard T (1 : rectDihedral) ^ (n * m / 2) +
      (m / 2) * (tileFixedCard T (1 : rectDihedral) ^ ((n * m - fa * 2) / 2) *
        tileFixedCard T rectRot180 ^ (fa * 2)))]
  rcases hn with ⟨k, rfl⟩; rcases hm with ⟨l, rfl⟩
  simp only [zero_mul, Nat.sub_zero, pow_zero, mul_one]
  have hkl : (k + k) * (l + l) = 4 * (k * l) := by ring
  rw [show (k + k) / 2 = k by omega, show (l + l) / 2 = l by omega,
    show 3 * ((k + k) * (l + l)) / 4 = 3 * (k * l) by rw [hkl]; omega,
    show (k + k) * (l + l) / 4 = k * l by rw [hkl]; omega,
    show ((k + k) * (l + l) - 2 * 2) / 2 = (k + k) * (l + l) / 2 - 2 by rw [hkl]; omega]
  ring

/-- Closed-form rational expression for `fxptRT n m T rectRot180` when both `n` and `m` are even:
$nm \left(\frac{3}{4} t_1^{nm/2} + \frac{1}{4} t_1^{nm/2 - 2} t_{r^2}^4\right)$. -/
theorem fxptRT_rectRot180_even_even_rat (n m : ℕ) [NeZero n] [NeZero m] (hn : Even n) (hm : Even m)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    (fxptRT n m T rectRot180 : ℚ) = (n : ℚ) * (m : ℚ) *
      ((3 / 4 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ (n * m / 2) +
        (1 / 4 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ (n * m / 2 - 2) *
          (tileFixedCard T rectRot180 : ℚ) ^ 4) := by
  rw [fxptRT_rectRot180_even_even n m hn hm T]
  rcases hn with ⟨k, rfl⟩; rcases hm with ⟨l, rfl⟩
  have hkl : (k + k) * (l + l) = 4 * (k * l) := by ring
  rw [show 3 * ((k + k) * (l + l)) / 4 = 3 * (k * l) by rw [hkl]; omega,
    show (k + k) * (l + l) / 4 = k * l by rw [hkl]; omega]
  push_cast; ring

/-- Closed-form expression for `fxptRT n m T rectRot180` when both `n` and `m` are odd:
$nm\, t_1^{(nm - 1)/2}\, t_{r^2}$. -/
theorem fxptRT_rectRot180_odd_odd (n m : ℕ) [NeZero n] [NeZero m] (hn : Odd n) (hm : Odd m)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRT n m T rectRot180 =
      n * m * tileFixedCard T (1 : rectDihedral) ^ ((n * m - 1) / 2) *
        tileFixedCard T rectRot180 := by
  rw [fxptRT_def, Fintype.sum_prod_type]
  simp_rw [fixedBy_rectRot180_term, torus_card_flip_sol_odd hn, torus_card_flip_sol_odd hm,
    mul_one, pow_one, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]; ring

/-- Closed-form integer expression for `fxptRT n m T rectRot180` when `n` and `m` have opposite
parities: $\frac{nm}{2} t_1^{nm/2} + \frac{nm}{2} t_1^{nm/2 - 1} t_{r^2}^2$. -/
theorem fxptRT_rectRot180_mixed (n m : ℕ) [NeZero n] [NeZero m]
    (h : (Even n ∧ Odd m) ∨ (Odd n ∧ Even m))
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRT n m T rectRot180 = (n * m / 2) * tileFixedCard T (1 : rectDihedral) ^ (n * m / 2) +
      (n * m / 2) * tileFixedCard T (1 : rectDihedral) ^ (n * m / 2 - 1) *
        tileFixedCard T rectRot180 ^ 2 := by
  rw [fxptRT_def, Fintype.sum_prod_type]; simp_rw [fixedBy_rectRot180_term]
  rcases h with ⟨hn, hm⟩ | ⟨hn, hm⟩
  · simp_rw [torus_card_flip_sol_odd hm, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul]
    rw [torus_sum_flip_sol_even hn (fun fa ↦ m * (tileFixedCard T (1 : rectDihedral) ^
      ((n * m - fa) / 2) * tileFixedCard T rectRot180 ^ fa))]
    rcases hn with ⟨k, rfl⟩; simp only [Nat.sub_zero, pow_zero, mul_one]
    have hkm : (k + k) * m = 2 * (k * m) := by ring
    rw [show (k + k) / 2 = k by omega, show (k + k) * m / 2 = k * m by rw [hkm]; omega,
      show ((k + k) * m - 2) / 2 = k * m - 1 by rw [hkm]; omega]; ring
  · simp_rw [torus_card_flip_sol_odd hn, one_mul]
    have hinner := torus_sum_flip_sol_even hm (fun fb ↦
      tileFixedCard T (1 : rectDihedral) ^ ((n * m - fb) / 2) * tileFixedCard T rectRot180 ^ fb)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    rcases hm with ⟨l, rfl⟩; simp only [Nat.sub_zero, pow_zero, mul_one]
    have hnl : n * (l + l) = 2 * (n * l) := by ring
    rw [show (l + l) / 2 = l by omega, show n * (l + l) / 2 = n * l by rw [hnl]; omega,
      show (n * (l + l) - 2) / 2 = n * l - 1 by rw [hnl]; omega]; ring

/-- Closed-form rational expression for `fxptRT n m T rectRot180` when `n` and `m` have opposite
parities: $nm \left(\frac{1}{2} t_1^{nm/2} + \frac{1}{2} t_1^{nm/2 - 1} t_{r^2}^2\right)$. -/
theorem fxptRT_rectRot180_mixed_rat (n m : ℕ) [NeZero n] [NeZero m]
    (h : (Even n ∧ Odd m) ∨ (Odd n ∧ Even m))
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    (fxptRT n m T rectRot180 : ℚ) = (n : ℚ) * (m : ℚ) *
      ((1 / 2 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ (n * m / 2) +
        (1 / 2 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ (n * m / 2 - 1) *
          (tileFixedCard T rectRot180 : ℚ) ^ 2) := by
  rw [fxptRT_rectRot180_mixed n m h T]
  rcases h with ⟨⟨k, rfl⟩, _⟩ | ⟨_, ⟨l, rfl⟩⟩
  · rw [show (k + k) * m / 2 = k * m by rw [show (k + k) * m = 2 * (k * m) by ring]; omega]
    push_cast; ring
  · rw [show n * (l + l) / 2 = n * l by rw [show n * (l + l) = 2 * (n * l) by ring]; omega]
    push_cast; ring

/-! ### Reflections $f$ and $r^2 f$ on the Rectangular Torus -/

private lemma fixedBy_rectFlipH_term {n m : ℕ} [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (a : ZMod n) (b : ZMod m) :
    let fa := Nat.card {x : ZMod n // -1 - (x + a) = x}
    let c := addOrderOf b
    Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (rectTorusElem (hR := le_rfl) (a, b) rectFlipH))) =
      tileFixedCard T (1 : rectDihedral) ^ ((n - fa) * m / Nat.lcm 2 c) *
        tileFixedCard T (rectFlipH ^ c) ^ (fa * m / c) := by
  let s := rectTorusElem (hR := le_rfl) (a, b) rectFlipH; let c := addOrderOf b
  have hc_pos : 0 < c := Nat.pos_of_mem_divisors (torus_addOrderOf_mem_divisors b)
  have hlcm_pos : 0 < Nat.lcm 2 c := Nat.lcm_pos (by decide) hc_pos
  have hpow : ∀ (k : ℕ) (x : ZMod n) (y : ZMod m),
      MulOpposite.op (s ^ k) • ((x, y) : Cell n m) =
        (if Even k then x else -1 - (x + a), y + k • b) := fun k x y ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, MulOpposite.op_mul, mul_smul, ih, rectTorusElem_smul_flipH, succ_nsmul,
        add_assoc]; congr 1
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, ite_eq_right_iff.mpr fun h ↦ absurd h hk1]
      · have hk1 : Even (k + 1) := by simp [Nat.even_add_one, hk]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ite_eq_left_iff.mpr fun h ↦ absurd hk1 h]
        ring
  let P : Cell n m → Prop := fun p ↦ -1 - (p.1 + a) = p.1
  have hP_inv : ∀ p : Cell n m, P (MulOpposite.op s • p) ↔ P p := fun ⟨x, y⟩ ↦ by
    rw [rectTorusElem_smul_flipH]; dsimp only [P]
    rw [show -1 - (-1 - (x + a) + a) = x by ring, eq_comm]
  have horb₁ : ∀ p : Cell n m, P p → Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ p) = c :=
    fun ⟨x, y⟩ hp ↦ torus_orbit_card_eq_of_pow_iff s (x, y) fun k ↦ by
      dsimp only [P] at hp; rw [hpow, hp, ite_self, Prod.mk.injEq, and_iff_right rfl, add_eq_left,
        ← addOrderOf_dvd_iff_nsmul_eq_zero]
  have horb₂ : ∀ p : Cell n m, ¬ P p →
      Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ p) = Nat.lcm 2 c :=
    fun ⟨x, y⟩ hp ↦ torus_orbit_card_eq_of_pow_iff s (x, y) fun k ↦ by
      dsimp only [P] at hp
      rw [hpow, Prod.mk.injEq, add_eq_left, ← addOrderOf_dvd_iff_nsmul_eq_zero, Nat.lcm_dvd_iff,
        ← even_iff_two_dvd]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨hk, h2⟩ ↦ ?_⟩
      · by_contra hk; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk] at h1; exact hp h1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]; exact ⟨rfl, h2⟩
  have hred := torus_card_tiling_fixedBy_of_two_orbit_cards (T := T)
    SemidirectProduct.rightHom s P hP_inv hc_pos hlcm_pos horb₁ horb₂
  have hk₁ : Nat.card {p : Cell n m // P p} =
      Nat.card {x : ZMod n // -1 - (x + a) = x} * m := by
    calc Nat.card {p : Cell n m // P p}
        = Nat.card ({x : ZMod n // -1 - (x + a) = x} × ZMod m) := Nat.card_congr
          { toFun := fun ⟨⟨x, y⟩, hx⟩ ↦ (⟨x, hx⟩, y)
            invFun := fun ⟨⟨x, hx⟩, y⟩ ↦ ⟨(x, y), hx⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      _ = _ := by rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod m), ZMod.card]
  have hpow_lcm : rectFlipH ^ Nat.lcm 2 c = (1 : rectDihedral) := by
    rcases Nat.dvd_lcm_left 2 c with ⟨q, hq⟩; rw [hq, pow_mul, sq, rectFlipH_mul_self, one_pow]
  change Nat.card (MulAction.fixedBy (Tiling n m T) (MulOpposite.op s)) =
    tileFixedCard T (rectFlipH ^ Nat.lcm 2 c) ^
      ((n * m - Nat.card {p : Cell n m // P p}) / Nat.lcm 2 c) *
      tileFixedCard T (rectFlipH ^ c) ^ (Nat.card {p : Cell n m // P p} / c) at hred
  rwa [hpow_lcm, hk₁, ← Nat.sub_mul] at hred

/-- Closed-form integer expression for `fxptRT n m T rectFlipH` when `n` is even:
$\sum_{c \mid m} \varphi(c)\left(\frac{n}{2} t_1^{nm/\mathrm{lcm}(2, c)} +
\frac{n}{2} t_1^{(n - 2)m/\mathrm{lcm}(2, c)} t_{f^c}^{2m/c}\right)$. -/
theorem fxptRT_rectFlipH_even (n m : ℕ) [NeZero n] [NeZero m] (hn : Even n)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRT n m T rectFlipH = ∑ c ∈ m.divisors, Nat.totient c *
      ((n / 2) * tileFixedCard T (1 : rectDihedral) ^ (n * m / Nat.lcm 2 c) +
        (n / 2) * tileFixedCard T (1 : rectDihedral) ^ ((n - 2) * m / Nat.lcm 2 c) *
          tileFixedCard T (rectFlipH ^ c) ^ (2 * m / c)) := by
  rw [fxptRT_def, Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [fixedBy_rectFlipH_term]
  have hinner : ∀ b : ZMod m, (∑ a : ZMod n, tileFixedCard T (1 : rectDihedral) ^
        ((n - Nat.card {x : ZMod n // -1 - (x + a) = x}) * m / Nat.lcm 2 (addOrderOf b)) *
      tileFixedCard T (rectFlipH ^ addOrderOf b) ^
        (Nat.card {x : ZMod n // -1 - (x + a) = x} * m / addOrderOf b)) =
      (n / 2) * tileFixedCard T (1 : rectDihedral) ^ (n * m / Nat.lcm 2 (addOrderOf b)) +
        (n / 2) * tileFixedCard T (1 : rectDihedral) ^ ((n - 2) * m / Nat.lcm 2 (addOrderOf b)) *
          tileFixedCard T (rectFlipH ^ addOrderOf b) ^ (2 * m / addOrderOf b) := fun b ↦ by
    have h := torus_sum_flip_sol_even hn (fun fa ↦
      tileFixedCard T (1 : rectDihedral) ^ ((n - fa) * m / Nat.lcm 2 (addOrderOf b)) *
        tileFixedCard T (rectFlipH ^ addOrderOf b) ^ (fa * m / addOrderOf b))
    rw [h, Nat.sub_zero, zero_mul, Nat.zero_div, pow_zero, mul_one, mul_assoc]
  simp_rw [hinner]
  exact torus_sum_zmod_by_addOrderOf (fun c ↦
    (n / 2) * tileFixedCard T (1 : rectDihedral) ^ (n * m / Nat.lcm 2 c) +
      (n / 2) * tileFixedCard T (1 : rectDihedral) ^ ((n - 2) * m / Nat.lcm 2 c) *
        tileFixedCard T (rectFlipH ^ c) ^ (2 * m / c))

/-- Closed-form rational expression for `fxptRT n m T rectFlipH` when `n` is even:
$n \sum_{c \mid m} \varphi(c)\left(\frac{1}{2} t_1^{nm/\mathrm{lcm}(2, c)} +
\frac{1}{2} t_1^{(n - 2)m/\mathrm{lcm}(2, c)} t_{f^c}^{2m/c}\right)$. -/
theorem fxptRT_rectFlipH_even_rat (n m : ℕ) [NeZero n] [NeZero m] (hn : Even n)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    (fxptRT n m T rectFlipH : ℚ) = (n : ℚ) * ∑ c ∈ m.divisors, (Nat.totient c : ℚ) *
      ((1 / 2 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ (n * m / Nat.lcm 2 c) +
        (1 / 2 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ ((n - 2) * m / Nat.lcm 2 c) *
          (tileFixedCard T (rectFlipH ^ c) : ℚ) ^ (2 * m / c)) := by
  rw [fxptRT_rectFlipH_even n m hn T]; rcases hn with ⟨k, rfl⟩
  simp_rw [show (k + k) / 2 = k by omega]; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Closed-form expression for `fxptRT n m T rectFlipH` when `n` is odd:
$n \sum_{c \mid m} \varphi(c)\, t_1^{(n - 1)m/\mathrm{lcm}(2, c)}\, t_{f^c}^{m/c}$. -/
theorem fxptRT_rectFlipH_odd (n m : ℕ) [NeZero n] [NeZero m] (hn : Odd n)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRT n m T rectFlipH = n * ∑ c ∈ m.divisors, Nat.totient c *
      tileFixedCard T (1 : rectDihedral) ^ ((n - 1) * m / Nat.lcm 2 c) *
        tileFixedCard T (rectFlipH ^ c) ^ (m / c) := by
  rw [fxptRT_def, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [fixedBy_rectFlipH_term, torus_card_flip_sol_odd hn, one_mul, Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul, ← Finset.mul_sum]
  rw [torus_sum_zmod_by_addOrderOf (fun c ↦
    tileFixedCard T (1 : rectDihedral) ^ ((n - 1) * m / Nat.lcm 2 c) *
      tileFixedCard T (rectFlipH ^ c) ^ (m / c))]
  congr 1; exact Finset.sum_congr rfl fun c _ ↦ (mul_assoc _ _ _).symm

/-- Axis-swapping automorphism of `rectDihedral` exchanging `rectFlipH` and `rectFlipV`. -/
private def swapRectDihedral : rectDihedral ≃* rectDihedral where
  toFun g := match g.1 with
    | .r i => match Fin.val i with | 2 => rectRot180 | _ => 1
    | .sr i => match Fin.val i with | 2 => rectFlipH | _ => rectFlipV
  invFun g := match g.1 with
    | .r i => match Fin.val i with | 2 => rectRot180 | _ => 1
    | .sr i => match Fin.val i with | 2 => rectFlipH | _ => rectFlipV
  left_inv g := by rcases rectDihedral_cases g with rfl | rfl | rfl | rfl <;> rfl
  right_inv g := by rcases rectDihedral_cases g with rfl | rfl | rfl | rfl <;> rfl
  map_mul' a b := by
    rcases rectDihedral_cases a with rfl | rfl | rfl | rfl <;>
      rcases rectDihedral_cases b with rfl | rfl | rfl | rfl <;>
      simp only [one_mul, mul_one, rectRot180_mul_self, rectRot180_mul_flipH,
        rectRot180_mul_flipV, rectFlipH_mul_rot180, rectFlipH_mul_self, rectFlipH_mul_flipV,
        rectFlipV_mul_rot180, rectFlipV_mul_flipH, rectFlipV_mul_self] <;> rfl

private def SwappedTile (T : Type*) : Type _ := T

private instance instFiniteSwappedTile (T : Type*) [Finite T] : Finite (SwappedTile T) :=
  ‹Finite T›

private instance instMulActionSwappedTile (T : Type*) [MulAction rectDihedralᵐᵒᵖ T] :
    MulAction rectDihedralᵐᵒᵖ (SwappedTile T) :=
  MulAction.compHom T swapRectDihedral.toMonoidHom.op

private lemma tileFixedCard_swappedTile (T : Type*) [MulAction rectDihedralᵐᵒᵖ T]
    (g : rectDihedral) : tileFixedCard (SwappedTile T) g = tileFixedCard T (swapRectDihedral g) :=
  rfl

private lemma fxptRT_rectFlipV_eq_swap (n m : ℕ) [NeZero n] [NeZero m] (T : Type*)
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRT n m T rectFlipV = fxptRT m n (SwappedTile T) rectFlipH := by
  rw [fxptRT_def, fxptRT_def]
  refine Fintype.sum_equiv (Equiv.prodComm (ZMod n) (ZMod m)) _ _ fun ⟨a, b⟩ ↦ Nat.card_congr
    ⟨fun ⟨F, hF⟩ ↦ ⟨fun p ↦ (F (p.2, p.1) : SwappedTile T), ?_⟩,
      fun ⟨G, hG⟩ ↦ ⟨fun p ↦ (G (p.2, p.1) : T), ?_⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  · have hF' := (mem_fixedBy_tiling_iff SemidirectProduct.rightHom
      (rectTorusElem (hR := le_rfl) (a, b) rectFlipV) F).mp hF
    refine (mem_fixedBy_tiling_iff SemidirectProduct.rightHom
      (rectTorusElem (hR := le_rfl) (b, a) rectFlipH) _).mpr fun ⟨y, x⟩ ↦ ?_
    have hxy := hF' (x, y); rw [rectTorusElem_smul_flipV] at hxy
    rw [rectTorusElem_smul_flipH]; exact hxy
  · have hG' := (mem_fixedBy_tiling_iff SemidirectProduct.rightHom
      (rectTorusElem (hR := le_rfl) (b, a) rectFlipH) G).mp hG
    refine (mem_fixedBy_tiling_iff SemidirectProduct.rightHom
      (rectTorusElem (hR := le_rfl) (a, b) rectFlipV) _).mpr fun ⟨x, y⟩ ↦ ?_
    have hyx := hG' (y, x)
    rw [rectTorusElem_smul_flipH] at hyx; rwa [rectTorusElem_smul_flipV]

/-- Closed-form integer expression for `fxptRT n m T rectFlipV` when `m` is even:
$\sum_{d \mid n} \varphi(d)\left(\frac{m}{2} t_1^{nm/\mathrm{lcm}(d, 2)} +
\frac{m}{2} t_1^{n(m - 2)/\mathrm{lcm}(d, 2)} t_{(r^2 f)^d}^{2n/d}\right)$. -/
theorem fxptRT_rectFlipV_even (n m : ℕ) [NeZero n] [NeZero m] (hm : Even m)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRT n m T rectFlipV = ∑ d ∈ n.divisors, Nat.totient d *
      ((m / 2) * tileFixedCard T (1 : rectDihedral) ^ (n * m / Nat.lcm d 2) +
        (m / 2) * tileFixedCard T (1 : rectDihedral) ^ (n * (m - 2) / Nat.lcm d 2) *
          tileFixedCard T (rectFlipV ^ d) ^ (2 * n / d)) := by
  rw [fxptRT_rectFlipV_eq_swap, fxptRT_rectFlipH_even m n hm (SwappedTile T)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [tileFixedCard_swappedTile, map_one, tileFixedCard_swappedTile, map_pow,
    show swapRectDihedral rectFlipH = rectFlipV from rfl, Nat.mul_comm m n,
    Nat.mul_comm (m - 2) n, Nat.lcm_comm 2 d]

/-- Closed-form rational expression for `fxptRT n m T rectFlipV` when `m` is even:
$m \sum_{d \mid n} \varphi(d)\left(\frac{1}{2} t_1^{nm/\mathrm{lcm}(d, 2)} +
\frac{1}{2} t_1^{n(m - 2)/\mathrm{lcm}(d, 2)} t_{(r^2 f)^d}^{2n/d}\right)$. -/
theorem fxptRT_rectFlipV_even_rat (n m : ℕ) [NeZero n] [NeZero m] (hm : Even m)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    (fxptRT n m T rectFlipV : ℚ) = (m : ℚ) * ∑ d ∈ n.divisors, (Nat.totient d : ℚ) *
      ((1 / 2 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ (n * m / Nat.lcm d 2) +
        (1 / 2 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ (n * (m - 2) / Nat.lcm d 2) *
          (tileFixedCard T (rectFlipV ^ d) : ℚ) ^ (2 * n / d)) := by
  rw [fxptRT_rectFlipV_even n m hm T]; rcases hm with ⟨l, rfl⟩
  simp_rw [show (l + l) / 2 = l by omega]; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Closed-form expression for `fxptRT n m T rectFlipV` when `m` is odd:
$m \sum_{d \mid n} \varphi(d)\, t_1^{n(m - 1)/\mathrm{lcm}(d, 2)}\, t_{(r^2 f)^d}^{n/d}$. -/
theorem fxptRT_rectFlipV_odd (n m : ℕ) [NeZero n] [NeZero m] (hm : Odd m)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRT n m T rectFlipV = m * ∑ d ∈ n.divisors, Nat.totient d *
      tileFixedCard T (1 : rectDihedral) ^ (n * (m - 1) / Nat.lcm d 2) *
        tileFixedCard T (rectFlipV ^ d) ^ (n / d) := by
  rw [fxptRT_rectFlipV_eq_swap, fxptRT_rectFlipH_odd m n hm (SwappedTile T)]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [tileFixedCard_swappedTile, map_one, tileFixedCard_swappedTile, map_pow,
    show swapRectDihedral rectFlipH = rectFlipV from rfl, Nat.mul_comm (m - 1) n, Nat.lcm_comm 2 d]

/-! ### Distinct Tilings of the $n \times m$ Rectangular Torus -/

/-- Integer Burnside formula for the number of distinct tilings of the `n × m` rectangular torus up
to `RectTorusGroup n m R hR` (`R ≤ D_4`), multiplied by `n * m * |R|`. -/
theorem rectTorus_orbit_count_mul (n m : ℕ) [NeZero n] [NeZero m]
    (R : Subgroup (DihedralGroup 4)) [Fintype R] (hR : R ≤ rectDihedral)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    Nat.card (MulAction.orbitRel.Quotient (RectTorusGroup n m R hR)ᵐᵒᵖ (Tiling n m T)) *
      (n * m * Nat.card R) = ∑ g : R, fxptRT n m T ⟨g.1, hR g.2⟩ := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype (Multiplicative (Cell n m)) := Fintype.ofEquiv (Cell n m) Multiplicative.ofAdd
  let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
  have hburn := burnside_nat (RectTorusGroup n m R hR) (Tiling n m T)
  rw [show Fintype.card (RectTorusGroup n m R hR) = n * m * Nat.card R by
    rw [card_semidirect, Fintype.card_congr Multiplicative.toAdd, card_cell,
      Nat.card_eq_fintype_card]] at hburn
  rw [hburn]
  let eG : Cell n m × R ≃ RectTorusGroup n m R hR :=
    ⟨fun p ↦ rectTorusElem (hR := hR) p.1 p.2,
      fun s ↦ (Multiplicative.toAdd s.left, s.right), fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.sum_equiv eG _ (fun s ↦ Fintype.card (MulAction.fixedBy (Tiling n m T)
    (MulOpposite.op s))) (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [fxptRT_def]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, show eG (ab, g) = rectTorusElem (hR := hR) ab g from rfl]
  rw [show MulAction.fixedBy (Tiling n m T) (MulOpposite.op (rectTorusElem (hR := hR) ab g)) =
      MulAction.fixedBy (Tiling n m T)
        (MulOpposite.op (rectTorusElem (hR := le_rfl) ab ⟨g.1, hR g.2⟩)) from
    Set.ext fun F ↦
      (mem_fixedBy_tiling_iff SemidirectProduct.rightHom (rectTorusElem (hR := hR) ab g) F).trans
        (mem_fixedBy_tiling_iff SemidirectProduct.rightHom
          (rectTorusElem (hR := le_rfl) ab ⟨g.1, hR g.2⟩) F).symm]

/-- Rational Burnside formula for the number of distinct tilings of the `n × m` rectangular torus
up to `RectTorusGroup n m R hR` (`R ≤ D_4`):
$\frac{1}{nm|R|} \sum_{g \in R} \mathrm{fxpt}^{\mathrm{RT}}_g(n, m)$. -/
theorem rectTorus_orbit_count_eq_rat (n m : ℕ) [NeZero n] [NeZero m]
    (R : Subgroup (DihedralGroup 4)) [Fintype R] (hR : R ≤ rectDihedral)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    (Nat.card (MulAction.orbitRel.Quotient (RectTorusGroup n m R hR)ᵐᵒᵖ (Tiling n m T)) : ℚ) =
      (1 / ((n : ℚ) * (m : ℚ) * (Nat.card R : ℚ))) *
        ∑ g : R, (fxptRT n m T ⟨g.1, hR g.2⟩ : ℚ) := by
  have hdenom : (n : ℚ) * (m : ℚ) * (Nat.card R : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
      (Nat.cast_ne_zero.mpr (NeZero.ne m))) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hq : (Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m R hR)ᵐᵒᵖ (Tiling n m T)) : ℚ) *
      ((n : ℚ) * (m : ℚ) * (Nat.card R : ℚ)) = ∑ g : R, (fxptRT n m T ⟨g.1, hR g.2⟩ : ℚ) := by
    exact_mod_cast rectTorus_orbit_count_mul n m R hR T
  rw [eq_div_of_mul_eq hdenom hq, one_div_mul_eq_div]

end Papers.arxiv_2311_13072
