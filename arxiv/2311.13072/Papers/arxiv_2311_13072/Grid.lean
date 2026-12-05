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

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2311_13072.CountingStrategy

import Mathlib.Tactic.Ring

/-!
# Counting Tilings of the $n \times m$ and $n \times n$ Grids

This module formalizes the rectangular-grid and square-grid fixed-point and Burnside enumeration
formulas of Peter Kagey and William Keehn, *Counting tilings of the $n \times m$ grid, cylinder,
and torus* (`arXiv:2311.13072v1`), under standard Lean axioms:

1. **The $n \times m$ rectangular grid**:
   - `fxptRG`: the fixed-tiling count $\mathrm{fxpt}^{\mathrm{RG}}_g(n, m)$ for $g \in D_4$
     (`rectDihedral`), together with subgroup restriction compatibility
     (`card_fixedBy_rectGridGroup_eq_fxptRG`).
   - Closed-form fixed-point counts `fxptRG_one`, `fxptRG_rectRot180_even`,
     `fxptRG_rectRot180_odd`, `fxptRG_rectRot180`, `fxptRG_rectFlipH_even`, `fxptRG_rectFlipH_odd`,
     `fxptRG_rectFlipH`, `fxptRG_rectFlipV_even`, `fxptRG_rectFlipV_odd`, and `fxptRG_rectFlipV`,
     plus Burnside's orbit-counting formula (`rectGrid_orbit_count_mul`,
     `rectGrid_orbit_count_eq_rat`) for any subgroup $R \le D_4$.
2. **The $n \times n$ square grid**:
   - `fxptSG`: the fixed-tiling count $\mathrm{fxpt}^{\mathrm{SG}}_g(n)$ for $g \in D_8$
     (`DihedralGroup 4`), together with restriction compatibility (`fxptSG_eq_fxptRG`,
     `card_fixedBy_sqGrid_eq_fxptSG`).
   - Closed-form fixed-point counts for all eight elements of $D_8$ (`fxptSG_one`,
     `fxptSG_rot180_even`, `fxptSG_rot180_odd`, `fxptSG_flipH_even`, `fxptSG_flipH_odd`,
     `fxptSG_flipV_even`, `fxptSG_flipV_odd`, `fxptSG_rot90_eq_rot270`, `fxptSG_rot90_even`,
     `fxptSG_rot90_odd`, `fxptSG_rot90`, `fxptSG_flipDiag`, `fxptSG_flipAntidiag`), plus Burnside's
     orbit-counting formula (`sqGrid_orbit_count_mul`, `sqGrid_orbit_count_eq_rat`) for any
     subgroup $R \le D_8$.

## Main declarations

- `Papers.arxiv_2311_13072.fxptRG`: fixed-tiling count $\mathrm{fxpt}^{\mathrm{RG}}_g(n, m)$ on
  the $n \times m$ grid.
- `Papers.arxiv_2311_13072.fxptRG_one`, `Papers.arxiv_2311_13072.fxptRG_rectRot180`,
  `Papers.arxiv_2311_13072.fxptRG_rectFlipH`, `Papers.arxiv_2311_13072.fxptRG_rectFlipV`,
  `Papers.arxiv_2311_13072.rectGrid_orbit_count_eq_rat`: closed-form fixed-point and orbit counts
  on the $n \times m$ grid.
- `Papers.arxiv_2311_13072.fxptSG`: fixed-tiling count $\mathrm{fxpt}^{\mathrm{SG}}_g(n)$ on the
  $n \times n$ grid.
- `Papers.arxiv_2311_13072.fxptSG_eq_fxptRG`, `Papers.arxiv_2311_13072.fxptSG_rot90_even`,
  `Papers.arxiv_2311_13072.fxptSG_rot90_odd`, `Papers.arxiv_2311_13072.fxptSG_flipDiag`,
  `Papers.arxiv_2311_13072.fxptSG_flipAntidiag`,
  `Papers.arxiv_2311_13072.sqGrid_orbit_count_eq_rat`: closed-form fixed-point and orbit counts
  on the $n \times n$ grid.

## Source correspondence

- `main.tex` (`arXiv:2311.13072v1`):
  - Section 2.1, Definition 2.1.1 (`main.tex:775-782`): `fxptRG`,
    `card_fixedBy_rectGridGroup_eq_fxptRG`.
  - Section 2.1, Theorem 2.1.2 (`\label{thm:nXmGridFormulae}`, `main.tex:784-853`):
    - Equation (4) (`\label{eq:fxpt_R_id}`, `main.tex:789-790`): `fxptRG_one`.
    - Equation (5) (`\label{eq:fxpt_R_rr}`, `main.tex:792-796`): `fxptRG_rectRot180_even`,
      `fxptRG_rectRot180_odd`, `fxptRG_rectRot180`.
    - Equation (6) (`\label{eq:fxpt_R_f}`, `main.tex:798-802`): `fxptRG_rectFlipH_even`,
      `fxptRG_rectFlipH_odd`, `fxptRG_rectFlipH`.
    - Equation (7) (`\label{eq:fxpt_R_rrf}`, `main.tex:804-808`): `fxptRG_rectFlipV_even`,
      `fxptRG_rectFlipV_odd`, `fxptRG_rectFlipV`.
    - Equation (8) (`\label{eq:distinctTilingsR}`, `main.tex:810-815`): `rectGrid_orbit_count_mul`,
      `rectGrid_orbit_count_eq_rat`.
  - Section 2.2, Definition 2.2.1 (`main.tex:859-866`): `fxptSG`, `card_fixedBy_sqGrid_eq_fxptSG`.
  - Section 2.2, Theorem 2.2.2 (`\label{thm:nXnGridFormulae}`, `main.tex:868-963`):
    - Rectangular-subgroup specialization (`main.tex:872-897, 925-926`): `fxptSG_eq_fxptRG`.
    - Equation (9) (`\label{eq:fxpt_S_id}`, `main.tex:872-874`): `fxptSG_one`.
    - Equation (10) (`\label{eq:fxpt_S_rr}`, `main.tex:877-882`): `fxptSG_rot180_even`,
      `fxptSG_rot180_odd`.
    - Equation (11) (`\label{eq:fxpt_S_f}`, `main.tex:885-890`): `fxptSG_flipH_even`,
      `fxptSG_flipH_odd`.
    - Equation (12) (`\label{eq:fxpt_S_rrf}`, `main.tex:892-897`): `fxptSG_flipV_even`,
      `fxptSG_flipV_odd`.
    - Equation (13) (`\label{eq:fxpt_S_r}`, `main.tex:899-904`): `fxptSG_rot90_eq_rot270`,
      `fxptSG_rot90_even`, `fxptSG_rot90_odd`, `fxptSG_rot90`.
    - Equation (14) (`\label{eq:fxpt_S_rf}`, `main.tex:907-909`): `fxptSG_flipDiag`.
    - Equation (15) (`\label{eq:fxpt_S_rrrf}`, `main.tex:911-913`): `fxptSG_flipAntidiag`.
    - Equation (16) (`\label{eq:distinctTilingsS}`, `main.tex:915-920`): `sqGrid_orbit_count_mul`,
      `sqGrid_orbit_count_eq_rat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

/-! ### Coordinate Midpoint Helpers on `ZMod n` -/

private lemma neg_one_sub_eq_self_iff {n : ℕ} [NeZero n] (x : ZMod n) :
    -1 - x = x ↔ 2 * x.val + 1 = n := by
  rw [← (ZMod.val_injective n).eq_iff, val_neg_one_sub]
  have hx : x.val < n := ZMod.val_lt x
  omega

private lemma card_fixed_neg_one_sub_even {n : ℕ} [NeZero n] (hn : Even n) :
    Nat.card {x : ZMod n // -1 - x = x} = 0 := by
  have hempty : IsEmpty {x : ZMod n // -1 - x = x} := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    have hval := (neg_one_sub_eq_self_iff x).mp hx
    rcases hn with ⟨k, rfl⟩
    omega
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private lemma card_fixed_neg_one_sub_odd {n : ℕ} [NeZero n] (hn : Odd n) :
    Nat.card {x : ZMod n // -1 - x = x} = 1 := by
  rcases hn with ⟨k, hnk⟩
  let x₀ : ZMod n := (k : ℕ)
  have hklt : k < n := by omega
  have hx₀val : x₀.val = k := ZMod.val_natCast_of_lt hklt
  have hx₀ : -1 - x₀ = x₀ := (neg_one_sub_eq_self_iff x₀).mpr (by omega)
  have huniq : Unique {x : ZMod n // -1 - x = x} :=
    { default := ⟨x₀, hx₀⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext <| ZMod.val_injective n <| by
        have hval := (neg_one_sub_eq_self_iff x).mp hx
        dsimp only
        omega }
  exact Nat.card_unique

/-! ### The $n \times m$ Rectangular Grid -/

/-- For a set of tile designs `T` with a right action of `rectDihedral` ($D_4$) and an element
`g : rectDihedral`, `fxptRG n m T g` is the number $\mathrm{fxpt}^{\mathrm{RG}}_g(n, m)$ of tilings
of the $n \times m$ grid fixed by `g`. -/
noncomputable def fxptRG (n m : ℕ) (T : Type*)
    [MulAction rectDihedralᵐᵒᵖ T] (g : rectDihedral) : ℕ :=
  Nat.card (MulAction.fixedBy (Tiling n m T)
    (MulOpposite.op (⟨g⟩ : RectGridGroup rectDihedral le_rfl)))

theorem fxptRG_def (n m : ℕ) (T : Type*) [MulAction rectDihedralᵐᵒᵖ T] (g : rectDihedral) :
    fxptRG n m T g =
      Nat.card (MulAction.fixedBy (Tiling n m T)
        (MulOpposite.op (⟨g⟩ : RectGridGroup rectDihedral le_rfl))) := rfl

/-- For any subgroup $R \le D_4$ and $g \in R$, the number of tilings of the $n \times m$ grid fixed
by $g$ under `RectGridGroup R hR` (with `T` given the restricted $R$-action) equals
`fxptRG n m T (Subgroup.inclusion hR g)`. -/
theorem card_fixedBy_rectGridGroup_eq_fxptRG
    (n m : ℕ) (T : Type*) [MulAction rectDihedralᵐᵒᵖ T]
    (R : Subgroup (DihedralGroup 4)) (hR : R ≤ rectDihedral) (g : R) :
    let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
    Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (⟨g⟩ : RectGridGroup R hR))) =
      fxptRG n m T (Subgroup.inclusion hR g) := by
  let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
  rfl

/-- Every tiling of the $n \times m$ grid is fixed by $1 \in D_4$:
$\mathrm{fxpt}^{\mathrm{RG}}_{\mathrm{id}}(n, m) = t_{\mathrm{id}}^{nm}$. -/
theorem fxptRG_one (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRG n m T 1 = tileFixedCard T (1 : rectDihedral) ^ (n * m) := by
  rw [fxptRG_def]
  let s : RectGridGroup rectDihedral le_rfl := ⟨1⟩
  have horb : ∀ c : Cell n m,
      Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) = 1 := fun c ↦ by
    have h1 := (zpow_smul_eq_self_iff_orbit_card_dvd s c 1).mp (rectCellAct_one c)
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp h1)
  have h := card_tiling_fixedBy_of_const_orbit_card
    (T := T) RectGridGroup.mulEquiv.toMonoidHom s 1 Nat.one_pos horb
  change _ = tileFixedCard T ((1 : rectDihedral) ^ 1) ^ (n * m / 1) at h
  simpa using h

private lemma fxptRG_of_involution (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (g : rectDihedral) (hg : g * g = 1) :
    let fcells := Nat.card {c : Cell n m // rectCellAct g c = c}
    fxptRG n m T g =
      tileFixedCard T (1 : rectDihedral) ^ ((n * m - fcells) / 2) *
        tileFixedCard T g ^ fcells := by
  rw [fxptRG_def]
  let s : RectGridGroup rectDihedral le_rfl := ⟨g⟩
  have hs2 : ∀ c : Cell n m, MulOpposite.op (s ^ 2) • c = c := fun c ↦ by
    have hsq : s ^ 2 = 1 := by rw [sq]; exact congrArg RectGridGroup.mk hg
    rw [hsq, MulOpposite.op_one, one_smul]
  have hg2 : (RectGridGroup.mulEquiv.toMonoidHom s) ^ 2 = 1 := by change g ^ 2 = 1; rw [sq, hg]
  exact card_tiling_fixedBy_of_involution (T := T) RectGridGroup.mulEquiv.toMonoidHom s hs2 hg2

private lemma card_fixedCells_rectRot180 (n m : ℕ) :
    Nat.card {c : Cell n m // rectCellAct rectRot180 c = c} =
      Nat.card {x : ZMod n // -1 - x = x} * Nat.card {y : ZMod m // -1 - y = y} := by
  let e : {c : Cell n m // rectCellAct rectRot180 c = c} ≃
      {x : ZMod n // -1 - x = x} × {y : ZMod m // -1 - y = y} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨⟨x, (Prod.mk.inj h).1⟩, ⟨y, (Prod.mk.inj h).2⟩⟩
      invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨(x, y), Prod.ext hx hy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod]

/-- When $nm$ is even, the number of tilings of a positive $n \times m$ grid fixed by $180^\circ$
rotation $r^2 \in D_4$ satisfies $\mathrm{fxpt}^{\mathrm{RG}}_{r^2}(n, m) = t_{\mathrm{id}}^{nm/2}$.
-/
theorem fxptRG_rectRot180_even (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hnm : Even (n * m)) :
    fxptRG n m T rectRot180 = tileFixedCard T (1 : rectDihedral) ^ (n * m / 2) := by
  have h := fxptRG_of_involution n m T rectRot180 rectRot180_mul_self
  dsimp only at h
  rw [card_fixedCells_rectRot180] at h
  have hf0 : Nat.card {x : ZMod n // -1 - x = x} * Nat.card {y : ZMod m // -1 - y = y} = 0 := by
    rcases Nat.even_mul.mp hnm with hn | hm
    · rw [card_fixed_neg_one_sub_even hn, zero_mul]
    · rw [card_fixed_neg_one_sub_even hm, mul_zero]
  rw [hf0, Nat.sub_zero, pow_zero, mul_one] at h
  exact h

/-- When $nm$ is odd, the number of tilings of a positive $n \times m$ grid fixed by $180^\circ$
rotation $r^2 \in D_4$ satisfies
$\mathrm{fxpt}^{\mathrm{RG}}_{r^2}(n, m) = t_{\mathrm{id}}^{(nm - 1)/2} t_{r^2}$. -/
theorem fxptRG_rectRot180_odd (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hnm : Odd (n * m)) :
    fxptRG n m T rectRot180 =
      tileFixedCard T (1 : rectDihedral) ^ ((n * m - 1) / 2) *
        tileFixedCard T rectRot180 := by
  have h := fxptRG_of_involution n m T rectRot180 rectRot180_mul_self
  dsimp only at h
  rw [card_fixedCells_rectRot180] at h
  rcases Nat.odd_mul.mp hnm with ⟨hn, hm⟩
  rw [card_fixed_neg_one_sub_odd hn, card_fixed_neg_one_sub_odd hm, mul_one, pow_one] at h
  exact h

/-- Combined parity formula for $\mathrm{fxpt}^{\mathrm{RG}}_{r^2}(n, m)$ on a positive $n \times m$
grid. -/
theorem fxptRG_rectRot180 (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRG n m T rectRot180 =
      if Even (n * m) then tileFixedCard T (1 : rectDihedral) ^ (n * m / 2)
      else tileFixedCard T (1 : rectDihedral) ^ ((n * m - 1) / 2) *
        tileFixedCard T rectRot180 := by
  split_ifs with hnm
  · exact fxptRG_rectRot180_even n m T hnm
  · exact fxptRG_rectRot180_odd n m T (Nat.not_even_iff_odd.mp hnm)

private lemma card_fixedCells_rectFlipH (n m : ℕ) [NeZero m] :
    Nat.card {c : Cell n m // rectCellAct rectFlipH c = c} =
      Nat.card {x : ZMod n // -1 - x = x} * m := by
  let e : {c : Cell n m // rectCellAct rectFlipH c = c} ≃
      {x : ZMod n // -1 - x = x} × ZMod m :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨⟨x, (Prod.mk.inj h).1⟩, y⟩
      invFun := fun ⟨⟨x, hx⟩, y⟩ ↦ ⟨(x, y), Prod.ext hx rfl⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod m), ZMod.card]

/-- When $n$ is even, the number of tilings of a positive $n \times m$ grid fixed by horizontal
reflection $f \in D_4$ satisfies $\mathrm{fxpt}^{\mathrm{RG}}_f(n, m) = t_{\mathrm{id}}^{nm/2}$. -/
theorem fxptRG_rectFlipH_even (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hn : Even n) :
    fxptRG n m T rectFlipH = tileFixedCard T (1 : rectDihedral) ^ (n * m / 2) := by
  have h := fxptRG_of_involution n m T rectFlipH rectFlipH_mul_self
  dsimp only at h
  rw [card_fixedCells_rectFlipH, card_fixed_neg_one_sub_even hn, zero_mul, Nat.sub_zero, pow_zero,
    mul_one] at h
  exact h

/-- When $n$ is odd, the number of tilings of a positive $n \times m$ grid fixed by horizontal
reflection $f \in D_4$ satisfies
$\mathrm{fxpt}^{\mathrm{RG}}_f(n, m) = t_{\mathrm{id}}^{m(n - 1)/2} t_f^m$. -/
theorem fxptRG_rectFlipH_odd (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hn : Odd n) :
    fxptRG n m T rectFlipH =
      tileFixedCard T (1 : rectDihedral) ^ (m * (n - 1) / 2) *
        tileFixedCard T rectFlipH ^ m := by
  have h := fxptRG_of_involution n m T rectFlipH rectFlipH_mul_self
  dsimp only at h
  rw [card_fixedCells_rectFlipH, card_fixed_neg_one_sub_odd hn, one_mul] at h
  have hsub : n * m - m = m * (n - 1) := by rw [Nat.mul_sub_left_distrib, mul_one, mul_comm]
  rwa [hsub] at h

/-- Combined parity formula for $\mathrm{fxpt}^{\mathrm{RG}}_f(n, m)$ on a positive $n \times m$
grid. -/
theorem fxptRG_rectFlipH (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRG n m T rectFlipH =
      if Even n then tileFixedCard T (1 : rectDihedral) ^ (n * m / 2)
      else tileFixedCard T (1 : rectDihedral) ^ (m * (n - 1) / 2) *
        tileFixedCard T rectFlipH ^ m := by
  split_ifs with hn
  · exact fxptRG_rectFlipH_even n m T hn
  · exact fxptRG_rectFlipH_odd n m T (Nat.not_even_iff_odd.mp hn)

private lemma card_fixedCells_rectFlipV (n m : ℕ) [NeZero n] :
    Nat.card {c : Cell n m // rectCellAct rectFlipV c = c} =
      n * Nat.card {y : ZMod m // -1 - y = y} := by
  let e : {c : Cell n m // rectCellAct rectFlipV c = c} ≃
      ZMod n × {y : ZMod m // -1 - y = y} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, (Prod.mk.inj h).2⟩⟩
      invFun := fun ⟨x, ⟨y, hy⟩⟩ ↦ ⟨(x, y), Prod.ext rfl hy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod n), ZMod.card]

/-- When $m$ is even, the number of tilings of a positive $n \times m$ grid fixed by vertical
reflection $r^2 f \in D_4$ satisfies
$\mathrm{fxpt}^{\mathrm{RG}}_{r^2 f}(n, m) = t_{\mathrm{id}}^{nm/2}$. -/
theorem fxptRG_rectFlipV_even (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hm : Even m) :
    fxptRG n m T rectFlipV = tileFixedCard T (1 : rectDihedral) ^ (n * m / 2) := by
  have h := fxptRG_of_involution n m T rectFlipV rectFlipV_mul_self
  dsimp only at h
  rw [card_fixedCells_rectFlipV, card_fixed_neg_one_sub_even hm, mul_zero, Nat.sub_zero, pow_zero,
    mul_one] at h
  exact h

/-- When $m$ is odd, the number of tilings of a positive $n \times m$ grid fixed by vertical
reflection $r^2 f \in D_4$ satisfies
$\mathrm{fxpt}^{\mathrm{RG}}_{r^2 f}(n, m) = t_{\mathrm{id}}^{n(m - 1)/2} t_{r^2 f}^n$. -/
theorem fxptRG_rectFlipV_odd (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hm : Odd m) :
    fxptRG n m T rectFlipV =
      tileFixedCard T (1 : rectDihedral) ^ (n * (m - 1) / 2) *
        tileFixedCard T rectFlipV ^ n := by
  have h := fxptRG_of_involution n m T rectFlipV rectFlipV_mul_self
  dsimp only at h
  rw [card_fixedCells_rectFlipV, card_fixed_neg_one_sub_odd hm, mul_one] at h
  have hsub : n * m - n = n * (m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  rwa [hsub] at h

/-- Combined parity formula for $\mathrm{fxpt}^{\mathrm{RG}}_{r^2 f}(n, m)$ on a positive
$n \times m$ grid. -/
theorem fxptRG_rectFlipV (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRG n m T rectFlipV =
      if Even m then tileFixedCard T (1 : rectDihedral) ^ (n * m / 2)
      else tileFixedCard T (1 : rectDihedral) ^ (n * (m - 1) / 2) *
        tileFixedCard T rectFlipV ^ n := by
  split_ifs with hm
  · exact fxptRG_rectFlipV_even n m T hm
  · exact fxptRG_rectFlipV_odd n m T (Nat.not_even_iff_odd.mp hm)

/-- Integer Burnside formula for the $n \times m$ rectangular grid: for any subgroup $R \le D_4$,
the number of $R$-inequivalent tilings of a positive $n \times m$ grid multiplied by $|R|$ equals
$\sum_{g \in R} \mathrm{fxpt}^{\mathrm{RG}}_g(n, m)$. -/
theorem rectGrid_orbit_count_mul (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (R : Subgroup (DihedralGroup 4)) [Fintype R]
    (hR : R ≤ rectDihedral) :
    let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
    Nat.card (MulAction.orbitRel.Quotient (RectGridGroup R hR)ᵐᵒᵖ (Tiling n m T)) *
      Nat.card R =
      ∑ g : R, fxptRG n m T ⟨g.1, hR g.2⟩ := by
  classical
  dsimp only
  let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
  let _ : Fintype T := Fintype.ofFinite T
  have hb := burnside_nat (RectGridGroup R hR) (Tiling n m T)
  rw [RectGridGroup.card_eq, ← Nat.card_eq_fintype_card (α := R)] at hb
  rw [hb]
  refine Fintype.sum_equiv RectGridGroup.mulEquiv.toEquiv _ _ fun ⟨g⟩ ↦ ?_
  rw [← Nat.card_eq_fintype_card]
  exact card_fixedBy_rectGridGroup_eq_fxptRG n m T R hR g

/-- Rational Burnside formula for the $n \times m$ rectangular grid: the number of distinct tilings
of a positive $n \times m$ grid up to $R \le D_4$ equals
$\frac{1}{|R|} \sum_{g \in R} \mathrm{fxpt}^{\mathrm{RG}}_g(n, m)$. -/
theorem rectGrid_orbit_count_eq_rat (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (R : Subgroup (DihedralGroup 4)) [Fintype R]
    (hR : R ≤ rectDihedral) :
    let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
    (Nat.card (MulAction.orbitRel.Quotient (RectGridGroup R hR)ᵐᵒᵖ (Tiling n m T)) : ℚ) =
      (1 / (Nat.card R : ℚ)) * ∑ g : R, (fxptRG n m T ⟨g.1, hR g.2⟩ : ℚ) := by
  dsimp only
  let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
  have hR0 : (Nat.card R : ℚ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul :
      (Nat.card (MulAction.orbitRel.Quotient (RectGridGroup R hR)ᵐᵒᵖ (Tiling n m T)) : ℚ) *
        (Nat.card R : ℚ) =
        ∑ g : R, (fxptRG n m T ⟨g.1, hR g.2⟩ : ℚ) := by
    exact_mod_cast rectGrid_orbit_count_mul n m T R hR
  rw [eq_div_of_mul_eq hR0 hmul, one_div_mul_eq_div]

/-! ### The $n \times n$ Square Grid -/

/-- Right `MulAction` of `DihedralGroup 4` ($D_8$) on tilings of the $n \times n$ square grid. -/
instance instMulActionDihedralSqTiling {n : ℕ} {T : Type*} [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    MulAction (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T) :=
  mkTilingRightMulAction (MonoidHom.id (DihedralGroup 4))

/-- For a set of tile designs `T` with a right action of `DihedralGroup 4` ($D_8$) and an element
`g : DihedralGroup 4`, `fxptSG n T g` is the number $\mathrm{fxpt}^{\mathrm{SG}}_g(n)$ of tilings of
the $n \times n$ square grid fixed by `g`. -/
noncomputable def fxptSG (n : ℕ) (T : Type*)
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (g : DihedralGroup 4) : ℕ :=
  Nat.card (MulAction.fixedBy (Tiling n n T) (MulOpposite.op g))

theorem fxptSG_def (n : ℕ) (T : Type*) [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (g : DihedralGroup 4) :
    fxptSG n T g = Nat.card (MulAction.fixedBy (Tiling n n T) (MulOpposite.op g)) := rfl

/-- Subgroup restriction compatibility on the $n \times n$ grid: for any subgroup $R \le D_8$ and
$g \in R$, the fixed-point count of $g$ under $R$ equals `fxptSG n T g.1`. -/
theorem card_fixedBy_sqGrid_eq_fxptSG (n : ℕ) (T : Type*)
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (R : Subgroup (DihedralGroup 4)) (g : R) :
    let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T R.subtype.op
    Nat.card (MulAction.fixedBy (Tiling n n T) (MulOpposite.op g)) = fxptSG n T g.1 := by
  let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T R.subtype.op
  rfl

/-- Rectangular-subgroup specialization on the $n \times n$ square grid: for every $g \in D_4$
(`rectDihedral`), $\mathrm{fxpt}^{\mathrm{SG}}_g(n) = \mathrm{fxpt}^{\mathrm{RG}}_g(n, n)$. -/
theorem fxptSG_eq_fxptRG (n : ℕ) (T : Type*) [MulAction (DihedralGroup 4)ᵐᵒᵖ T]
    (g : rectDihedral) :
    let _ : MulAction rectDihedralᵐᵒᵖ T := MulAction.compHom T rectDihedral.subtype.op
    fxptSG n T g.1 = fxptRG n n T g := by
  dsimp only
  let _ : MulAction rectDihedralᵐᵒᵖ T := MulAction.compHom T rectDihedral.subtype.op
  rw [fxptSG_def, fxptRG_def]
  have hset : MulAction.fixedBy (Tiling n n T) (MulOpposite.op g.1) =
      MulAction.fixedBy (Tiling n n T)
        (MulOpposite.op (⟨g⟩ : RectGridGroup rectDihedral le_rfl)) := by
    ext F
    rw [mem_fixedBy_tiling_iff (MonoidHom.id (DihedralGroup 4)) g.1 F,
      mem_fixedBy_tiling_iff RectGridGroup.mulEquiv.toMonoidHom
        (⟨g⟩ : RectGridGroup rectDihedral le_rfl) F]
    refine forall_congr' fun c ↦ ?_
    have hcell : MulOpposite.op (⟨g⟩ : RectGridGroup rectDihedral le_rfl) • c =
        MulOpposite.op g.1 • c := rectCellAct_eq_sqCellAct g c
    rw [hcell]; rfl
  rw [hset]

/-- Every tiling of a positive $n \times n$ square grid is fixed by $1 \in D_8$:
$\mathrm{fxpt}^{\mathrm{SG}}_{\mathrm{id}}(n) = t_{\mathrm{id}}^{n^2}$. -/
theorem fxptSG_one (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptSG n T 1 = tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2) := by
  let _ : MulAction rectDihedralᵐᵒᵖ T := MulAction.compHom T rectDihedral.subtype.op
  rw [sq]
  exact (fxptSG_eq_fxptRG n T 1).trans (fxptRG_one n n T)

/-- When $n$ is even, the number of tilings of a positive $n \times n$ grid fixed by $180^\circ$
rotation $r^2 \in D_8$ satisfies $\mathrm{fxpt}^{\mathrm{SG}}_{r^2}(n) = t_{\mathrm{id}}^{n^2/2}$.
-/
theorem fxptSG_rot180_even (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hn : Even n) :
    fxptSG n T rot180 = tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / 2) := by
  let _ : MulAction rectDihedralᵐᵒᵖ T := MulAction.compHom T rectDihedral.subtype.op
  rw [sq]
  exact (fxptSG_eq_fxptRG n T rectRot180).trans
    (fxptRG_rectRot180_even n n T (Nat.even_mul.mpr (Or.inl hn)))

/-- When $n$ is odd, the number of tilings of a positive $n \times n$ grid fixed by $180^\circ$
rotation $r^2 \in D_8$ satisfies
$\mathrm{fxpt}^{\mathrm{SG}}_{r^2}(n) = t_{\mathrm{id}}^{(n^2 - 1)/2} t_{r^2}$. -/
theorem fxptSG_rot180_odd (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hn : Odd n) :
    fxptSG n T rot180 =
      tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - 1) / 2) *
        tileFixedCard T rot180 := by
  let _ : MulAction rectDihedralᵐᵒᵖ T := MulAction.compHom T rectDihedral.subtype.op
  rw [sq]
  exact (fxptSG_eq_fxptRG n T rectRot180).trans
    (fxptRG_rectRot180_odd n n T (Nat.odd_mul.mpr ⟨hn, hn⟩))

/-- When $n$ is even, the number of tilings of a positive $n \times n$ grid fixed by horizontal
reflection $f \in D_8$ satisfies $\mathrm{fxpt}^{\mathrm{SG}}_f(n) = t_{\mathrm{id}}^{n^2/2}$. -/
theorem fxptSG_flipH_even (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hn : Even n) :
    fxptSG n T flipH = tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / 2) := by
  let _ : MulAction rectDihedralᵐᵒᵖ T := MulAction.compHom T rectDihedral.subtype.op
  rw [sq]
  exact (fxptSG_eq_fxptRG n T rectFlipH).trans (fxptRG_rectFlipH_even n n T hn)

/-- When $n$ is odd, the number of tilings of a positive $n \times n$ grid fixed by horizontal
reflection $f \in D_8$ satisfies
$\mathrm{fxpt}^{\mathrm{SG}}_f(n) = t_{\mathrm{id}}^{(n^2 - n)/2} t_f^n$. -/
theorem fxptSG_flipH_odd (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hn : Odd n) :
    fxptSG n T flipH =
      tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - n) / 2) *
        tileFixedCard T flipH ^ n := by
  let _ : MulAction rectDihedralᵐᵒᵖ T := MulAction.compHom T rectDihedral.subtype.op
  have hsub : n ^ 2 - n = n * (n - 1) := by rw [sq, Nat.mul_sub_left_distrib, mul_one]
  rw [hsub]
  exact (fxptSG_eq_fxptRG n T rectFlipH).trans (fxptRG_rectFlipH_odd n n T hn)

/-- When $n$ is even, the number of tilings of a positive $n \times n$ grid fixed by vertical
reflection $r^2 f \in D_8$ satisfies
$\mathrm{fxpt}^{\mathrm{SG}}_{r^2 f}(n) = t_{\mathrm{id}}^{n^2/2}$. -/
theorem fxptSG_flipV_even (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hn : Even n) :
    fxptSG n T flipV = tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / 2) := by
  let _ : MulAction rectDihedralᵐᵒᵖ T := MulAction.compHom T rectDihedral.subtype.op
  rw [sq]
  exact (fxptSG_eq_fxptRG n T rectFlipV).trans (fxptRG_rectFlipV_even n n T hn)

/-- When $n$ is odd, the number of tilings of a positive $n \times n$ grid fixed by vertical
reflection $r^2 f \in D_8$ satisfies
$\mathrm{fxpt}^{\mathrm{SG}}_{r^2 f}(n) = t_{\mathrm{id}}^{(n^2 - n)/2} t_{r^2 f}^n$. -/
theorem fxptSG_flipV_odd (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hn : Odd n) :
    fxptSG n T flipV =
      tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - n) / 2) *
        tileFixedCard T flipV ^ n := by
  let _ : MulAction rectDihedralᵐᵒᵖ T := MulAction.compHom T rectDihedral.subtype.op
  have hsub : n ^ 2 - n = n * (n - 1) := by rw [sq, Nat.mul_sub_left_distrib, mul_one]
  rw [hsub]
  exact (fxptSG_eq_fxptRG n T rectFlipV).trans (fxptRG_rectFlipV_odd n n T hn)

private lemma fixedBy_op_inv_eq {G X : Type*} [Group G] [MulAction Gᵐᵒᵖ X] (g : G) :
    MulAction.fixedBy X (MulOpposite.op g⁻¹) = MulAction.fixedBy X (MulOpposite.op g) := by
  ext x
  simp only [MulAction.mem_fixedBy]
  constructor <;> intro hx
  · have h : MulOpposite.op g • (MulOpposite.op g⁻¹ • x) = MulOpposite.op g • x :=
      congrArg (fun y ↦ MulOpposite.op g • y) hx
    rw [← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul] at h
    exact h.symm
  · have h : MulOpposite.op g⁻¹ • (MulOpposite.op g • x) = MulOpposite.op g⁻¹ • x :=
      congrArg (fun y ↦ MulOpposite.op g⁻¹ • y) hx
    rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul] at h
    exact h.symm

/-- Inverse rotational symmetry on the $n \times n$ square grid:
$\mathrm{fxpt}^{\mathrm{SG}}_r(n) = \mathrm{fxpt}^{\mathrm{SG}}_{r^3}(n)$. -/
theorem fxptSG_rot90_eq_rot270 (n : ℕ) (T : Type*)
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptSG n T rot90 = fxptSG n T rot270 := by
  rw [fxptSG_def, fxptSG_def, ← rot90_inv, fixedBy_op_inv_eq]

private lemma card_fixedCells_rot90 (n : ℕ) :
    Nat.card {c : Cell n n // MulOpposite.op rot90 • c = c} =
      Nat.card {x : ZMod n // -1 - x = x} := by
  let e : {c : Cell n n // MulOpposite.op rot90 • c = c} ≃
      {x : ZMod n // -1 - x = x} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦
        have hp : (-1 - y, x) = (x, y) := h
        have h1 : -1 - y = x := (Prod.mk.inj hp).1
        have h2 : x = y := (Prod.mk.inj hp).2
        ⟨x, by rw [h2]; exact h1.trans h2⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨(x, x), Prod.ext hx rfl⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext <| by
        dsimp only
        exact Prod.ext rfl (Prod.mk.inj h).2
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Nat.card_congr e

private lemma card_fixedCells_rot180_sq (n : ℕ) :
    Nat.card {c : Cell n n // MulOpposite.op (rot90 ^ 2) • c = c} =
      Nat.card {x : ZMod n // -1 - x = x} * Nat.card {y : ZMod n // -1 - y = y} := by
  rw [rot90_sq]
  let e : {c : Cell n n // MulOpposite.op rot180 • c = c} ≃
      {x : ZMod n // -1 - x = x} × {y : ZMod n // -1 - y = y} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦
        have hp : (-1 - x, -1 - y) = (x, y) := h
        ⟨⟨x, (Prod.mk.inj hp).1⟩, ⟨y, (Prod.mk.inj hp).2⟩⟩
      invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨(x, y), Prod.ext hx hy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod]

/-- When $n$ is even, the number of tilings of a positive $n \times n$ grid fixed by $90^\circ$
rotation $r \in D_8$ satisfies $\mathrm{fxpt}^{\mathrm{SG}}_r(n) = t_{\mathrm{id}}^{n^2/4}$. -/
theorem fxptSG_rot90_even (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hn : Even n) :
    fxptSG n T rot90 = tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / 4) := by
  rw [fxptSG_def]
  have hs4 : ∀ c : Cell n n, MulOpposite.op (rot90 ^ 4) • c = c := fun c ↦ by
    rw [rot90_pow_four, MulOpposite.op_one, one_smul]
  have h := card_tiling_fixedBy_of_order_four (T := T)
    (MonoidHom.id (DihedralGroup 4)) rot90 hs4 rot90_pow_four
  dsimp only [MonoidHom.id_apply] at h
  rw [card_fixedCells_rot90, card_fixedCells_rot180_sq, card_fixed_neg_one_sub_even hn,
    zero_mul, Nat.sub_zero, ← sq] at h
  simpa using h

/-- When $n$ is odd, the number of tilings of a positive $n \times n$ grid fixed by $90^\circ$
rotation $r \in D_8$ satisfies
$\mathrm{fxpt}^{\mathrm{SG}}_r(n) = t_{\mathrm{id}}^{(n^2 - 1)/4} t_r$. -/
theorem fxptSG_rot90_odd (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hn : Odd n) :
    fxptSG n T rot90 =
      tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - 1) / 4) *
        tileFixedCard T rot90 := by
  rw [fxptSG_def]
  have hs4 : ∀ c : Cell n n, MulOpposite.op (rot90 ^ 4) • c = c := fun c ↦ by
    rw [rot90_pow_four, MulOpposite.op_one, one_smul]
  have h := card_tiling_fixedBy_of_order_four (T := T)
    (MonoidHom.id (DihedralGroup 4)) rot90 hs4 rot90_pow_four
  dsimp only [MonoidHom.id_apply] at h
  rw [card_fixedCells_rot90, card_fixedCells_rot180_sq, card_fixed_neg_one_sub_odd hn,
    mul_one, Nat.sub_self, Nat.zero_div, pow_zero, mul_one, pow_one, ← sq] at h
  exact h

/-- Combined parity formula for $\mathrm{fxpt}^{\mathrm{SG}}_r(n)$ on a positive $n \times n$ grid.
-/
theorem fxptSG_rot90 (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptSG n T rot90 =
      if Even n then tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / 4)
      else tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - 1) / 4) *
        tileFixedCard T rot90 := by
  split_ifs with hn
  · exact fxptSG_rot90_even n T hn
  · exact fxptSG_rot90_odd n T (Nat.not_even_iff_odd.mp hn)

/-- The number of tilings of a positive $n \times n$ grid fixed by diagonal reflection $rf \in D_8$
satisfies $\mathrm{fxpt}^{\mathrm{SG}}_{rf}(n) = t_{\mathrm{id}}^{(n^2 - n)/2} t_{rf}^n$. -/
theorem fxptSG_flipDiag (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptSG n T flipDiag =
      tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - n) / 2) *
        tileFixedCard T flipDiag ^ n := by
  rw [fxptSG_def]
  have hs2 : ∀ c : Cell n n, MulOpposite.op (flipDiag ^ 2) • c = c := fun c ↦ by
    rw [flipDiag_sq, MulOpposite.op_one, one_smul]
  have h := card_tiling_fixedBy_of_involution (T := T)
    (MonoidHom.id (DihedralGroup 4)) flipDiag hs2 flipDiag_sq
  dsimp only [MonoidHom.id_apply] at h
  have hf : Nat.card {c : Cell n n // MulOpposite.op flipDiag • c = c} = n := by
    let e : {c : Cell n n // MulOpposite.op flipDiag • c = c} ≃ ZMod n :=
      { toFun := fun ⟨⟨x, _⟩, _⟩ ↦ x
        invFun := fun x ↦ ⟨(x, x), rfl⟩
        left_inv := fun ⟨⟨x, y⟩, hc⟩ ↦ Subtype.ext <| by
          dsimp only
          exact Prod.ext rfl (Prod.mk.inj hc).2
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  rw [hf, ← sq] at h
  exact h

/-- The number of tilings of a positive $n \times n$ grid fixed by antidiagonal reflection
$r^3 f \in D_8$ satisfies
$\mathrm{fxpt}^{\mathrm{SG}}_{r^3 f}(n) = t_{\mathrm{id}}^{(n^2 - n)/2} t_{r^3 f}^n$. -/
theorem fxptSG_flipAntidiag (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptSG n T flipAntidiag =
      tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - n) / 2) *
        tileFixedCard T flipAntidiag ^ n := by
  rw [fxptSG_def]
  have hs2 : ∀ c : Cell n n, MulOpposite.op (flipAntidiag ^ 2) • c = c := fun c ↦ by
    rw [flipAntidiag_sq, MulOpposite.op_one, one_smul]
  have h := card_tiling_fixedBy_of_involution (T := T)
    (MonoidHom.id (DihedralGroup 4)) flipAntidiag hs2 flipAntidiag_sq
  dsimp only [MonoidHom.id_apply] at h
  have hf : Nat.card {c : Cell n n // MulOpposite.op flipAntidiag • c = c} = n := by
    let e : {c : Cell n n // MulOpposite.op flipAntidiag • c = c} ≃ ZMod n :=
      { toFun := fun ⟨⟨x, _⟩, _⟩ ↦ x
        invFun := fun x ↦ ⟨(x, -1 - x), by
          change (-1 - (-1 - x), -1 - x) = (x, -1 - x)
          exact Prod.ext (by ring) rfl⟩
        left_inv := fun ⟨⟨x, y⟩, hc⟩ ↦ Subtype.ext <| by
          dsimp only
          exact Prod.ext rfl (Prod.mk.inj hc).2
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  rw [hf, ← sq] at h
  exact h

/-- Integer Burnside formula for the $n \times n$ square grid: for any subgroup $R \le D_8$, the
number of $R$-inequivalent tilings of a positive $n \times n$ grid multiplied by $|R|$ equals
$\sum_{g \in R} \mathrm{fxpt}^{\mathrm{SG}}_g(n)$. -/
theorem sqGrid_orbit_count_mul (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (R : Subgroup (DihedralGroup 4)) [Fintype R] :
    let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T R.subtype.op
    Nat.card (MulAction.orbitRel.Quotient Rᵐᵒᵖ (Tiling n n T)) * Nat.card R =
      ∑ g : R, fxptSG n T g.1 := by
  classical
  dsimp only
  let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T R.subtype.op
  let _ : Fintype T := Fintype.ofFinite T
  have hb := burnside_nat R (Tiling n n T)
  rw [← Nat.card_eq_fintype_card (α := R)] at hb
  rw [hb]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]; exact card_fixedBy_sqGrid_eq_fxptSG n T R g

/-- Rational Burnside formula for the $n \times n$ square grid: the number of distinct tilings of a
positive $n \times n$ grid up to $R \le D_8$ equals
$\frac{1}{|R|} \sum_{g \in R} \mathrm{fxpt}^{\mathrm{SG}}_g(n)$. -/
theorem sqGrid_orbit_count_eq_rat (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (R : Subgroup (DihedralGroup 4)) [Fintype R] :
    let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T R.subtype.op
    (Nat.card (MulAction.orbitRel.Quotient Rᵐᵒᵖ (Tiling n n T)) : ℚ) =
      (1 / (Nat.card R : ℚ)) * ∑ g : R, (fxptSG n T g.1 : ℚ) := by
  dsimp only
  let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T R.subtype.op
  have hR0 : (Nat.card R : ℚ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul :
      (Nat.card (MulAction.orbitRel.Quotient Rᵐᵒᵖ (Tiling n n T)) : ℚ) * (Nat.card R : ℚ) =
        ∑ g : R, (fxptSG n T g.1 : ℚ) := by
    exact_mod_cast sqGrid_orbit_count_mul n T R
  rw [eq_div_of_mul_eq hR0 hmul, one_div_mul_eq_div]

end Papers.arxiv_2311_13072
