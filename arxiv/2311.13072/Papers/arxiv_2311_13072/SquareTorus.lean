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

public import Mathlib.Data.Int.GCD
public import Papers.arxiv_2311_13072.RectTorus

import Mathlib.Tactic.Ring

/-!
# Counting Tilings of the $n \times n$ Square Torus and Axis-Swapping Descent

This module formalizes Section 4.2 and Section 5.1 of Peter Kagey and William Keehn,
*Counting tilings of the $n \times m$ grid, cylinder, and torus* (`arXiv:2311.13072v1`), under
standard Lean axioms:

1. **Square-torus fixed-point sums** $\mathrm{fxpt}^{\mathrm{ST}}_g(n)$ (`fxptST`) for elements of
   $D_4 \le D_8$ (`fxptST_eq_fxptRT`, `fxptST_one`, `fxptST_rot180_odd`, `fxptST_rot180_even`,
   `fxptST_flipH_even`, `fxptST_flipH_odd`, `fxptST_flipV_even`, `fxptST_flipV_odd`), quarter-turn
   rotations $r, r^3$ (`fxptST_rot90_eq_rot270`, `fxptST_rot90_odd`, `fxptST_rot90_even`), and
   diagonal reflections $rf, r^3 f$ (`fxptST_flipDiag`, `fxptST_flipAntidiag`).
2. **Burnside orbit-counting formula** for $(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z})
   \rtimes R$ with $R \le D_8$ (`sqTorus_orbit_count_mul`, `sqTorus_orbit_count_eq_rat`).
3. **Descent of axis-swapping periodic plane tilings**
   (`plane_tiling_fixed_axisSwap_descends_to_gcd_torus`): any plane tiling described by an
   $n \times m$ torus ($n > 0$) that is fixed under $((a, b), g)$ for
   $g \in \{r, r^3, rf, r^3 f\}$ descends uniquely to a $\gcd(n, m) \times \gcd(n, m)$ square
   torus tiling.

## Main declarations

- `Papers.arxiv_2311_13072.fxptST`, `Papers.arxiv_2311_13072.fxptST_eq_fxptRT`,
  `Papers.arxiv_2311_13072.fxptST_one`, `Papers.arxiv_2311_13072.fxptST_rot180_odd`,
  `Papers.arxiv_2311_13072.fxptST_rot180_even`, `Papers.arxiv_2311_13072.fxptST_flipH_even`,
  `Papers.arxiv_2311_13072.fxptST_flipH_odd`, `Papers.arxiv_2311_13072.fxptST_flipV_even`,
  `Papers.arxiv_2311_13072.fxptST_flipV_odd`: square-torus fixed-point sums for $D_4 \le D_8$.
- `Papers.arxiv_2311_13072.fxptST_rot90_eq_rot270`,
  `Papers.arxiv_2311_13072.fxptST_rot90_odd`, `Papers.arxiv_2311_13072.fxptST_rot90_even`,
  `Papers.arxiv_2311_13072.fxptST_flipDiag`, `Papers.arxiv_2311_13072.fxptST_flipAntidiag`:
  closed-form square-torus fixed-point sums for $r, r^3, rf, r^3 f$.
- `Papers.arxiv_2311_13072.sqTorus_orbit_count_mul`,
  `Papers.arxiv_2311_13072.sqTorus_orbit_count_eq_rat`: Burnside formula for distinct tilings of
  the $n \times n$ square torus.
- `Papers.arxiv_2311_13072.PlaneTiling`, `Papers.arxiv_2311_13072.IsPeriodicPlaneTiling`,
  `Papers.arxiv_2311_13072.liftTorusTiling`, `Papers.arxiv_2311_13072.planeDihedralAct`,
  `Papers.arxiv_2311_13072.planeCellAct`, `Papers.arxiv_2311_13072.IsFixedPlaneTiling`:
  doubly periodic tilings of $\mathbb{Z} \times \mathbb{Z}$ and lifted $(\mathbb{Z} \times
  \mathbb{Z}) \rtimes D_8$ symmetries.
- `Papers.arxiv_2311_13072.isPeriodicPlaneTiling_gcd_of_fixed_axisSwap`,
  `Papers.arxiv_2311_13072.plane_tiling_fixed_axisSwap_descends_to_gcd_torus`,
  `Papers.arxiv_2311_13072.fig_rectangularTorusRotation_witness`: unconditional proof of
  $\gcd(n, m) \times \gcd(n, m)$ square-torus descent under axis-swapping symmetries and Figure 11
  $6 \times 4 \to 2 \times 2$ witness.

## Source correspondence

- `main.tex` (`arXiv:2311.13072v1`):
  - Section 4.2 (`main.tex:1498-1508`): `fxptST`.
  - Section 4.2, Theorem 4.2.1 (`main.tex:1504-1544`):
    `fxptST_eq_fxptRT`, `fxptST_one`, `fxptST_rot180_odd`, `fxptST_rot180_even`,
    `fxptST_rot180_even_rat`, `fxptST_flipH_even`, `fxptST_flipH_even_rat`, `fxptST_flipH_odd`,
    `fxptST_flipV_even`, `fxptST_flipV_even_rat`, `fxptST_flipV_odd`.
  - Section 4.2, Theorem 4.2.2 (Eqs. `\eqref{eq:fxpt_St_r_odd}`, `\eqref{eq:fxpt_St_r_even}`,
    `main.tex:1545-1620`): `fxptST_rot90_eq_rot270`, `fxptST_rot90_odd`, `fxptST_rot90_even`,
    `fxptST_rot90_even_rat`.
  - Section 4.2, Theorem 4.2.3 (Eqs. `\eqref{eq:fxpt_St_rf_odd}`–`\eqref{eq:fxpt_St_rf_even}`,
    `main.tex:1622-1690`): `fxptST_flipDiag`, `fxptST_flipAntidiag`.
  - Section 4.2, Theorem 4.2.4 (`\label{thm:nXnTorusFormula}`, `main.tex:1692-1704`):
    `sqTorus_orbit_count_mul`, `sqTorus_orbit_count_eq_rat`.
  - Section 5.1, Conjecture 5.1.1 (`main.tex:1721-1737`) & Figure 11
    (`Illustrations/fig_rectangularTorusRotation.tex:1-21`): `PlaneTiling`, `IsPeriodicPlaneTiling`,
    `liftTorusTiling`, `isPeriodicPlaneTiling_gcd_of_fixed_axisSwap`,
    `plane_tiling_fixed_axisSwap_descends_to_gcd_torus` (unconditional proof under standard Lean
    axioms), and `fig_rectangularTorusRotation_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

/-! ### Square Torus Fixed-Point Sums -/

/-- Sum over `(a, b) ∈ ℤ/nℤ × ℤ/nℤ` of the number of `n × n` square-torus tilings fixed by
`((a, b), g)` for a dihedral symmetry `g ∈ D_8`. -/
noncomputable def fxptST (n : ℕ) [NeZero n] (T : Type*)
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (g : DihedralGroup 4) : ℕ :=
  ∑ ab : Cell n n, Nat.card (MulAction.fixedBy (Tiling n n T)
    (MulOpposite.op (sqTorusElem (R := ⊤) ab ⟨g, trivial⟩)))

theorem fxptST_def (n : ℕ) [NeZero n] (T : Type*) [MulAction (DihedralGroup 4)ᵐᵒᵖ T]
    (g : DihedralGroup 4) : fxptST n T g = ∑ ab : Cell n n,
      Nat.card (MulAction.fixedBy (Tiling n n T)
        (MulOpposite.op (sqTorusElem (R := ⊤) ab ⟨g, trivial⟩))) := rfl

private lemma sqTorusElem_smul_rot90 {n : ℕ} (a b x y : ZMod n) :
    MulOpposite.op (sqTorusElem (R := ⊤) (a, b) ⟨rot90, trivial⟩) • ((x, y) : Cell n n) =
      (-1 - (y + b), x + a) := by
  change sqCellAct rot90 (torusShift (a, b) (x, y)) = _; rw [torusShift_apply]; rfl

private lemma sqTorusElem_smul_flipDiag {n : ℕ} (a b x y : ZMod n) :
    MulOpposite.op (sqTorusElem (R := ⊤) (a, b) ⟨flipDiag, trivial⟩) • ((x, y) : Cell n n) =
      (y + b, x + a) := by
  change sqCellAct flipDiag (torusShift (a, b) (x, y)) = _; rw [torusShift_apply]; rfl

/-! ### Elements of $D_4 \le D_8$ on the Square Torus -/

/-- For every element `g ∈ rectDihedral` ($D_4 \le D_8$), the square-torus fixed-point sum
`fxptST n T g.1` coincides with the diagonal specialization `fxptRT n n T g`. -/
theorem fxptST_eq_fxptRT (n : ℕ) [NeZero n] (T : Type*)
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (g : rectDihedral) :
    fxptST n T g.1 = fxptRT n n T g := by
  rw [fxptST_def, fxptRT_def]; refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [show MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (sqTorusElem (R := ⊤) ab ⟨g.1, trivial⟩)) =
      MulAction.fixedBy (Tiling n n T) (MulOpposite.op (rectTorusElem (hR := le_rfl) ab g)) from
    Set.ext fun F ↦ (mem_fixedBy_tiling_iff SemidirectProduct.rightHom
      (sqTorusElem (R := ⊤) ab ⟨g.1, trivial⟩) F).trans
      ((forall_congr' fun c ↦ by
        change (F (sqCellAct g.1 (torusShift ab c)) = MulOpposite.op g.1 • F c) ↔
          (F (rectCellAct g (torusShift ab c)) = MulOpposite.op g.1 • F c)
        rw [rectCellAct_eq_sqCellAct]).trans
      (mem_fixedBy_tiling_iff SemidirectProduct.rightHom
        (rectTorusElem (hR := le_rfl) ab g) F).symm)]

/-- Closed-form square-torus fixed-point sum `fxptST n T 1` over pure toroidal shifts:
$\sum_{d_1 \mid n} \sum_{d_2 \mid n} \varphi(d_1)\varphi(d_2)\, t_1^{n^2 / \mathrm{lcm}(d_1, d_2)}$.
-/
theorem fxptST_one (n : ℕ) [NeZero n] (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T 1 = ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
      Nat.totient d₁ * Nat.totient d₂ *
        tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / Nat.lcm d₁ d₂) := by
  rw [show (1 : DihedralGroup 4) = (1 : rectDihedral).1 from rfl, fxptST_eq_fxptRT,
    fxptRT_one n n T, ← sq]; rfl

/-- Closed-form expression for `fxptST n T rot180` when `n` is odd:
$n^2\, t_1^{(n^2 - 1)/2}\, t_{r^2}$. -/
theorem fxptST_rot180_odd (n : ℕ) [NeZero n] (hn : Odd n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T rot180 =
      n ^ 2 * tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - 1) / 2) *
        tileFixedCard T rot180 := by
  rw [show rot180 = rectRot180.1 from rfl, fxptST_eq_fxptRT,
    fxptRT_rectRot180_odd_odd n n hn hn T, ← sq]; rfl

/-- Closed-form integer expression for `fxptST n T rot180` when `n` is even:
$\frac{3n^2}{4} t_1^{n^2/2} + \frac{n^2}{4} t_1^{n^2/2 - 2} t_{r^2}^4$. -/
theorem fxptST_rot180_even (n : ℕ) [NeZero n] (hn : Even n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T rot180 = (3 * n ^ 2 / 4) * tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / 2) +
      (n ^ 2 / 4) * tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / 2 - 2) *
        tileFixedCard T rot180 ^ 4 := by
  rw [show rot180 = rectRot180.1 from rfl, fxptST_eq_fxptRT,
    fxptRT_rectRot180_even_even n n hn hn T, ← sq]; rfl

/-- Closed-form rational expression for `fxptST n T rot180` when `n` is even:
$n^2 \left(\frac{3}{4} t_1^{n^2/2} + \frac{1}{4} t_1^{n^2/2 - 2} t_{r^2}^4\right)$. -/
theorem fxptST_rot180_even_rat (n : ℕ) [NeZero n] (hn : Even n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    (fxptST n T rot180 : ℚ) =
      (n : ℚ) ^ 2 * ((3 / 4 : ℚ) * (tileFixedCard T (1 : DihedralGroup 4) : ℚ) ^ (n ^ 2 / 2) +
        (1 / 4 : ℚ) * (tileFixedCard T (1 : DihedralGroup 4) : ℚ) ^ (n ^ 2 / 2 - 2) *
          (tileFixedCard T rot180 : ℚ) ^ 4) := by
  rw [show rot180 = rectRot180.1 from rfl, fxptST_eq_fxptRT,
    fxptRT_rectRot180_even_even_rat n n hn hn T]; simp_rw [← sq]; rfl

/-- Closed-form integer expression for `fxptST n T flipH` when `n` is even:
$\sum_{d \mid n} \varphi(d)\left(\frac{n}{2} t_1^{n^2/\mathrm{lcm}(2, d)} +
\frac{n}{2} t_1^{(n^2 - 2n)/\mathrm{lcm}(2, d)} t_{f^d}^{2n/d}\right)$. -/
theorem fxptST_flipH_even (n : ℕ) [NeZero n] (hn : Even n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T flipH = ∑ d ∈ n.divisors, Nat.totient d *
      ((n / 2) * tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / Nat.lcm 2 d) +
        (n / 2) * tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - 2 * n) / Nat.lcm 2 d) *
          tileFixedCard T (flipH ^ d) ^ (2 * n / d)) := by
  rw [show flipH = rectFlipH.1 from rfl, fxptST_eq_fxptRT, fxptRT_rectFlipH_even n n hn T]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [Nat.sub_mul, ← sq]; rfl

/-- Closed-form rational expression for `fxptST n T flipH` when `n` is even:
$n \sum_{d \mid n} \varphi(d)\left(\frac{1}{2} t_1^{n^2/\mathrm{lcm}(2, d)} +
\frac{1}{2} t_1^{(n^2 - 2n)/\mathrm{lcm}(2, d)} t_{f^d}^{2n/d}\right)$. -/
theorem fxptST_flipH_even_rat (n : ℕ) [NeZero n] (hn : Even n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    (fxptST n T flipH : ℚ) = (n : ℚ) * ∑ d ∈ n.divisors, (Nat.totient d : ℚ) *
      ((1 / 2 : ℚ) * (tileFixedCard T (1 : DihedralGroup 4) : ℚ) ^ (n ^ 2 / Nat.lcm 2 d) +
        (1 / 2 : ℚ) *
          (tileFixedCard T (1 : DihedralGroup 4) : ℚ) ^ ((n ^ 2 - 2 * n) / Nat.lcm 2 d) *
          (tileFixedCard T (flipH ^ d) : ℚ) ^ (2 * n / d)) := by
  rw [fxptST_flipH_even n hn T]; rcases hn with ⟨k, rfl⟩
  simp_rw [show (k + k) / 2 = k by omega]; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Closed-form expression for `fxptST n T flipH` when `n` is odd:
$n \sum_{d \mid n} \varphi(d)\, t_1^{(n^2 - n)/\mathrm{lcm}(2, d)}\, t_{f^d}^{n/d}$. -/
theorem fxptST_flipH_odd (n : ℕ) [NeZero n] (hn : Odd n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T flipH = n * ∑ d ∈ n.divisors, Nat.totient d *
      tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - n) / Nat.lcm 2 d) *
        tileFixedCard T (flipH ^ d) ^ (n / d) := by
  rw [show flipH = rectFlipH.1 from rfl, fxptST_eq_fxptRT, fxptRT_rectFlipH_odd n n hn T,
    Nat.sub_mul, one_mul, ← sq]; rfl

/-- Closed-form integer expression for `fxptST n T flipV` when `n` is even:
$\sum_{d \mid n} \varphi(d)\left(\frac{n}{2} t_1^{n^2/\mathrm{lcm}(2, d)} +
\frac{n}{2} t_1^{(n^2 - 2n)/\mathrm{lcm}(2, d)} t_{(r^2 f)^d}^{2n/d}\right)$. -/
theorem fxptST_flipV_even (n : ℕ) [NeZero n] (hn : Even n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T flipV = ∑ d ∈ n.divisors, Nat.totient d *
      ((n / 2) * tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / Nat.lcm 2 d) +
        (n / 2) * tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - 2 * n) / Nat.lcm 2 d) *
          tileFixedCard T (flipV ^ d) ^ (2 * n / d)) := by
  rw [show flipV = rectFlipV.1 from rfl, fxptST_eq_fxptRT, fxptRT_rectFlipV_even n n hn T]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Nat.mul_sub, mul_comm n 2, ← sq, Nat.lcm_comm d 2]; rfl

/-- Closed-form rational expression for `fxptST n T flipV` when `n` is even:
$n \sum_{d \mid n} \varphi(d)\left(\frac{1}{2} t_1^{n^2/\mathrm{lcm}(2, d)} +
\frac{1}{2} t_1^{(n^2 - 2n)/\mathrm{lcm}(2, d)} t_{(r^2 f)^d}^{2n/d}\right)$. -/
theorem fxptST_flipV_even_rat (n : ℕ) [NeZero n] (hn : Even n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    (fxptST n T flipV : ℚ) = (n : ℚ) * ∑ d ∈ n.divisors, (Nat.totient d : ℚ) *
      ((1 / 2 : ℚ) * (tileFixedCard T (1 : DihedralGroup 4) : ℚ) ^ (n ^ 2 / Nat.lcm 2 d) +
        (1 / 2 : ℚ) *
          (tileFixedCard T (1 : DihedralGroup 4) : ℚ) ^ ((n ^ 2 - 2 * n) / Nat.lcm 2 d) *
          (tileFixedCard T (flipV ^ d) : ℚ) ^ (2 * n / d)) := by
  rw [fxptST_flipV_even n hn T]; rcases hn with ⟨k, rfl⟩
  simp_rw [show (k + k) / 2 = k by omega]; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Closed-form expression for `fxptST n T flipV` when `n` is odd:
$n \sum_{d \mid n} \varphi(d)\, t_1^{(n^2 - n)/\mathrm{lcm}(2, d)}\, t_{(r^2 f)^d}^{n/d}$. -/
theorem fxptST_flipV_odd (n : ℕ) [NeZero n] (hn : Odd n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T flipV = n * ∑ d ∈ n.divisors, Nat.totient d *
      tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - n) / Nat.lcm 2 d) *
        tileFixedCard T (flipV ^ d) ^ (n / d) := by
  rw [show flipV = rectFlipV.1 from rfl, fxptST_eq_fxptRT, fxptRT_rectFlipV_odd n n hn T,
    Nat.mul_sub, mul_one, ← sq]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [Nat.lcm_comm d 2]; rfl

/-! ### Quarter-Turn Rotations $r$ and $r^3$ on the Square Torus -/

/-- Inversion symmetry `((a, b), r)⁻¹ = ((b, -a), r^3)` in `SqTorusGroup n ⊤` equates the
quarter-turn fixed-point sums `fxptST n T rot90` and `fxptST n T rot270`. -/
theorem fxptST_rot90_eq_rot270 (n : ℕ) [NeZero n] (T : Type*)
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] : fxptST n T rot90 = fxptST n T rot270 := by
  rw [fxptST_def, fxptST_def]
  let e : Cell n n ≃ Cell n n :=
    { toFun := fun p ↦ (p.2, -p.1), invFun := fun p ↦ (-p.2, p.1),
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ring) (by ring),
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ring) (by ring) }
  refine Fintype.sum_equiv e _ _ fun ⟨a, b⟩ ↦ ?_
  have hinv : (sqTorusElem (R := ⊤) (a, b) ⟨rot90, trivial⟩)⁻¹ =
      sqTorusElem (R := ⊤) (b, -a) ⟨rot270, trivial⟩ := by
    refine inv_eq_of_mul_eq_one_right (SemidirectProduct.ext ?_ (Subtype.ext rot90_mul_rot270))
    change Multiplicative.ofAdd ((a, b) + sqTorusAddAut n rot90 (b, -a)) = 1
    rw [sqTorusAddAut_rot90, show ((a, b) + (-a, -b) : Cell n n) = 0 from Prod.ext (by simp)
      (by simp), ofAdd_zero]
  have hcard := tileFixedCard_inv (Tiling n n T) (sqTorusElem (R := ⊤) (a, b) ⟨rot90, trivial⟩)
  change Nat.card (MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (sqTorusElem (R := ⊤) (a, b) ⟨rot90, trivial⟩)⁻¹)) =
    Nat.card (MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (sqTorusElem (R := ⊤) (a, b) ⟨rot90, trivial⟩))) at hcard
  rw [hinv] at hcard; exact hcard.symm

private lemma fixedBy_sqTorus_rot90_term {n : ℕ} [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (a b : ZMod n) :
    let u := Nat.card {x : ZMod n // -1 - (x + (a + b)) = x}
    Nat.card (MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (sqTorusElem (R := ⊤) (a, b) ⟨rot90, trivial⟩))) =
      tileFixedCard T (1 : DihedralGroup 4) ^ ((n * n - u * u) / 4) *
        tileFixedCard T rot180 ^ ((u * u - u) / 2) * tileFixedCard T rot90 ^ u := by
  let s := sqTorusElem (R := ⊤) (a, b) ⟨rot90, trivial⟩
  have hs2 : ∀ x y : ZMod n, MulOpposite.op (s ^ 2) • ((x, y) : Cell n n) =
      (-1 - (x + (a + b)), -1 - (y + (b - a))) := fun x y ↦ by
    rw [sq, MulOpposite.op_mul, mul_smul, sqTorusElem_smul_rot90, sqTorusElem_smul_rot90]
    exact Prod.ext (by ring) (by ring)
  have hs4 : ∀ c : Cell n n, MulOpposite.op (s ^ 4) • c = c := fun ⟨x, y⟩ ↦ by
    rw [show s ^ 4 = s ^ 2 * s ^ 2 by rw [← pow_add], MulOpposite.op_mul, mul_smul, hs2, hs2]
    exact Prod.ext (by ring) (by ring)
  have hg4 : (SemidirectProduct.rightHom s) ^ 4 = (1 : (⊤ : Subgroup (DihedralGroup 4))) :=
    Subtype.ext rot90_pow_four
  have hord := card_tiling_fixedBy_of_order_four (T := T) SemidirectProduct.rightHom s hs4 hg4
  have hf1 : Nat.card {c : Cell n n // MulOpposite.op s • c = c} =
      Nat.card {x : ZMod n // -1 - (x + (a + b)) = x} :=
    Nat.card_congr
      { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, by
          rw [sqTorusElem_smul_rot90, Prod.mk.injEq] at h
          calc -1 - (x + (a + b)) = -1 - ((x + a) + b) := by ring
            _ = x := by rw [h.2, h.1]⟩,
        invFun := fun ⟨x, hx⟩ ↦ ⟨(x, x + a), by
          rw [sqTorusElem_smul_rot90, Prod.mk.injEq]
          exact ⟨(by ring : -1 - (x + a + b) = -1 - (x + (a + b))).trans hx, rfl⟩⟩,
        left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext <| Prod.ext rfl <| by
          rw [sqTorusElem_smul_rot90, Prod.mk.injEq] at h; exact h.2,
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hshift_eq : Nat.card {y : ZMod n // -1 - (y + (b - a)) = y} =
      Nat.card {x : ZMod n // -1 - (x + (a + b)) = x} :=
    Nat.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨y - a, by
          calc -1 - (y - a + (a + b)) = -1 - (y + (b - a)) - a := by ring
            _ = y - a := by rw [hy]⟩,
        invFun := fun ⟨x, hx⟩ ↦ ⟨x + a, by
          calc -1 - (x + a + (b - a)) = -1 - (x + (a + b)) + a := by ring
            _ = x + a := by rw [hx]⟩,
        left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by dsimp only; ring),
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by dsimp only; ring) }
  have hf2 : Nat.card {c : Cell n n // MulOpposite.op (s ^ 2) • c = c} =
      Nat.card {x : ZMod n // -1 - (x + (a + b)) = x} *
        Nat.card {x : ZMod n // -1 - (x + (a + b)) = x} := by
    suffices Nat.card {c : Cell n n // MulOpposite.op (s ^ 2) • c = c} =
        Nat.card {x : ZMod n // -1 - (x + (a + b)) = x} *
          Nat.card {y : ZMod n // -1 - (y + (b - a)) = y} by rw [this, hshift_eq]
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ by rw [hs2, Prod.mk.injEq] at h; exact (⟨x, h.1⟩, ⟨y, h.2⟩),
        invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨(x, y), by rw [hs2, Prod.mk.injEq]; exact ⟨hx, hy⟩⟩,
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hsq : (SemidirectProduct.rightHom s) ^ 2 = (⟨rot180, trivial⟩ :
      (⊤ : Subgroup (DihedralGroup 4))) := Subtype.ext rot90_sq
  change Nat.card (MulAction.fixedBy (Tiling n n T) (MulOpposite.op s)) =
    tileFixedCard T (1 : (⊤ : Subgroup (DihedralGroup 4))) ^
      ((n * n - Nat.card {c : Cell n n // MulOpposite.op (s ^ 2) • c = c}) / 4) *
    tileFixedCard T ((SemidirectProduct.rightHom s) ^ 2) ^
      ((Nat.card {c : Cell n n // MulOpposite.op (s ^ 2) • c = c} -
        Nat.card {c : Cell n n // MulOpposite.op s • c = c}) / 2) *
    tileFixedCard T (SemidirectProduct.rightHom s) ^
      Nat.card {c : Cell n n // MulOpposite.op s • c = c} at hord
  rwa [hf1, hf2, hsq] at hord

private lemma sum_cell_by_add {n : ℕ} [NeZero n] (f : ZMod n → ℕ) :
    (∑ ab : Cell n n, f (ab.1 + ab.2)) = n * ∑ z : ZMod n, f z := by
  let e : Cell n n ≃ Cell n n :=
    { toFun := fun ab ↦ (ab.1 + ab.2, ab.2), invFun := fun zb ↦ (zb.1 - zb.2, zb.2),
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ring) rfl,
      right_inv := fun ⟨z, b⟩ ↦ Prod.ext (by ring) rfl }
  rw [Fintype.sum_equiv e (fun ab : Cell n n ↦ f (ab.1 + ab.2))
    (fun zb : Cell n n ↦ f zb.1) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, ← Finset.mul_sum]

/-- Closed-form expression for `fxptST n T rot90` when `n` is odd:
$n^2\, t_1^{(n^2 - 1)/4}\, t_r$. -/
theorem fxptST_rot90_odd (n : ℕ) [NeZero n] (hn : Odd n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T rot90 =
      n ^ 2 * tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - 1) / 4) *
        tileFixedCard T rot90 := by
  rw [fxptST_def]
  have hterm : ∀ ab : Cell n n, Nat.card (MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (sqTorusElem (R := ⊤) ab ⟨rot90, trivial⟩))) =
      tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - 1) / 4) *
        tileFixedCard T rot90 := fun ⟨a, b⟩ ↦ by
    rw [fixedBy_sqTorus_rot90_term, torus_card_flip_sol_odd hn (a + b), ← sq]; simp
  exact (Finset.sum_congr rfl fun ab _ ↦ hterm ab).trans
    (by rw [Finset.sum_const, Finset.card_univ, card_cell, smul_eq_mul, ← sq]; ring)

/-- Closed-form integer expression for `fxptST n T rot90` when `n` is even:
$\frac{n^2}{2} t_1^{n^2/4} + \frac{n^2}{2} t_1^{(n^2 - 4)/4} t_r^2 t_{r^2}$. -/
theorem fxptST_rot90_even (n : ℕ) [NeZero n] (hn : Even n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T rot90 = (n ^ 2 / 2) * tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / 4) +
      (n ^ 2 / 2) * tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - 4) / 4) *
        tileFixedCard T rot90 ^ 2 * tileFixedCard T rot180 := by
  rw [fxptST_def]
  let g : ℕ → ℕ := fun u ↦ tileFixedCard T (1 : DihedralGroup 4) ^ ((n * n - u * u) / 4) *
    tileFixedCard T rot180 ^ ((u * u - u) / 2) * tileFixedCard T rot90 ^ u
  let f : ZMod n → ℕ := fun z ↦ g (Nat.card {x : ZMod n // -1 - (x + z) = x})
  have hrew : (∑ ab : Cell n n, Nat.card (MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (sqTorusElem (R := ⊤) ab ⟨rot90, trivial⟩)))) =
      ∑ ab : Cell n n, f (ab.1 + ab.2) :=
    Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ fixedBy_sqTorus_rot90_term T a b
  have hg0 : g 0 = tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / 4) := by
    dsimp only [g]; rw [← sq]; simp
  have hg2 : g 2 = tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - 4) / 4) *
      tileFixedCard T rot180 * tileFixedCard T rot90 ^ 2 := by
    dsimp only [g]; rw [← sq]; simp
  rw [hrew, sum_cell_by_add f]; dsimp only [f]; rw [torus_sum_flip_sol_even hn g, hg0, hg2]
  rcases hn with ⟨k, rfl⟩
  rw [show (k + k) / 2 = k by omega,
    show (k + k) ^ 2 / 2 = 2 * k ^ 2 by rw [show (k + k) ^ 2 = 2 * (2 * k ^ 2) by ring]; omega]
  ring

/-- Closed-form rational expression for `fxptST n T rot90` when `n` is even:
$n^2 \left(\frac{1}{2} t_1^{n^2/4} + \frac{1}{2} t_1^{(n^2 - 4)/4} t_r^2 t_{r^2}\right)$. -/
theorem fxptST_rot90_even_rat (n : ℕ) [NeZero n] (hn : Even n) (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    (fxptST n T rot90 : ℚ) =
      (n : ℚ) ^ 2 * ((1 / 2 : ℚ) * (tileFixedCard T (1 : DihedralGroup 4) : ℚ) ^ (n ^ 2 / 4) +
        (1 / 2 : ℚ) * (tileFixedCard T (1 : DihedralGroup 4) : ℚ) ^ ((n ^ 2 - 4) / 4) *
          (tileFixedCard T rot90 : ℚ) ^ 2 * (tileFixedCard T rot180 : ℚ)) := by
  rw [fxptST_rot90_even n hn T]; rcases hn with ⟨k, rfl⟩
  rw [show (k + k) ^ 2 / 2 = 2 * k ^ 2 by rw [show (k + k) ^ 2 = 2 * (2 * k ^ 2) by ring]; omega]
  push_cast; ring

/-! ### Diagonal Reflections $rf$ and $r^3 f$ on the Square Torus -/

private lemma fixedBy_sqTorus_flipDiag_term {n : ℕ} [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (a b : ZMod n) :
    let d := addOrderOf (a + b)
    Nat.card (MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (sqTorusElem (R := ⊤) (a, b) ⟨flipDiag, trivial⟩))) =
      if Odd d then
        tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - n) / (2 * d)) *
          tileFixedCard T flipDiag ^ (n / d)
      else tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / (2 * d)) := by
  let s := sqTorusElem (R := ⊤) (a, b) ⟨flipDiag, trivial⟩
  let z := a + b; let d := addOrderOf z
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors (torus_addOrderOf_mem_divisors z)
  have hpow : ∀ (k : ℕ) (x y : ZMod n), MulOpposite.op (s ^ k) • ((x, y) : Cell n n) =
      if Even k then (x + (k / 2) • z, y + (k / 2) • z)
      else (y + (k / 2) • z + b, x + (k / 2) • z + a) := fun k x y ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, MulOpposite.op_mul, mul_smul, ih]
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
        rcases hk with ⟨q, hkq⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨q, hkq⟩ h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
          show k / 2 = q by omega, show (k + 1) / 2 = q by omega, sqTorusElem_smul_flipDiag]
      · have hk1 : Even (k + 1) := by simp [Nat.even_add_one, hk]
        rcases Nat.not_even_iff_odd.mp hk with ⟨q, hkq⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ite_eq_left_iff.mpr fun h ↦ absurd hk1 h,
          show k / 2 = q by omega, show (k + 1) / 2 = q + 1 by omega, sqTorusElem_smul_flipDiag,
          succ_nsmul]
        exact Prod.ext (by dsimp only [z]; ring) (by dsimp only [z]; ring)
  have hpow_even : ∀ (m : ℕ) (x y : ZMod n),
      MulOpposite.op (s ^ (2 * m)) • ((x, y) : Cell n n) = (x + m • z, y + m • z) := fun m x y ↦ by
    rw [hpow, ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, by ring⟩ h,
      Nat.mul_div_right m (by decide : 0 < 2)]
  let P : Cell n n → Prop := fun p ↦ MulOpposite.op (s ^ d) • p = p
  have hP_inv : ∀ p : Cell n n, P (MulOpposite.op s • p) ↔ P p := fun p ↦ by
    dsimp only [P]
    rw [← mul_smul, ← MulOpposite.op_mul, (Commute.self_pow s d).eq, MulOpposite.op_mul, mul_smul]
    exact MulAction.injective (MulOpposite.op s) |>.eq_iff
  have horb₁ : ∀ p : Cell n n, P p → Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ p) = d :=
    fun ⟨x, y⟩ hp ↦ by
      set L := Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ (x, y))
      have hLd : L ∣ d := (torus_pow_smul_eq_self_iff_orbit_card_dvd s (x, y) d).mp hp
      have hL2 : MulOpposite.op (s ^ (2 * L)) • ((x, y) : Cell n n) = (x, y) :=
        (torus_pow_smul_eq_self_iff_orbit_card_dvd s (x, y) (2 * L)).mpr (dvd_mul_left L 2)
      rw [hpow_even, Prod.mk.injEq, add_eq_left, ← addOrderOf_dvd_iff_nsmul_eq_zero] at hL2
      exact Nat.dvd_antisymm hLd hL2.1
  have horb₂ : ∀ p : Cell n n, ¬ P p →
      Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ p) = 2 * d := fun ⟨x, y⟩ hp ↦ by
    set L := Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ (x, y))
    have hnotLd : ¬ (L ∣ d) := mt (torus_pow_smul_eq_self_iff_orbit_card_dvd s (x, y) d).mpr hp
    have hL2d : L ∣ 2 * d := (torus_pow_smul_eq_self_iff_orbit_card_dvd s (x, y) (2 * d)).mp
      (by rw [hpow_even, addOrderOf_nsmul_eq_zero, add_zero, add_zero])
    have hL2 : MulOpposite.op (s ^ (2 * L)) • ((x, y) : Cell n n) = (x, y) :=
      (torus_pow_smul_eq_self_iff_orbit_card_dvd s (x, y) (2 * L)).mpr (dvd_mul_left L 2)
    rw [hpow_even, Prod.mk.injEq, add_eq_left, ← addOrderOf_dvd_iff_nsmul_eq_zero] at hL2
    rcases hL2.1 with ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl; rw [mul_zero] at hr
      have : Nonempty (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ (x, y)) :=
        ⟨⟨(x, y), MulAction.mem_orbit_self _⟩⟩
      exact Nat.card_pos.ne' hr
    have hr2 : r ∣ 2 := by
      rcases hL2d with ⟨u, hu⟩
      exact ⟨u, Nat.eq_of_mul_eq_mul_left hd_pos
        ((mul_comm d 2).trans (hu.trans (by rw [hr, mul_assoc])))⟩
    have hr_le : r ≤ 2 := Nat.le_of_dvd (by decide) hr2
    have hr_ne1 : r ≠ 1 := by rintro rfl; rw [mul_one] at hr; exact hnotLd (hr ▸ dvd_rfl)
    rw [hr, show r = 2 by omega, mul_comm]
  have hred := torus_card_tiling_fixedBy_of_two_orbit_cards (T := T)
    SemidirectProduct.rightHom s P hP_inv hd_pos (by omega : 0 < 2 * d) horb₁ horb₂
  have hpow2d : (SemidirectProduct.rightHom s) ^ (2 * d) = 1 :=
    Subtype.ext <| by change flipDiag ^ (2 * d) = 1; rw [pow_mul, flipDiag_sq, one_pow]
  change Nat.card (MulAction.fixedBy (Tiling n n T) (MulOpposite.op s)) =
    tileFixedCard T ((SemidirectProduct.rightHom s) ^ (2 * d)) ^
      ((n * n - Nat.card {p : Cell n n // P p}) / (2 * d)) *
    tileFixedCard T ((SemidirectProduct.rightHom s) ^ d) ^
      (Nat.card {p : Cell n n // P p} / d) at hred
  rw [hpow2d, ← sq] at hred
  by_cases hodd : Odd d
  · rcases hodd with ⟨q, hdq⟩
    have hpowd : (SemidirectProduct.rightHom s) ^ d = ⟨flipDiag, trivial⟩ := Subtype.ext <| by
      change flipDiag ^ d = flipDiag
      rw [hdq, pow_add, pow_mul, flipDiag_sq, one_pow, one_mul, pow_one]
    have hdz : (2 * q + 1) • z = 0 := by
      have h0 : d • z = 0 := addOrderOf_nsmul_eq_zero z; rwa [hdq] at h0
    have hk₁ : Nat.card {p : Cell n n // P p} = n :=
      (Nat.card_congr
        { toFun := fun ⟨⟨x, _⟩, _⟩ ↦ x,
          invFun := fun x ↦ ⟨(x, x - q • z - b), by
            dsimp only [P]
            have hnot_even : ¬ Even d := by rw [Nat.not_even_iff_odd]; exact ⟨q, hdq⟩
            rw [hpow, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_even, show d / 2 = q by omega]
            refine Prod.ext (by ring) ?_
            have hsum : (2 * q + 1) • z = q • z + q • z + (a + b) := by
              rw [add_nsmul, mul_nsmul', two_nsmul, one_nsmul]
            rw [hsum] at hdz
            calc x + q • z + a = (x - q • z - b) + (q • z + q • z + (a + b)) := by ring
              _ = x - q • z - b := by rw [hdz, add_zero]⟩,
          left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext <| Prod.ext rfl <| by
            dsimp only [P] at h
            have hnot_even : ¬ Even d := by rw [Nat.not_even_iff_odd]; exact ⟨q, hdq⟩
            rw [hpow, ite_eq_right_iff.mpr fun he ↦ absurd he hnot_even,
              show d / 2 = q by omega, Prod.mk.injEq] at h
            calc x - q • z - b = (y + q • z + b) - q • z - b := by rw [h.1]
              _ = y := by ring,
          right_inv := fun _ ↦ rfl }).trans (by rw [Nat.card_eq_fintype_card, ZMod.card])
    rw [hpowd, hk₁] at hred
    exact hred.trans (ite_eq_left_iff.mpr fun h ↦ absurd ⟨q, hdq⟩ h).symm
  · rcases Nat.not_odd_iff_even.mp hodd with ⟨q, hdq⟩
    have hemp : IsEmpty {p : Cell n n // P p} := ⟨fun ⟨⟨x, y⟩, hp⟩ ↦ by
      dsimp only [P] at hp
      rw [show d = 2 * q by omega, hpow_even, Prod.mk.injEq, add_eq_left,
        ← addOrderOf_dvd_iff_nsmul_eq_zero] at hp
      have := Nat.le_of_dvd (by omega) hp.1; omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp), Nat.sub_zero, Nat.zero_div, pow_zero, mul_one] at hred
    exact hred.trans (ite_eq_right_iff.mpr fun h ↦ absurd h hodd).symm

/-- Closed-form expression for `fxptST n T flipDiag`:
$n \sum_{d \mid n, \, d \text{ odd}} \varphi(d)\, t_1^{(n^2 - n)/(2d)}\, t_{rf}^{n/d}
+ n \sum_{d \mid n, \, d \text{ even}} \varphi(d)\, t_1^{n^2/(2d)}$. -/
theorem fxptST_flipDiag (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T flipDiag = n * ∑ d ∈ n.divisors,
      if Odd d then
        Nat.totient d * tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - n) / (2 * d)) *
          tileFixedCard T flipDiag ^ (n / d)
      else Nat.totient d * tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / (2 * d)) := by
  rw [fxptST_def]
  let g : ℕ → ℕ := fun d ↦ if Odd d then
      tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - n) / (2 * d)) *
        tileFixedCard T flipDiag ^ (n / d)
    else tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / (2 * d))
  let f : ZMod n → ℕ := fun z ↦ g (addOrderOf z)
  have hrew : (∑ ab : Cell n n, Nat.card (MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (sqTorusElem (R := ⊤) ab ⟨flipDiag, trivial⟩)))) =
      ∑ ab : Cell n n, f (ab.1 + ab.2) :=
    Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ fixedBy_sqTorus_flipDiag_term T a b
  rw [hrew, sum_cell_by_add f]; dsimp only [f]; rw [torus_sum_zmod_by_addOrderOf g]; dsimp only [g]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hodd : Odd d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h,
      ite_eq_left_iff.mpr fun h ↦ absurd hodd h, mul_assoc]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hodd]

/-- Closed-form expression for `fxptST n T flipAntidiag`, proved via conjugacy
`r⁻¹ (rf) r = r^3 f` in `DihedralGroup 4`. -/
theorem fxptST_flipAntidiag (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T flipAntidiag = n * ∑ d ∈ n.divisors,
      if Odd d then
        Nat.totient d * tileFixedCard T (1 : DihedralGroup 4) ^ ((n ^ 2 - n) / (2 * d)) *
          tileFixedCard T flipAntidiag ^ (n / d)
      else Nat.totient d * tileFixedCard T (1 : DihedralGroup 4) ^ (n ^ 2 / (2 * d)) := by
  have hconjD : rot90⁻¹ * flipDiag * rot90 = flipAntidiag := by
    rw [← rot90_mul_flipH, ← mul_assoc, inv_mul_cancel, one_mul, flipH_mul_rot90]
  have ht : tileFixedCard T flipAntidiag = tileFixedCard T flipDiag := by
    rw [← hconjD]; exact tileFixedCard_conj T flipDiag rot90
  have hfxpt : fxptST n T flipAntidiag = fxptST n T flipDiag := by
    rw [fxptST_def, fxptST_def]
    let h₀ : SqTorusGroup n ⊤ := sqTorusElem (R := ⊤) (0, 0) ⟨rot90, trivial⟩
    have hh₀_inv : h₀⁻¹ = sqTorusElem (R := ⊤) (0, 0) ⟨rot270, trivial⟩ := by
      refine inv_eq_of_mul_eq_one_right (SemidirectProduct.ext ?_ (Subtype.ext rot90_mul_rot270))
      change Multiplicative.ofAdd ((0 : Cell n n) + sqTorusAddAut n rot90 0) = 1
      rw [map_zero, add_zero, ofAdd_zero]
    let e : Cell n n ≃ Cell n n :=
      { toFun := fun p ↦ (-p.2, p.1), invFun := fun p ↦ (p.2, -p.1),
        left_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ring) (by ring),
        right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ring) (by ring) }
    symm; refine Fintype.sum_equiv e _ _ fun ⟨a, b⟩ ↦ ?_
    have hconjG : h₀⁻¹ * sqTorusElem (R := ⊤) (a, b) ⟨flipDiag, trivial⟩ * h₀ =
        sqTorusElem (R := ⊤) (-b, a) ⟨flipAntidiag, trivial⟩ := by
      rw [hh₀_inv]; apply SemidirectProduct.ext
      · change Multiplicative.ofAdd (((0 : Cell n n) + sqTorusAddAut n rot270 (a, b)) +
          sqTorusAddAut n (rot270 * flipDiag) 0) = Multiplicative.ofAdd (-b, a)
        rw [sqTorusAddAut_rot270, map_zero, add_zero, zero_add]
      · exact Subtype.ext (by rw [← rot90_inv]; exact hconjD)
    have hc := tileFixedCard_conj (Tiling n n T) (sqTorusElem (R := ⊤) (a, b) ⟨flipDiag, trivial⟩)
      h₀
    change Nat.card (MulAction.fixedBy (Tiling n n T)
        (MulOpposite.op (h₀⁻¹ * sqTorusElem (R := ⊤) (a, b) ⟨flipDiag, trivial⟩ * h₀))) =
      Nat.card (MulAction.fixedBy (Tiling n n T)
        (MulOpposite.op (sqTorusElem (R := ⊤) (a, b) ⟨flipDiag, trivial⟩))) at hc
    rw [hconjG] at hc; exact hc.symm
  rw [hfxpt, fxptST_flipDiag, ht]

/-! ### Distinct Tilings of the $n \times n$ Square Torus -/

/-- Integer Burnside formula for the number of distinct tilings of the `n × n` square torus up to
`SqTorusGroup n R` (`R ≤ D_8`), multiplied by `n^2 * |R|`. -/
theorem sqTorus_orbit_count_mul (n : ℕ) [NeZero n] (R : Subgroup (DihedralGroup 4)) [Fintype R]
    (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n R)ᵐᵒᵖ (Tiling n n T)) *
      (n ^ 2 * Nat.card R) = ∑ g : R, fxptST n T g.1 := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype (Multiplicative (Cell n n)) := Fintype.ofEquiv (Cell n n) Multiplicative.ofAdd
  have hburn := burnside_nat (SqTorusGroup n R) (Tiling n n T)
  have hcardG : Fintype.card (SqTorusGroup n R) = n ^ 2 * Nat.card R := by
    rw [card_semidirect, Fintype.card_congr Multiplicative.toAdd, card_cell, ← sq,
      Nat.card_eq_fintype_card]
  rw [hcardG] at hburn; rw [hburn]
  let eG : Cell n n × R ≃ SqTorusGroup n R :=
    { toFun := fun p ↦ sqTorusElem p.1 p.2,
      invFun := fun s ↦ (Multiplicative.toAdd s.left, s.right),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.sum_equiv eG _ (fun s ↦ Fintype.card (MulAction.fixedBy (Tiling n n T)
    (MulOpposite.op s))) (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [fxptST_def]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, show eG (ab, g) = sqTorusElem ab g from rfl]
  rw [show MulAction.fixedBy (Tiling n n T) (MulOpposite.op (sqTorusElem (R := R) ab g)) =
      MulAction.fixedBy (Tiling n n T)
        (MulOpposite.op (sqTorusElem (R := ⊤) ab ⟨g.1, trivial⟩)) from
    Set.ext fun F ↦
      (mem_fixedBy_tiling_iff SemidirectProduct.rightHom (sqTorusElem (R := R) ab g) F).trans
        (mem_fixedBy_tiling_iff SemidirectProduct.rightHom
          (sqTorusElem (R := ⊤) ab ⟨g.1, trivial⟩) F).symm]

/-- Rational Burnside formula for the number of distinct tilings of the `n × n` square torus up to
`SqTorusGroup n R` (`R ≤ D_8`):
$\frac{1}{n^2 |R|} \sum_{g \in R} \mathrm{fxpt}^{\mathrm{ST}}_g(n)$. -/
theorem sqTorus_orbit_count_eq_rat (n : ℕ) [NeZero n] (R : Subgroup (DihedralGroup 4)) [Fintype R]
    (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    (Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n R)ᵐᵒᵖ (Tiling n n T)) : ℚ) =
      (1 / ((n : ℚ) ^ 2 * (Nat.card R : ℚ))) * ∑ g : R, (fxptST n T g.1 : ℚ) := by
  have hn0 : (n : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hR0 : (Nat.card R : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hdenom : (n : ℚ) ^ 2 * (Nat.card R : ℚ) ≠ 0 := mul_ne_zero hn0 hR0
  have hq : (Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n R)ᵐᵒᵖ (Tiling n n T)) : ℚ) *
      ((n : ℚ) ^ 2 * (Nat.card R : ℚ)) = ∑ g : R, (fxptST n T g.1 : ℚ) := by
    exact_mod_cast sqTorus_orbit_count_mul n R T
  rw [eq_div_of_mul_eq hdenom hq, one_div_mul_eq_div]

/-! ### Descent of Axis-Swapping Periodic Plane Tilings -/

/-- A tiling of the infinite integer grid $\mathbb{Z} \times \mathbb{Z}$. -/
abbrev PlaneTiling (T : Type*) : Type _ := ℤ × ℤ → T

/-- Periodicity of a plane tiling with horizontal period `n` and vertical period `m`. -/
def IsPeriodicPlaneTiling (n m : ℕ) {T : Type*} (P : PlaneTiling T) : Prop :=
  ∀ x y : ℤ, P (x + n, y) = P (x, y) ∧ P (x, y + m) = P (x, y)

/-- Canonical lift of an `n × m` torus tiling to $\mathbb{Z} \times \mathbb{Z}$. -/
def liftTorusTiling {n m : ℕ} {T : Type*} (F : Tiling n m T) : PlaneTiling T :=
  fun p ↦ F ((p.1 : ZMod n), (p.2 : ZMod m))

@[simp] theorem liftTorusTiling_apply {n m : ℕ} {T : Type*} (F : Tiling n m T) (x y : ℤ) :
    liftTorusTiling F (x, y) = F ((x : ZMod n), (y : ZMod m)) := rfl

/-- The lift of any `n × m` torus tiling is `(n, m)`-periodic on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem liftTorusTiling_isPeriodic {n m : ℕ} {T : Type*} (F : Tiling n m T) :
    IsPeriodicPlaneTiling n m (liftTorusTiling F) := fun x y ↦ by
  simp only [liftTorusTiling_apply, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero,
    and_self]

private lemma periodic_add_int_mul {T : Type*} {f : ℤ → T} {p : ℕ}
    (hp : ∀ z : ℤ, f (z + p) = f z) (k z : ℤ) : f (z + k * p) = f z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show z + ((k : ℤ) + 1) * (p : ℤ) = (z + k * p) + p by ring, hp, ih]
  | pred k ih =>
    have hsub : ∀ w : ℤ, f (w - p) = f w := fun w ↦ by
      have h := hp (w - p); rw [sub_add_cancel] at h; exact h.symm
    rw [show z + (-(k : ℤ) - 1) * (p : ℤ) = (z + -(k : ℤ) * p) - p by ring, hsub, ih]

/-- For positive periods `n, m`, a plane tiling is `(n, m)`-periodic if and only if it is the lift
of a unique `n × m` torus tiling. -/
theorem isPeriodicPlaneTiling_iff_existsUnique_liftTorusTiling {n m : ℕ} [NeZero n] [NeZero m]
    {T : Type*} (P : PlaneTiling T) :
    IsPeriodicPlaneTiling n m P ↔ ∃! F : Tiling n m T, liftTorusTiling F = P := by
  refine ⟨fun hP ↦ ⟨fun c ↦ P (c.1.val, c.2.val), ?_, ?_⟩,
    fun ⟨F, hF, _⟩ ↦ hF ▸ liftTorusTiling_isPeriodic F⟩
  · funext ⟨x, y⟩; dsimp only [liftTorusTiling]
    have hxv : ((((x : ZMod n).val : ℤ) - x : ℤ) : ZMod n) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, sub_self]
    have hyv : ((((y : ZMod m).val : ℤ) - y : ℤ) : ZMod m) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, sub_self]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hxv with ⟨kx, hkx⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hyv with ⟨ky, hky⟩
    have hx_eq : ((x : ZMod n).val : ℤ) = x + kx * n :=
      (by ring : ((x : ZMod n).val : ℤ) = x + (((x : ZMod n).val : ℤ) - x)).trans
        (by rw [hkx]; ring)
    have hy_eq : ((y : ZMod m).val : ℤ) = y + ky * m :=
      (by ring : ((y : ZMod m).val : ℤ) = y + (((y : ZMod m).val : ℤ) - y)).trans
        (by rw [hky]; ring)
    rw [hx_eq, hy_eq]
    exact (periodic_add_int_mul (f := fun z ↦ P (z, y + ky * m)) (p := n)
      (fun z ↦ (hP z _).1) kx x).trans
      (periodic_add_int_mul (f := fun z ↦ P (x, z)) (p := m) (fun z ↦ (hP x z).2) ky y)
  · intro F' hF'; funext ⟨u, v⟩
    have hval := congrFun hF' (u.val, v.val); dsimp only [liftTorusTiling] at hval
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hval; exact hval

/-- Integer lift of the right action `sqCellAct` of `DihedralGroup 4` on $\mathbb{Z} \times
\mathbb{Z}$. -/
def planeDihedralAct (g : DihedralGroup 4) (c : ℤ × ℤ) : ℤ × ℤ :=
  match g with
  | .r i => match Fin.val i with
    | 0 => (c.1, c.2) | 1 => (-1 - c.2, c.1) | 2 => (-1 - c.1, -1 - c.2) | _ => (c.2, -1 - c.1)
  | .sr i => match Fin.val i with
    | 0 => (-1 - c.1, c.2) | 3 => (c.2, c.1) | 2 => (c.1, -1 - c.2) | _ => (-1 - c.2, -1 - c.1)

@[simp] theorem planeDihedralAct_one (c : ℤ × ℤ) : planeDihedralAct 1 c = c := by
  rw [DihedralGroup.one_def]; rcases c with ⟨x, y⟩; rfl
@[simp] theorem planeDihedralAct_rot90 (x y : ℤ) : planeDihedralAct rot90 (x, y) = (-1 - y, x) :=
  rfl
@[simp] theorem planeDihedralAct_rot180 (x y : ℤ) :
    planeDihedralAct rot180 (x, y) = (-1 - x, -1 - y) := rfl
@[simp] theorem planeDihedralAct_rot270 (x y : ℤ) :
    planeDihedralAct rot270 (x, y) = (y, -1 - x) := rfl
@[simp] theorem planeDihedralAct_flipH (x y : ℤ) : planeDihedralAct flipH (x, y) = (-1 - x, y) :=
  rfl
@[simp] theorem planeDihedralAct_flipDiag (x y : ℤ) : planeDihedralAct flipDiag (x, y) = (y, x) :=
  rfl
@[simp] theorem planeDihedralAct_flipV (x y : ℤ) : planeDihedralAct flipV (x, y) = (x, -1 - y) :=
  rfl
@[simp] theorem planeDihedralAct_flipAntidiag (x y : ℤ) :
    planeDihedralAct flipAntidiag (x, y) = (-1 - y, -1 - x) := rfl

/-- Right action of `((a, b), g) ∈ (ℤ × ℤ) ⋊ D_8` on `(x, y) ∈ ℤ × ℤ`: shift by `(a, b)` then
apply `g`. -/
def planeCellAct (a b : ℤ) (g : DihedralGroup 4) (c : ℤ × ℤ) : ℤ × ℤ :=
  planeDihedralAct g (c.1 + a, c.2 + b)

/-- Modulo `n`, `planeCellAct` agrees identically with `sqTorusCellAct` on `Cell n n`. -/
theorem planeCellAct_cast_zmod (n : ℕ) (a b : ℤ) (g : DihedralGroup 4) (x y : ℤ) :
    (((planeCellAct a b g (x, y)).1 : ZMod n), ((planeCellAct a b g (x, y)).2 : ZMod n)) =
      sqTorusCellAct (sqTorusElem (R := ⊤) ((a : ZMod n), (b : ZMod n)) ⟨g, trivial⟩)
        ((x : ZMod n), (y : ZMod n)) := by
  change (((planeDihedralAct g (x + a, y + b)).1 : ZMod n),
      ((planeDihedralAct g (x + a, y + b)).2 : ZMod n)) =
    sqCellAct g ((x : ZMod n) + (a : ZMod n), (y : ZMod n) + (b : ZMod n))
  rcases dihedral4_cases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [planeDihedralAct_one, planeDihedralAct_rot90, planeDihedralAct_rot180,
      planeDihedralAct_rot270, planeDihedralAct_flipH, planeDihedralAct_flipDiag,
      planeDihedralAct_flipV, planeDihedralAct_flipAntidiag, sqCellAct_one, sqCellAct_rot90,
      sqCellAct_rot180, sqCellAct_rot270, sqCellAct_flipH, sqCellAct_flipDiag, sqCellAct_flipV,
      sqCellAct_flipAntidiag] <;> push_cast <;> rfl

/-- Fixed-point predicate for a plane tiling `P : ℤ × ℤ → T` under `((a, b), g)`. -/
def IsFixedPlaneTiling {T : Type*} [MulAction (DihedralGroup 4)ᵐᵒᵖ T]
    (a b : ℤ) (g : DihedralGroup 4) (P : PlaneTiling T) : Prop :=
  ∀ x y : ℤ, P (planeCellAct a b g (x, y)) = MulOpposite.op g • P (x, y)

/-- On an `n × n` square torus (`n > 0`), `liftTorusTiling F` is fixed by `((a, b), g)` on the
plane iff `F` is fixed by `(((a : ZMod n), (b : ZMod n)), g)` in `SqTorusGroup n ⊤`. -/
theorem isFixedPlaneTiling_liftTorusTiling_iff {n : ℕ} [NeZero n] {T : Type*}
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (F : Tiling n n T) (a b : ℤ) (g : DihedralGroup 4) :
    IsFixedPlaneTiling a b g (liftTorusTiling F) ↔
      F ∈ MulAction.fixedBy (Tiling n n T)
        (MulOpposite.op (sqTorusElem (R := ⊤) ((a : ZMod n), (b : ZMod n)) ⟨g, trivial⟩)) := by
  have hmem := mem_fixedBy_tiling_iff SemidirectProduct.rightHom
    (sqTorusElem (R := ⊤) ((a : ZMod n), (b : ZMod n)) ⟨g, trivial⟩) F
  refine ⟨fun hF ↦ hmem.mpr fun ⟨u, v⟩ ↦ ?_, fun hF x y ↦ ?_⟩
  · have huv := hF u.val v.val
    rw [liftTorusTiling_apply, planeCellAct_cast_zmod, liftTorusTiling_apply] at huv
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at huv; exact huv
  · rw [liftTorusTiling_apply, planeCellAct_cast_zmod, liftTorusTiling_apply]
    exact (hmem.mp hF) ((x : ZMod n), (y : ZMod n))

/-- If an `(n, m)`-periodic plane tiling `P` is fixed under `((a, b), g)` for an axis-swapping
element `g ∈ {rot90, rot270, flipDiag, flipAntidiag}`, then `P` is
`(gcd n m, gcd n m)`-periodic. -/
theorem isPeriodicPlaneTiling_gcd_of_fixed_axisSwap {n m : ℕ} {T : Type*}
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] {P : PlaneTiling T} (hper : IsPeriodicPlaneTiling n m P)
    {a b : ℤ} {g : DihedralGroup 4}
    (hg : g = rot90 ∨ g = rot270 ∨ g = flipDiag ∨ g = flipAntidiag)
    (hfix : IsFixedPlaneTiling a b g P) :
    IsPeriodicPlaneTiling (Nat.gcd n m) (Nat.gcd n m) P := by
  have hper_sub_x : ∀ x y : ℤ, P (x - n, y) = P (x, y) := fun x y ↦ by
    have h := (hper (x - n) y).1; rw [sub_add_cancel] at h; exact h.symm
  have hper_sub_y : ∀ x y : ℤ, P (x, y - m) = P (x, y) := fun x y ↦ by
    have h := (hper x (y - m)).2; rw [sub_add_cancel] at h; exact h.symm
  have hswap_x : ∀ x y : ℤ, P (x + m, y) = P (x, y) := fun x y ↦ by
    apply MulAction.injective (MulOpposite.op g); dsimp only; rw [← hfix (x + m) y, ← hfix x y]
    rcases hg with rfl | rfl | rfl | rfl
    · simp only [planeCellAct, planeDihedralAct_rot90]
      rw [show x + m + a = (x + a) + m by ring]; exact (hper _ _).2
    · simp only [planeCellAct, planeDihedralAct_rot270]
      rw [show -1 - (x + m + a) = (-1 - (x + a)) - m by ring]; exact hper_sub_y _ _
    · simp only [planeCellAct, planeDihedralAct_flipDiag]
      rw [show x + m + a = (x + a) + m by ring]; exact (hper _ _).2
    · simp only [planeCellAct, planeDihedralAct_flipAntidiag]
      rw [show -1 - (x + m + a) = (-1 - (x + a)) - m by ring]; exact hper_sub_y _ _
  have hswap_y : ∀ x y : ℤ, P (x, y + n) = P (x, y) := fun x y ↦ by
    apply MulAction.injective (MulOpposite.op g); dsimp only; rw [← hfix x (y + n), ← hfix x y]
    rcases hg with rfl | rfl | rfl | rfl
    · simp only [planeCellAct, planeDihedralAct_rot90]
      rw [show -1 - (y + n + b) = (-1 - (y + b)) - n by ring]; exact hper_sub_x _ _
    · simp only [planeCellAct, planeDihedralAct_rot270]
      rw [show y + n + b = (y + b) + n by ring]; exact (hper _ _).1
    · simp only [planeCellAct, planeDihedralAct_flipDiag]
      rw [show y + n + b = (y + b) + n by ring]; exact (hper _ _).1
    · simp only [planeCellAct, planeDihedralAct_flipAntidiag]
      rw [show -1 - (y + n + b) = (-1 - (y + b)) - n by ring]; exact hper_sub_x _ _
  have hbez := Nat.gcd_eq_gcd_ab n m
  refine fun x y ↦ ⟨?_, ?_⟩
  · calc P (x + Nat.gcd n m, y) = P ((x + Nat.gcdA n m * n) + Nat.gcdB n m * m, y) := by
          rw [hbez, show x + ((n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m) =
            (x + Nat.gcdA n m * n) + Nat.gcdB n m * m by ring]
      _ = P (x + Nat.gcdA n m * n, y) :=
          periodic_add_int_mul (f := fun z ↦ P (z, y)) (p := m) (fun z ↦ hswap_x z y)
            (Nat.gcdB n m) (x + Nat.gcdA n m * n)
      _ = P (x, y) :=
          periodic_add_int_mul (f := fun z ↦ P (z, y)) (p := n) (fun z ↦ (hper z y).1)
            (Nat.gcdA n m) x
  · calc P (x, y + Nat.gcd n m) = P (x, (y + Nat.gcdA n m * n) + Nat.gcdB n m * m) := by
          rw [hbez, show y + ((n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m) =
            (y + Nat.gcdA n m * n) + Nat.gcdB n m * m by ring]
      _ = P (x, y + Nat.gcdA n m * n) :=
          periodic_add_int_mul (f := fun z ↦ P (x, z)) (p := m) (fun z ↦ (hper x z).2)
            (Nat.gcdB n m) (y + Nat.gcdA n m * n)
      _ = P (x, y) :=
          periodic_add_int_mul (f := fun z ↦ P (x, z)) (p := n) (fun z ↦ hswap_y x z)
            (Nat.gcdA n m) y

/-- If the plane tiling described by an `n × m` torus tiling `F` (`n > 0`) is fixed under
`((a, b), g)` for an axis-swapping element `g ∈ {rot90, rot270, flipDiag, flipAntidiag}`, then it
descends to a unique `gcd(n, m) × gcd(n, m)` square-torus tiling `F'`, which is itself fixed under
`(((a : ZMod (gcd n m)), (b : ZMod (gcd n m))), g)`. -/
theorem plane_tiling_fixed_axisSwap_descends_to_gcd_torus {n m : ℕ} [NeZero n] {T : Type*}
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (F : Tiling n m T) (a b : ℤ) (g : DihedralGroup 4)
    (hg : g = rot90 ∨ g = rot270 ∨ g = flipDiag ∨ g = flipAntidiag)
    (hfix : IsFixedPlaneTiling a b g (liftTorusTiling F)) :
    ∃! F' : Tiling (Nat.gcd n m) (Nat.gcd n m) T,
      liftTorusTiling F' = liftTorusTiling F ∧
        F' ∈ MulAction.fixedBy (Tiling (Nat.gcd n m) (Nat.gcd n m) T)
          (MulOpposite.op (sqTorusElem (R := ⊤)
            ((a : ZMod (Nat.gcd n m)), (b : ZMod (Nat.gcd n m))) ⟨g, trivial⟩)) := by
  let d := Nat.gcd n m
  let _ : NeZero d := ⟨Nat.gcd_ne_zero_left (NeZero.ne n)⟩
  have hper_d : IsPeriodicPlaneTiling d d (liftTorusTiling F) :=
    isPeriodicPlaneTiling_gcd_of_fixed_axisSwap (liftTorusTiling_isPeriodic F) hg hfix
  rcases (isPeriodicPlaneTiling_iff_existsUnique_liftTorusTiling (liftTorusTiling F)).mp hper_d with
    ⟨F', hF'_eq, hF'_uniq⟩
  have hF'_fix : F' ∈ MulAction.fixedBy (Tiling d d T)
      (MulOpposite.op (sqTorusElem (R := ⊤) ((a : ZMod d), (b : ZMod d)) ⟨g, trivial⟩)) := by
    rw [← isFixedPlaneTiling_liftTorusTiling_iff, hF'_eq]; exact hfix
  exact ⟨F', ⟨hF'_eq, hF'_fix⟩, fun G hG ↦ hF'_uniq G hG.1⟩

/-- Non-vacuity witness for `plane_tiling_fixed_axisSwap_descends_to_gcd_torus` (Figure 11,
`Illustrations/fig_rectangularTorusRotation.tex`): a non-constant $6 \times 4$ torus checkerboard
tiling ($\gcd(6, 4) = 2$) whose plane lift is fixed under $((0, 0), r)$ and descends uniquely to
a $2 \times 2$ square torus tiling. -/
theorem fig_rectangularTorusRotation_witness :
    let _ : MulAction (DihedralGroup 4)ᵐᵒᵖ Bool :=
      { smul := fun g b ↦ match g.unop with
          | .r i => xor b (decide (i.val % 2 = 1))
          | .sr i => xor b (decide (i.val % 2 = 1))
        one_smul := fun b ↦ by
          dsimp only [HSMul.hSMul, SMul.smul]
          rw [MulOpposite.unop_one, DihedralGroup.one_def]; cases b <;> rfl
        mul_smul := fun g₁ g₂ b ↦ by
          rcases g₁ with ⟨a⟩; rcases g₂ with ⟨c⟩; revert a c b; decide }
    let F : Tiling 6 4 Bool := fun c ↦ decide ((ZMod.cast c.1 : ZMod 2) + ZMod.cast c.2 = 0)
    (∃ c₁ c₂, F c₁ ≠ F c₂) ∧
      IsFixedPlaneTiling 0 0 rot90 (liftTorusTiling F) ∧
      ∃! F' : Tiling 2 2 Bool,
        liftTorusTiling F' = liftTorusTiling F ∧
          F' ∈ MulAction.fixedBy (Tiling 2 2 Bool) (MulOpposite.op
            (sqTorusElem (R := ⊤) ((0 : ZMod 2), (0 : ZMod 2)) ⟨rot90, trivial⟩)) := by
  let _ : MulAction (DihedralGroup 4)ᵐᵒᵖ Bool :=
    { smul := fun g b ↦ match g.unop with
        | .r i => xor b (decide (i.val % 2 = 1))
        | .sr i => xor b (decide (i.val % 2 = 1))
      one_smul := fun b ↦ by
        dsimp only [HSMul.hSMul, SMul.smul]
        rw [MulOpposite.unop_one, DihedralGroup.one_def]; cases b <;> rfl
      mul_smul := fun g₁ g₂ b ↦ by
        rcases g₁ with ⟨a⟩; rcases g₂ with ⟨c⟩; revert a c b; decide }
  let F : Tiling 6 4 Bool := fun c ↦ decide ((ZMod.cast c.1 : ZMod 2) + ZMod.cast c.2 = 0)
  have hne : ∃ c₁ c₂, F c₁ ≠ F c₂ := ⟨((0 : ZMod 6), (0 : ZMod 4)), ((1 : ZMod 6), (0 : ZMod 4)),
    by decide⟩
  have hfix : IsFixedPlaneTiling 0 0 rot90 (liftTorusTiling F) := fun x y ↦ by
    simp only [planeCellAct, planeDihedralAct_rot90, add_zero, liftTorusTiling_apply, F,
      ZMod.cast_intCast (by decide : 2 ∣ 6), ZMod.cast_intCast (by decide : 2 ∣ 4)]
    have hact : MulOpposite.op rot90 • decide ((x : ZMod 2) + (y : ZMod 2) = 0) =
        xor (decide ((x : ZMod 2) + (y : ZMod 2) = 0)) true := rfl
    rw [hact]
    have hpar : ∀ u v : ZMod 2,
        decide ((-1 - v + u : ZMod 2) = 0) = xor (decide (u + v = 0)) true := by decide
    push_cast; exact hpar (x : ZMod 2) (y : ZMod 2)
  exact ⟨hne, hfix,
    plane_tiling_fixed_axisSwap_descends_to_gcd_torus F 0 0 rot90 (Or.inl rfl) hfix⟩

end Papers.arxiv_2311_13072
