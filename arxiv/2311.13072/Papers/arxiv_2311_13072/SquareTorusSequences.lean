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

public import Papers.arxiv_2311_13072.RectTorusSequences
public import Papers.arxiv_2311_13072.SquareGridSequences
public import Papers.arxiv_2311_13072.SquareTorus

import Mathlib.Tactic.Ring

/-!
# Square Torus Tiling Sequences and Illustrations

This module formalizes the square-torus tiling evaluations of Peter Kagey and William Keehn,
*Counting tilings of the $n \times m$ grid, cylinder, and torus* (`arXiv:2311.13072v2`), under
standard Lean axioms:

1. **Square-torus subgroups, fixed-point sums, and Burnside evaluators** (`rot90Subgroup`,
   `flipDiagSubgroup`, `torusFxptRot90`, `torusFxptFlipDiag`, `sqTorusD8Eval`, `sqTorusDiagEval`,
   `sqTorusRotEval`, `sqTorusRfEval`, reusing `diagDihedral` from `SquareGridSequences`) for
   single-orbit-type tile sets on the $n \times n$ square torus.
2. **The $2 \times 2$ Truchet torus count and all 17 square-torus sequence propositions**
   (`truchet_2x2_torus_count`, `truchet_2x2_torus_truchetTile`, and `prop_nXnTorus_r_f_r_f` through
   `prop_nXnTorus_rf_id`), establishing both the general closed-form Burnside count for all
   $n \ge 1$ and the tabulated initial sequence terms.
3. **All 17 square-torus illustration counts** (`illustrations_B_5_counts`).

## Main declarations

- `Papers.arxiv_2311_13072.rot90Subgroup`, `Papers.arxiv_2311_13072.flipDiagSubgroup`,
  `Papers.arxiv_2311_13072.flipAntidiagSubgroup`: square dihedral subgroups
  $\langle r \rangle$, $\langle rf \rangle$, and $\langle r^3 f \rangle$ of $D_8$.
- `Papers.arxiv_2311_13072.torusFxptRot90`, `Papers.arxiv_2311_13072.torusFxptFlipDiag`:
  closed-form square-torus $90^\circ$-rotation and diagonal-reflection fixed-point sums.
- `Papers.arxiv_2311_13072.sqTorusD8Eval`, `Papers.arxiv_2311_13072.sqTorusDiagEval`,
  `Papers.arxiv_2311_13072.sqTorusRotEval`, `Papers.arxiv_2311_13072.sqTorusRfEval`:
  closed-form square-torus Burnside evaluators.
- `Papers.arxiv_2311_13072.truchet_2x2_torus_count`,
  `Papers.arxiv_2311_13072.truchet_2x2_torus_truchetTile`: the $2 \times 2$ Truchet
  square-torus orbit count `17` (both for arbitrary single-orbit-type tile sets and concretely on
  `TruchetTile`).
- `Papers.arxiv_2311_13072.prop_nXnTorus_r_f_r_f`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_f_rr_f`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_f_rr_rf`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_f_r`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_f_f`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_f_rrf`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_f_rf`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_f_r3f`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_f_rr`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_f_id`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_rr_rf_rr_rf`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_rr_rf_rf`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_rr_rf_rr`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_rr_rf_id`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_r`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_rr`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_r_id`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_rf_rf`,
  `Papers.arxiv_2311_13072.prop_nXnTorus_rf_id`: closed-form and tabulated square-torus orbit
  sequences (including parenthetical vertical and diagonal reflection companions).
- `Papers.arxiv_2311_13072.illustrations_B_5_counts`: verification of all 17 square-torus
  illustration counts.

## Source correspondence

- `main.tex` (`arXiv:2311.13072v2`):
  - Section 1.1 (`main.tex:179-183`), $2 \times 2$ Truchet torus count `17`:
    `truchet_2x2_torus_count`, `truchet_2x2_torus_truchetTile`.
- `Subsections/Tables/nXnTorus.tex` (`arXiv:2311.13072v2`,
  Appendix A.5):
  - Proposition A.5.1.1 (`\label{seq:nXnTorus_r_f__r_f}`, OEIS A255016):
    `prop_nXnTorus_r_f_r_f`.
  - Proposition A.5.1.2 (`\label{seq:nXnTorus_r_f__rr_f}`, OEIS A367533):
    `prop_nXnTorus_r_f_rr_f`.
  - Proposition A.5.1.3 (`\label{seq:nXnTorus_r_f__rr_rf}`, OEIS A295223):
    `prop_nXnTorus_r_f_rr_rf`.
  - Proposition A.5.1.4 (`\label{seq:nXnTorus_r_f__r}`, OEIS A367534):
    `prop_nXnTorus_r_f_r`.
  - Proposition A.5.1.5 (`\label{seq:nXnTorus_r_f__f}`, OEIS A367535, including parenthetical
    vertical reflections $\langle r^2 f \rangle$): `prop_nXnTorus_r_f_f`, `prop_nXnTorus_r_f_rrf`.
  - Proposition A.5.1.6 (`\label{seq:nXnTorus_r_f__rf}`, OEIS A367536, including parenthetical
    diagonal reflections $\langle r^3 f \rangle$): `prop_nXnTorus_r_f_rf`,
    `prop_nXnTorus_r_f_r3f`.
  - Proposition A.5.1.7 (`\label{seq:nXnTorus_r_f__rr}`, OEIS A368137; Table A.5 index prints
    A367537): `prop_nXnTorus_r_f_rr`.
  - Proposition A.5.1.8 (`\label{seq:nXnTorus_r_f__id}`, OEIS A368138; Table A.5 index prints
    A367538): `prop_nXnTorus_r_f_id`.
  - Proposition A.5.2.1 (`\label{seq:nXnTorus_rr_rf__rr_rf}`, OEIS A368139):
    `prop_nXnTorus_rr_rf_rr_rf`.
  - Proposition A.5.2.2 (`\label{seq:nXnTorus_rr_rf__rf}`, OEIS A368140):
    `prop_nXnTorus_rr_rf_rf`.
  - Proposition A.5.2.3 (`\label{seq:nXnTorus_rr_rf__rr}`, OEIS A368141):
    `prop_nXnTorus_rr_rf_rr`.
  - Proposition A.5.2.4 (`\label{seq:nXnTorus_rr_rf__id}`, OEIS A368142):
    `prop_nXnTorus_rr_rf_id`.
  - Proposition A.5.3.1 (`\label{seq:nXnTorus_r__r}`, OEIS A368143): `prop_nXnTorus_r_r`.
  - Proposition A.5.3.2 (`\label{seq:nXnTorus_r__rr}`, OEIS A368144): `prop_nXnTorus_r_rr`.
  - Proposition A.5.3.3 (`\label{seq:nXnTorus_r__id}`, OEIS A368145): `prop_nXnTorus_r_id`.
  - Proposition A.5.4.1 (`\label{seq:nXnTorus_rf__rf}`, OEIS A255015): `prop_nXnTorus_rf_rf`.
  - Proposition A.5.4.2 (`\label{seq:nXnTorus_rf__id}`, OEIS A367530): `prop_nXnTorus_rf_id`.
- `Subsections/AppendixIllustrations/nXnTorus.tex`
  (`arXiv:2311.13072v2`, Appendix B.5):
  - Illustrations B.5.1.1–B.5.4.2 (`nXnTorus.tex:1-124`): `illustrations_B_5_counts`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

/-! ### Square-Specific Subgroups and Closed-Form Evaluators -/

/-- The quarter-turn cyclic rotation subgroup $\langle r \rangle = C_4 \le D_8$. -/
def rot90Subgroup : Subgroup (DihedralGroup 4) := Subgroup.zpowers rot90

/-- The antidiagonal-reflection subgroup $\langle rf \rangle \le D_8$. -/
def flipDiagSubgroup : Subgroup (DihedralGroup 4) := Subgroup.zpowers flipDiag

/-- The main-diagonal reflection subgroup $\langle r^3 f \rangle \le D_8$. -/
def flipAntidiagSubgroup : Subgroup (DihedralGroup 4) := Subgroup.zpowers flipAntidiag

private def isRotElem : DihedralGroup 4 → Bool | .r _ => true | .sr _ => false

private def isFlipVElem : DihedralGroup 4 → Bool
  | .r i => i.1 == 0 | .sr i => i.1 == 2

private def isFlipDiagElem : DihedralGroup 4 → Bool
  | .r i => i.1 == 0 | .sr i => i.1 == 3

private def isFlipAntidiagElem : DihedralGroup 4 → Bool
  | .r i => i.1 == 0 | .sr i => i.1 == 1

private lemma mem_diagDihedral_bool (g : DihedralGroup 4) :
    g ∈ diagDihedral ↔ isDiagDihedralElem g = true := Iff.rfl

private lemma mem_rot90Subgroup_bool (g : DihedralGroup 4) :
    g ∈ rot90Subgroup ↔ isRotElem g = true := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ht ↦ ?_⟩
  · change rot90 ^ k = g at hk; rw [← hk]
    have hmod : rot90 ^ k = rot90 ^ (k % 4).toNat := by
      conv_lhs => rw [← Int.mul_ediv_add_emod k 4]
      rw [zpow_add, zpow_mul, show rot90 ^ (4 : ℤ) = 1 from rot90_pow_four, one_zpow, one_mul,
        ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
    rw [hmod]
    have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
    have := Int.emod_nonneg k (by decide : (4 : ℤ) ≠ 0)
    rcases (by omega : (k % 4).toNat = 0 ∨ (k % 4).toNat = 1 ∨
        (k % 4).toNat = 2 ∨ (k % 4).toNat = 3) with h | h | h | h <;> rw [h]
    · rw [pow_zero, DihedralGroup.one_def]; rfl
    · rw [pow_one]; rfl
    · rw [rot90_sq]; rfl
    · rw [rot90_cube]; rfl
  · have hc : g = 1 ∨ g = rot90 ∨ g = rot180 ∨ g = rot270 := by
      rw [DihedralGroup.one_def]; revert g ht; decide
    rcases hc with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
    · rw [← rot90_sq]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2
    · rw [← rot90_cube]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 3

private lemma mem_flipVSubgroup_bool (g : DihedralGroup 4) :
    g ∈ flipVSubgroup ↔ isFlipVElem g = true := by
  rw [flipVSubgroup_def, mem_zpowers_inv_iff flipV_sq, DihedralGroup.one_def]
  revert g; decide

private lemma mem_flipDiagSubgroup_bool (g : DihedralGroup 4) :
    g ∈ flipDiagSubgroup ↔ isFlipDiagElem g = true := by
  rw [flipDiagSubgroup, mem_zpowers_inv_iff flipDiag_sq, DihedralGroup.one_def]
  revert g; decide

private lemma mem_flipAntidiagSubgroup_bool (g : DihedralGroup 4) :
    g ∈ flipAntidiagSubgroup ↔ isFlipAntidiagElem g = true := by
  rw [flipAntidiagSubgroup, mem_zpowers_inv_iff flipAntidiag_sq, DihedralGroup.one_def]
  revert g; decide

/-- Closed-form square-torus $90^\circ$-rotation fixed-point sum. -/
def torusFxptRot90 (n t₁ tR tRR : ℕ) : ℕ :=
  if Even n then
    (n ^ 2 / 2) * t₁ ^ (n ^ 2 / 4) + (n ^ 2 / 2) * t₁ ^ ((n ^ 2 - 4) / 4) * tR ^ 2 * tRR
  else n ^ 2 * t₁ ^ ((n ^ 2 - 1) / 4) * tR

/-- Closed-form square-torus diagonal-reflection fixed-point sum. -/
def torusFxptFlipDiag (n t₁ tRF : ℕ) : ℕ :=
  n * ∑ d ∈ n.divisors,
    if Odd d then Nat.totient d * t₁ ^ ((n ^ 2 - n) / (2 * d)) * tRF ^ (n / d)
    else Nat.totient d * t₁ ^ (n ^ 2 / (2 * d))

/-- Closed-form Burnside evaluator for the $n \times n$ square torus under $D_8$. -/
def sqTorusD8Eval (n t1 tR tRR tF tFV tRF tR3F : ℕ) : ℕ :=
  (torusFxptId n n t1 + 2 * torusFxptRot90 n t1 tR tRR + torusFxptRot180 n n t1 tRR +
   torusFxptFlipH n n t1 tF + torusFxptFlipV n n t1 tFV +
   torusFxptFlipDiag n t1 tRF + torusFxptFlipDiag n t1 tR3F) / (n ^ 2 * 8)

/-- Closed-form Burnside evaluator for the $n \times n$ square torus under
$\langle r^2, rf \rangle$. -/
def sqTorusDiagEval (n t1 tRR tRF tR3F : ℕ) : ℕ :=
  (torusFxptId n n t1 + torusFxptRot180 n n t1 tRR +
   torusFxptFlipDiag n t1 tRF + torusFxptFlipDiag n t1 tR3F) / (n ^ 2 * 4)

/-- Closed-form Burnside evaluator for the $n \times n$ square torus under $\langle r \rangle$. -/
def sqTorusRotEval (n t1 tR tRR : ℕ) : ℕ :=
  (torusFxptId n n t1 + 2 * torusFxptRot90 n t1 tR tRR +
   torusFxptRot180 n n t1 tRR) / (n ^ 2 * 4)

/-- Closed-form Burnside evaluator for the $n \times n$ square torus under
$\langle rf \rangle$. -/
def sqTorusRfEval (n t1 tRF : ℕ) : ℕ :=
  (torusFxptId n n t1 + torusFxptFlipDiag n t1 tRF) / (n ^ 2 * 2)

private lemma fxptST_rot90_eq_torusFxptRot90 {n : ℕ} [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    fxptST n T rot90 =
      torusFxptRot90 n (tileFixedCard T (1 : DihedralGroup 4))
        (tileFixedCard T rot90) (tileFixedCard T rot180) := by
  unfold torusFxptRot90
  rcases Nat.even_or_odd n with hn | hn
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]; exact fxptST_rot90_even n hn T
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)]
    exact fxptST_rot90_odd n hn T

/-! ### Square Torus Master Evaluators -/

private lemma sqTorusD8Eval_eq {T : Type*} [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    {S₀ : Subgroup (⊤ : Subgroup (DihedralGroup 4))} {k t1 tR tRR tF tFV tRF tR3F : ℕ}
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T S₀ k)
    (pS : DihedralGroup 4 → Bool)
    (hpS : ∀ x : (⊤ : Subgroup (DihedralGroup 4)), x ∈ S₀ ↔ pS x.1 = true)
    (hchk : torusFixedCheck k (fun _ ↦ true) pS 1 t1 ∧
      torusFixedCheck k (fun _ ↦ true) pS rot90 tR ∧
      torusFixedCheck k (fun _ ↦ true) pS rot180 tRR ∧
      torusFixedCheck k (fun _ ↦ true) pS flipH tF ∧
      torusFixedCheck k (fun _ ↦ true) pS flipV tFV ∧
      torusFixedCheck k (fun _ ↦ true) pS flipDiag tRF ∧
      torusFixedCheck k (fun _ ↦ true) pS flipAntidiag tR3F) (n : ℕ) [NeZero n] :
    Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n ⊤)ᵐᵒᵖ (Tiling n n T)) =
      sqTorusD8Eval n t1 tR tRR tF tFV tRF tR3F := by
  let _ : Fintype (⊤ : Subgroup (DihedralGroup 4)) := Fintype.ofFinite _
  let _ : MulAction (DihedralGroup 4)ᵐᵒᵖ T :=
    MulAction.compHom T (Subgroup.topEquiv (G := DihedralGroup 4)).symm.toMonoidHom.op
  have hburn := sqTorus_orbit_count_mul n ⊤ T
  have hcard : Nat.card (⊤ : Subgroup (DihedralGroup 4)) = 8 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
  have hsum : (∑ g : (⊤ : Subgroup (DihedralGroup 4)), fxptST n T g.1) =
      ∑ g : DihedralGroup 4, fxptST n T g :=
    Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun _ ↦ rfl
  have huniv : (Finset.univ : Finset (DihedralGroup 4)) =
      {1, rot90, rot180, rot270, flipH, flipDiag, flipV, flipAntidiag} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact dihedral4_cases g
  have h1mem : (1 : DihedralGroup 4) ∉ ({rot90, rot180, rot270, flipH, flipDiag, flipV,
      flipAntidiag} : Finset (DihedralGroup 4)) := by rw [DihedralGroup.one_def]; decide
  have hsum8 : (∑ g : DihedralGroup 4, fxptST n T g) =
      fxptST n T 1 + 2 * fxptST n T rot90 + fxptST n T rot180 + fxptST n T flipH +
        fxptST n T flipV + fxptST n T flipDiag + fxptST n T flipAntidiag := by
    rw [huniv, Finset.sum_insert h1mem, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      ← fxptST_rot90_eq_rot270]; ring
  have htf : ∀ (g : DihedralGroup 4) (v : ℕ), torusFixedCheck k (fun _ ↦ true) pS g v →
      tileFixedCard T g = v := fun g v hv ↦
    torus_tileFixedCard_eq_of_check S₀ k hT (fun _ ↦ true) pS (fun _ ↦ by simp) hpS
      ⟨g, trivial⟩ v hv
  have ht1 : tileFixedCard T (1 : DihedralGroup 4) = t1 := htf 1 t1 hchk.1
  have ht1r : tileFixedCard T (1 : rectDihedral) = t1 := ht1
  have e1 : fxptST n T 1 = torusFxptId n n t1 := by
    rw [show (1 : DihedralGroup 4) = (1 : rectDihedral).1 from rfl, fxptST_eq_fxptRT, fxptRT_one,
      ht1r]; rfl
  have err : fxptST n T rot180 = torusFxptRot180 n n t1 tRR := by
    rw [show rot180 = rectRot180.1 from rfl, fxptST_eq_fxptRT, fxptRT_rot180_eq_torusFxptRot180,
      ht1r]
    exact congrArg (torusFxptRot180 n n t1) (htf rot180 tRR hchk.2.2.1)
  have efh : fxptST n T flipH = torusFxptFlipH n n t1 tF := by
    rw [show flipH = rectFlipH.1 from rfl, fxptST_eq_fxptRT, fxptRT_flipH_eq_torusFxptFlipH, ht1r]
    exact congrArg (torusFxptFlipH n n t1) (htf flipH tF hchk.2.2.2.1)
  have efv : fxptST n T flipV = torusFxptFlipV n n t1 tFV := by
    rw [show flipV = rectFlipV.1 from rfl, fxptST_eq_fxptRT, fxptRT_flipV_eq_torusFxptFlipV, ht1r]
    exact congrArg (torusFxptFlipV n n t1) (htf flipV tFV hchk.2.2.2.2.1)
  have er90 : fxptST n T rot90 = torusFxptRot90 n t1 tR tRR := by
    rw [fxptST_rot90_eq_torusFxptRot90, ht1, htf rot90 tR hchk.2.1, htf rot180 tRR hchk.2.2.1]
  have erf : fxptST n T flipDiag = torusFxptFlipDiag n t1 tRF := by
    rw [fxptST_flipDiag, ht1, htf flipDiag tRF hchk.2.2.2.2.2.1]; rfl
  have er3f : fxptST n T flipAntidiag = torusFxptFlipDiag n t1 tR3F := by
    rw [fxptST_flipAntidiag, ht1, htf flipAntidiag tR3F hchk.2.2.2.2.2.2]; rfl
  rw [hcard, hsum, hsum8, e1, er90, err, efh, efv, erf, er3f] at hburn
  exact Nat.eq_div_of_mul_eq_left (Nat.mul_pos (pow_pos (NeZero.pos n) 2) (by decide)).ne' hburn

private lemma sq_sum_fixedBy_eq_fxptRT {n : ℕ} [NeZero n] {R : Subgroup (DihedralGroup 4)}
    {T : Type*} [Finite T] [MulAction Rᵐᵒᵖ T] (φ : rectDihedral →* R) (g : R)
    (hg : g.1 ∈ rectDihedral) (hφ : φ ⟨g.1, hg⟩ = g) :
    (∑ ab : Cell n n, Nat.card (MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (SemidirectProduct.mk (Multiplicative.ofAdd ab) g : SqTorusGroup n R)))) =
      if ⟨g.1, hg⟩ = (1 : rectDihedral) then
        torusFxptId n n (tileFixedCard T (1 : R))
      else if ⟨g.1, hg⟩ = rectRot180 then
        torusFxptRot180 n n (tileFixedCard T (1 : R)) (tileFixedCard T g)
      else if ⟨g.1, hg⟩ = rectFlipH then
        torusFxptFlipH n n (tileFixedCard T (1 : R)) (tileFixedCard T g)
      else
        torusFxptFlipV n n (tileFixedCard T (1 : R)) (tileFixedCard T g) :=
  torus_sum_fixedBy_eq_fxptRT φ g hg hφ fun ab c ↦ by
    change sqCellAct g.1 (torusShift ab c) = rectCellAct ⟨g.1, hg⟩ (torusShift ab c)
    exact (rectCellAct_eq_sqCellAct ⟨g.1, hg⟩ _).symm

private lemma sq_sum_fixedBy_one_eq {n : ℕ} [NeZero n] {R : Subgroup (DihedralGroup 4)}
    {T : Type*} [Finite T] [MulAction Rᵐᵒᵖ T] (φ : rectDihedral →* R) :
    (∑ ab : Cell n n, Nat.card (MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (SemidirectProduct.mk (Multiplicative.ofAdd ab) (1 : R) :
        SqTorusGroup n R)))) = torusFxptId n n (tileFixedCard T (1 : R)) := by
  rw [sq_sum_fixedBy_eq_fxptRT φ 1 (Subgroup.one_mem _) (map_one φ),
    ite_eq_left_iff.mpr fun hc ↦ absurd (Subtype.ext (Subgroup.coe_one R)) hc]

private lemma sq_sum_fixedBy_rot180_eq {n : ℕ} [NeZero n] {R : Subgroup (DihedralGroup 4)}
    {T : Type*} [Finite T] [MulAction Rᵐᵒᵖ T] (φ : rectDihedral →* R) (g : R)
    (hg : g.1 = rot180) (hφ : φ rectRot180 = g) :
    (∑ ab : Cell n n, Nat.card (MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (SemidirectProduct.mk (Multiplicative.ofAdd ab) g :
        SqTorusGroup n R)))) =
      torusFxptRot180 n n (tileFixedCard T (1 : R)) (tileFixedCard T g) := by
  have hmem : g.1 ∈ rectDihedral := hg ▸ rot180_mem_rectDihedral
  have hge : (⟨g.1, hmem⟩ : rectDihedral) = rectRot180 := Subtype.ext hg
  have hne1 : rectRot180 ≠ (1 : rectDihedral) := by
    intro h; have hv := congrArg Subtype.val h
    rw [Subgroup.coe_one, DihedralGroup.one_def] at hv; exact absurd hv (by decide)
  rw [sq_sum_fixedBy_eq_fxptRT φ g hmem (by rwa [hge]), hge,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc hne1,
    ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]

private lemma sq_sum_fixedBy_eq_fxptST {n : ℕ} [NeZero n] {R : Subgroup (DihedralGroup 4)}
    {T : Type*} [MulAction Rᵐᵒᵖ T] (φ : DihedralGroup 4 →* R) (g : R) (hφ : φ g.1 = g) :
    (∑ ab : Cell n n, Nat.card (MulAction.fixedBy (Tiling n n T)
      (MulOpposite.op (SemidirectProduct.mk (Multiplicative.ofAdd ab) g : SqTorusGroup n R)))) =
      @fxptST n _ T (MulAction.compHom T φ.op) g.1 := by
  rw [@fxptST_def n _ T (MulAction.compHom T φ.op)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  refine congrArg (fun S : Set (Tiling n n T) ↦ Nat.card S) (Set.ext fun F ↦ ?_)
  rw [mem_fixedBy_tiling_iff SemidirectProduct.rightHom
      (SemidirectProduct.mk (Multiplicative.ofAdd ab) g : SqTorusGroup n R) F,
    @mem_fixedBy_tiling_iff n n (SqTorusGroup n ⊤) (⊤ : Subgroup (DihedralGroup 4)) T _ _ _
      (@instSubgroupOpMulAction (DihedralGroup 4) T _ (MulAction.compHom T φ.op) ⊤)
      SemidirectProduct.rightHom (sqTorusElem (R := ⊤) ab ⟨g.1, trivial⟩) F]
  refine forall_congr' fun c ↦ ?_
  change (F (sqCellAct g.1 (torusShift ab c)) = MulOpposite.op g • F c) ↔
    (F (sqCellAct g.1 (torusShift ab c)) = MulOpposite.op (φ g.1) • F c)
  rw [hφ]

private lemma sqTorusDiagEval_eq {T : Type*} [Finite T] [MulAction diagDihedralᵐᵒᵖ T]
    {S₀ : Subgroup diagDihedral} {k t1 tRR tRF tR3F : ℕ}
    (hT : IsSingleOrbitType diagDihedral T S₀ k)
    (pS : DihedralGroup 4 → Bool) (hpS : ∀ x : diagDihedral, x ∈ S₀ ↔ pS x.1 = true)
    (hchk : torusFixedCheck k isDiagDihedralElem pS 1 t1 ∧
      torusFixedCheck k isDiagDihedralElem pS rot180 tRR ∧
      torusFixedCheck k isDiagDihedralElem pS flipDiag tRF ∧
      torusFixedCheck k isDiagDihedralElem pS flipAntidiag tR3F) (n : ℕ) [NeZero n] :
    Nat.card (MulAction.orbitRel.Quotient
      (SqTorusGroup n diagDihedral)ᵐᵒᵖ (Tiling n n T)) =
      sqTorusDiagEval n t1 tRR tRF tR3F := by
  let _ : Fintype diagDihedral := Fintype.ofFinite _
  let rr₀ : diagDihedral := diagRot180
  let rf₀ : diagDihedral := diagFlipDiag
  let r3f₀ : diagDihedral := diagFlipAntidiag
  have hdiv := torus_semidirect_orbit_card_eq_div (n := n) (m := n) (kR := 4)
    ((sqTorusAutHom n).comp diagDihedral.subtype) T
    (by rw [torus_card_subgroup_eq_filter mem_diagDihedral_bool]; decide) (by decide)
    (s := torusFxptId n n t1 + torusFxptRot180 n n t1 tRR +
      torusFxptFlipDiag n t1 tRF + torusFxptFlipDiag n t1 tR3F) ?_
  · simpa [sqTorusDiagEval, sq] using hdiv
  have huniv : (Finset.univ : Finset diagDihedral) = {1, rr₀, rf₀, r3f₀} := by
    ext ⟨g, hg⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (mem_diagDihedral_iff g).mp hg with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]
  have hne : (1 : diagDihedral) ≠ rr₀ ∧ (1 : diagDihedral) ≠ rf₀ ∧
      (1 : diagDihedral) ≠ r3f₀ ∧ rr₀ ≠ rf₀ ∧ rr₀ ≠ r3f₀ ∧ rf₀ ≠ r3f₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Subtype.val h <;>
      (try simp only [Subgroup.coe_one, DihedralGroup.one_def] at hv) <;>
      exact absurd hv (by decide)
  let φRR := torusRectRetractRR rr₀ (Subtype.ext rot180_sq)
  let φRF := torusReflRetract rf₀ (Subtype.ext flipDiag_sq)
  let φR3F := torusReflRetract r3f₀ (Subtype.ext flipAntidiag_sq)
  have htf1 := torus_tileFixedCard_eq_of_check S₀ k hT isDiagDihedralElem pS mem_diagDihedral_bool
    hpS 1 t1 hchk.1
  have htfrr := torus_tileFixedCard_eq_of_check S₀ k hT isDiagDihedralElem pS mem_diagDihedral_bool
    hpS rr₀ tRR hchk.2.1
  have htfrf := torus_tileFixedCard_eq_of_check S₀ k hT isDiagDihedralElem pS mem_diagDihedral_bool
    hpS rf₀ tRF hchk.2.2.1
  have htfr3f := torus_tileFixedCard_eq_of_check S₀ k hT isDiagDihedralElem pS mem_diagDihedral_bool
    hpS r3f₀ tR3F hchk.2.2.2
  rw [huniv, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.2.2]), Finset.sum_singleton,
    sq_sum_fixedBy_one_eq φRR, sq_sum_fixedBy_rot180_eq φRR rr₀ rfl rfl,
    sq_sum_fixedBy_eq_fxptST φRF rf₀ rfl, sq_sum_fixedBy_eq_fxptST φR3F r3f₀ rfl]
  have erf : @fxptST n _ T (MulAction.compHom T φRF.op) rf₀.1 = torusFxptFlipDiag n t1 tRF := by
    change @fxptST n _ T (MulAction.compHom T φRF.op) flipDiag = _
    rw [@fxptST_flipDiag n _ T _ (MulAction.compHom T φRF.op)]
    have hc1 : @tileFixedCard (DihedralGroup 4) _ T (MulAction.compHom T φRF.op) 1 = t1 := by
      change tileFixedCard T (φRF 1) = t1; rw [map_one, htf1]
    have hcrf : @tileFixedCard (DihedralGroup 4) _ T (MulAction.compHom T φRF.op) flipDiag =
        tRF := htfrf
    rw [hc1, hcrf]; rfl
  have er3f : @fxptST n _ T (MulAction.compHom T φR3F.op) r3f₀.1 =
      torusFxptFlipDiag n t1 tR3F := by
    change @fxptST n _ T (MulAction.compHom T φR3F.op) flipAntidiag = _
    rw [@fxptST_flipAntidiag n _ T _ (MulAction.compHom T φR3F.op)]
    have hc1 : @tileFixedCard (DihedralGroup 4) _ T (MulAction.compHom T φR3F.op) 1 = t1 := by
      change tileFixedCard T (φR3F 1) = t1; rw [map_one, htf1]
    have hcr3f : @tileFixedCard (DihedralGroup 4) _ T (MulAction.compHom T φR3F.op) flipAntidiag =
        tR3F := htfr3f
    rw [hc1, hcr3f]; rfl
  rw [htf1, htfrr, erf, er3f]; ring

private lemma sqTorusRfEval_eq {T : Type*} [Finite T] [MulAction flipDiagSubgroupᵐᵒᵖ T]
    {S₀ : Subgroup flipDiagSubgroup} {k t1 tRF : ℕ}
    (hT : IsSingleOrbitType flipDiagSubgroup T S₀ k)
    (pS : DihedralGroup 4 → Bool) (hpS : ∀ x : flipDiagSubgroup, x ∈ S₀ ↔ pS x.1 = true)
    (hchk : torusFixedCheck k isFlipDiagElem pS 1 t1 ∧
      torusFixedCheck k isFlipDiagElem pS flipDiag tRF) (n : ℕ) [NeZero n] :
    Nat.card (MulAction.orbitRel.Quotient
      (SqTorusGroup n flipDiagSubgroup)ᵐᵒᵖ (Tiling n n T)) = sqTorusRfEval n t1 tRF := by
  let _ : Fintype flipDiagSubgroup := Fintype.ofFinite _
  let rf₀ : flipDiagSubgroup := ⟨flipDiag, Subgroup.mem_zpowers _⟩
  let φ := torusReflRetract rf₀ (Subtype.ext flipDiag_sq)
  have hdiv := torus_semidirect_orbit_card_eq_div (n := n) (m := n) (kR := 2)
    ((sqTorusAutHom n).comp flipDiagSubgroup.subtype) T
    (by rw [torus_card_subgroup_eq_filter mem_flipDiagSubgroup_bool]; decide) (by decide)
    (s := torusFxptId n n t1 + torusFxptFlipDiag n t1 tRF) ?_
  · simpa [sqTorusRfEval, sq] using hdiv
  have huniv : (Finset.univ : Finset flipDiagSubgroup) = {1, rf₀} := by
    ext ⟨g, hg⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (mem_zpowers_inv_iff flipDiag_sq).mp hg with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  have hne : (1 : flipDiagSubgroup) ≠ rf₀ := fun h ↦ by
    have hv : (1 : DihedralGroup 4) = flipDiag := congrArg Subtype.val h
    rw [DihedralGroup.one_def] at hv; exact absurd hv (by decide)
  rw [huniv, Finset.sum_pair hne,
    sq_sum_fixedBy_one_eq (φ.comp rectDihedral.subtype),
    sq_sum_fixedBy_eq_fxptST φ rf₀ rfl]
  have htf1 := torus_tileFixedCard_eq_of_check S₀ k hT isFlipDiagElem pS
    mem_flipDiagSubgroup_bool hpS 1 t1 hchk.1
  have htfrf := torus_tileFixedCard_eq_of_check S₀ k hT isFlipDiagElem pS
    mem_flipDiagSubgroup_bool hpS rf₀ tRF hchk.2
  rw [htf1]
  change torusFxptId n n t1 + @fxptST n _ T (MulAction.compHom T φ.op) flipDiag = _
  rw [@fxptST_flipDiag n _ T _ (MulAction.compHom T φ.op)]
  have hc1 : @tileFixedCard (DihedralGroup 4) _ T (MulAction.compHom T φ.op) 1 = t1 := by
    change tileFixedCard T (φ 1) = t1; rw [map_one, htf1]
  have hcrf : @tileFixedCard (DihedralGroup 4) _ T (MulAction.compHom T φ.op) flipDiag =
      tRF := htfrf
  rw [hc1, hcrf]; rfl

private lemma sqTorusRotEval_eq {T : Type*} [Finite T] [MulAction rot90Subgroupᵐᵒᵖ T]
    {S₀ : Subgroup rot90Subgroup} (S₁ : Subgroup (DihedralGroup 4)) {k t1 tR tRR : ℕ}
    (hT : IsSingleOrbitType rot90Subgroup T S₀ k)
    (pS₁ : DihedralGroup 4 → Bool) (hpS₁ : ∀ x, x ∈ S₁ ↔ pS₁ x = true)
    (hcov : ∀ g : DihedralGroup 4, ∃ u : rot90Subgroup, g * u.1⁻¹ ∈ S₁)
    (hinter : ∀ u : rot90Subgroup, u ∈ S₀ ↔ u.1 ∈ S₁)
    (hchk : torusFixedCheck k (fun _ ↦ true) pS₁ 1 t1 ∧
      torusFixedCheck k (fun _ ↦ true) pS₁ rot90 tR ∧
      torusFixedCheck k (fun _ ↦ true) pS₁ rot180 tRR)
    (n : ℕ) [NeZero n] :
    Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n rot90Subgroup)ᵐᵒᵖ (Tiling n n T)) =
      sqTorusRotEval n t1 tR tRR := by
  classical
  let T₀ := CanonicalOrbitTile (DihedralGroup 4) S₁ k
  let q1 : (DihedralGroup 4)ᵐᵒᵖ ⧸ S₁.op := QuotientGroup.mk 1
  let base (i : Fin k) : CanonicalOrbitTile (DihedralGroup 4) S₁ k := (i, q1)
  let eOrb : MulAction.orbitRel.Quotient rot90Subgroupᵐᵒᵖ T₀ ≃ Fin k :=
    { toFun := Quotient.lift Prod.fst fun _ _ ⟨r, hr⟩ ↦ by rw [← hr]; rfl
      invFun := fun i ↦ Quotient.mk'' (base i)
      left_inv := fun q ↦ Quotient.inductionOn' q fun p ↦ by
        rcases p with ⟨i, x⟩
        refine Quotient.inductionOn' x fun r ↦ ?_
        rcases hcov r.unop with ⟨u, hu⟩
        refine Quotient.sound ⟨MulOpposite.op u⁻¹, Prod.ext rfl ?_⟩
        change (QuotientGroup.mk (MulOpposite.op u.1⁻¹ * r) : (DihedralGroup 4)ᵐᵒᵖ ⧸ S₁.op) =
          QuotientGroup.mk 1
        rw [← MulOpposite.op_unop r, ← MulOpposite.op_mul, QuotientGroup.eq, mul_one,
          ← MulOpposite.op_inv, Subgroup.mem_op]; exact S₁.inv_mem hu
      right_inv := fun _ ↦ rfl }
  have hstab : ∀ i : Fin k, rightStabilizer rot90Subgroup (base i) = S₀ := fun i ↦ by
    ext u; rw [mem_rightStabilizer_iff, hinter u]
    refine ⟨fun h ↦ ?_, fun hu ↦ Prod.ext rfl ?_⟩
    · have h2 : (QuotientGroup.mk (MulOpposite.op u.1 * 1) : (DihedralGroup 4)ᵐᵒᵖ ⧸ S₁.op) =
          QuotientGroup.mk 1 := congrArg Prod.snd h
      rw [mul_one, QuotientGroup.eq, mul_one, ← MulOpposite.op_inv, Subgroup.mem_op] at h2
      simpa using S₁.inv_mem h2
    · change (QuotientGroup.mk (MulOpposite.op u.1 * 1) : (DihedralGroup 4)ᵐᵒᵖ ⧸ S₁.op) =
        QuotientGroup.mk 1
      rw [mul_one, QuotientGroup.eq, mul_one, ← MulOpposite.op_inv, Subgroup.mem_op]
      exact S₁.inv_mem hu
  have hT₀ : IsSingleOrbitType rot90Subgroup T₀ S₀ k :=
    isSingleOrbitType_of_orbitEquiv eOrb fun ω ↦ by
      rw [(eOrb.symm_apply_apply ω).symm]; exact (orbitStabClass_mk _).trans (by rw [hstab])
  rw [(tiling_orbit_count_depends_only_on_orbitCountByStab (n := n) (m := n)
    (G := SqTorusGroup n rot90Subgroup) (R := rot90Subgroup) (T := T) (T' := T₀)
    SemidirectProduct.rightHom (orbitCountByStab_eq_of_isSingleOrbitType hT hT₀)).2]
  let _ : Fintype rot90Subgroup := Fintype.ofFinite _
  have hburn := sqTorus_orbit_count_mul n rot90Subgroup T₀
  have hcard : Nat.card rot90Subgroup = 4 := by
    rw [torus_card_subgroup_eq_filter mem_rot90Subgroup_bool]; decide
  let r1 : rot90Subgroup := ⟨rot90, (mem_rot90Subgroup_bool _).mpr rfl⟩
  let r2 : rot90Subgroup := ⟨rot180, (mem_rot90Subgroup_bool _).mpr rfl⟩
  let r3 : rot90Subgroup := ⟨rot270, (mem_rot90Subgroup_bool _).mpr rfl⟩
  have huniv : (Finset.univ : Finset rot90Subgroup) = {1, r1, r2, r3} := by
    ext ⟨g, hg⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have ht := (mem_rot90Subgroup_bool g).mp hg
    have hc : g = 1 ∨ g = rot90 ∨ g = rot180 ∨ g = rot270 := by
      clear hg; rw [DihedralGroup.one_def]; revert g ht; decide
    rcases hc with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]
  have hne : (1 : rot90Subgroup) ≠ r1 ∧ (1 : rot90Subgroup) ≠ r2 ∧
      (1 : rot90Subgroup) ≠ r3 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Subtype.val h <;>
      (try simp only [Subgroup.coe_one, DihedralGroup.one_def] at hv) <;>
      exact absurd hv (by decide)
  have htf : ∀ (g : DihedralGroup 4) (v : ℕ), torusFixedCheck k (fun _ ↦ true) pS₁ g v →
      tileFixedCard (R := DihedralGroup 4) T₀ g = v := fun g v hv ↦ by
    have hmul := card_fixedBy_canonicalOrbitTile_mul S₁ k g
    have hS : Nat.card S₁ = (Finset.univ.filter fun a : DihedralGroup 4 ↦ pS₁ a = true).card :=
      torus_card_subgroup_eq_filter hpS₁
    have hN : Nat.card {a : DihedralGroup 4 // a * g * a⁻¹ ∈ S₁} =
        (Finset.univ.filter fun a : DihedralGroup 4 ↦ pS₁ (a * g * a⁻¹) = true).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
        (Finset.univ.filter fun a : DihedralGroup 4 ↦ pS₁ (a * g * a⁻¹) = true)
        (fun a ↦ by simp [hpS₁])]
    have hpos : 0 < Nat.card S₁ := Nat.card_pos
    rw [hS, hN] at hmul; rw [hS] at hpos
    exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans (by simpa [torusFixedCheck_def] using hv))
  rw [hcard, huniv, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.2.2]), Finset.sum_singleton] at hburn
  have hsum4 : fxptST n T₀ (1 : rot90Subgroup).1 + (fxptST n T₀ r1.1 +
      (fxptST n T₀ r2.1 + fxptST n T₀ r3.1)) =
      torusFxptId n n t1 + 2 * torusFxptRot90 n t1 tR tRR +
        torusFxptRot180 n n t1 tRR := by
    change fxptST n T₀ 1 + (fxptST n T₀ rot90 + (fxptST n T₀ rot180 + fxptST n T₀ rot270)) = _
    rw [← fxptST_rot90_eq_rot270, fxptST_rot90_eq_torusFxptRot90,
      show fxptST n T₀ 1 = torusFxptId n n (tileFixedCard (R := DihedralGroup 4) T₀ 1) by
        rw [show (1 : DihedralGroup 4) = (1 : rectDihedral).1 from rfl, fxptST_eq_fxptRT,
          fxptRT_one]; rfl,
      show fxptST n T₀ rot180 = torusFxptRot180 n n
          (tileFixedCard (R := DihedralGroup 4) T₀ 1)
          (tileFixedCard (R := DihedralGroup 4) T₀ rot180) by
        rw [show rot180 = rectRot180.1 from rfl, fxptST_eq_fxptRT,
          fxptRT_rot180_eq_torusFxptRot180]; rfl,
      htf 1 t1 hchk.1, htf rot90 tR hchk.2.1, htf rot180 tRR hchk.2.2]; ring
  rw [hsum4] at hburn
  exact Nat.eq_div_of_mul_eq_left (Nat.mul_pos (pow_pos (NeZero.pos n) 2) (by decide)).ne' hburn

/-! ### Square Torus Orbit-Count Sequences and Illustration Counts -/

/-- Count of $n \times n$ square-torus tilings up to $D_8 = \langle r, f \rangle$ for any tile set
$T$ consisting of two $D_8$-fixed orbits ($\mathcal{O}^{D_8}_{D_8}(T) = 2$), together with the
initial sequence values for $1 \le n \le 8$. -/
theorem prop_nXnTorus_r_f_r_f (T : Type*) [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T ⊤ 2) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n ⊤)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusD8Eval n 2 2 2 2 2 2 2) ∧
    List.ofFn (fun i : Fin 8 ↦ sqTorusD8Eval (i.1 + 1) 2 2 2 2 2 2 2) =
      [2, 6, 26, 805, 172112, 239123150, 1436120190288, 36028817512382026] :=
  ⟨fun n _ ↦ sqTorusD8Eval_eq hT (fun _ ↦ true) (fun _ ↦ by simp)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $D_8 = \langle r, f \rangle$ for any tile set
$T$ consisting of a single orbit with stabilizer $\langle r^2, f \rangle$
($\mathcal{O}^{D_8}_{\langle r^2, f \rangle}(T) = 1$), together with the initial sequence values
for $1 \le n \le 8$. -/
theorem prop_nXnTorus_r_f_rr_f (T : Type*) [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T
      (torusSubIn ⊤ rectDihedral) 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n ⊤)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusD8Eval n 2 0 2 2 2 0 0) ∧
    List.ofFn (fun i : Fin 8 ↦ sqTorusD8Eval (i.1 + 1) 2 0 2 2 2 0 0) =
      [1, 4, 18, 733, 170440, 239035502, 1436110601256, 36028815364865610] :=
  ⟨fun n _ ↦ sqTorusD8Eval_eq hT isRectDihedralElem (fun _ ↦ Iff.rfl)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $D_8 = \langle r, f \rangle$ for any tile set
$T$ consisting of a single orbit with stabilizer $\langle r^2, rf \rangle$
($\mathcal{O}^{D_8}_{\langle r^2, rf \rangle}(T) = 1$), together with the initial sequence values
for $1 \le n \le 8$. -/
theorem prop_nXnTorus_r_f_rr_rf (T : Type*) [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T
      (torusSubIn ⊤ diagDihedral) 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n ⊤)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusD8Eval n 2 0 2 0 0 2 2) ∧
    List.ofFn (fun i : Fin 8 ↦ sqTorusD8Eval (i.1 + 1) 2 0 2 0 0 2 2) =
      [1, 4, 18, 669, 170440, 238773358, 1436110601256, 36028800332480074] :=
  ⟨fun n _ ↦ sqTorusD8Eval_eq hT isDiagDihedralElem (fun ⟨g, _⟩ ↦ mem_diagDihedral_bool g)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $D_8 = \langle r, f \rangle$ for any tile set
$T$ consisting of a single orbit with stabilizer $\langle r \rangle$
($\mathcal{O}^{D_8}_{\langle r \rangle}(T) = 1$), together with the initial sequence values for
$1 \le n \le 8$. -/
theorem prop_nXnTorus_r_f_r (T : Type*) [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T
      (torusSubIn ⊤ rot90Subgroup) 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n ⊤)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusD8Eval n 2 2 2 0 0 0 0) ∧
    List.ofFn (fun i : Fin 8 ↦ sqTorusD8Eval (i.1 + 1) 2 2 2 0 0 0 0) =
      [1, 4, 14, 613, 168832, 238686222, 1436101016320, 36028798185029194] :=
  ⟨fun n _ ↦ sqTorusD8Eval_eq hT isRotElem (fun ⟨g, _⟩ ↦ mem_rot90Subgroup_bool g)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $D_8 = \langle r, f \rangle$ for any tile set
$T$ consisting of a single orbit with horizontal-reflection stabilizer $\langle f \rangle$
($\mathcal{O}^{D_8}_{\langle f \rangle}(T) = 1$), together with the initial sequence values for
$1 \le n \le 6$. -/
theorem prop_nXnTorus_r_f_f (T : Type*) [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T
      (torusSubIn ⊤ flipHSubgroup) 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n ⊤)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusD8Eval n 4 0 0 2 2 0 0) ∧
    List.ofFn (fun i : Fin 6 ↦ sqTorusD8Eval (i.1 + 1) 4 0 0 2 2 0 0) =
      [1, 16, 3692, 33570410, 5629501212064, 16397105856182791856] :=
  ⟨fun n _ ↦ sqTorusD8Eval_eq hT isFlipHElem (fun ⟨g, _⟩ ↦ mem_flipHSubgroup_bool g)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $D_8 = \langle r, f \rangle$ for any tile set
$T$ consisting of a single orbit with conjugate vertical-reflection stabilizer
$\langle r^2 f \rangle$, together with the initial sequence values for $1 \le n \le 6$. -/
theorem prop_nXnTorus_r_f_rrf (T : Type*) [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T
      (torusSubIn ⊤ flipVSubgroup) 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n ⊤)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusD8Eval n 4 0 0 2 2 0 0) ∧
    List.ofFn (fun i : Fin 6 ↦ sqTorusD8Eval (i.1 + 1) 4 0 0 2 2 0 0) =
      [1, 16, 3692, 33570410, 5629501212064, 16397105856182791856] :=
  ⟨fun n _ ↦ sqTorusD8Eval_eq hT isFlipVElem (fun ⟨g, _⟩ ↦ mem_flipVSubgroup_bool g)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $D_8 = \langle r, f \rangle$ for any tile set
$T$ consisting of a single orbit with antidiagonal-reflection stabilizer $\langle rf \rangle$
($\mathcal{O}^{D_8}_{\langle rf \rangle}(T) = 1$), together with the initial sequence values for
$1 \le n \le 6$. -/
theorem prop_nXnTorus_r_f_rf (T : Type*) [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T
      (torusSubIn ⊤ flipDiagSubgroup) 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n ⊤)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusD8Eval n 4 0 0 0 0 2 2) ∧
    List.ofFn (fun i : Fin 6 ↦ sqTorusD8Eval (i.1 + 1) 4 0 0 0 0 2 2) =
      [1, 17, 3692, 33572458, 5629501212064, 16397105857614447792] :=
  ⟨fun n _ ↦ sqTorusD8Eval_eq hT isFlipDiagElem
    (fun ⟨g, _⟩ ↦ mem_flipDiagSubgroup_bool g)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $D_8 = \langle r, f \rangle$ for any tile set
$T$ consisting of a single orbit with conjugate main-diagonal-reflection stabilizer
$\langle r^3 f \rangle$, together with the initial sequence values for $1 \le n \le 6$. -/
theorem prop_nXnTorus_r_f_r3f (T : Type*) [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T
      (torusSubIn ⊤ flipAntidiagSubgroup) 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n ⊤)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusD8Eval n 4 0 0 0 0 2 2) ∧
    List.ofFn (fun i : Fin 6 ↦ sqTorusD8Eval (i.1 + 1) 4 0 0 0 0 2 2) =
      [1, 17, 3692, 33572458, 5629501212064, 16397105857614447792] :=
  ⟨fun n _ ↦ sqTorusD8Eval_eq hT isFlipAntidiagElem
    (fun ⟨g, _⟩ ↦ mem_flipAntidiagSubgroup_bool g)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- There are $17$ distinct tilings of the $2 \times 2$ square torus up to
$(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}) \rtimes D_8$ by the four rotations of a
diagonally symmetric Truchet tile ($\mathcal{O}^{D_8}_{\langle rf \rangle}(T) = 1$). -/
theorem truchet_2x2_torus_count (T : Type*) [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T
      (torusSubIn ⊤ flipDiagSubgroup) 1) :
    Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup 2 ⊤)ᵐᵒᵖ (Tiling 2 2 T)) = 17 := by
  rw [(prop_nXnTorus_r_f_rf T hT).1 2]; decide

/-- Concrete evaluation on `TruchetTile`: there are $17$ distinct $2 \times 2$ square-torus
tilings by `TruchetTile` up to `SqTorusGroup 2 ⊤`. -/
theorem truchet_2x2_torus_truchetTile :
    let _ : MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ TruchetTile :=
      MulAction.compHom TruchetTile (⊤ : Subgroup (DihedralGroup 4)).subtype.op
    let _ : MulAction (SqTorusGroup 2 ⊤)ᵐᵒᵖ (Tiling 2 2 TruchetTile) :=
      mkTilingRightMulAction SemidirectProduct.rightHom
    Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup 2 ⊤)ᵐᵒᵖ (Tiling 2 2 TruchetTile)) =
      17 := by
  let _ : MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ TruchetTile :=
    MulAction.compHom TruchetTile (⊤ : Subgroup (DihedralGroup 4)).subtype.op
  let _ : MulAction (SqTorusGroup 2 ⊤)ᵐᵒᵖ (Tiling 2 2 TruchetTile) :=
    mkTilingRightMulAction SemidirectProduct.rightHom
  refine truchet_2x2_torus_count TruchetTile ?_
  have hstab : rightStabilizer (⊤ : Subgroup (DihedralGroup 4)) TruchetTile.sw =
      torusSubIn ⊤ flipDiagSubgroup := by
    ext ⟨g, _⟩
    change g ∈ rightStabilizer (DihedralGroup 4) TruchetTile.sw ↔ g ∈ Subgroup.zpowers flipDiag
    rw [isSingleOrbitType_truchetTile.1]
  let eOrb : MulAction.orbitRel.Quotient (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ TruchetTile ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ Quotient.mk'' TruchetTile.sw
      left_inv := fun q ↦ Quotient.inductionOn' q fun t ↦ by
        cases t
        · symm
          exact Quotient.sound
            ⟨MulOpposite.op (⟨rot270, trivial⟩ : (⊤ : Subgroup (DihedralGroup 4))), rfl⟩
        · rfl
        · symm
          exact Quotient.sound
            ⟨MulOpposite.op (⟨rot90, trivial⟩ : (⊤ : Subgroup (DihedralGroup 4))), rfl⟩
        · symm
          exact Quotient.sound
            ⟨MulOpposite.op (⟨rot180, trivial⟩ : (⊤ : Subgroup (DihedralGroup 4))), rfl⟩
      right_inv := fun i ↦ Fin.eq_zero i ▸ rfl }
  exact isSingleOrbitType_of_orbitEquiv eOrb fun ω ↦ by
    rw [← eOrb.symm_apply_apply ω, Fin.eq_zero (eOrb ω)]
    exact congrArg toSubgroupConjClass hstab

/-- Count of $n \times n$ square-torus tilings up to $D_8 = \langle r, f \rangle$ for any tile set
$T$ consisting of a single orbit with stabilizer $\langle r^2 \rangle$
($\mathcal{O}^{D_8}_{\langle r^2 \rangle}(T) = 1$), together with the initial sequence values for
$1 \le n \le 6$. -/
theorem prop_nXnTorus_r_f_rr (T : Type*) [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T
      (torusSubIn ⊤ rot180Subgroup) 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n ⊤)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusD8Eval n 4 0 4 0 0 0 0) ∧
    List.ofFn (fun i : Fin 6 ↦ sqTorusD8Eval (i.1 + 1) 4 0 4 0 0 0 0) =
      [1, 23, 3776, 33601130, 5629507922944, 16397105889110874288] :=
  ⟨fun n _ ↦ sqTorusD8Eval_eq hT isRot180Elem (fun ⟨g, _⟩ ↦ mem_rot180Subgroup_bool g)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $D_8 = \langle r, f \rangle$ for any tile set
$T$ consisting of a single free $D_8$-orbit ($\mathcal{O}^{D_8}_{\mathbbm{1}}(T) = 1$), together
with the initial sequence values for $1 \le n \le 5$. -/
theorem prop_nXnTorus_r_f_id (T : Type*) [Finite T]
    [MulAction (⊤ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊤ : Subgroup (DihedralGroup 4)) T ⊥ 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n ⊤)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusD8Eval n 8 0 0 0 0 0 0) ∧
    List.ofFn (fun i : Fin 5 ↦ sqTorusD8Eval (i.1 + 1) 8 0 0 0 0 0 0) =
      [1, 154, 1864192, 2199026796168, 188894659314785812480] :=
  ⟨fun n _ ↦ sqTorusD8Eval_eq hT isOneElem (fun _ ↦ by
    rw [← mem_bot_dihedral_bool, Subgroup.mem_bot, Subgroup.mem_bot, Subtype.ext_iff]; rfl)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $\langle r^2, rf \rangle$ for any tile set
$T$ consisting of two $\langle r^2, rf \rangle$-fixed orbits
($\mathcal{O}^{\langle r^2, rf \rangle}_{\langle r^2, rf \rangle}(T) = 2$), together with the
initial sequence values for $1 \le n \le 8$. -/
theorem prop_nXnTorus_rr_rf_rr_rf (T : Type*) [Finite T] [MulAction diagDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType diagDihedral T ⊤ 2) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient
        (SqTorusGroup n diagDihedral)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusDiagEval n 2 2 2 2) ∧
    List.ofFn (fun i : Fin 8 ↦ sqTorusDiagEval (i.1 + 1) 2 2 2 2) =
      [2, 6, 36, 1282, 340880, 477513804, 2872221202512, 72057600262282324] :=
  ⟨fun n _ ↦ sqTorusDiagEval_eq hT (fun _ ↦ true) (fun _ ↦ by simp)
    ⟨rfl, rfl, rfl, rfl⟩ n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $\langle r^2, rf \rangle$ for any tile set
$T$ consisting of a single orbit with stabilizer $\langle rf \rangle$
($\mathcal{O}^{\langle r^2, rf \rangle}_{\langle rf \rangle}(T) = 1$), together with the initial
sequence values for $1 \le n \le 8$. -/
theorem prop_nXnTorus_rr_rf_rf (T : Type*) [Finite T] [MulAction diagDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType diagDihedral T
      (torusSubIn diagDihedral flipDiagSubgroup) 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient
        (SqTorusGroup n diagDihedral)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusDiagEval n 2 0 2 0) ∧
    List.ofFn (fun i : Fin 8 ↦ sqTorusDiagEval (i.1 + 1) 2 0 2 0) =
      [1, 4, 22, 1154, 337192, 477360876, 2872203226920, 72057597041056852] :=
  ⟨fun n _ ↦ sqTorusDiagEval_eq hT isFlipDiagElem
    (fun ⟨g, _⟩ ↦ mem_flipDiagSubgroup_bool g)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $\langle r^2, rf \rangle$ for any tile set
$T$ consisting of a single orbit with stabilizer $\langle r^2 \rangle$
($\mathcal{O}^{\langle r^2, rf \rangle}_{\langle r^2 \rangle}(T) = 1$), together with the initial
sequence values for $1 \le n \le 8$. -/
theorem prop_nXnTorus_rr_rf_rr (T : Type*) [Finite T] [MulAction diagDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType diagDihedral T
      (torusSubIn diagDihedral rot180Subgroup) 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient
        (SqTorusGroup n diagDihedral)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusDiagEval n 2 2 0 0) ∧
    List.ofFn (fun i : Fin 8 ↦ sqTorusDiagEval (i.1 + 1) 2 2 0 0) =
      [1, 4, 24, 1154, 337600, 477339020, 2872202028544, 72057595967315028] :=
  ⟨fun n _ ↦ sqTorusDiagEval_eq hT isRot180Elem
    (fun ⟨g, _⟩ ↦ mem_rot180Subgroup_bool g)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $\langle r^2, rf \rangle$ for any tile set
$T$ consisting of a single free $\langle r^2, rf \rangle$-orbit
($\mathcal{O}^{\langle r^2, rf \rangle}_{\mathbbm{1}}(T) = 1$), together with the initial sequence
values for $1 \le n \le 6$. -/
theorem prop_nXnTorus_rr_rf_id (T : Type*) [Finite T] [MulAction diagDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType diagDihedral T ⊥ 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient
        (SqTorusGroup n diagDihedral)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusDiagEval n 4 0 0 0) ∧
    List.ofFn (fun i : Fin 6 ↦ sqTorusDiagEval (i.1 + 1) 4 0 0 0) =
      [1, 23, 7296, 67124308, 11258999068672, 32794211700912270688] :=
  ⟨fun n _ ↦ sqTorusDiagEval_eq hT isOneElem (fun _ ↦ by
    rw [← mem_bot_dihedral_bool, Subgroup.mem_bot, Subgroup.mem_bot, Subtype.ext_iff]; rfl)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $\langle r \rangle$ for any tile set $T$
consisting of two $\langle r \rangle$-fixed orbits
($\mathcal{O}^{\langle r \rangle}_{\langle r \rangle}(T) = 2$), together with the initial sequence
values for $1 \le n \le 8$. -/
theorem prop_nXnTorus_r_r (T : Type*) [Finite T] [MulAction rot90Subgroupᵐᵒᵖ T]
    (hT : IsSingleOrbitType rot90Subgroup T ⊤ 2) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient
        (SqTorusGroup n rot90Subgroup)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusRotEval n 2 2 2) ∧
    List.ofFn (fun i : Fin 8 ↦ sqTorusRotEval (i.1 + 1) 2 2 2) =
      [2, 6, 28, 1171, 337664, 477339616, 2872202032640, 72057595967392816] :=
  ⟨fun n _ ↦ sqTorusRotEval_eq ⊤ hT (fun _ ↦ true) (fun _ ↦ by simp) (fun _ ↦ ⟨1, trivial⟩)
    (fun _ ↦ by simp) ⟨rfl, rfl, rfl⟩ n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $\langle r \rangle$ for any tile set $T$
consisting of a single orbit with stabilizer $\langle r^2 \rangle$
($\mathcal{O}^{\langle r \rangle}_{\langle r^2 \rangle}(T) = 1$), together with the initial
sequence values for $1 \le n \le 8$. -/
theorem prop_nXnTorus_r_rr (T : Type*) [Finite T] [MulAction rot90Subgroupᵐᵒᵖ T]
    (hT : IsSingleOrbitType rot90Subgroup T
      (torusSubIn rot90Subgroup rot180Subgroup) 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient
        (SqTorusGroup n rot90Subgroup)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusRotEval n 2 0 2) ∧
    List.ofFn (fun i : Fin 8 ↦ sqTorusRotEval (i.1 + 1) 2 0 2) =
      [1, 4, 24, 1155, 337600, 477339104, 2872202028544, 72057595967327280] :=
  ⟨fun n _ ↦ sqTorusRotEval_eq rectDihedral hT isRectDihedralElem mem_rectDihedral_bool
    (fun g ↦ if hg : isRectDihedralElem g = true then
        ⟨1, by rw [Subgroup.coe_one, inv_one, mul_one]; exact hg⟩
      else ⟨⟨rot90, Subgroup.mem_zpowers _⟩, by
        change isRectDihedralElem (g * rot90⁻¹) = true; revert g hg; decide⟩)
    (fun ⟨g, hg⟩ ↦ by
      change g ∈ rot180Subgroup ↔ g ∈ rectDihedral
      rw [mem_rot180Subgroup_bool, mem_rectDihedral_bool]
      have ht := (mem_rot90Subgroup_bool g).mp hg; clear hg; revert g ht; decide)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $\langle r \rangle$ for any tile set $T$
consisting of a single free $\langle r \rangle$-orbit
($\mathcal{O}^{\langle r \rangle}_{\mathbbm{1}}(T) = 1$), together with the initial sequence
values for $1 \le n \le 6$. -/
theorem prop_nXnTorus_r_id (T : Type*) [Finite T] [MulAction rot90Subgroupᵐᵒᵖ T]
    (hT : IsSingleOrbitType rot90Subgroup T ⊥ 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient
        (SqTorusGroup n rot90Subgroup)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusRotEval n 4 0 0) ∧
    List.ofFn (fun i : Fin 6 ↦ sqTorusRotEval (i.1 + 1) 4 0 0) =
      [1, 23, 7296, 67124336, 11258999068672, 32794211700912314368] :=
  ⟨fun n _ ↦ sqTorusRotEval_eq flipDiagSubgroup hT isFlipDiagElem
    mem_flipDiagSubgroup_bool
    (fun g ↦ match g with
      | .r i => ⟨⟨.r i, (mem_rot90Subgroup_bool _).mpr rfl⟩, by
          rw [mul_inv_cancel]; exact one_mem _⟩
      | .sr i => ⟨⟨.r (i - 3), (mem_rot90Subgroup_bool _).mpr rfl⟩, by
          rw [mem_flipDiagSubgroup_bool]; revert i; decide⟩)
    (fun ⟨g, hg⟩ ↦ by
      change (⟨g, hg⟩ : rot90Subgroup) = 1 ↔ g ∈ flipDiagSubgroup
      rw [Subtype.ext_iff, Subgroup.coe_one, mem_flipDiagSubgroup_bool, DihedralGroup.one_def]
      change g = DihedralGroup.r 0 ↔ isFlipDiagElem g = true
      have ht := (mem_rot90Subgroup_bool g).mp hg; clear hg; revert g ht; decide)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $\langle rf \rangle$ for any tile set $T$
consisting of two $\langle rf \rangle$-fixed orbits
($\mathcal{O}^{\langle rf \rangle}_{\langle rf \rangle}(T) = 2$), together with the initial
sequence values for $1 \le n \le 8$. -/
theorem prop_nXnTorus_rf_rf (T : Type*) [Finite T] [MulAction flipDiagSubgroupᵐᵒᵖ T]
    (hT : IsSingleOrbitType flipDiagSubgroup T ⊤ 2) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient
        (SqTorusGroup n flipDiagSubgroup)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusRfEval n 2 2) ∧
    List.ofFn (fun i : Fin 8 ↦ sqTorusRfEval (i.1 + 1) 2 2) =
      [2, 6, 44, 2209, 674384, 954623404, 5744406453840, 144115192471496836] :=
  ⟨fun n _ ↦ sqTorusRfEval_eq hT (fun _ ↦ true) (fun _ ↦ by simp) ⟨rfl, rfl⟩ n, by decide⟩

/-- Count of $n \times n$ square-torus tilings up to $\langle rf \rangle$ for any tile set $T$
consisting of a single free $\langle rf \rangle$-orbit
($\mathcal{O}^{\langle rf \rangle}_{\mathbbm{1}}(T) = 1$), together with the initial sequence
values for $1 \le n \le 8$. -/
theorem prop_nXnTorus_rf_id (T : Type*) [Finite T] [MulAction flipDiagSubgroupᵐᵒᵖ T]
    (hT : IsSingleOrbitType flipDiagSubgroup T ⊥ 1) :
    (∀ n : ℕ, [NeZero n] →
      Nat.card (MulAction.orbitRel.Quotient
        (SqTorusGroup n flipDiagSubgroup)ᵐᵒᵖ (Tiling n n T)) =
        sqTorusRfEval n 2 0) ∧
    List.ofFn (fun i : Fin 8 ↦ sqTorusRfEval (i.1 + 1) 2 0) =
      [1, 4, 32, 2081, 671104, 954448620, 5744387279872, 144115188176529540] :=
  ⟨fun n _ ↦ sqTorusRfEval_eq hT isOneElem (fun _ ↦ by
    rw [← mem_bot_dihedral_bool, Subgroup.mem_bot, Subgroup.mem_bot, Subtype.ext_iff]; rfl)
    (by simp only [torusFixedCheck_def, DihedralGroup.one_def]; decide) n, by decide⟩

/-- Exact orbit counts for all seventeen small square-torus tiling configurations on $2 \times 2$
and $3 \times 3$ tori across $D_8$, $\langle r^2, rf \rangle$, $\langle r \rangle$, and
$\langle rf \rangle$ for single-orbit-type canonical tile sets. -/
theorem illustrations_B_5_counts :
    let sc (n : ℕ) (R : Subgroup (DihedralGroup 4)) (S₀ : Subgroup R) (k : ℕ) :=
      Nat.card (MulAction.orbitRel.Quotient (SqTorusGroup n R)ᵐᵒᵖ
        (Tiling n n (CanonicalOrbitTile R S₀ k)))
    sc 3 ⊤ ⊤ 2 = 26 ∧ sc 3 ⊤ (torusSubIn ⊤ rectDihedral) 1 = 18 ∧
    sc 3 ⊤ (torusSubIn ⊤ diagDihedral) 1 = 18 ∧
    sc 2 ⊤ (torusSubIn ⊤ rot90Subgroup) 1 = 4 ∧
    sc 2 ⊤ (torusSubIn ⊤ flipHSubgroup) 1 = 16 ∧
    sc 2 ⊤ (torusSubIn ⊤ flipDiagSubgroup) 1 = 17 ∧
    sc 2 ⊤ (torusSubIn ⊤ rot180Subgroup) 1 = 23 ∧ sc 2 ⊤ ⊥ 1 = 154 ∧
    sc 3 diagDihedral ⊤ 2 = 36 ∧
    sc 3 diagDihedral (torusSubIn diagDihedral flipDiagSubgroup) 1 = 22 ∧
    sc 3 diagDihedral (torusSubIn diagDihedral rot180Subgroup) 1 = 24 ∧
    sc 2 diagDihedral ⊥ 1 = 23 ∧ sc 3 rot90Subgroup ⊤ 2 = 28 ∧
    sc 3 rot90Subgroup (torusSubIn rot90Subgroup rot180Subgroup) 1 = 24 ∧
    sc 2 rot90Subgroup ⊥ 1 = 23 ∧ sc 3 flipDiagSubgroup ⊤ 2 = 44 ∧
    sc 3 flipDiagSubgroup ⊥ 1 = 32 := by
  dsimp only
  let w := isSingleOrbitType_canonicalOrbitTile
  exact ⟨((prop_nXnTorus_r_f_r_f _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnTorus_r_f_rr_f _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnTorus_r_f_rr_rf _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnTorus_r_f_r _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnTorus_r_f_f _ (w _ _ _)).1 2).trans (by decide),
    truchet_2x2_torus_count _ (w _ _ _),
    ((prop_nXnTorus_r_f_rr _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnTorus_r_f_id _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnTorus_rr_rf_rr_rf _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnTorus_rr_rf_rf _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnTorus_rr_rf_rr _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnTorus_rr_rf_id _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnTorus_r_r _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnTorus_r_rr _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnTorus_r_id _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnTorus_rf_rf _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnTorus_rf_id _ (w _ _ _)).1 3).trans (by decide)⟩

end Papers.arxiv_2311_13072
