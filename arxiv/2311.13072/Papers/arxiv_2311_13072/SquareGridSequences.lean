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

public import Papers.arxiv_2311_13072.CountingStrategy
public import Papers.arxiv_2311_13072.Grid
public import Papers.arxiv_2311_13072.OrbitClassification
public import Papers.arxiv_2311_13072.RectGridSequences

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Square Grid Tiling Sequences, Truchet Benchmarks, and Illustrations

Formalizes under standard Lean axioms the Truchet tile action and $2 \times 2$ benchmark counts,
subgroup-conjugacy representatives and fixed-tile decompositions on $D_8$ and
$\langle r^2, rf \rangle$, and all seventeen $n \times n$ square grid tiling sequences, the all-$n$
sequence coincidence, and small-grid illustration counts of Kagey and Keehn (`arXiv:2311.13072v1`).

## Main declarations

* `TruchetTile`, `truchetAct`, `isSingleOrbitType_truchetTile`: the four-element Truchet tile set
  with its right $D_8$-action and single-orbit-type classification (stabilizer
  $\langle rf \rangle$).
* `truchet_2x2_fixed_count`, `truchet_2x2_rot_count`, `truchet_2x2_dihedral_count`: the $2 \times 2$
  Truchet tiling counts $256$, $70$, and $43$.
* `isDiagDihedralElem`, `diagDihedral`, `mem_diagDihedral_iff`, `diagDihedral_eq_closure`,
  `diagRot180`, `diagFlipDiag`, `diagFlipAntidiag`, `rot90SubRot180`: the diagonal/antidiagonal
  dihedral subgroup $\langle r^2, rf \rangle \le D_8$ and subgroup generators.
* `d8SubgroupReps`, `tileFixedCard_dihedral4_eq`, `counterexample_nXnGrid_tf_coeff`,
  `tileFixedCard_diagDihedral_eq`, `counterexample_nXnGrid_diagDihedral_tid_missing_free_orbit`:
  conjugacy representatives of $D_8$, sharp fixed-tile linear decompositions, and counterexamples.
* `sqD8Eval`, `sqDiagEval`, `sqRot90Eval`, `sqFlipDiagEval`: closed-form Burnside evaluators for
  $n \times n$ square grids modulo $D_8$, $\langle r^2, rf \rangle$, $\langle r \rangle$, and
  $\langle rf \rangle$.
* `prop_nXnGrid_r_f_r_f` through `prop_nXnGrid_rf_id` (including conjugate/dual stabilizer
  companions `prop_nXnGrid_r_f_rrf`, `prop_nXnGrid_r_f_r3f`, and `prop_nXnGrid_rr_rf_r3f`),
  `sqGrid_r_f_f_eq_r_f_rr`, and `illustrations_B_2_counts`: all seventeen $n \times n$ square grid
  enumerations, parenthetical reflection companions, the all-$n$ sequence equality, and small-grid
  illustration counts.

## Source correspondence

* `main.tex:169-178` (Introduction $2 \times 2$ Truchet benchmarks): `256` fixed tilings ↔
  `truchet_2x2_fixed_count`; `70` rotational orbits ↔ `truchet_2x2_rot_count`; `43` dihedral
  orbits ↔ `truchet_2x2_dihedral_count`.
* `Subsections/Tables/nXnGrid.tex` (Appendix A.2, Table 6 `\label{tabl:nXnGridIndex}`, Eqs. 37–44,
  Propositions A.2.1.1–A.2.4.2):
  - Appendix A.2.1 Eqs. 37–40 (`nXnGrid.tex:25-36`) ↔ `tileFixedCard_dihedral4_eq`,
    `counterexample_nXnGrid_tf_coeff`; `\label{seq:nXnGrid_r_f__r_f}` (A054247) ↔
    `prop_nXnGrid_r_f_r_f`; `\label{seq:nXnGrid_r_f__rr_f}` (A367522) ↔ `prop_nXnGrid_r_f_rr_f`;
    `\label{seq:nXnGrid_r_f__rr_rf}` (A295229) ↔ `prop_nXnGrid_r_f_rr_rf`;
    `\label{seq:nXnGrid_r_f__r}` (A367523) ↔ `prop_nXnGrid_r_f_r`; `\label{seq:nXnGrid_r_f__f}`
    (A367524, including parenthetical $\langle r^2 f \rangle$) ↔ `prop_nXnGrid_r_f_f`,
    `prop_nXnGrid_r_f_rrf`; `\label{seq:nXnGrid_r_f__rf}` (A302484, including parenthetical
    $\langle r^3 f \rangle$) ↔ `prop_nXnGrid_r_f_rf`, `prop_nXnGrid_r_f_r3f`;
    `\label{seq:nXnGrid_r_f__rr}` (A367524) ↔ `prop_nXnGrid_r_f_rr`;
    all-$n$ coincidence (`nXnGrid.tex:131-133`, A367524) ↔ `sqGrid_r_f_f_eq_r_f_rr`;
    `\label{seq:nXnGrid_r_f__id}` (A367525) ↔ `prop_nXnGrid_r_f_id`.
  - Appendix A.2.2 Eqs. 41–44 (`nXnGrid.tex:158-167`) ↔ `tileFixedCard_diagDihedral_eq`,
    `counterexample_nXnGrid_diagDihedral_tid_missing_free_orbit`;
    `\label{seq:nXnGrid_rr_rf__rr_rf}` (A367526) ↔ `prop_nXnGrid_rr_rf_rr_rf`;
    `\label{seq:nXnGrid_rr_rf__rf}` (A367527, including parenthetical $\langle r^3 f \rangle$) ↔
    `prop_nXnGrid_rr_rf_rf`, `prop_nXnGrid_rr_rf_r3f`;
    `\label{seq:nXnGrid_rr_rf__rr}` (A367528) ↔ `prop_nXnGrid_rr_rf_rr`;
    `\label{seq:nXnGrid_rr_rf__id}` (A367529) ↔ `prop_nXnGrid_rr_rf_id`.
  - Appendix A.2.3–A.2.4: `\label{seq:nXnGrid_r__r}` (A047937) ↔ `prop_nXnGrid_r_r`;
    `\label{seq:nXnGrid_r__rr}` (A367531) ↔ `prop_nXnGrid_r_rr`; `\label{seq:nXnGrid_r__id}`
    (A367532) ↔ `prop_nXnGrid_r_id`; `\label{seq:nXnGrid_rf__rf}` (A200564) ↔ `prop_nXnGrid_rf_rf`;
    `\label{seq:nXnGrid_rf__id}` (A103488) ↔ `prop_nXnGrid_rf_id`.
* `Subsections/AppendixIllustrations/nXnGrid.tex` (Appendix B.2, Illustrations B.2.1.1–B.2.4.2,
  `nXnGrid.tex:1-154`) ↔ `illustrations_B_2_counts`.

## Formalization Notes

* In Appendix A.2.1 Eq. 39 (`Subsections/Tables/nXnGrid.tex:34`), $t_f = t_{r^2 f}$ is printed with
  coefficient $4$ on $\mathcal{O}^{\langle r, f \rangle}_{\langle f \rangle}$; since only $2$ of
  the $4$ tiles in a $\langle f \rangle$-orbit are fixed by $f$ (the remaining two have stabilizer
  $r \langle f \rangle r^{-1} = \langle r^2 f \rangle$), the sharp coefficient is $2$ (matching
  Proposition A.2.1.5). See `tileFixedCard_dihedral4_eq`, `counterexample_nXnGrid_tf_coeff`, and
  `README.md#formalization-notes`.
* In Appendix A.2.2 Eqs. 41–44 (`Subsections/Tables/nXnGrid.tex:158-167`), the linear system for
  $\langle r^2, rf \rangle$ retains copy-pasted $D_4 = \langle r^2, f \rangle$ notation ($f$ and
  $r^2 f$ in place of $rf$ and $r^3 f$) and omits the free-orbit term
  $+ 4 \mathcal{O}^{\langle r^2, rf \rangle}_{\mathbbm{1}}$ in $t_{\mathrm{id}}$ (included in
  Proposition A.2.2.4). See `tileFixedCard_diagDihedral_eq`,
  `counterexample_nXnGrid_diagDihedral_tid_missing_free_orbit`, and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

open scoped Pointwise

/-! ### 1. Truchet Tile Action and $2 \times 2$ Benchmark Counts -/

/-- The four rotational orientations of the diagonally split half-square Truchet triangle tile. -/
inductive TruchetTile : Type | nw | sw | se | ne deriving DecidableEq

/-- Finite enumeration of the four `TruchetTile` orientations. -/
instance instFintypeTruchetTile : Fintype TruchetTile where
  elems := {.nw, .sw, .se, .ne}; complete := fun t ↦ by cases t <;> simp

/-- Right action map of `DihedralGroup 4` on `TruchetTile` with stabilizer $\langle rf \rangle$ at
`TruchetTile.sw`. -/
def truchetAct (g : DihedralGroup 4) (t : TruchetTile) : TruchetTile :=
  let idx : TruchetTile → Fin 4 | .nw => 0 | .sw => 1 | .se => 2 | _ => 3
  let ofIdx : Fin 4 → TruchetTile | 0 => .nw | 1 => .sw | 2 => .se | _ => .ne
  match g with
  | .r i => ofIdx (idx t + Fin.cast (by decide) i)
  | .sr i => ofIdx ((3 - idx t) + Fin.cast (by decide) i)

/-- Right `MulAction` of `DihedralGroup 4` on `TruchetTile`. -/
instance instMulActionTruchetTile : MulAction (DihedralGroup 4)ᵐᵒᵖ TruchetTile where
  smul g t := truchetAct g.unop t
  one_smul t := by change truchetAct 1 t = t; rw [DihedralGroup.one_def]; revert t; decide
  mul_smul g₁ g₂ t := by
    change truchetAct (g₂.unop * g₁.unop) t = truchetAct g₁.unop (truchetAct g₂.unop t)
    rcases g₁ with ⟨a⟩; rcases g₂ with ⟨b⟩; revert a b t; decide

private lemma mem_zpowers_rot90_iff (g : DihedralGroup 4) :
    g ∈ Subgroup.zpowers rot90 ↔ g = 1 ∨ g = rot90 ∨ g = rot180 ∨ g = rot270 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · dsimp only at hk; subst hk; let n : ℕ := (k % 4).toNat
    have hn4 : n < 4 := by
      have := Int.emod_nonneg k (by decide : (4 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4); omega
    rw [show k = (n : ℤ) + 4 * (k / 4) by
        rw [show (n : ℤ) = k % 4 by have := Int.emod_nonneg k (by decide : (4 : ℤ) ≠ 0); omega]
        exact (Int.emod_add_mul_ediv k 4).symm,
      zpow_add, zpow_mul, show rot90 ^ (4 : ℤ) = 1 from rot90_pow_four,
      one_zpow, mul_one, zpow_natCast]
    interval_cases n <;> simp [rot90_sq, rot90_cube]
  · rcases h with rfl | rfl | rfl | rfl
    exacts [Subgroup.one_mem _, Subgroup.mem_zpowers _,
      rot90_sq ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2,
      rot90_cube ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 3]

/-- `TruchetTile.sw` has right stabilizer $\langle rf \rangle$ and `TruchetTile` forms a single
right $D_8$-orbit of stabilizer class $\langle rf \rangle$. -/
theorem isSingleOrbitType_truchetTile :
    rightStabilizer (DihedralGroup 4) TruchetTile.sw = Subgroup.zpowers flipDiag ∧
      IsSingleOrbitType (DihedralGroup 4) TruchetTile (Subgroup.zpowers flipDiag) 1 := by
  have hstab : rightStabilizer (DihedralGroup 4) TruchetTile.sw = Subgroup.zpowers flipDiag := by
    ext g; rw [mem_rightStabilizer_iff, mem_zpowers_of_sq_eq_one flipDiag_sq]
    change truchetAct g TruchetTile.sw = TruchetTile.sw ↔ _; rw [DihedralGroup.one_def]
    revert g; decide
  let huniq : Unique (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ TruchetTile) :=
    { default := Quotient.mk'' TruchetTile.sw
      uniq := fun q ↦ Quotient.inductionOn' q fun t ↦ by
        cases t; exacts [Quotient.sound ⟨MulOpposite.op rot270, rfl⟩,
          Quotient.sound ⟨1, one_smul _ _⟩, Quotient.sound ⟨MulOpposite.op rot90, rfl⟩,
          Quotient.sound ⟨MulOpposite.op rot180, rfl⟩] }
  have hcl : ∀ ω : MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ TruchetTile,
      orbitStabClass ω = toSubgroupConjClass (Subgroup.zpowers flipDiag) := fun ω ↦ by
    rw [show ω = Quotient.mk'' TruchetTile.sw from huniq.uniq ω, orbitStabClass_mk, hstab]
  exact ⟨hstab, by rw [orbitCountByStab_def, Nat.card_congr (Equiv.subtypeUnivEquiv hcl)]
                   exact Nat.card_unique,
    fun S hne ↦ by
      rw [orbitCountByStab_def]
      exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨ω, hω⟩ ↦ hne (hω.symm.trans (hcl ω))⟩)⟩

/-- There are $4^4 = 256$ fixed $2 \times 2$ Truchet tilings without symmetry identification. -/
theorem truchet_2x2_fixed_count : Nat.card (Tiling 2 2 TruchetTile) = 256 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, card_cell]; decide

/-! ### 2. Subgroup Representatives and Fixed-Tile Linear Decompositions -/

/-- Boolean membership predicate for the diagonal/antidiagonal subgroup
$\langle r^2, rf \rangle \le D_8$. -/
def isDiagDihedralElem : DihedralGroup 4 → Bool
  | .r i => match Fin.val i with | 0 | 2 => true | _ => false
  | .sr i => match Fin.val i with | 1 | 3 => true | _ => false

/-- The Klein four-subgroup $\langle r^2, rf \rangle \le D_8$ generated by $180^\circ$ rotation and
antidiagonal reflection. -/
def diagDihedral : Subgroup (DihedralGroup 4) where
  carrier := {g | isDiagDihedralElem g = true}
  mul_mem' {a b} ha hb := by
    rcases a with i | i <;> rcases b with j | j <;>
      (simp only [Set.mem_ofPred_eq, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] at ha hb ⊢; revert i j ha hb; decide)
  one_mem' := by rw [Set.mem_ofPred_eq, DihedralGroup.one_def]; rfl
  inv_mem' {a} ha := by
    rcases a with i | i <;>
      (simp only [Set.mem_ofPred_eq, DihedralGroup.inv_r, DihedralGroup.inv_sr] at ha ⊢
       revert i ha; decide)

/-- Decidable membership in `diagDihedral`. -/
instance instDecidableMemDiagDihedral (g : DihedralGroup 4) : Decidable (g ∈ diagDihedral) :=
  inferInstanceAs (Decidable (isDiagDihedralElem g = true))

/-- Explicit four-element characterization of membership in `diagDihedral`. -/
theorem mem_diagDihedral_iff (g : DihedralGroup 4) :
    g ∈ diagDihedral ↔ g = 1 ∨ g = rot180 ∨ g = flipDiag ∨ g = flipAntidiag := by
  change isDiagDihedralElem g = true ↔ _; rw [DihedralGroup.one_def]; revert g; decide

/-- `diagDihedral` is generated as a subgroup by `rot180` and `flipDiag`. -/
theorem diagDihedral_eq_closure :
    diagDihedral = Subgroup.closure ({rot180, flipDiag} : Set (DihedralGroup 4)) := by
  refine le_antisymm (fun g hg ↦ ?_) (by rw [Subgroup.closure_le]; rintro g (rfl | rfl) <;> rfl)
  rcases (mem_diagDihedral_iff g).mp hg with rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp)
  · rw [show flipAntidiag = rot180 * flipDiag by
      simp only [rot180_def, flipDiag_def, flipAntidiag_def, DihedralGroup.r_mul_sr]; decide]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

/-- The $180^\circ$ rotation viewed as an element of `diagDihedral`. -/
def diagRot180 : diagDihedral := ⟨rot180, rfl⟩
/-- The antidiagonal reflection $rf$ viewed as an element of `diagDihedral`. -/
def diagFlipDiag : diagDihedral := ⟨flipDiag, rfl⟩
/-- The main-diagonal reflection $r^3 f$ viewed as an element of `diagDihedral`. -/
def diagFlipAntidiag : diagDihedral := ⟨flipAntidiag, rfl⟩
/-- The $180^\circ$ rotation $r^2$ inside the cyclic subgroup `Subgroup.zpowers rot90`. -/
def rot90SubRot180 : Subgroup.zpowers rot90 := ⟨rot180, ⟨2, rot90_sq⟩⟩

private lemma sub_ne_one {H : Subgroup (DihedralGroup 4)} {x : H} (hx : x.1 ≠ 1) : x ≠ 1 :=
  fun h ↦ hx (congrArg Subtype.val h)
private lemma sub_ne_sub {H : Subgroup (DihedralGroup 4)} {x y : H} (hxy : x.1 ≠ y.1) : x ≠ y :=
  fun h ↦ hxy (congrArg Subtype.val h)
private lemma ne_one_d8 {g : DihedralGroup 4} (h : g ≠ .r 0) : g ≠ 1 := by
  rwa [DihedralGroup.one_def]
private lemma ne_d8_triple {H : Subgroup (DihedralGroup 4)} {a b c : H}
    (ha : a.1 ≠ .r 0) (hb : b.1 ≠ .r 0) (hc : c.1 ≠ .r 0)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨sub_ne_one (ne_one_d8 ha), sub_ne_one (ne_one_d8 hb), sub_ne_one (ne_one_d8 hc),
   sub_ne_sub hab, sub_ne_sub hac, sub_ne_sub hbc⟩

private def fin8EquivD8 : Fin 8 ≃ DihedralGroup 4 where
  toFun | 0 => 1 | 1 => rot90 | 2 => rot180 | 3 => rot270
        | 4 => flipH | 5 => flipDiag | 6 => flipV | 7 => flipAntidiag
  invFun | .r i => match i.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
         | .sr i => match i.1 with | 0 => 4 | 3 => 5 | 2 => 6 | _ => 7
  left_inv i := by fin_cases i <;> rfl
  right_inv g := by
    rcases dihedral4_cases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private noncomputable def fin4EquivDiag : Fin 4 ≃ diagDihedral :=
  fin4EquivOfCases diagRot180 diagFlipDiag diagFlipAntidiag
    (fun ⟨g, hg⟩ ↦ by rcases (mem_diagDihedral_iff g).mp hg with rfl | rfl | rfl | rfl <;> tauto)
    (ne_d8_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
private noncomputable def fin4EquivRot90 : Fin 4 ≃ Subgroup.zpowers rot90 :=
  fin4EquivOfCases ⟨rot90, Subgroup.mem_zpowers _⟩ rot90SubRot180
    ⟨rot270, (mem_zpowers_rot90_iff _).mpr (by tauto)⟩
    (fun ⟨g, hg⟩ ↦ by rcases (mem_zpowers_rot90_iff g).mp hg with rfl | rfl | rfl | rfl <;> tauto)
    (ne_d8_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
private lemma diag_comm (x y : diagDihedral) : x * y = y * x := by
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; apply Subtype.ext; change x * y = y * x
  rcases (mem_diagDihedral_iff x).mp hx with rfl | rfl | rfl | rfl <;>
    rcases (mem_diagDihedral_iff y).mp hy with rfl | rfl | rfl | rfl <;>
    first | simp | (simp only [rot180_def, flipDiag_def, flipAntidiag_def, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]; decide)

/-- Up to $90^\circ$ rotations (`Subgroup.zpowers rot90`), there are $70$ distinct $2 \times 2$
Truchet tilings. -/
theorem truchet_2x2_rot_count :
    let _ : MulAction (Subgroup.zpowers rot90)ᵐᵒᵖ TruchetTile :=
      MulAction.compHom TruchetTile (Subgroup.zpowers rot90).subtype.op
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers rot90)ᵐᵒᵖ (Tiling 2 2 TruchetTile)) =
      70 := by
  classical dsimp only
  let _ : Fintype (Subgroup.zpowers rot90) := Fintype.ofEquiv (Fin 4) fin4EquivRot90
  have hm := sqGrid_orbit_count_mul 2 TruchetTile (Subgroup.zpowers rot90); dsimp only at hm
  have ht1 : tileFixedCard TruchetTile (1 : DihedralGroup 4) = 4 := by rw [tileFixedCard_one]; rfl
  rw [show Nat.card (Subgroup.zpowers rot90) = 4 from
      (Nat.card_congr fin4EquivRot90).symm.trans (by simp),
    ← Equiv.sum_comp fin4EquivRot90, Fin.sum_univ_four] at hm
  simp only [fin4EquivRot90, fin4EquivOfCases_apply, Subgroup.coe_one,
    rot90SubRot180, fxptSG_one, fxptSG_rot90_even 2 TruchetTile ⟨1, rfl⟩,
    fxptSG_rot180_even 2 TruchetTile ⟨1, rfl⟩, ← fxptSG_rot90_eq_rot270, ht1] at hm
  omega

/-- Complete linear decomposition of $t_{\mathrm{id}}, t_{rf}, t_{r^3 f}, t_{r^2}$ in terms of
stabilizer orbit counts for any finite right `diagDihedral`-set $T$. -/
theorem tileFixedCard_diagDihedral_eq (T : Type*) [Finite T] [MulAction diagDihedralᵐᵒᵖ T] :
    tileFixedCard T (1 : diagDihedral) = orbitCountByStab diagDihedral T ⊤ +
        2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagFlipDiag) +
        2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagFlipAntidiag) +
        2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagRot180) +
        4 * orbitCountByStab diagDihedral T ⊥ ∧
      tileFixedCard T diagFlipDiag = orbitCountByStab diagDihedral T ⊤ +
        2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagFlipDiag) ∧
      tileFixedCard T diagFlipAntidiag = orbitCountByStab diagDihedral T ⊤ +
        2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagFlipAntidiag) ∧
      tileFixedCard T diagRot180 = orbitCountByStab diagDihedral T ⊤ +
        2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagRot180) :=
  tileFixedCard_klein_four diagFlipDiag diagFlipAntidiag diagRot180
    (fun ⟨g, hg⟩ ↦ by rcases (mem_diagDihedral_iff g).mp hg with rfl | rfl | rfl | rfl <;> tauto)
    (by rw [← Nat.card_congr fin4EquivDiag, Nat.card_eq_fintype_card, Fintype.card_fin])
    (Subtype.ext flipDiag_sq) (Subtype.ext flipAntidiag_sq) (Subtype.ext rot180_sq)
    (Subtype.ext (by simp only [diagFlipDiag, diagFlipAntidiag, diagRot180, flipDiag_def,
      flipAntidiag_def, rot180_def, Subgroup.coe_mul, DihedralGroup.sr_mul_sr]; decide)) diag_comm
    (ne_d8_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- For a single free orbit of tiles under `diagDihedral`, the identity fixes $4$ tiles whereas
the sum over nontrivial-stabilizer orbit counts vanishes ($4 \neq 0$). -/
theorem counterexample_nXnGrid_diagDihedral_tid_missing_free_orbit :
    let T := CanonicalOrbitTile diagDihedral ⊥ 1
    tileFixedCard T (1 : diagDihedral) = 4 ∧
      orbitCountByStab diagDihedral T ⊤ +
        2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagFlipDiag) +
        2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagFlipAntidiag) +
        2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagRot180) = 0 ∧
      tileFixedCard T (1 : diagDihedral) ≠
        orbitCountByStab diagDihedral T ⊤ +
          2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagFlipDiag) +
          2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagFlipAntidiag) +
          2 * orbitCountByStab diagDihedral T (Subgroup.zpowers diagRot180) := by
  intro T; have hcfg := isSingleOrbitType_canonicalOrbitTile diagDihedral ⊥ 1
  have hz : ∀ (S : Subgroup diagDihedral) (x : diagDihedral), x ∈ S → x.1 ≠ 1 →
      orbitCountByStab diagDihedral T S = 0 := fun S x hx hx1 ↦ hcfg.2 S fun h ↦
    sub_ne_one hx1 (Subgroup.mem_bot.mp ((conj_class_eq_iff_of_comm diag_comm S ⊥).mp h ▸ hx))
  have h0 := hz ⊤ diagRot180 trivial (ne_one_d8 (by decide))
  have h1 := hz _ diagFlipDiag (Subgroup.mem_zpowers _) (ne_one_d8 (by decide))
  have h2 := hz _ diagFlipAntidiag (Subgroup.mem_zpowers _) (ne_one_d8 (by decide))
  have h3 := hz _ diagRot180 (Subgroup.mem_zpowers _) (ne_one_d8 (by decide))
  have hdec := (tileFixedCard_diagDihedral_eq T).1
  rw [h0, h1, h2, h3, hcfg.1] at hdec
  exact ⟨hdec, by rw [h0, h1, h2, h3], by rw [hdec, h0, h1, h2, h3]; decide⟩

/-- The eight canonical subgroup-conjugacy representatives of `DihedralGroup 4`:
$D_8$, $\langle r^2, f \rangle$, $\langle r^2, rf \rangle$, $\langle r \rangle$,
$\langle f \rangle$, $\langle rf \rangle$, $\langle r^2 \rangle$, and $\mathbbm{1}$. -/
def d8SubgroupReps : Fin 8 → Subgroup (DihedralGroup 4)
  | 0 => ⊤ | 1 => rectDihedral | 2 => diagDihedral | 3 => Subgroup.zpowers rot90
  | 4 => Subgroup.zpowers flipH | 5 => Subgroup.zpowers flipDiag | 6 => Subgroup.zpowers rot180
  | 7 => ⊥

private def d8RepMem : Fin 8 → DihedralGroup 4 → Bool
  | 0, _ => true | 1, g => isRectDihedralElem g | 2, g => isDiagDihedralElem g
  | 3, .r _ => true | 3, .sr _ => false
  | 4, .r i => i.1 == 0 | 4, .sr i => i.1 == 0 | 5, .r i => i.1 == 0 | 5, .sr i => i.1 == 3
  | 6, .r i => i.1 == 0 || i.1 == 2 | 6, .sr _ => false
  | 7, .r i => i.1 == 0 | 7, .sr _ => false

private lemma mem_d8Reps_iff (i : Fin 8) (g : DihedralGroup 4) :
    g ∈ d8SubgroupReps i ↔ d8RepMem i g = true := by
  fin_cases i
  · simp [d8SubgroupReps, d8RepMem]
  · exact Iff.rfl
  · exact Iff.rfl
  · change g ∈ Subgroup.zpowers rot90 ↔ _; rw [mem_zpowers_rot90_iff, DihedralGroup.one_def]
    revert g; decide
  · change g ∈ Subgroup.zpowers flipH ↔ _
    rw [mem_zpowers_of_sq_eq_one flipH_sq, DihedralGroup.one_def]; revert g; decide
  · change g ∈ Subgroup.zpowers flipDiag ↔ _
    rw [mem_zpowers_of_sq_eq_one flipDiag_sq, DihedralGroup.one_def]; revert g; decide
  · change g ∈ Subgroup.zpowers rot180 ↔ _
    rw [mem_zpowers_of_sq_eq_one rot180_sq, DihedralGroup.one_def]; revert g; decide
  · change g ∈ (⊥ : Subgroup _) ↔ _; rw [Subgroup.mem_bot, DihedralGroup.one_def]; revert g; decide

private lemma d8_reps_injective :
    Function.Injective fun i : Fin 8 ↦ toSubgroupConjClass (d8SubgroupReps i) := by
  intro i j hij; rcases Quotient.exact hij with ⟨c, hc⟩
  have hdec : ∀ i j : Fin 8,
      (∃ g : DihedralGroup 4, ∀ x, d8RepMem i x = d8RepMem j (g⁻¹ * x * g)) → i = j := by decide
  refine hdec i j ⟨ConjAct.ofConjAct c, fun x ↦ Bool.eq_iff_iff.mpr ?_⟩
  rw [← mem_d8Reps_iff, ← mem_d8Reps_iff, ← hc]
  change x ∈ ConjAct.toConjAct (ConjAct.ofConjAct c) • d8SubgroupReps j ↔ _
  rw [mem_conjAct_smul_subgroup_iff]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ by rwa [← hxy,
      show (ConjAct.ofConjAct c)⁻¹ * (ConjAct.ofConjAct c * y * (ConjAct.ofConjAct c)⁻¹) *
        ConjAct.ofConjAct c = y by simp [mul_assoc]],
    fun h ↦ ⟨(ConjAct.ofConjAct c)⁻¹ * x * ConjAct.ofConjAct c, h, by simp [mul_assoc]⟩⟩

private lemma d8_reps_complete (S : Subgroup (DihedralGroup 4)) :
    ∃ i : Fin 8, toSubgroupConjClass (d8SubgroupReps i) = toSubgroupConjClass S := by
  classical
  have h7 : ∀ (b1 b2 b3 b4 b5 b6 b7 : Bool),
      let g : DihedralGroup 4 → Bool
        | .r i => match i.1 with | 0 => true | 1 => b1 | 2 => b2 | _ => b3
        | .sr i => match i.1 with | 0 => b4 | 3 => b5 | 2 => b6 | _ => b7
      (∀ a b, g a = true → g b = true → g (a * b) = true) → (∀ a, g a = true → g a⁻¹ = true) →
      ∃ i : Fin 8, ∃ c : DihedralGroup 4, ∀ x, g x = d8RepMem i (c * x * c⁻¹) := by decide
  let f : DihedralGroup 4 → Bool := fun x ↦ decide (x ∈ S)
  have hfeq : f = fun
      | .r i => match i.1 with | 0 => true | 1 => f rot90 | 2 => f rot180 | _ => f rot270
      | .sr i => match i.1 with | 0 => f flipH | 3 => f flipDiag | 2 => f flipV
                                | _ => f flipAntidiag := by
    funext x; rcases dihedral4_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact decide_eq_true S.one_mem
    all_goals rfl
  rcases h7 (f rot90) (f rot180) (f rot270) (f flipH) (f flipDiag) (f flipV) (f flipAntidiag)
    (fun a b ha hb ↦ by rw [← hfeq] at ha hb ⊢; exact decide_eq_true (S.mul_mem
      (of_decide_eq_true ha) (of_decide_eq_true hb)))
    (fun a ha ↦ by rw [← hfeq] at ha ⊢; exact decide_eq_true (S.inv_mem (of_decide_eq_true ha)))
    with ⟨i, c, hc⟩
  refine ⟨i, Quotient.sound ⟨ConjAct.toConjAct c, ?_⟩⟩; change ConjAct.toConjAct c • S = _
  ext y; rw [mem_conjAct_smul_subgroup_iff, mem_d8Reps_iff]
  have hall : ∀ x, x ∈ S ↔ d8RepMem i (c * x * c⁻¹) = true := fun x ↦ by
    rw [← hc x, ← hfeq]; exact ⟨decide_eq_true, of_decide_eq_true⟩
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hall x).mp hx, fun hy ↦ ⟨c⁻¹ * y * c,
    (hall _).mpr (by rwa [show c * (c⁻¹ * y * c) * c⁻¹ = y by simp [mul_assoc]]),
    by simp [mul_assoc]⟩⟩

/-- Complete linear decomposition of `tileFixedCard` on `DihedralGroup 4` across the eight
conjugacy classes of subgroups, with coefficient $2$ on $\mathcal{O}^{D_8}_{\langle f \rangle}$
in $t_f = t_{r^2 f}$. -/
theorem tileFixedCard_dihedral4_eq (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] :
    tileFixedCard T (1 : DihedralGroup 4) = orbitCountByStab (DihedralGroup 4) T ⊤ +
        2 * orbitCountByStab (DihedralGroup 4) T rectDihedral +
        2 * orbitCountByStab (DihedralGroup 4) T diagDihedral +
        2 * orbitCountByStab (DihedralGroup 4) T (Subgroup.zpowers rot90) +
        4 * orbitCountByStab (DihedralGroup 4) T (Subgroup.zpowers flipH) +
        4 * orbitCountByStab (DihedralGroup 4) T (Subgroup.zpowers flipDiag) +
        4 * orbitCountByStab (DihedralGroup 4) T (Subgroup.zpowers rot180) +
        8 * orbitCountByStab (DihedralGroup 4) T ⊥ ∧
      tileFixedCard T rot90 = orbitCountByStab (DihedralGroup 4) T ⊤ +
        2 * orbitCountByStab (DihedralGroup 4) T (Subgroup.zpowers rot90) ∧
      tileFixedCard T rot180 = orbitCountByStab (DihedralGroup 4) T ⊤ +
        2 * orbitCountByStab (DihedralGroup 4) T rectDihedral +
        2 * orbitCountByStab (DihedralGroup 4) T diagDihedral +
        2 * orbitCountByStab (DihedralGroup 4) T (Subgroup.zpowers rot90) +
        4 * orbitCountByStab (DihedralGroup 4) T (Subgroup.zpowers rot180) ∧
      tileFixedCard T flipH = orbitCountByStab (DihedralGroup 4) T ⊤ +
        2 * orbitCountByStab (DihedralGroup 4) T rectDihedral +
        2 * orbitCountByStab (DihedralGroup 4) T (Subgroup.zpowers flipH) ∧
      tileFixedCard T flipV = tileFixedCard T flipH ∧
      tileFixedCard T flipDiag = orbitCountByStab (DihedralGroup 4) T ⊤ +
        2 * orbitCountByStab (DihedralGroup 4) T diagDihedral +
        2 * orbitCountByStab (DihedralGroup 4) T (Subgroup.zpowers flipDiag) ∧
      tileFixedCard T flipAntidiag = tileFixedCard T flipDiag := by
  have hstep (g : DihedralGroup 4) (w : Fin 8 → ℕ) (hw : ∀ i : Fin 8,
      (Finset.univ.filter fun a : DihedralGroup 4 ↦ d8RepMem i (a * g * a⁻¹) = true).card /
        (Finset.univ.filter fun a : DihedralGroup 4 ↦ d8RepMem i a = true).card = w i) :
      tileFixedCard T g = ∑ i : Fin 8, w i * orbitCountByStab (DihedralGroup 4) T
        (d8SubgroupReps i) := by
    rw [tileFixedCard_sum_orbits d8SubgroupReps d8_reps_complete d8_reps_injective g]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ mem_d8Reps_iff i (a * g * a⁻¹)),
      Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ mem_d8Reps_iff i a), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, hw i]
  refine ⟨by rw [hstep 1 ![1, 2, 2, 2, 4, 4, 4, 8] (by rw [DihedralGroup.one_def]; decide),
      Fin.sum_univ_eight]; simp [d8SubgroupReps],
    by rw [hstep rot90 ![1, 0, 0, 2, 0, 0, 0, 0] (by decide), Fin.sum_univ_eight]
       simp [d8SubgroupReps],
    by rw [hstep rot180 ![1, 2, 2, 2, 0, 0, 4, 0] (by decide), Fin.sum_univ_eight]
       simp [d8SubgroupReps],
    by rw [hstep flipH ![1, 2, 0, 0, 2, 0, 0, 0] (by decide), Fin.sum_univ_eight]
       simp [d8SubgroupReps],
    by rw [show flipV = rot90⁻¹ * flipH * rot90 by decide, tileFixedCard_conj],
    by rw [hstep flipDiag ![1, 0, 2, 0, 0, 2, 0, 0] (by decide), Fin.sum_univ_eight]
       simp [d8SubgroupReps],
    by rw [show flipAntidiag = rot90⁻¹ * flipDiag * rot90 by decide, tileFixedCard_conj]⟩

/-- For a single $D_8$-orbit of tiles with horizontal-reflection stabilizer $\langle f \rangle$,
horizontal reflection fixes $2$ tiles whereas weighting the $\langle f \rangle$-orbit count by $4$
yields $4$ ($2 \neq 4$). -/
theorem counterexample_nXnGrid_tf_coeff :
    let T := CanonicalOrbitTile (DihedralGroup 4) (Subgroup.zpowers flipH) 1
    tileFixedCard T flipH = 2 ∧
      orbitCountByStab (DihedralGroup 4) T ⊤ +
        2 * orbitCountByStab (DihedralGroup 4) T rectDihedral +
        4 * orbitCountByStab (DihedralGroup 4) T (Subgroup.zpowers flipH) = 4 ∧
      tileFixedCard T flipH ≠
        orbitCountByStab (DihedralGroup 4) T ⊤ +
          2 * orbitCountByStab (DihedralGroup 4) T rectDihedral +
          4 * orbitCountByStab (DihedralGroup 4) T (Subgroup.zpowers flipH) := by
  intro T
  have hcfg := isSingleOrbitType_canonicalOrbitTile (DihedralGroup 4) (Subgroup.zpowers flipH) 1
  have h0 : orbitCountByStab (DihedralGroup 4) T ⊤ = 0 :=
    hcfg.2 ⊤ fun h ↦ absurd (d8_reps_injective (a₁ := 0) (a₂ := 4) h) (by decide)
  have h1 : orbitCountByStab (DihedralGroup 4) T rectDihedral = 0 :=
    hcfg.2 rectDihedral fun h ↦ absurd (d8_reps_injective (a₁ := 1) (a₂ := 4) h) (by decide)
  have hdec := (tileFixedCard_dihedral4_eq T).2.2.2.1
  rw [h0, h1, hcfg.1] at hdec ⊢; exact ⟨hdec, rfl, by rw [hdec]; decide⟩

/-! ### 3. Square Grid Burnside Evaluators, Sequences, Coincidence, and Illustrations -/

/-- Closed-form Burnside evaluator for $n \times n$ square grids modulo $D_8$. -/
def sqD8Eval (t₁ tR tRR tF tRF n : ℕ) : ℕ :=
  (t₁ ^ (n ^ 2) +
    2 * (if Even n then t₁ ^ (n ^ 2 / 4) else t₁ ^ ((n ^ 2 - 1) / 4) * tR) +
    (if Even n then t₁ ^ (n ^ 2 / 2) else t₁ ^ ((n ^ 2 - 1) / 2) * tRR) +
    2 * (if Even n then t₁ ^ (n ^ 2 / 2) else t₁ ^ ((n ^ 2 - n) / 2) * tF ^ n) +
    2 * (t₁ ^ ((n ^ 2 - n) / 2) * tRF ^ n)) / 8
/-- Closed-form Burnside evaluator for $n \times n$ square grids modulo `diagDihedral`. -/
def sqDiagEval (t₁ tRR tRF tRRRF n : ℕ) : ℕ :=
  (t₁ ^ (n ^ 2) + (if Even n then t₁ ^ (n ^ 2 / 2) else t₁ ^ ((n ^ 2 - 1) / 2) * tRR) +
    t₁ ^ ((n ^ 2 - n) / 2) * tRF ^ n + t₁ ^ ((n ^ 2 - n) / 2) * tRRRF ^ n) / 4
/-- Closed-form Burnside evaluator for $n \times n$ square grids modulo $\langle r \rangle$. -/
def sqRot90Eval (t₁ tR tRR n : ℕ) : ℕ :=
  (t₁ ^ (n ^ 2) + 2 * (if Even n then t₁ ^ (n ^ 2 / 4) else t₁ ^ ((n ^ 2 - 1) / 4) * tR) +
    (if Even n then t₁ ^ (n ^ 2 / 2) else t₁ ^ ((n ^ 2 - 1) / 2) * tRR)) / 4
/-- Closed-form Burnside evaluator for $n \times n$ square grids modulo $\langle rf \rangle$. -/
def sqFlipDiagEval (t₁ tRF n : ℕ) : ℕ := (t₁ ^ (n ^ 2) + t₁ ^ ((n ^ 2 - n) / 2) * tRF ^ n) / 2

private def retrInv {H : Subgroup (DihedralGroup 4)} (u : H) (hu2 : u * u = 1) :
    DihedralGroup 4 →* H where
  toFun | .r _ => 1 | .sr _ => u
  map_one' := by rw [DihedralGroup.one_def]
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, hu2]

private lemma fxpt_transfer_sq {n : ℕ} {R : Subgroup (DihedralGroup 4)}
    (T : Type*) [MulAction Rᵐᵒᵖ T] (g : R)
    (φ : DihedralGroup 4 →* R) (hφ : φ g.1 = g) :
    let _ : MulAction (DihedralGroup 4)ᵐᵒᵖ T := MulAction.compHom T φ.op
    Nat.card (MulAction.fixedBy (Tiling n n T) (MulOpposite.op g)) = fxptSG n T g.1 := by
  let _ : MulAction (DihedralGroup 4)ᵐᵒᵖ T := MulAction.compHom T φ.op
  refine Nat.card_congr (Equiv.subtypeEquivRight fun F ↦ ?_)
  rw [mem_fixedBy_tiling_iff (MonoidHom.id R) g F,
    mem_fixedBy_tiling_iff (MonoidHom.id (DihedralGroup 4)) g.1 F]
  exact forall_congr' fun c ↦ by
    change F (sqCellAct g.1 c) = MulOpposite.op g • F c ↔
      F (sqCellAct g.1 c) = MulOpposite.op (φ g.1) • F c; rw [hφ]

private lemma singleOrbit_D8_eval (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (i : Fin 8) (k : ℕ)
    (hT : IsSingleOrbitType (DihedralGroup 4) T (d8SubgroupReps i) k) :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) =
      match i with
      | 0 => sqD8Eval k k k k k n | 1 => sqD8Eval (2 * k) 0 (2 * k) (2 * k) 0 n
      | 2 => sqD8Eval (2 * k) 0 (2 * k) 0 (2 * k) n | 3 => sqD8Eval (2 * k) (2 * k) (2 * k) 0 0 n
      | 4 => sqD8Eval (4 * k) 0 0 (2 * k) 0 n | 5 => sqD8Eval (4 * k) 0 0 0 (2 * k) n
      | 6 => sqD8Eval (4 * k) 0 (4 * k) 0 0 n | 7 => sqD8Eval (8 * k) 0 0 0 0 n := by
  classical
  let _ : Fintype T := Fintype.ofFinite T; have hb := burnside_nat (DihedralGroup 4) (Tiling n n T)
  have hfix : ∀ g : DihedralGroup 4,
      Fintype.card (MulAction.fixedBy (Tiling n n T) (MulOpposite.op g)) = fxptSG n T g :=
    fun _ ↦ Nat.card_eq_fintype_card.symm
  simp only [DihedralGroup.card, hfix] at hb
  rw [← Equiv.sum_comp fin8EquivD8, Fin.sum_univ_eight] at hb
  simp only [fin8EquivD8, Equiv.coe_fn_mk] at hb
  have hdec := tileFixedCard_dihedral4_eq T
  have hsq : Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) =
      sqD8Eval (tileFixedCard T (1 : DihedralGroup 4)) (tileFixedCard T rot90)
        (tileFixedCard T rot180) (tileFixedCard T flipH) (tileFixedCard T flipDiag) n := by
    refine Nat.eq_div_of_mul_eq_left (by decide) ?_
    rw [hb, fxptSG_one, ← fxptSG_rot90_eq_rot270, fxptSG_flipDiag, fxptSG_flipAntidiag,
      hdec.2.2.2.2.2.2]
    by_cases hn : Even n
    · simp only [hn, ↓reduceIte, fxptSG_rot90_even n T hn, fxptSG_rot180_even n T hn,
        fxptSG_flipH_even n T hn, fxptSG_flipV_even n T hn]; ring
    · have ho := Nat.not_even_iff_odd.mp hn
      simp only [hn, ↓reduceIte, fxptSG_rot90_odd n T ho, fxptSG_rot180_odd n T ho,
        fxptSG_flipH_odd n T ho, fxptSG_flipV_odd n T ho, hdec.2.2.2.2.1]; ring
  have hv : ∀ j : Fin 8, orbitCountByStab (DihedralGroup 4) T (d8SubgroupReps j) =
      if j = i then k else 0 := fun j ↦ by
    split_ifs with hji
    · rw [hji, hT.1]
    · exact hT.2 _ fun h ↦ hji (d8_reps_injective h)
  rw [hsq, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2.2.1]
  have hv' (j : Fin 8) := hv j; simp only [d8SubgroupReps] at hv'
  rw [hv' 0, hv' 1, hv' 2, hv' 3, hv' 4, hv' 5, hv' 6, hv' 7]; fin_cases i <;> simp

/-- Up to `DihedralGroup 4`, there are $43$ distinct $2 \times 2$ Truchet tilings. -/
theorem truchet_2x2_dihedral_count :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling 2 2 TruchetTile)) = 43 := by
  rw [singleOrbit_D8_eval 2 TruchetTile 5 1 isSingleOrbitType_truchetTile.2]; decide

private def rectToDiagRot180 : rectDihedral →* diagDihedral where
  toFun g := if g.1 = rot180 ∨ g.1 = flipV then diagRot180 else 1
  map_one' := by
    change (if (1 : DihedralGroup 4) = rot180 ∨ (1 : DihedralGroup 4) = flipV then _ else _) = 1
    rw [DihedralGroup.one_def]; decide
  map_mul' a b := by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; apply Subtype.ext
    simp only [Subgroup.coe_mul, apply_ite Subtype.val, Subgroup.coe_one]
    change isRectDihedralElem a = true at ha; change isRectDihedralElem b = true at hb
    change (if a * b = rot180 ∨ a * b = flipV then rot180 else 1) =
      (if a = rot180 ∨ a = flipV then rot180 else 1) *
        (if b = rot180 ∨ b = flipV then rot180 else 1)
    rw [DihedralGroup.one_def]; revert a ha b hb; decide

private lemma fxpt_sq_rot180 {n : ℕ} [NeZero n] (T : Type*) [Finite T]
    [MulAction diagDihedralᵐᵒᵖ T] :
    Nat.card (MulAction.fixedBy (Tiling n n T) (MulOpposite.op diagRot180)) =
      if Even n then tileFixedCard T (1 : diagDihedral) ^ (n ^ 2 / 2)
      else tileFixedCard T (1 : diagDihedral) ^ ((n ^ 2 - 1) / 2) *
        tileFixedCard T diagRot180 := by
  let _ : MulAction rectDihedralᵐᵒᵖ T := MulAction.compHom T rectToDiagRot180.op
  have hrr : rectToDiagRot180 rectRot180 = diagRot180 := by
    change (if rot180 = rot180 ∨ rot180 = flipV then diagRot180 else 1) = diagRot180; simp
  have htr : Nat.card (MulAction.fixedBy (Tiling n n T) (MulOpposite.op diagRot180)) =
      fxptRG n n T rectRot180 := Nat.card_congr (Equiv.subtypeEquivRight fun F ↦ by
    rw [mem_fixedBy_tiling_iff (MonoidHom.id diagDihedral) diagRot180 F,
      mem_fixedBy_tiling_iff RectGridGroup.mulEquiv.toMonoidHom ⟨rectRot180⟩ F]
    refine forall_congr' fun _ ↦ ?_
    change F _ = MulOpposite.op diagRot180 • F _ ↔
      F _ = MulOpposite.op (rectToDiagRot180 rectRot180) • F _; rw [hrr]; rfl)
  have ht1 : tileFixedCard T (1 : rectDihedral) = tileFixedCard T (1 : diagDihedral) := by
    rw [tileFixedCard_def, tileFixedCard_def]; refine Nat.card_congr (Equiv.subtypeEquivRight
      fun d ↦ ?_)
    change MulOpposite.op (rectToDiagRot180 1) • d = d ↔ MulOpposite.op (1 : diagDihedral) • d = d
    rw [map_one]
  have htrr : tileFixedCard T rectRot180 = tileFixedCard T diagRot180 := by
    rw [tileFixedCard_def, tileFixedCard_def]; refine Nat.card_congr (Equiv.subtypeEquivRight
      fun d ↦ ?_)
    change MulOpposite.op (rectToDiagRot180 rectRot180) • d = d ↔ MulOpposite.op diagRot180 • d = d
    rw [hrr]
  rw [htr, fxptRG_rectRot180, ← sq, ht1, htrr]; simp only [Nat.even_pow' (by decide : 2 ≠ 0)]

private lemma sqDiag_card_eq_eval (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction diagDihedralᵐᵒᵖ T] :
    Nat.card (MulAction.orbitRel.Quotient diagDihedralᵐᵒᵖ (Tiling n n T)) =
      sqDiagEval (tileFixedCard T (1 : diagDihedral)) (tileFixedCard T diagRot180)
        (tileFixedCard T diagFlipDiag) (tileFixedCard T diagFlipAntidiag) n := by
  classical
  let _ : Fintype T := Fintype.ofFinite T; have hb := burnside_nat diagDihedral (Tiling n n T)
  rw [← Fintype.card_congr fin4EquivDiag, Fintype.card_fin, ← Equiv.sum_comp fin4EquivDiag,
    Fin.sum_univ_four, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hb
  simp only [fin4EquivDiag, fin4EquivOfCases_apply] at hb
  let φD := retrInv (H := diagDihedral) diagFlipDiag (Subtype.ext flipDiag_mul_self)
  let φA := retrInv (H := diagDihedral) diagFlipAntidiag (Subtype.ext flipAntidiag_mul_self)
  have h1 := (fxpt_transfer_sq (n := n) T (1 : diagDihedral) φD (map_one _)).trans
    (by let _ : MulAction (DihedralGroup 4)ᵐᵒᵖ T := MulAction.compHom T φD.op; exact fxptSG_one n T)
  have hD := (fxpt_transfer_sq (n := n) T diagFlipDiag φD rfl).trans
    (by let _ : MulAction (DihedralGroup 4)ᵐᵒᵖ T := MulAction.compHom T φD.op
        exact fxptSG_flipDiag n T)
  have hA := (fxpt_transfer_sq (n := n) T diagFlipAntidiag φA rfl).trans
    (by let _ : MulAction (DihedralGroup 4)ᵐᵒᵖ T := MulAction.compHom T φA.op
        exact fxptSG_flipAntidiag n T)
  rw [h1, fxpt_sq_rot180 T, hD, hA] at hb
  exact Nat.eq_div_of_mul_eq_left (by decide : 4 ≠ 0) hb

private lemma singleOrbit_diag_eval (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction diagDihedralᵐᵒᵖ T] (i : Fin 4) (k : ℕ) (hT : IsSingleOrbitType diagDihedral T
      (match i with | 0 => ⊤ | 1 => Subgroup.zpowers diagFlipDiag
                    | 2 => Subgroup.zpowers diagRot180 | 3 => ⊥) k) :
    Nat.card (MulAction.orbitRel.Quotient diagDihedralᵐᵒᵖ (Tiling n n T)) = match i with
      | 0 => sqDiagEval k k k k n | 1 => sqDiagEval (2 * k) 0 (2 * k) 0 n
      | 2 => sqDiagEval (2 * k) (2 * k) 0 0 n | 3 => sqDiagEval (4 * k) 0 0 0 n := by
  have ht := singleOrbit_klein_four_tileFixedCard diag_comm
    ((Nat.card_congr fin4EquivDiag).symm.trans (by simp))
    (a := diagFlipDiag) (b := diagRot180) (c := diagFlipAntidiag) (Subtype.ext flipDiag_sq)
    (Subtype.ext rot180_sq)
    (ne_d8_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) i k hT
  rw [sqDiag_card_eq_eval n T]; fin_cases i <;>
    (simp only [Prod.mk.injEq] at ht; rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2])

private lemma singleOrbit_D8_sub_t (j : Fin 8) (k c : ℕ) (g : DihedralGroup 4)
    (hc : (Finset.univ.filter fun a : DihedralGroup 4 ↦ d8RepMem j (a * g * a⁻¹) = true).card /
      (Finset.univ.filter fun a : DihedralGroup 4 ↦ d8RepMem j a = true).card = c) :
    tileFixedCard (CanonicalOrbitTile (DihedralGroup 4) (d8SubgroupReps j) k) g = c * k := by
  rw [tileFixedCard_canonicalOrbitTile,
    Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ mem_d8Reps_iff j (a * g * a⁻¹)),
    Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ mem_d8Reps_iff j a), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, hc, mul_comm]

private lemma singleOrbit_rot90_eval (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (Subgroup.zpowers rot90)ᵐᵒᵖ T] (i : Fin 3) (k : ℕ) (hT : IsSingleOrbitType
      (Subgroup.zpowers rot90) T (match i with | 0 => ⊤ | 1 => Subgroup.zpowers rot90SubRot180
                                               | 2 => ⊥) k) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers rot90)ᵐᵒᵖ (Tiling n n T)) =
      match i with | 0 => sqRot90Eval k k k n | 1 => sqRot90Eval (2 * k) 0 (2 * k) n
                   | 2 => sqRot90Eval (4 * k) 0 0 n := by
  classical
  let j : Fin 8 := ![0, 1, 4] i; let T' := CanonicalOrbitTile (DihedralGroup 4) (d8SubgroupReps j) k
  have hmem : ∀ r : Subgroup.zpowers rot90, r.1 ∈ d8SubgroupReps j ↔ r ∈ (match i with
      | 0 => (⊤ : Subgroup (Subgroup.zpowers rot90)) | 1 => Subgroup.zpowers rot90SubRot180
      | 2 => ⊥) := by
    rintro ⟨g, hg⟩; rw [mem_d8Reps_iff]; have hg3 := (mem_d8Reps_iff 3 g).mp hg
    revert hT; fin_cases i <;> intro _
    · simp [j, d8RepMem]
    · rw [mem_zpowers_of_sq_eq_one (Subtype.ext rot180_sq), Subtype.ext_iff, Subtype.ext_iff]
      change d8RepMem 1 g = true ↔ g = 1 ∨ g = rot180
      rw [DihedralGroup.one_def]; clear hg; revert g hg3; decide
    · rw [Subgroup.mem_bot, Subtype.ext_iff]; change d8RepMem 4 g = true ↔ g = 1
      rw [DihedralGroup.one_def]; clear hg; revert g hg3; decide
  have hsurj : ∀ d : DihedralGroup 4, ∃ r : Subgroup.zpowers rot90, d * r.1 ∈ d8SubgroupReps j :=
    fun d ↦ by
      have hdec : ∀ (ii : Fin 3) (x : DihedralGroup 4), ∃ y : DihedralGroup 4,
          d8RepMem 3 y = true ∧ d8RepMem (![0, 1, 4] ii) (x * y) = true := by decide
      rcases hdec i d with ⟨y, hy3, hyd⟩
      exact ⟨⟨y, (mem_d8Reps_iff 3 y).mpr hy3⟩, (mem_d8Reps_iff j (d * y)).mpr hyd⟩
  have heq := singleOrbit_tiling_eq_lift (n := n) (m := n) (MonoidHom.id _)
    (Subgroup.zpowers rot90).subtype (d8SubgroupReps j) hT hmem hsurj
  let _ : Fintype (Subgroup.zpowers rot90) := Fintype.ofEquiv (Fin 4) fin4EquivRot90
  have hm := sqGrid_orbit_count_mul n T' (Subgroup.zpowers rot90); dsimp only at heq hm
  rw [show Nat.card (Subgroup.zpowers rot90) = 4 from
    (Nat.card_congr fin4EquivRot90).symm.trans (by simp),
    ← Equiv.sum_comp fin4EquivRot90, Fin.sum_univ_four] at hm
  simp only [fin4EquivRot90, fin4EquivOfCases_apply, Subgroup.coe_one, rot90SubRot180,
    fxptSG_one, fxptSG_rot90, ← fxptSG_rot90_eq_rot270] at hm
  have h180 : fxptSG n T' rot180 = if Even n then tileFixedCard T' (1 : DihedralGroup 4) ^
      (n ^ 2 / 2) else tileFixedCard T' (1 : DihedralGroup 4) ^ ((n ^ 2 - 1) / 2) *
      tileFixedCard T' rot180 := by
    split_ifs with hn
    exacts [fxptSG_rot180_even n T' hn, fxptSG_rot180_odd n T' (Nat.not_even_iff_odd.mp hn)]
  rw [h180] at hm
  have hdiv : Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers rot90)ᵐᵒᵖ (Tiling n n T)) =
      sqRot90Eval (tileFixedCard T' (1 : DihedralGroup 4)) (tileFixedCard T' rot90)
        (tileFixedCard T' rot180) n := by
    rw [heq]; refine Nat.eq_div_of_mul_eq_left (by decide : 4 ≠ 0) ?_; rw [hm]; ring
  rw [hdiv]; dsimp only [T']; clear hmem hsurj heq hm h180 hdiv T'
  have h1d : (1 : DihedralGroup 4) = DihedralGroup.r 0 := DihedralGroup.one_def
  revert hT; fin_cases i <;> intro _
  · rw [show j = 0 from rfl, singleOrbit_D8_sub_t 0 k 1 _ (by rw [h1d]; decide),
      singleOrbit_D8_sub_t 0 k 1 rot90 (by decide), singleOrbit_D8_sub_t 0 k 1 rot180 (by decide),
      one_mul]
  · rw [show j = 1 from rfl, singleOrbit_D8_sub_t 1 k 2 _ (by rw [h1d]; decide),
      singleOrbit_D8_sub_t 1 k 0 rot90 (by decide), singleOrbit_D8_sub_t 1 k 2 rot180 (by decide),
      zero_mul]
  · rw [show j = 4 from rfl, singleOrbit_D8_sub_t 4 k 4 _ (by rw [h1d]; decide),
      singleOrbit_D8_sub_t 4 k 0 rot90 (by decide), singleOrbit_D8_sub_t 4 k 0 rot180 (by decide),
      zero_mul]

private lemma singleOrbit_flipDiag_eval (n : ℕ) [NeZero n] (T : Type*) [Finite T]
    [MulAction (Subgroup.zpowers flipDiag)ᵐᵒᵖ T] (b : Bool) (k : ℕ)
    (hT : IsSingleOrbitType (Subgroup.zpowers flipDiag) T (if b then ⊤ else ⊥) k) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers flipDiag)ᵐᵒᵖ (Tiling n n T)) =
      sqFlipDiagEval (if b then k else 2 * k) (if b then k else 0) n := by
  classical
  let j : Fin 8 := if b then 0 else 1; let T' := CanonicalOrbitTile _ (d8SubgroupReps j) k
  have hmem : ∀ r : Subgroup.zpowers flipDiag, r.1 ∈ d8SubgroupReps j ↔
      r ∈ (if b then (⊤ : Subgroup (Subgroup.zpowers flipDiag)) else ⊥) := by
    rintro ⟨g, hg⟩; rw [mem_d8Reps_iff]; have hg5 := (mem_d8Reps_iff 5 g).mp hg
    revert hT; cases b <;> intro _
    · simp only [j, Bool.false_eq_true, ↓reduceIte, Subgroup.mem_bot, Subtype.ext_iff]
      change d8RepMem 1 g = true ↔ g = 1; rw [DihedralGroup.one_def]; clear hg; revert g hg5; decide
    · simp [j, d8RepMem]
  have hsurj : ∀ d : DihedralGroup 4, ∃ r : Subgroup.zpowers flipDiag,
      d * r.1 ∈ d8SubgroupReps j := fun d ↦ by
    have hdec : ∀ (bb : Bool) (x : DihedralGroup 4), ∃ y : DihedralGroup 4,
        d8RepMem 5 y = true ∧ d8RepMem (if bb then 0 else 1) (x * y) = true := by decide
    rcases hdec b d with ⟨y, hy5, hyd⟩
    exact ⟨⟨y, (mem_d8Reps_iff 5 y).mpr hy5⟩, (mem_d8Reps_iff j (d * y)).mpr hyd⟩
  have heq := singleOrbit_tiling_eq_lift (n := n) (m := n) (MonoidHom.id _)
    (Subgroup.zpowers flipDiag).subtype (d8SubgroupReps j) hT hmem hsurj
  let eFD := fin2EquivZpowers flipDiag (ne_one_d8 (by decide)) flipDiag_sq
  let _ : Fintype (Subgroup.zpowers flipDiag) := Fintype.ofEquiv (Fin 2) eFD
  have hm := sqGrid_orbit_count_mul n T' (Subgroup.zpowers flipDiag); dsimp only at heq hm
  rw [show Nat.card (Subgroup.zpowers flipDiag) = 2 from (Nat.card_congr eFD).symm.trans (by simp),
    ← Equiv.sum_comp eFD, Fin.sum_univ_two] at hm
  simp only [eFD, fin2EquivZpowers_apply, Subgroup.coe_one, fxptSG_one,
    fxptSG_flipDiag] at hm
  have hdiv : Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers flipDiag)ᵐᵒᵖ (Tiling n n T)) =
      sqFlipDiagEval (tileFixedCard T' (1 : DihedralGroup 4)) (tileFixedCard T' flipDiag) n :=
    heq.trans (Nat.eq_div_of_mul_eq_left (by decide : 2 ≠ 0) hm)
  rw [hdiv]; dsimp only [T']; clear hmem hsurj heq hm hdiv T'
  have h1d : (1 : DihedralGroup 4) = DihedralGroup.r 0 := DihedralGroup.one_def
  revert hT; cases b <;> intro _
  · rw [show j = 1 from rfl, singleOrbit_D8_sub_t 1 k 2 _ (by rw [h1d]; decide),
      singleOrbit_D8_sub_t 1 k 0 flipDiag (by decide), zero_mul]; simp
  · rw [show j = 0 from rfl, singleOrbit_D8_sub_t 0 k 1 _ (by rw [h1d]; decide),
      singleOrbit_D8_sub_t 0 k 1 flipDiag (by decide), one_mul]; simp

/-- Count and prefix of $n \times n$ tilings modulo $D_8$ for two symmetric tile orbits. -/
theorem prop_nXnGrid_r_f_r_f (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hT :
    IsSingleOrbitType (DihedralGroup 4) T ⊤ 2) : (∀ (n : ℕ) [NeZero n], Nat.card
      (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) = sqD8Eval 2 2 2 2 2 n) ∧
    (List.ofFn fun i : Fin 8 ↦ sqD8Eval 2 2 2 2 2 (i.1 + 1)) =
      [2, 6, 102, 8548, 4211744, 8590557312, 70368882591744, 2305843028004192256] :=
  ⟨fun n _ ↦ singleOrbit_D8_eval n T 0 2 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo $D_8$ for stabilizer `rectDihedral`. -/
theorem prop_nXnGrid_r_f_rr_f (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hT :
    IsSingleOrbitType (DihedralGroup 4) T rectDihedral 1) : (∀ (n : ℕ) [NeZero n], Nat.card
      (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) = sqD8Eval 2 0 2 2 0 n) ∧
    (List.ofFn fun i : Fin 8 ↦ sqD8Eval 2 0 2 2 0 (i.1 + 1)) =
      [1, 4, 84, 8292, 4203520, 8590033024, 70368815480832, 2305843010824323072] :=
  ⟨fun n _ ↦ singleOrbit_D8_eval n T 1 1 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo $D_8$ for stabilizer `diagDihedral`. -/
theorem prop_nXnGrid_r_f_rr_rf (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hT :
    IsSingleOrbitType (DihedralGroup 4) T diagDihedral 1) : (∀ (n : ℕ) [NeZero n], Nat.card
      (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) = sqD8Eval 2 0 2 0 2 n) ∧
    (List.ofFn fun i : Fin 8 ↦ sqD8Eval 2 0 2 0 2 (i.1 + 1)) =
      [1, 6, 84, 8548, 4203520, 8590557312, 70368815480832, 2305843028004192256] :=
  ⟨fun n _ ↦ singleOrbit_D8_eval n T 2 1 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo $D_8$ for stabilizer $\langle r \rangle$. -/
theorem prop_nXnGrid_r_f_r (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hT :
    IsSingleOrbitType (DihedralGroup 4) T (Subgroup.zpowers rot90) 1) : (∀ (n : ℕ) [NeZero n],
      Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) =
        sqD8Eval 2 2 2 0 0 n) ∧ (List.ofFn fun i : Fin 8 ↦ sqD8Eval 2 2 2 0 0 (i.1 + 1)) =
      [1, 4, 70, 8292, 4195360, 8590033024, 70368748374016, 2305843010824323072] :=
  ⟨fun n _ ↦ singleOrbit_D8_eval n T 3 1 hT, by decide⟩
private lemma conjClass_zpowers_of_conj {G : Type*} [Group G] {u v c : G}
    (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) (hc : c * v * c⁻¹ = u) :
    toSubgroupConjClass (Subgroup.zpowers u) = toSubgroupConjClass (Subgroup.zpowers v) := by
  refine Quotient.sound ⟨ConjAct.toConjAct c, ?_⟩
  change ConjAct.toConjAct c • Subgroup.zpowers v = Subgroup.zpowers u
  ext x; rw [mem_conjAct_smul_subgroup_iff, mem_zpowers_of_sq_eq_one hu]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst hxy; rcases (mem_zpowers_of_sq_eq_one hv).mp hy with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr hc
  · rcases hx with rfl | rfl
    · exact ⟨1, Subgroup.one_mem _, by simp⟩
    · exact ⟨v, Subgroup.mem_zpowers v, hc⟩

private lemma isSingleOrbitType_of_conj {R T : Type*} [Group R] [MulAction Rᵐᵒᵖ T]
    {S₁ S₂ : Subgroup R} {k : ℕ} (hconj : toSubgroupConjClass S₁ = toSubgroupConjClass S₂)
    (hT : IsSingleOrbitType R T S₁ k) : IsSingleOrbitType R T S₂ k :=
  ⟨(orbitCountByStab_congr hconj.symm).trans hT.1, fun S hne ↦ hT.2 S (hconj ▸ hne)⟩

/-- Count and prefix of $n \times n$ tilings modulo $D_8$ for stabilizer $\langle f \rangle$. -/
theorem prop_nXnGrid_r_f_f (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hT :
    IsSingleOrbitType (DihedralGroup 4) T (Subgroup.zpowers flipH) 1) : (∀ (n : ℕ) [NeZero n],
      Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) =
        sqD8Eval 4 0 0 2 0 n) ∧ (List.ofFn fun i : Fin 6 ↦ sqD8Eval 4 0 0 2 0 (i.1 + 1)) =
      [1, 39, 32896, 536895552, 140737496743936, 590295810384475521024] :=
  ⟨fun n _ ↦ singleOrbit_D8_eval n T 4 1 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo $D_8$ for conjugate vertical-reflection
stabilizer $\langle r^2 f \rangle$. -/
theorem prop_nXnGrid_r_f_rrf (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hT :
    IsSingleOrbitType (DihedralGroup 4) T (Subgroup.zpowers flipV) 1) : (∀ (n : ℕ) [NeZero n],
      Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) =
        sqD8Eval 4 0 0 2 0 n) ∧ (List.ofFn fun i : Fin 6 ↦ sqD8Eval 4 0 0 2 0 (i.1 + 1)) =
      [1, 39, 32896, 536895552, 140737496743936, 590295810384475521024] :=
  prop_nXnGrid_r_f_f T (isSingleOrbitType_of_conj
    (conjClass_zpowers_of_conj flipV_sq flipH_sq (by decide : rot90⁻¹ * flipH * rot90⁻¹⁻¹ = flipV))
    hT)
/-- Count and prefix of $n \times n$ tilings modulo $D_8$ for stabilizer $\langle rf \rangle$. -/
theorem prop_nXnGrid_r_f_rf (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hT :
    IsSingleOrbitType (DihedralGroup 4) T (Subgroup.zpowers flipDiag) 1) : (∀ (n : ℕ) [NeZero n],
      Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) =
        sqD8Eval 4 0 0 0 2 n) ∧ (List.ofFn fun i : Fin 6 ↦ sqD8Eval 4 0 0 0 2 (i.1 + 1)) =
      [1, 43, 32896, 536911936, 140737496743936, 590295810401655390208] :=
  ⟨fun n _ ↦ singleOrbit_D8_eval n T 5 1 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo $D_8$ for conjugate diagonal-reflection
stabilizer $\langle r^3 f \rangle$. -/
theorem prop_nXnGrid_r_f_r3f (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hT :
    IsSingleOrbitType (DihedralGroup 4) T (Subgroup.zpowers flipAntidiag) 1) :
    (∀ (n : ℕ) [NeZero n],
      Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) =
        sqD8Eval 4 0 0 0 2 n) ∧ (List.ofFn fun i : Fin 6 ↦ sqD8Eval 4 0 0 0 2 (i.1 + 1)) =
      [1, 43, 32896, 536911936, 140737496743936, 590295810401655390208] :=
  prop_nXnGrid_r_f_rf T (isSingleOrbitType_of_conj (conjClass_zpowers_of_conj flipAntidiag_sq
    flipDiag_sq (by decide : rot90⁻¹ * flipDiag * rot90⁻¹⁻¹ = flipAntidiag)) hT)
/-- Count and prefix of $n \times n$ tilings modulo $D_8$ for stabilizer $\langle r^2 \rangle$. -/
theorem prop_nXnGrid_r_f_rr (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hT :
    IsSingleOrbitType (DihedralGroup 4) T (Subgroup.zpowers rot180) 1) : (∀ (n : ℕ) [NeZero n],
      Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) =
        sqD8Eval 4 0 4 0 0 n) ∧ (List.ofFn fun i : Fin 6 ↦ sqD8Eval 4 0 4 0 0 (i.1 + 1)) =
      [1, 39, 32896, 536895552, 140737496743936, 590295810384475521024] :=
  ⟨fun n _ ↦ singleOrbit_D8_eval n T 6 1 hT, by decide⟩

/-- For every $n \ge 1$, $n \times n$ square grid tilings modulo $D_8$ by a single
$\langle f \rangle$-orbit and by a single $\langle r^2 \rangle$-orbit have equal cardinality. -/
theorem sqGrid_r_f_f_eq_r_f_rr (n : ℕ) [NeZero n] (T₁ T₂ : Type*) [Finite T₁] [Finite T₂]
    [MulAction (DihedralGroup 4)ᵐᵒᵖ T₁] [MulAction (DihedralGroup 4)ᵐᵒᵖ T₂]
    (hT₁ : IsSingleOrbitType (DihedralGroup 4) T₁ (Subgroup.zpowers flipH) 1)
    (hT₂ : IsSingleOrbitType (DihedralGroup 4) T₂ (Subgroup.zpowers rot180) 1) :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T₁)) =
      Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T₂)) := by
  rw [(prop_nXnGrid_r_f_f T₁ hT₁).1 n, (prop_nXnGrid_r_f_rr T₂ hT₂).1 n]; dsimp only [sqD8Eval]
  by_cases hn : Even n
  · simp [hn]
  · rcases Nat.not_even_iff_odd.mp hn with ⟨k, rfl⟩
    simp only [hn, ↓reduceIte, mul_zero, zero_pow (NeZero.ne (2 * k + 1)), add_zero]; congr 1
    have he1 : ((2 * k + 1) ^ 2 - (2 * k + 1)) / 2 = 2 * k ^ 2 + k := by
      have : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + k) + (2 * k + 1) := by ring
      omega
    have he2 : ((2 * k + 1) ^ 2 - 1) / 2 = 2 * k ^ 2 + 2 * k := by
      have : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
      omega
    rw [he1, he2, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
      show 2 * 2 ^ (2 * (2 * k ^ 2 + k) + (2 * k + 1)) =
        2 ^ 1 * 2 ^ (2 * (2 * k ^ 2 + k) + (2 * k + 1)) by rw [pow_one], ← pow_add, ← pow_add]
    congr 2; ring

/-- Count and prefix of $n \times n$ tilings modulo $D_8$ for a free $8$-tile orbit. -/
theorem prop_nXnGrid_r_f_id (T : Type*) [Finite T] [MulAction (DihedralGroup 4)ᵐᵒᵖ T] (hT :
    IsSingleOrbitType (DihedralGroup 4) T ⊥ 1) : (∀ (n : ℕ) [NeZero n], Nat.card
      (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ (Tiling n n T)) = sqD8Eval 8 0 0 0 0 n) ∧
    (List.ofFn fun i : Fin 5 ↦ sqD8Eval 8 0 0 0 0 (i.1 + 1)) =
      [1, 538, 16777216, 35184378381312, 4722366482869645213696] :=
  ⟨fun n _ ↦ singleOrbit_D8_eval n T 7 1 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo `diagDihedral` for two invariant orbits. -/
theorem prop_nXnGrid_rr_rf_rr_rf (T : Type*) [Finite T] [MulAction diagDihedralᵐᵒᵖ T] (hT :
    IsSingleOrbitType diagDihedral T ⊤ 2) : (∀ (n : ℕ) [NeZero n], Nat.card
      (MulAction.orbitRel.Quotient diagDihedralᵐᵒᵖ (Tiling n n T)) = sqDiagEval 2 2 2 2 n) ∧
    (List.ofFn fun i : Fin 8 ↦ sqDiagEval 2 2 2 2 (i.1 + 1)) =
      [2, 9, 168, 16960, 8407040, 17180983296, 140737630961664, 4611686053860868096] :=
  ⟨fun n _ ↦ singleOrbit_diag_eval n T 0 2 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo `diagDihedral` for $\langle rf \rangle$. -/
theorem prop_nXnGrid_rr_rf_rf (T : Type*) [Finite T] [MulAction diagDihedralᵐᵒᵖ T] (hT :
    IsSingleOrbitType diagDihedral T (Subgroup.zpowers diagFlipDiag) 1) : (∀ (n : ℕ) [NeZero n],
      Nat.card (MulAction.orbitRel.Quotient diagDihedralᵐᵒᵖ (Tiling n n T)) =
        sqDiagEval 2 0 2 0 n) ∧ (List.ofFn fun i : Fin 8 ↦ sqDiagEval 2 0 2 0 (i.1 + 1)) =
      [1, 7, 144, 16704, 8396800, 17180459008, 140737555464192, 4611686036680998912] :=
  ⟨fun n _ ↦ singleOrbit_diag_eval n T 1 1 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo `diagDihedral` for $\langle r^3 f \rangle$. -/
theorem prop_nXnGrid_rr_rf_r3f (T : Type*) [Finite T] [MulAction diagDihedralᵐᵒᵖ T] (hT :
    IsSingleOrbitType diagDihedral T (Subgroup.zpowers diagFlipAntidiag) 1) : (∀ (n : ℕ) [NeZero n],
      Nat.card (MulAction.orbitRel.Quotient diagDihedralᵐᵒᵖ (Tiling n n T)) =
        sqDiagEval 2 0 2 0 n) ∧ (List.ofFn fun i : Fin 8 ↦ sqDiagEval 2 0 2 0 (i.1 + 1)) =
      [1, 7, 144, 16704, 8396800, 17180459008, 140737555464192, 4611686036680998912] := by
  refine ⟨fun n _ ↦ ?_, by decide⟩
  have ht := singleOrbit_klein_four_tileFixedCard diag_comm
    ((Nat.card_congr fin4EquivDiag).symm.trans (by simp))
    (a := diagFlipAntidiag) (b := diagRot180) (c := diagFlipDiag) (Subtype.ext flipAntidiag_sq)
    (Subtype.ext rot180_sq)
    (ne_d8_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) 1 1 hT
  simp only [Prod.mk.injEq, Nat.mul_one] at ht
  rw [sqDiag_card_eq_eval n T, ht.1, ht.2.2.1, ht.2.2.2, ht.2.1]
  unfold sqDiagEval; congr 1; ring
/-- Count and prefix of $n \times n$ tilings modulo `diagDihedral` for $\langle r^2 \rangle$. -/
theorem prop_nXnGrid_rr_rf_rr (T : Type*) [Finite T] [MulAction diagDihedralᵐᵒᵖ T] (hT :
    IsSingleOrbitType diagDihedral T (Subgroup.zpowers diagRot180) 1) : (∀ (n : ℕ) [NeZero n],
      Nat.card (MulAction.orbitRel.Quotient diagDihedralᵐᵒᵖ (Tiling n n T)) =
        sqDiagEval 2 2 0 0 n) ∧ (List.ofFn fun i : Fin 8 ↦ sqDiagEval 2 2 0 0 (i.1 + 1)) =
      [1, 5, 136, 16448, 8390656, 17179934720, 140737496743936, 4611686019501129728] :=
  ⟨fun n _ ↦ singleOrbit_diag_eval n T 2 1 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo `diagDihedral` for a free orbit. -/
theorem prop_nXnGrid_rr_rf_id (T : Type*) [Finite T] [MulAction diagDihedralᵐᵒᵖ T] (hT :
    IsSingleOrbitType diagDihedral T ⊥ 1) : (∀ (n : ℕ) [NeZero n], Nat.card
      (MulAction.orbitRel.Quotient diagDihedralᵐᵒᵖ (Tiling n n T)) = sqDiagEval 4 0 0 0 n) ∧
    (List.ofFn fun i : Fin 6 ↦ sqDiagEval 4 0 0 0 (i.1 + 1)) =
      [1, 68, 65536, 1073758208, 281474976710656, 1180591620734591172608] :=
  ⟨fun n _ ↦ singleOrbit_diag_eval n T 3 1 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo $\langle r \rangle$ for two invariant orbits. -/
theorem prop_nXnGrid_r_r (T : Type*) [Finite T] [MulAction (Subgroup.zpowers rot90)ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (Subgroup.zpowers rot90) T ⊤ 2) :
    (∀ (n : ℕ) [NeZero n], Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers rot90)ᵐᵒᵖ
      (Tiling n n T)) = sqRot90Eval 2 2 2 n) ∧ (List.ofFn fun i : Fin 8 ↦
      sqRot90Eval 2 2 2 (i.1 + 1)) =
      [2, 6, 140, 16456, 8390720, 17179934976, 140737496748032, 4611686019501162496] :=
  ⟨fun n _ ↦ singleOrbit_rot90_eval n T 0 2 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo $\langle r \rangle$ for $\langle r^2\rangle$. -/
theorem prop_nXnGrid_r_rr (T : Type*) [Finite T] [MulAction (Subgroup.zpowers rot90)ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (Subgroup.zpowers rot90) T (Subgroup.zpowers rot90SubRot180) 1) :
    (∀ (n : ℕ) [NeZero n], Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers rot90)ᵐᵒᵖ
      (Tiling n n T)) = sqRot90Eval 2 0 2 n) ∧ (List.ofFn fun i : Fin 8 ↦
      sqRot90Eval 2 0 2 (i.1 + 1)) =
      [1, 6, 136, 16456, 8390656, 17179934976, 140737496743936, 4611686019501162496] :=
  ⟨fun n _ ↦ singleOrbit_rot90_eval n T 1 1 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo $\langle r \rangle$ for a free orbit. -/
theorem prop_nXnGrid_r_id (T : Type*) [Finite T] [MulAction (Subgroup.zpowers rot90)ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (Subgroup.zpowers rot90) T ⊥ 1) :
    (∀ (n : ℕ) [NeZero n], Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers rot90)ᵐᵒᵖ
      (Tiling n n T)) = sqRot90Eval 4 0 0 n) ∧ (List.ofFn fun i : Fin 6 ↦
      sqRot90Eval 4 0 0 (i.1 + 1)) =
      [1, 70, 65536, 1073758336, 281474976710656, 1180591620734591303680] :=
  ⟨fun n _ ↦ singleOrbit_rot90_eval n T 2 1 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo $\langle rf\rangle$ for two invariant orbits. -/
theorem prop_nXnGrid_rf_rf (T : Type*) [Finite T] [MulAction (Subgroup.zpowers flipDiag)ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (Subgroup.zpowers flipDiag) T ⊤ 2) :
    (∀ (n : ℕ) [NeZero n], Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers flipDiag)ᵐᵒᵖ
      (Tiling n n T)) = sqFlipDiagEval 2 2 n) ∧ (List.ofFn fun i : Fin 8 ↦
      sqFlipDiagEval 2 2 (i.1 + 1)) =
      [2, 12, 288, 33280, 16793600, 34360786944, 281475110928384, 9223372071214514176] :=
  ⟨fun n _ ↦ singleOrbit_flipDiag_eval n T true 2 hT, by decide⟩
/-- Count and prefix of $n \times n$ tilings modulo $\langle rf \rangle$ for a free orbit. -/
theorem prop_nXnGrid_rf_id (T : Type*) [Finite T] [MulAction (Subgroup.zpowers flipDiag)ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (Subgroup.zpowers flipDiag) T ⊥ 1) :
    (∀ (n : ℕ) [NeZero n], Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers flipDiag)ᵐᵒᵖ
      (Tiling n n T)) = sqFlipDiagEval 2 0 n) ∧ (List.ofFn fun i : Fin 8 ↦
      sqFlipDiagEval 2 0 (i.1 + 1)) =
      [1, 8, 256, 32768, 16777216, 34359738368, 281474976710656, 9223372036854775808] :=
  ⟨fun n _ ↦ singleOrbit_flipDiag_eval n T false 1 hT, by decide⟩

/-- Exact orbit counts for all seventeen small square-grid tiling configurations on $2 \times 2$
and $3 \times 3$ grids across $D_8$, $\langle r^2, rf \rangle$, $\langle r \rangle$, and
$\langle rf \rangle$ for single-orbit-type canonical tile sets. -/
theorem illustrations_B_2_counts :
    let sd (n : ℕ) (S₀ : Subgroup (DihedralGroup 4)) (k : ℕ) :=
      Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4)ᵐᵒᵖ
        (Tiling n n (CanonicalOrbitTile (DihedralGroup 4) S₀ k)))
    let sr (n : ℕ) (R : Subgroup (DihedralGroup 4)) (S₀ : Subgroup R) (k : ℕ) :=
      Nat.card (MulAction.orbitRel.Quotient Rᵐᵒᵖ (Tiling n n (CanonicalOrbitTile R S₀ k)))
    sd 2 ⊤ 2 = 6 ∧ sd 2 rectDihedral 1 = 4 ∧ sd 2 diagDihedral 1 = 6 ∧
    sd 3 (Subgroup.zpowers rot90) 1 = 70 ∧ sd 2 (Subgroup.zpowers flipH) 1 = 39 ∧
    sd 2 (Subgroup.zpowers flipDiag) 1 = 43 ∧ sd 2 (Subgroup.zpowers rot180) 1 = 39 ∧
    sd 2 ⊥ 1 = 538 ∧ sr 3 diagDihedral ⊤ 2 = 168 ∧
    sr 3 diagDihedral (Subgroup.zpowers diagFlipDiag) 1 = 144 ∧
    sr 2 diagDihedral (Subgroup.zpowers diagRot180) 1 = 5 ∧ sr 2 diagDihedral ⊥ 1 = 68 ∧
    sr 3 (Subgroup.zpowers rot90) ⊤ 2 = 140 ∧
    sr 3 (Subgroup.zpowers rot90) (Subgroup.zpowers rot90SubRot180) 1 = 136 ∧
    sr 2 (Subgroup.zpowers rot90) ⊥ 1 = 70 ∧
    sr 2 (Subgroup.zpowers flipDiag) ⊤ 2 = 12 ∧ sr 2 (Subgroup.zpowers flipDiag) ⊥ 1 = 8 := by
  dsimp only; let w := isSingleOrbitType_canonicalOrbitTile
  exact ⟨((prop_nXnGrid_r_f_r_f _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnGrid_r_f_rr_f _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnGrid_r_f_rr_rf _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnGrid_r_f_r _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnGrid_r_f_f _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnGrid_r_f_rf _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnGrid_r_f_rr _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnGrid_r_f_id _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnGrid_rr_rf_rr_rf _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnGrid_rr_rf_rf _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnGrid_rr_rf_rr _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnGrid_rr_rf_id _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnGrid_r_r _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnGrid_r_rr _ (w _ _ _)).1 3).trans (by decide),
    ((prop_nXnGrid_r_id _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnGrid_rf_rf _ (w _ _ _)).1 2).trans (by decide),
    ((prop_nXnGrid_rf_id _ (w _ _ _)).1 2).trans (by decide)⟩

end Papers.arxiv_2311_13072
