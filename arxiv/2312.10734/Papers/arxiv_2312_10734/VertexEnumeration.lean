module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10734.ChshSymmetry
public import Papers.arxiv_2312_10734.ClassicalLifts
public import Papers.arxiv_2312_10734.MerminNeighbors

import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Double Description Vertex Enumeration of $\overline{\mathrm{MP}}$

This module formalizes the Double Description (DD) enumeration of the new vertices $u_0, u_1, u_2,
u_3$ of $\overline{\mathrm{MP}} = \mathrm{MP} \cap \overline{\mathrm{CL}}$ and their orbits under
the local Clifford group $G = \mathrm{localCliffordGroup}$, together with two source
discrepancies in
`ClassInt-v32.tex`, under standard Lean axioms.

## Main declarations

- `canonV_ne_wVec`, `w1Printed_ne_wVec_one`, `jointRank_canonV_w1Printed`,
  `midpoint_canonV_w1Printed`: distinctness of `canonV` from `wVec i` and Erratum #2 showing that
  the printed $w_1$ in Table 1 (`w1Printed = wVec 0`) differs from `wVec 1` while yielding `uVec 0`
  at the midpoint with `canonV`.
- `tightChshVWParams`, `tightChshHalfspacesVW`, `jointActiveHalfspaces_chshHalfspaces_canonV_wVec`,
  `card_jointActiveHalfspaces_chshHalfspaces_canonV_wVec`, `rrefTableRows`,
  `tightMermin_iff_rrefTable`, `tight_eqs_wVec`, `finrank_jointActive_mermin_tightChsh`,
  `finrank_uActiveHalfspaces`: Lemma 4.10, Table 1 reduced row echelon form, and exact rank-$8$
  and rank-$9$ certificates for the joint tight inequalities of `canonV`, `wVec i`, and $h_v$.
- `uWeight_mem_Ioo`, `uWeight_mem_Icc`, `uVec_eq_convexComb`, `uVec_mem_barCLSet`,
  `uVec_mem_barMPSet`, `mem_extremePoints_barMPSet_of_dd_cut`, `uVec_mem_extremePoints_barMPSet`,
  `cliffordActNonLocal_uVec_mem_extremePoints_barMPSet`: DD survival verification on
  $\overline{\mathrm{MP}}$, Theorem 4.11 proving
  $u_0, u_1, u_2, u_3 \in \mathrm{ext}(\overline{\mathrm{MP}})$, and $G$-orbit extremality.
- `uVecPrinted_ne_uVec`, `uVecPrinted_notMem_barMPSet`, `uVecPrinted_two_mem_barMPSet`: Erratum #3
  showing the printed formula $u_i = p v + (p - 1) w_i$ in Eq. (21) disagrees with `uVec i` for all
  $i \in \mathrm{Fin}\,4$ and leaves $\overline{\mathrm{MP}}$ for $i \in \{0, 1, 3\}$ (while for
  $i = 2$ it lies in $\overline{\mathrm{MP}}$ as a distinct point).

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 4.3 (lines 1188–1562), Proposition 4.9, Lemma 4.10, Table 1, and Theorem 4.11
    (Equation (21)).

## Formalization Notes

- **Erratum #2 (Table 1 / Proposition 4.9)**: Table 1 duplicates $w_0$ as $w_1$ (`w1Printed`),
  whereas `wVec 1` is needed to produce `uVec 1` as `(canonV + wVec 1) / 2`.
- **Erratum #3 (Theorem 4.11, Eq. (21))**: prints $u_i = p v + (p - 1) w_i$ (`uVecPrinted i`)
  instead of $u_i = p v + (1 - p) w_i$ (`uVec i`). `uVecPrinted i ≠ uVec i` for all $i$,
  `uVecPrinted i ∉ barMPSet` for $i \in \{0, 1, 3\}$, and `uVecPrinted 2 ∈ barMPSet`.
-/

public section

namespace Papers.arxiv_2312_10734

/-! ### 1. Integer Encodings for `wVec` and Erratum #2 (`w1Printed`) -/

private def wParamSpec : Fin 4 → (Fin 6 ⊕ Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2)
  | 0 => (Sum.inr (1, 2), (1, 0, 1))
  | 1 => (Sum.inr (2, 2), (0, 0, 1))
  | 2 => (Sum.inl 4, (1, 1, 1))
  | 3 => (Sum.inr (0, 1), (1, 1, 1))

private def wInt (i : Fin 4) : Fin 9 → ℤ :=
  rawMerminVecInt (wParamSpec i)

private def wMatInt : Fin 4 → Fin 3 → Fin 3 → ℤ
  | 0 => ![![1, -1, 0], ![0, 0, -1], ![-1, -1, 0]]
  | 1 => ![![1, -1, 0], ![-1, -1, 0], ![0, 0, 1]]
  | 2 => ![![0, -1, 0], ![0, -1, 0], ![0, -1, 0]]
  | 3 => ![![0, -1, 0], ![-1, 0, -1], ![-1, 0, 1]]

private lemma wInt_eq_wMatInt :
    ∀ (k : Fin 4) (i j : Fin 3), wInt k ⟨3 * i.val + j.val, by omega⟩ = wMatInt k i j := by
  decide

private lemma wVec_eq_vecOfIntRow (i : Fin 4) : wVec i = vecOfIntRow (wInt i) := by
  symm
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    [rw [wVec_zero]; rw [wVec_one]; rw [wVec_two]; rw [wVec_three]] <;>
    refine vecOfIntRow_eq_mkNonLocalVec _ _ fun r c => ?_ <;>
    · rw [wInt_eq_wMatInt]; fin_cases r <;> fin_cases c <;> norm_num [wMatInt]

/-- `canonV` is distinct from every `wVec i` ($i \in \mathrm{Fin}\,4$). -/
theorem canonV_ne_wVec (i : Fin 4) : canonV ≠ wVec i := by
  intro h
  have h1 := congrArg (fun v => v (nlAt 1)) h
  rw [canonV_eq_vecOfIntRow, wVec_eq_vecOfIntRow, vecOfIntRow_nlAt, vecOfIntRow_nlAt] at h1
  have h1' : canonVInt 1 = wInt i 1 := by exact_mod_cast h1
  revert h1'; fin_cases i <;> decide

/-- Erratum #2: the printed `w1Printed` ($\equiv w_0$) differs from the corrected `wVec 1`. -/
theorem w1Printed_ne_wVec_one : w1Printed ≠ wVec 1 := by
  intro h
  have h1 := congrFun h (jointNonLocal 1 0)
  rw [w1Printed_def, wVec_zero, wVec_one, mkNonLocalVec_jointNonLocal,
    mkNonLocalVec_jointNonLocal] at h1
  norm_num at h1

/-- Joint Mermin rank of `canonV` and `w1Printed` equals $7$ (`w1Printed = wVec 0`). -/
theorem jointRank_canonV_w1Printed :
    jointRank merminHalfspaces canonV w1Printed = 7 := by
  rw [w1Printed_def, jointRank_canonV_wVec]
  rfl

/-- Midpoint of `canonV` and `w1Printed` reproduces `uVec 0` rather than `uVec 1`. -/
theorem midpoint_canonV_w1Printed :
    (1 / 2 : ℝ) • canonV + (1 / 2 : ℝ) • w1Printed = uVec 0 ∧ uVec 0 ≠ uVec 1 := by
  refine ⟨?_, ?_⟩
  · ext a
    obtain ⟨⟨r, c⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    have heq : nonLocalPauliEquiv.symm (r, c) = jointNonLocal r c := rfl
    rw [heq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, w1Printed_def,
      canonV_def, wVec_zero, uVec_zero]
    fin_cases r <;> fin_cases c <;> norm_num [mkNonLocalVec_jointNonLocal]
  · intro h
    have h1 := congrFun h (jointNonLocal 1 0)
    rw [uVec_zero, uVec_one, mkNonLocalVec_jointNonLocal, mkNonLocalVec_jointNonLocal] at h1
    norm_num at h1

/-! ### 2. Lemma 4.10, Table 1 RREF, and Rank-9 Certificates -/

/-- Parameter list of the CHSH inequalities simultaneously tight at `canonV` and `wVec i`. -/
def tightChshVWParams : Fin 4 → Finset ((Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2))
  | 0 => {((0, 0), (0, 0, 0)), ((0, 2), (1, 0, 0)), ((1, 1), (1, 1, 0)), ((2, 1), (1, 1, 1))}
  | 1 => {((0, 0), (0, 0, 0)), ((0, 0), (0, 1, 1)), ((1, 1), (1, 0, 1)), ((1, 1), (1, 1, 0))}
  | 2 => {((0, 0), (0, 0, 0)), ((0, 2), (1, 0, 0))}
  | 3 => {((0, 0), (0, 0, 0)), ((1, 1), (1, 1, 0))}

/-- Finite set of CHSH halfspaces simultaneously tight at `canonV` and `wVec i`. -/
noncomputable def tightChshHalfspacesVW (i : Fin 4) :
    Finset (Convex.AffineHalfspace ℝ NonLocalVec) := by
  classical
  exact (tightChshVWParams i).image fun p => chshHalfspace (chshParamEquiv.symm p)

/-- Definitional expansion of `tightChshHalfspacesVW`. -/
lemma tightChshHalfspacesVW_def (i : Fin 4) :
    tightChshHalfspacesVW i =
      @Finset.image _ _ (Classical.typeDecidableEq _)
        (fun p => chshHalfspace (chshParamEquiv.symm p)) (tightChshVWParams i) := by
  rfl

/-- Membership characterization for `tightChshHalfspacesVW i`. -/
@[simp]
lemma mem_tightChshHalfspacesVW_iff (i : Fin 4)
    (h : Convex.AffineHalfspace ℝ NonLocalVec) :
    h ∈ tightChshHalfspacesVW i ↔
      ∃ p ∈ tightChshVWParams i, chshHalfspace (chshParamEquiv.symm p) = h := by
  classical
  rw [tightChshHalfspacesVW_def]
  exact Finset.mem_image

private lemma chshSlack2Int_canonV_wInt_iff (i : Fin 4) (q : Fin 3 × Fin 3)
    (c : ZMod 2 × ZMod 2 × ZMod 2) :
    (chshSlack2Int (q, c) canonVInt == 0 && chshSlack2Int (q, c) (wInt i) == 0) = true ↔
      (q, c) ∈ tightChshVWParams i := by
  rcases q with ⟨q1, q2⟩
  fin_cases i <;> fin_cases q1 <;> fin_cases q2 <;> decide +revert

/-- Exact classification of CHSH halfspaces tight at both `canonV` and `wVec i` (Lemma 4.10). -/
theorem jointActiveHalfspaces_chshHalfspaces_canonV_wVec (i : Fin 4) :
    jointActiveHalfspaces chshHalfspaces canonV (wVec i) = tightChshHalfspacesVW i := by
  ext h
  rw [mem_jointActiveHalfspaces_iff, mem_chshHalfspaces_iff, mem_tightChshHalfspacesVW_iff]
  constructor
  · rintro ⟨⟨p, rfl⟩, hvc, hwc⟩
    have hp : p = chshParamEquiv.symm (chshParamEquiv p) := (Equiv.symm_apply_apply _ _).symm
    have hvc' : halfspaceSlack (chshHalfspace (chshParamEquiv.symm (chshParamEquiv p)))
        (vecOfIntRow canonVInt) = 0 := by
      rw [← hp, ← canonV_eq_vecOfIntRow, halfspaceSlack_apply, hvc, sub_self]
    have hwc' : halfspaceSlack (chshHalfspace (chshParamEquiv.symm (chshParamEquiv p)))
        (vecOfIntRow (wInt i)) = 0 := by
      rw [← hp, ← wVec_eq_vecOfIntRow i, halfspaceSlack_apply, hwc, sub_self]
    rw [halfspaceSlack_chshHalfspace_symm_vecOfIntRow, Int.cast_eq_zero] at hvc' hwc'
    refine ⟨chshParamEquiv p, ?_, congrArg chshHalfspace hp.symm⟩
    exact (chshSlack2Int_canonV_wInt_iff i _ _).mp
      (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hvc', beq_iff_eq.mpr hwc'⟩)
  · rintro ⟨p, hp, rfl⟩
    have hs := Bool.and_eq_true_iff.mp ((chshSlack2Int_canonV_wInt_iff i p.1 p.2).mpr hp)
    refine ⟨⟨chshParamEquiv.symm p, rfl⟩, ?_, ?_⟩
    · have hz := halfspaceSlack_chshHalfspace_symm_vecOfIntRow p canonVInt
      rw [beq_iff_eq.mp hs.1, Int.cast_zero, halfspaceSlack_apply, ← canonV_eq_vecOfIntRow] at hz
      linarith
    · have hz := halfspaceSlack_chshHalfspace_symm_vecOfIntRow p (wInt i)
      rw [beq_iff_eq.mp hs.2, Int.cast_zero, halfspaceSlack_apply, ← wVec_eq_vecOfIntRow i] at hz
      linarith

/-- Cardinality of joint tight CHSH halfspaces for `canonV` and `wVec i` ($4, 4, 2, 2$). -/
theorem card_jointActiveHalfspaces_chshHalfspaces_canonV_wVec (i : Fin 4) :
    (jointActiveHalfspaces chshHalfspaces canonV (wVec i)).card = ![4, 4, 2, 2] i := by
  classical
  rw [jointActiveHalfspaces_chshHalfspaces_canonV_wVec, tightChshHalfspacesVW_def,
    Finset.card_image_of_injective]
  · fin_cases i <;> decide
  · intro p1 p2 h; exact chshParamEquiv.symm.injective (chshHalfspace_injective h)

/-- Augmented RREF rows of Table 1 (`XX, XY, XZ, YX, YY, YZ, ZX, ZY, ZZ, II`) for the Mermin
inequalities tight at both `canonV` and `wVec i`. -/
def rrefTableRows : Fin 4 → List (Fin 10 → ℤ)
  | 0 => [ ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1], ![0, 1, 0, 0, 0, 0, 0, -1, -1, 0],
           ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],  ![0, 0, 0, 1, 0, 0, 0, -1, 0, -1],
           ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0],  ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0],
           ![0, 0, 0, 0, 0, 0, 1, 0, -1, 1] ]
  | 1 => [ ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1], ![0, 1, 0, -1, 0, 0, 0, 0, 0, 0],
           ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0],  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
           ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1] ]
  | 2 => [ ![1, 0, 0, 0, 0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0, 1, -1, -1, 0],
           ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0],  ![0, 0, 0, 1, 0, 0, 1, -1, 0, -1],
           ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1],  ![0, 0, 0, 0, 0, 1, 0, -1, 1, -1] ]
  | 3 => [ ![1, 0, 0, 0, 0, -1, 0, 1, 0, -1], ![0, 1, 0, 0, 0, -1, -1, 0, 0, -1],
           ![0, 0, 1, 0, 0, -1, 1, 1, 0, 0],  ![0, 0, 0, 1, 0, -1, -1, 0, 0, -1],
           ![0, 0, 0, 0, 1, 1, 0, -1, 0, 1],  ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1] ]

private def rref9Rows (i : Fin 4) : List (Fin 9 → ℤ) :=
  (rrefTableRows i).map fun r k => r k.castSucc

private lemma mem_halfspaceLinSpan {S : Finset (Convex.AffineHalfspace ℝ NonLocalVec)}
    {h : Convex.AffineHalfspace ℝ NonLocalVec} (hh : h ∈ S) :
    h.lin ∈ halfspaceLinSpan S := by
  rw [halfspaceLinSpan_def]
  exact Submodule.mem_iSup_of_mem h (Submodule.mem_iSup_of_mem hh (Submodule.subset_span rfl))

private lemma mem_allMerminTriples :
    ∀ (k : Fin 6) (c1 c2 : ZMod 2), (k, c1, c2) ∈ allMerminTriples := by
  decide

private def localActiveMerminRows (v1 v2 : Fin 9 → ℤ) : List (Fin 9 → ℤ) :=
  (allMerminTriples.filter fun t =>
    (dotInt9 (merminRowInt t.1 t.2.1 t.2.2) v1 == -1) &&
    (dotInt9 (merminRowInt t.1 t.2.1 t.2.2) v2 == -1)).map
    fun t => merminRowInt t.1 t.2.1 t.2.2

private def checkNullBasis (rows1 rows2 : List (Fin 9 → ℤ)) (r : ℕ)
    (nullVecs : List (Fin 9 × (Fin 9 → ℤ))) : Bool :=
  (r + nullVecs.length == 9) &&
  nullVecs.all (fun nv =>
    rows1.all (fun row => dotInt9 row nv.2 == 0) &&
    rows2.all (fun row => dotInt9 row nv.2 == 0)) &&
  (List.finRange nullVecs.length).all (fun a =>
    let zm := nullVecs[a].2
    (List.finRange nullVecs.length).all (fun b =>
      let fn := nullVecs[b].1
      if a.1 == b.1 then zm fn != 0 else zm fn == 0))

private lemma localActiveMerminRows_subset_linSpan (v1 v2 : Fin 9 → ℤ)
    {S : Finset (Convex.AffineHalfspace ℝ NonLocalVec)}
    (hsub : jointActiveHalfspaces merminHalfspaces (vecOfIntRow v1) (vecOfIntRow v2) ⊆ S) :
    ∀ row ∈ localActiveMerminRows v1 v2, linOfIntRow row ∈ halfspaceLinSpan S := by
  intro row hrow
  simp only [localActiveMerminRows, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq] at hrow
  rcases hrow with ⟨⟨k, c1, c2⟩, ⟨_, hd1, hd2⟩, rfl⟩
  rw [← merminHalfspace_lin_eq_linOfIntRow k c1 c2]
  refine mem_halfspaceLinSpan (hsub ((mem_jointActiveHalfspaces_iff _ _ _ _).mpr ?_))
  refine ⟨(mem_merminHalfspaces_iff _).mpr ⟨_, rfl⟩, ?_, ?_⟩ <;>
    rw [merminHalfspace_lin_eq_linOfIntRow, merminHalfspace_rhs, linOfIntRow_vecOfIntRow]
  · rw [hd1]; norm_num
  · rw [hd2]; norm_num

private lemma jointActive_mermin_mem_rows (v1 v2 : Fin 9 → ℤ) :
    ∀ h ∈ jointActiveHalfspaces merminHalfspaces (vecOfIntRow v1) (vecOfIntRow v2),
      ∃ row ∈ localActiveMerminRows v1 v2, h.lin = linOfIntRow row := by
  intro h hh
  rw [mem_jointActiveHalfspaces_iff] at hh
  obtain ⟨s, rfl⟩ := (mem_merminHalfspaces_iff h).mp hh.1
  obtain ⟨⟨k, c1, c2⟩, hs⟩ := nonLocalStabParamOf_surjective s
  refine ⟨merminRowInt k c1 c2, ?_, by rw [← hs, merminHalfspace_lin_eq_linOfIntRow]⟩
  simp only [localActiveMerminRows, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq]
  refine ⟨(k, c1, c2), ⟨mem_allMerminTriples k c1 c2, ?_, ?_⟩, rfl⟩
  · have h1 := hh.2.1
    rw [← hs, merminHalfspace_lin_eq_linOfIntRow, merminHalfspace_rhs,
      linOfIntRow_vecOfIntRow] at h1
    exact_mod_cast h1
  · have h2 := hh.2.2
    rw [← hs, merminHalfspace_lin_eq_linOfIntRow, merminHalfspace_rhs,
      linOfIntRow_vecOfIntRow] at h2
    exact_mod_cast h2

private lemma kernel_eq_of_checkIntRank9 {rows1 rows2 : List (Fin 9 → ℤ)} {r : ℕ}
    {S1 S2 : Finset (Convex.AffineHalfspace ℝ NonLocalVec)}
    (h1_in : ∀ row ∈ rows1, linOfIntRow row ∈ halfspaceLinSpan S1)
    (hS1 : ∀ h ∈ S1, ∃ row ∈ rows1, h.lin = linOfIntRow row)
    (h2_in : ∀ row ∈ rows2, linOfIntRow row ∈ halfspaceLinSpan S2)
    (hS2 : ∀ h ∈ S2, ∃ row ∈ rows2, h.lin = linOfIntRow row)
    (hc1 : checkIntRank9 rows1 r = true) (hc2 : checkIntRank9 rows2 r = true)
    (nullVecs : List (Fin 9 × (Fin 9 → ℤ)))
    (hnull : checkNullBasis rows1 rows2 r nullVecs = true) :
    (⨅ h ∈ S1, LinearMap.ker h.lin) = (⨅ h ∈ S2, LinearMap.ker h.lin) := by
  have hr1 := finrank_halfspaceLinSpan_eq_of_checkIntRank9 h1_in hS1 hc1
  have hr2 := finrank_halfspaceLinSpan_eq_of_checkIntRank9 h2_in hS2 hc2
  have ht1 := finrank_halfspaceLinSpan_add_finrank_ker S1
  have ht2 := finrank_halfspaceLinSpan_add_finrank_ker S2
  rw [hr1, finrank_nonLocalVec] at ht1
  rw [hr2, finrank_nonLocalVec] at ht2
  simp only [checkNullBasis, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange] at hnull
  rcases hnull with ⟨⟨hlenSum, hnullBoth⟩, hnullDiag⟩
  have hnull1 : ∀ nv ∈ nullVecs, ∀ row ∈ rows1, dotInt9 row nv.2 = 0 := fun nv hnv =>
    (hnullBoth nv hnv).1
  have hnull2 : ∀ nv ∈ nullVecs, ∀ row ∈ rows2, dotInt9 row nv.2 = 0 := fun nv hnv =>
    (hnullBoth nv hnv).2
  set K1 : Submodule ℝ NonLocalVec := ⨅ h ∈ S1, LinearMap.ker h.lin
  set K2 : Submodule ℝ NonLocalVec := ⨅ h ∈ S2, LinearMap.ker h.lin
  let ψ : Fin nullVecs.length → ↥(K1 ⊓ K2) := fun a =>
    ⟨vecOfIntRow nullVecs[a].2, by
      have ha_mem : nullVecs[a] ∈ nullVecs := List.getElem_mem a.2
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩ <;>
        simp only [K1, K2, Submodule.mem_iInf, LinearMap.mem_ker]
      · intro h hh
        obtain ⟨row, hrow, hlin⟩ := hS1 h hh
        rw [hlin, linOfIntRow_vecOfIntRow, hnull1 _ ha_mem row hrow, Int.cast_zero]
      · intro h hh
        obtain ⟨row, hrow, hlin⟩ := hS2 h hh
        rw [hlin, linOfIntRow_vecOfIntRow, hnull2 _ ha_mem row hrow, Int.cast_zero]⟩
  have hli_ψ : LinearIndependent ℝ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hc_val : (∑ a : Fin nullVecs.length, c a • (ψ a).1) = 0 := by
      simpa using congrArg Subtype.val hc
    let fb := nullVecs[b].1
    have hev := congrFun hc_val (nlAt fb)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    have hterm (a : Fin nullVecs.length) :
        c a * (ψ a).1 (nlAt fb) =
          if a = b then c b * (nullVecs[b].2 fb : ℝ) else 0 := by
      change c a * vecOfIntRow nullVecs[a].2 (nlAt fb) = _
      rw [vecOfIntRow_nlAt]
      have hd := hnullDiag a trivial b trivial
      by_cases hab : a = b
      · subst hab; simp
      · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        simp only [beq_iff_eq, hne, ↓reduceIte] at hd
        simp only [hab, ↓reduceIte, mul_eq_zero, Int.cast_eq_zero]
        exact Or.inr hd
    simp_rw [hterm] at hev
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    have hd_ne : nullVecs[b].2 fb ≠ 0 := by
      have hd := hnullDiag b trivial b trivial
      simp only [↓reduceIte, bne_iff_ne] at hd
      exact hd
    exact (mul_eq_zero.mp hev).resolve_right (Int.cast_ne_zero.mpr hd_ne)
  have hle : nullVecs.length ≤ Module.finrank ℝ ↥(K1 ⊓ K2) := by
    simpa [Fintype.card_fin] using hli_ψ.fintype_card_le_finrank
  have hk1 : K1 ⊓ K2 = K1 := Submodule.eq_of_le_of_finrank_eq inf_le_left
    (le_antisymm (Submodule.finrank_mono inf_le_left) (by omega))
  have hk2 : K1 ⊓ K2 = K2 := Submodule.eq_of_le_of_finrank_eq inf_le_right
    (le_antisymm (Submodule.finrank_mono inf_le_right) (by omega))
  exact hk1.symm.trans hk2

private lemma rrefTable_canonV_eq_zero : ∀ (i : Fin 4),
    (rrefTableRows i).all (fun r => dotInt9 (fun k => r k.castSucc) canonVInt + r 9 == 0) =
      true := by
  decide

private lemma activeMermin_rref9_spec : ∀ i : Fin 4,
    checkIntRank9 (rref9Rows i) (![7, 6, 6, 6] i) = true ∧
      checkNullBasis (localActiveMerminRows canonVInt (wInt i)) (rref9Rows i)
        (![7, 6, 6, 6] i) (intCertOfRows (localActiveMerminRows canonVInt (wInt i))).2 = true := by
  intro i; fin_cases i <;> exact ⟨by decide, by decide⟩

/-- A point $y \in \mathbb{R}^9$ satisfies all Mermin halfspaces tight at `canonV` and `wVec i`
if and only if it satisfies the corresponding Table 1 RREF system `rrefTableRows i`. -/
theorem tightMermin_iff_rrefTable (i : Fin 4) (y : NonLocalVec) :
    (∀ h ∈ jointActiveHalfspaces merminHalfspaces canonV (wVec i), halfspaceSlack h y = 0) ↔
      (∀ r ∈ rrefTableRows i, linOfIntRow (fun k => r k.castSucc) y + (r 9 : ℝ) = 0) := by
  classical
  let S1 := jointActiveHalfspaces merminHalfspaces canonV (wVec i)
  let S2 : Finset (Convex.AffineHalfspace ℝ NonLocalVec) :=
    ((rref9Rows i).map fun row => ⟨linOfIntRow row, 0⟩).toFinset
  have h1_in : ∀ row ∈ localActiveMerminRows canonVInt (wInt i),
      linOfIntRow row ∈ halfspaceLinSpan S1 := by
    dsimp [S1]; rw [canonV_eq_vecOfIntRow, wVec_eq_vecOfIntRow i]
    exact localActiveMerminRows_subset_linSpan canonVInt (wInt i) (Finset.Subset.refl _)
  have hS1 : ∀ h ∈ S1, ∃ row ∈ localActiveMerminRows canonVInt (wInt i),
      h.lin = linOfIntRow row := by
    dsimp [S1]; rw [canonV_eq_vecOfIntRow, wVec_eq_vecOfIntRow i]
    exact jointActive_mermin_mem_rows canonVInt (wInt i)
  have h2_in : ∀ row ∈ rref9Rows i, linOfIntRow row ∈ halfspaceLinSpan S2 :=
    fun row hrow => mem_halfspaceLinSpan (List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, hrow, rfl⟩))
  have hS2 : ∀ h ∈ S2, ∃ row ∈ rref9Rows i, h.lin = linOfIntRow row := fun h hh =>
    let ⟨row, hrow, h_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
    ⟨row, hrow, h_eq ▸ rfl⟩
  have hc1 :
      checkIntRank9 (localActiveMerminRows canonVInt (wInt i)) (![7, 6, 6, 6] i) = true := by
    fin_cases i <;> decide
  have hy_mem : (y - canonV) ∈ (⨅ h ∈ S1, LinearMap.ker h.lin) ↔
      (y - canonV) ∈ (⨅ h ∈ S2, LinearMap.ker h.lin) := by
    rw [kernel_eq_of_checkIntRank9 h1_in hS1 h2_in hS2 hc1
      (activeMermin_rref9_spec i).1 _ (activeMermin_rref9_spec i).2]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, map_sub, sub_eq_zero] at hy_mem
  have hcv (r : Fin 10 → ℤ) (hr : r ∈ rrefTableRows i) :
      linOfIntRow (fun k => r k.castSucc) canonV + (r 9 : ℝ) = 0 := by
    have h0 := beq_iff_eq.mp (List.all_eq_true.mp (rrefTable_canonV_eq_zero i) r hr)
    rw [canonV_eq_vecOfIntRow, linOfIntRow_vecOfIntRow]
    exact_mod_cast h0
  constructor
  · intro hm r hr
    have hmem2 : (⟨linOfIntRow (fun k => r k.castSucc), 0⟩ :
        Convex.AffineHalfspace ℝ NonLocalVec) ∈ S2 :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, rfl⟩)
    have hlin := (hy_mem.mp fun h hh => by
      have hsl := hm h hh
      have hvc := (mem_jointActiveHalfspaces_iff _ _ _ _).mp hh
      rw [halfspaceSlack_apply] at hsl; linarith) _ hmem2
    have hcv_r := hcv r hr
    dsimp only at hlin; linarith
  · intro hr h hh
    have hlin := hy_mem.mpr (fun h2 hh2 => by
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hh2)
      obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hrow
      have hcv_r := hcv r hr_mem
      have hyr := hr r hr_mem
      dsimp only; linarith) h hh
    have hvc := (mem_jointActiveHalfspaces_iff _ _ _ _).mp hh
    rw [halfspaceSlack_apply]; linarith

private def tightChshVWList : Fin 4 → List ((Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2))
  | 0 => [((0, 0), (0, 0, 0)), ((0, 2), (1, 0, 0)), ((1, 1), (1, 1, 0)), ((2, 1), (1, 1, 1))]
  | 1 => [((0, 0), (0, 0, 0)), ((0, 0), (0, 1, 1)), ((1, 1), (1, 0, 1)), ((1, 1), (1, 1, 0))]
  | 2 => [((0, 0), (0, 0, 0)), ((0, 2), (1, 0, 0))]
  | 3 => [((0, 0), (0, 0, 0)), ((1, 1), (1, 1, 0))]

private lemma mem_tightChshVWList_iff (i : Fin 4)
    (p : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2)) :
    p ∈ tightChshVWList i ↔ p ∈ tightChshVWParams i := by
  fin_cases i <;> simp [tightChshVWList, tightChshVWParams]

private def tightChshIntRows (i : Fin 4) : List (Fin 9 → ℤ) :=
  (tightChshVWList i).map chshIntRow

private def canonChshIntRow : Fin 9 → ℤ :=
  chshIntRow ((2, 2), (1, 1, 1))

/-- Explicit reduced non-redundant linear equations (Eqs. (19)–(22) of the proof of
Theorem 4.11) cut out by the joint tight Mermin and CHSH inequalities of `canonV` and
`wVec i`. -/
theorem tight_eqs_wVec (i : Fin 4) {y : NonLocalVec}
    (hm : ∀ h ∈ jointActiveHalfspaces merminHalfspaces canonV (wVec i), halfspaceSlack h y = 0)
    (hc : ∀ h ∈ tightChshHalfspacesVW i, halfspaceSlack h y = 0) :
    match i with
    | 0 => 1 + y (jointNonLocal 2 1) - y (jointNonLocal 2 2) = 0
    | 1 => y (jointNonLocal 2 0) = 0 ∧ y (jointNonLocal 2 1) = 0
    | 2 => y (jointNonLocal 2 0) = 0 ∧ y (jointNonLocal 2 1) = y (jointNonLocal 2 2) - 1
    | 3 => y (jointNonLocal 1 2) = y (jointNonLocal 2 0) ∧ y (jointNonLocal 2 1) = 0 := by
  have hr := (tightMermin_iff_rrefTable i y).mp hm
  have hrow_eval (r : Fin 10 → ℤ) (hr_mem : r ∈ rrefTableRows i) :
      (∑ k : Fin 9, (r k.castSucc : ℝ) *
        y (jointNonLocal ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩)) + (r 9 : ℝ) = 0 := by
    have h1 := hr r hr_mem
    rw [linOfIntRow_apply] at h1
    simpa only [nlAt_eq_jointNonLocal_div_mod] using h1
  have hch_eval (p : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2))
      (row : Fin 9 → ℤ) (hrow : chshIntRow p = row) (hp : p ∈ tightChshVWParams i) :
      (∑ k : Fin 9, (row k : ℝ) *
        y (jointNonLocal ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩)) + 2 = 0 := by
    have h1 := hc _ ((mem_tightChshHalfspacesVW_iff i _).mpr ⟨p, hp, rfl⟩)
    rw [halfspaceSlack_apply, chshHalfspace_rhs, chshHalfspace_lin_eq_linOfIntRow,
      hrow, linOfIntRow_apply] at h1
    simpa only [nlAt_eq_jointNonLocal_div_mod] using (by linarith :
      (∑ k : Fin 9, (row k : ℝ) * y (nlAt k)) + 2 = 0)
  fin_cases i
  · have h1 := hrow_eval ![0, 1, 0, 0, 0, 0, 0, -1, -1, 0] (by simp [rrefTableRows])
    have h4 := hrow_eval ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] (by simp [rrefTableRows])
    have h5 := hrow_eval ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0] (by simp [rrefTableRows])
    have hs0 := hch_eval ((0, 0), (0, 0, 0)) ![0, 0, 0, 0, 1, 1, 0, 1, -1]
      (by decide) (by simp [tightChshVWParams])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h1 h4 h5 hs0
    norm_num at h1 h4 h5 hs0; linarith
  · have h0 := hrow_eval ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1] (by simp [rrefTableRows])
    have h2 := hrow_eval ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0] (by simp [rrefTableRows])
    have h3 := hrow_eval ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1] (by simp [rrefTableRows])
    have h4 := hrow_eval ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0] (by simp [rrefTableRows])
    have h5 := hrow_eval ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1] (by simp [rrefTableRows])
    have hs1 := hch_eval ((0, 0), (0, 1, 1)) ![0, 0, 0, 0, 1, -1, 0, -1, -1]
      (by decide) (by simp [tightChshVWParams])
    have hs2 := hch_eval ((1, 1), (1, 0, 1)) ![-1, 0, 1, 0, 0, 0, -1, 0, -1]
      (by decide) (by simp [tightChshVWParams])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h0 h2 h3 h4 h5 hs1 hs2
    norm_num at h0 h2 h3 h4 h5 hs1 hs2; exact ⟨by linarith, by linarith⟩
  · have h0 := hrow_eval ![1, 0, 0, 0, 0, 0, 0, 0, -1, 0] (by simp [rrefTableRows])
    have h2 := hrow_eval ![0, 0, 1, 0, 0, 0, 1, 0, 0, 0] (by simp [rrefTableRows])
    have h3 := hrow_eval ![0, 0, 0, 1, 0, 0, 1, -1, 0, -1] (by simp [rrefTableRows])
    have h4 := hrow_eval ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1] (by simp [rrefTableRows])
    have h5 := hrow_eval ![0, 0, 0, 0, 0, 1, 0, -1, 1, -1] (by simp [rrefTableRows])
    have hs0 := hch_eval ((0, 0), (0, 0, 0)) ![0, 0, 0, 0, 1, 1, 0, 1, -1]
      (by decide) (by simp [tightChshVWParams])
    have hs1 := hch_eval ((0, 2), (1, 0, 0)) ![0, 0, 0, -1, 1, 0, 1, 1, 0]
      (by decide) (by simp [tightChshVWParams])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h0 h2 h3 h4 h5 hs0 hs1
    norm_num at h0 h2 h3 h4 h5 hs0 hs1; exact ⟨by linarith, by linarith⟩
  · have h0 := hrow_eval ![1, 0, 0, 0, 0, -1, 0, 1, 0, -1] (by simp [rrefTableRows])
    have h2 := hrow_eval ![0, 0, 1, 0, 0, -1, 1, 1, 0, 0] (by simp [rrefTableRows])
    have h4 := hrow_eval ![0, 0, 0, 0, 1, 1, 0, -1, 0, 1] (by simp [rrefTableRows])
    have h5 := hrow_eval ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1] (by simp [rrefTableRows])
    have hs0 := hch_eval ((0, 0), (0, 0, 0)) ![0, 0, 0, 0, 1, 1, 0, 1, -1]
      (by decide) (by simp [tightChshVWParams])
    have hs1 := hch_eval ((1, 1), (1, 1, 0)) ![-1, 0, -1, 0, 0, 0, 1, 0, -1]
      (by decide) (by simp [tightChshVWParams])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h0 h2 h4 h5 hs0 hs1
    norm_num at h0 h2 h4 h5 hs0 hs1; exact ⟨by linarith, by linarith⟩

/-- Adjoining `tightChshHalfspacesVW i` raises the joint tight rank of `(canonV, wVec i)`
to $8$ for every $i \in \mathrm{Fin}\,4$. -/
theorem finrank_jointActive_mermin_tightChsh
    [DecidableEq (Convex.AffineHalfspace ℝ NonLocalVec)] (i : Fin 4) :
    Module.finrank ℝ (halfspaceLinSpan
      (jointActiveHalfspaces merminHalfspaces canonV (wVec i) ∪ tightChshHalfspacesVW i)) = 8 := by
  let rows := localActiveMerminRows canonVInt (wInt i) ++ tightChshIntRows i
  refine finrank_halfspaceLinSpan_eq_of_checkIntRank9 (rows := rows) ?_ ?_ ?_
  · intro row hrow
    rcases List.mem_append.mp hrow with hm | hc
    · rw [canonV_eq_vecOfIntRow, wVec_eq_vecOfIntRow i]
      exact localActiveMerminRows_subset_linSpan canonVInt (wInt i) Finset.subset_union_left
        row hm
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      rw [← chshHalfspace_lin_eq_linOfIntRow p]
      exact mem_halfspaceLinSpan (Finset.mem_union_right _
        ((mem_tightChshHalfspacesVW_iff i _).mpr ⟨p, (mem_tightChshVWList_iff i p).mp hp, rfl⟩))
  · intro h hh
    rcases Finset.mem_union.mp hh with hm | hc
    · rw [canonV_eq_vecOfIntRow, wVec_eq_vecOfIntRow i] at hm
      obtain ⟨row, hrow, hlin⟩ := jointActive_mermin_mem_rows canonVInt (wInt i) h hm
      exact ⟨row, List.mem_append_left _ hrow, hlin⟩
    · obtain ⟨p, hp, rfl⟩ := (mem_tightChshHalfspacesVW_iff i h).mp hc
      exact ⟨chshIntRow p, List.mem_append_right _
        (List.mem_map.mpr ⟨p, (mem_tightChshVWList_iff i p).mpr hp, rfl⟩),
        chshHalfspace_lin_eq_linOfIntRow p⟩
  · fin_cases i <;> decide

/-- Adjoining `chshHalfspace canonChshParam` to the joint tight Mermin and CHSH halfspaces of
`canonV` and `wVec i` yields full rank $9$. -/
theorem finrank_uActiveHalfspaces
    [DecidableEq (Convex.AffineHalfspace ℝ NonLocalVec)] (i : Fin 4) :
    Module.finrank ℝ (halfspaceLinSpan
      (jointActiveHalfspaces merminHalfspaces canonV (wVec i) ∪
        insert (chshHalfspace canonChshParam) (tightChshHalfspacesVW i))) = 9 := by
  let rows := (localActiveMerminRows canonVInt (wInt i) ++ tightChshIntRows i) ++
    [canonChshIntRow]
  refine finrank_halfspaceLinSpan_eq_of_checkIntRank9 (rows := rows) ?_ ?_ ?_
  · intro row hrow
    rcases List.mem_append.mp hrow with hm | hc
    · rcases List.mem_append.mp hm with hm1 | hc1
      · rw [canonV_eq_vecOfIntRow, wVec_eq_vecOfIntRow i]
        exact localActiveMerminRows_subset_linSpan canonVInt (wInt i) Finset.subset_union_left
          row hm1
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc1
        rw [← chshHalfspace_lin_eq_linOfIntRow p]
        exact mem_halfspaceLinSpan (Finset.mem_union_right _ (Finset.mem_insert_of_mem
          ((mem_tightChshHalfspacesVW_iff i _).mpr ⟨p, (mem_tightChshVWList_iff i p).mp hp, rfl⟩)))
    · rw [List.mem_singleton] at hc
      subst hc
      rw [canonChshIntRow, ← chshHalfspace_lin_eq_linOfIntRow ((2, 2), (1, 1, 1)),
        ← canonChshParam_def]
      exact mem_halfspaceLinSpan (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  · intro h hh
    rcases Finset.mem_union.mp hh with hm | hc
    · rw [canonV_eq_vecOfIntRow, wVec_eq_vecOfIntRow i] at hm
      obtain ⟨row, hrow, hlin⟩ := jointActive_mermin_mem_rows canonVInt (wInt i) h hm
      exact ⟨row, List.mem_append_left _ (List.mem_append_left _ hrow), hlin⟩
    · rcases Finset.mem_insert.mp hc with rfl | hc1
      · rw [canonChshParam_def]
        exact ⟨canonChshIntRow, List.mem_append_right _ List.mem_cons_self,
          chshHalfspace_lin_eq_linOfIntRow _⟩
      · obtain ⟨p, hp, rfl⟩ := (mem_tightChshHalfspacesVW_iff i h).mp hc1
        exact ⟨chshIntRow p, List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨p, (mem_tightChshVWList_iff i p).mpr hp, rfl⟩)),
          chshHalfspace_lin_eq_linOfIntRow p⟩
  · fin_cases i <;> decide

/-! ### 3. Theorem 4.11: DD Survival, Extremality of $u_0, u_1, u_2, u_3$, and $G$-Orbits -/

/-- Each weight `uWeight i` lies strictly in $(0, 1)$. -/
lemma uWeight_mem_Ioo (i : Fin 4) : 0 < uWeight i ∧ uWeight i < 1 := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · rw [uWeight_zero]; norm_num
  · rw [uWeight_one]; norm_num
  · rw [uWeight_two]; norm_num
  · rw [uWeight_three]; norm_num

/-- Each weight `uWeight i` lies in $[0, 1]$. -/
lemma uWeight_mem_Icc (i : Fin 4) : uWeight i ∈ Set.Icc (0 : ℝ) 1 :=
  let h := uWeight_mem_Ioo i
  ⟨h.1.le, h.2.le⟩

/-- Convex combination formula $u_i = p_i v + (1 - p_i) w_i$. -/
theorem uVec_eq_convexComb (i : Fin 4) :
    uVec i = uWeight i • canonV + (1 - uWeight i) • wVec i := by
  ext a
  obtain ⟨⟨r, c⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
  have heq : nonLocalPauliEquiv.symm (r, c) = jointNonLocal r c := rfl
  rw [heq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · rw [uVec_zero, uWeight_zero, canonV_def, wVec_zero]
    fin_cases r <;> fin_cases c <;> norm_num [mkNonLocalVec_jointNonLocal]
  · rw [uVec_one, uWeight_one, canonV_def, wVec_one]
    fin_cases r <;> fin_cases c <;> norm_num [mkNonLocalVec_jointNonLocal]
  · rw [uVec_two, uWeight_two, canonV_def, wVec_two]
    fin_cases r <;> fin_cases c <;> norm_num [mkNonLocalVec_jointNonLocal]
  · rw [uVec_three, uWeight_three, canonV_def, wVec_three]
    fin_cases r <;> fin_cases c <;> norm_num [mkNonLocalVec_jointNonLocal]

/-- Exact slack of the canonical CHSH inequality $h_v$ on `wVec i`: $2, 2, 2, 4$. -/
lemma halfspaceSlack_chshHalfspace_canonChshParam_wVec (i : Fin 4) :
    halfspaceSlack (chshHalfspace canonChshParam) (wVec i) = ![2, 2, 2, 4] i := by
  rw [canonChshParam_def, wVec_eq_vecOfIntRow i, halfspaceSlack_chshHalfspace_symm_vecOfIntRow]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · rw [show chshSlack2Int ((2, 2), (1, 1, 1)) (wInt 0) = 2 by decide]; norm_num
  · rw [show chshSlack2Int ((2, 2), (1, 1, 1)) (wInt 1) = 2 by decide]; norm_num
  · rw [show chshSlack2Int ((2, 2), (1, 1, 1)) (wInt 2) = 2 by decide]; norm_num
  · rw [show chshSlack2Int ((2, 2), (1, 1, 1)) (wInt 3) = 4 by decide]; norm_num

/-- Every new vertex `uVec i` lies on the cutting hyperplane $h_v = 0$. -/
lemma halfspaceSlack_chshHalfspace_canonChshParam_uVec (i : Fin 4) :
    halfspaceSlack (chshHalfspace canonChshParam) (uVec i) = 0 := by
  rw [uVec_eq_convexComb i, halfspaceSlack_apply, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  have hv := chshHalfspace_canonChshParam_slack_canonV
  have hw := halfspaceSlack_chshHalfspace_canonChshParam_wVec i
  rw [halfspaceSlack_apply] at hv hw
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · rw [uWeight_zero]; dsimp at hw; linarith
  · rw [uWeight_one]; dsimp at hw; linarith
  · rw [uWeight_two]; dsimp at hw; linarith
  · rw [uWeight_three]; dsimp at hw; linarith

/-- Every `uVec i` lies in $\overline{\mathrm{CL}}$. -/
lemma uVec_mem_barCLSet (i : Fin 4) : uVec i ∈ barCLSet := by
  obtain ⟨hmem, hpi⟩ := lambda2RepT_liftTargetIdx_mem_classicalPolytopeSet_and_piProj i
  exact (mem_barCLSet_iff _).mpr ⟨_, hmem, hpi⟩

/-- Every `uVec i` lies in $\overline{\mathrm{MP}} = \mathrm{MP} \cap \overline{\mathrm{CL}}$. -/
lemma uVec_mem_barMPSet (i : Fin 4) : uVec i ∈ barMPSet := by
  refine (mem_barMPSet_iff _).mpr ⟨?_, uVec_mem_barCLSet i⟩
  rw [uVec_eq_convexComb i]
  have hcv : canonV ∈ merminPolytopeSet := by
    rw [← merminVertex_canonVParam]; exact merminVertex_mem_merminPolytopeSet _
  have hwv : wVec i ∈ merminPolytopeSet := by
    rw [← merminVertex_wVecParam i]; exact merminVertex_mem_merminPolytopeSet _
  have hconv : Convex ℝ merminPolytopeSet := by
    rw [merminPolytopeSet_def]; exact Convex.convex_polyhedron _
  have hp := uWeight_mem_Icc i
  exact hconv hcv hwv hp.1 (sub_nonneg.mpr hp.2) (by ring)

private lemma invFunOn_chshDualHalfspaceMap_spec {v : NonLocalVec}
    (hv : v ∈ merminT2VertexFinset) :
    ∃ p : ChshParam,
      Function.invFunOn chshDualHalfspaceMap (chshHalfspaces : Set _) v = chshHalfspace p ∧
        merminVertex (chshDualEquiv p).1 = v := by
  have hbij := bijOn_chshDualHalfspaceMap_and_cut.1
  have hex : ∃ a ∈ (chshHalfspaces : Set (Convex.AffineHalfspace ℝ NonLocalVec)),
      chshDualHalfspaceMap a = v := hbij.surjOn hv
  have hmem := Function.invFunOn_mem hex
  have heq := Function.invFunOn_eq hex
  obtain ⟨p, hp⟩ := (mem_chshHalfspaces_iff _).mp hmem
  refine ⟨p, hp.symm, ?_⟩
  rw [← chshDualHalfspaceMap_chshHalfspace p, hp, heq]

/-- Proposition 4.1 DD survival specialization for $\overline{\mathrm{MP}} =
\mathrm{MP} \cap \overline{\mathrm{CL}}$: any combination $p v + (1 - p) w$ of `canonV` with a
Mermin vertex $w$ cut out by `chshHalfspace canonChshParam` that is extreme on a partial subset
`S ⊆ barCLHalfspaces` survives as an extreme point of $\overline{\mathrm{MP}}$. -/
theorem mem_extremePoints_barMPSet_of_dd_cut
    [DecidableEq (Convex.AffineHalfspace ℝ NonLocalVec)]
    {w : NonLocalVec} (hw : w ∈ merminVertexFinset)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (heq : (chshHalfspace canonChshParam).lin (p • canonV + (1 - p) • w) =
      (chshHalfspace canonChshParam).rhs)
    (hgt : 0 < halfspaceSlack (chshHalfspace canonChshParam) w)
    {S : Finset (Convex.AffineHalfspace ℝ NonLocalVec)} (hS : S ⊆ barCLHalfspaces)
    (hex : p • canonV + (1 - p) • w ∈
      (Convex.polyhedron (merminHalfspaces ∪ S)).extremePoints ℝ) :
    p • canonV + (1 - p) • w ∈ barMPSet.extremePoints ℝ := by
  have hbij := bijOn_chshDualHalfspaceMap_and_cut
  have hinv_canon :
      Function.invFunOn chshDualHalfspaceMap (chshHalfspaces : Set _) canonV =
        chshHalfspace canonChshParam := by
    refine hbij.1.injOn ?_ ((mem_chshHalfspaces_iff _).mpr ⟨canonChshParam, rfl⟩) ?_
    · exact Function.invFunOn_mem (hbij.1.surjOn canonV_mem_merminT2VertexFinset)
    · rw [Function.invFunOn_eq (hbij.1.surjOn canonV_mem_merminT2VertexFinset),
        chshDualHalfspaceMap_chshHalfspace, chshDualEquiv_canonChshParam, merminVertex_canonVParam]
  have hsurv := mem_extremePoints_inter_of_dd_conditions
    (H₁ := merminHalfspaces) (H₂ := barCLHalfspaces) (H₂' := chshHalfspaces)
    (V₁ := merminVertexFinset) (V₁' := merminT2VertexFinset) (φ := chshDualHalfspaceMap)
    (fun x hx => merminVertexFinset_eq_union ▸ Finset.mem_union_right _ hx)
    (fun x hx => by
      obtain ⟨q, rfl⟩ := (mem_merminVertexFinset_iff x).mp hx
      rw [← merminPolytopeSet_def]; exact merminVertex_mem_merminPolytopeSet q)
    (fun h hh x hx => by rw [← halfspaceSlack_apply]; exact hbij.2 h hh x hx)
    hbij.1
    (fun h hh x hx => by
      rw [← halfspaceSlack_apply]; exact halfspaceSlack_nonneg_of_mem_sdiff hh hx)
    (fun v' hv' w' hw' hnbr => by
      obtain ⟨pv, hpv, hmv⟩ := invFunOn_chshDualHalfspaceMap_spec hv'
      rw [hpv, ← halfspaceSlack_apply]
      exact t2Bar_neighbor_halfspaceSlack_le_zero pv hw' (hmv ▸ hnbr))
    (fun v' hv' w' hw' hne hnon => by
      obtain ⟨pv, hpv, hmv⟩ := invFunOn_chshDualHalfspaceMap_spec hv'
      obtain ⟨pw, hpw, hmw⟩ := invFunOn_chshDualHalfspaceMap_spec hw'
      rw [hpv, hpw]
      dsimp only
      rw [← halfspaceSlack_apply, ← halfspaceSlack_apply,
        ← halfspaceSlack_apply, ← halfspaceSlack_apply]
      have hcr := crossRatio_nonNeighbor_t2Bar pv pw (by rw [hmv, hmw]; exact hne.symm)
        (by rw [hmv, hmw]; exact hnon)
      rwa [hmv, hmw] at hcr)
    canonV_mem_merminT2VertexFinset hw hp
    (by rw [hinv_canon]; exact heq)
    (by rw [hinv_canon, ← halfspaceSlack_apply]; exact hgt)
  rw [barMPSet_eq_polyhedron]
  exact hsurv.2 S hS hex

/-- **Theorem 4.11**: the four DD representatives $u_0, u_1, u_2, u_3$ are extreme points of
$\overline{\mathrm{MP}}$. -/
theorem uVec_mem_extremePoints_barMPSet (i : Fin 4) :
    uVec i ∈ barMPSet.extremePoints ℝ := by
  classical
  let S : Finset (Convex.AffineHalfspace ℝ NonLocalVec) :=
    insert (chshHalfspace canonChshParam) (tightChshHalfspacesVW i)
  have hS : S ⊆ barCLHalfspaces := by
    intro h hh
    rcases Finset.mem_insert.mp hh with rfl | hmem
    · exact (mem_barCLHalfspaces_iff _).mpr (Or.inl ((mem_chshHalfspaces_iff _).mpr ⟨_, rfl⟩))
    · obtain ⟨p, _, rfl⟩ := (mem_tightChshHalfspacesVW_iff i h).mp hmem
      exact (mem_barCLHalfspaces_iff _).mpr (Or.inl ((mem_chshHalfspaces_iff _).mpr ⟨_, rfl⟩))
  have hmem_poly : uVec i ∈ Convex.polyhedron (merminHalfspaces ∪ S) := by
    have hsub := Convex.polyhedron_anti (Finset.union_subset_union_right hS :
      merminHalfspaces ∪ S ⊆ merminHalfspaces ∪ barCLHalfspaces)
    rw [← barMPSet_eq_polyhedron] at hsub
    exact hsub (uVec_mem_barMPSet i)
  have hact : jointActiveHalfspaces merminHalfspaces canonV (wVec i) ∪ S ⊆
      Convex.activeHalfspaces (merminHalfspaces ∪ S) (uVec i) := by
    intro h hh
    rw [Convex.mem_activeHalfspaces_iff]
    refine ⟨?_, ?_⟩
    · rcases Finset.mem_union.mp hh with hm | hs
      · exact Finset.mem_union_left _ ((mem_jointActiveHalfspaces_iff _ _ _ _).mp hm).1
      · exact Finset.mem_union_right _ hs
    · rcases Finset.mem_union.mp hh with hm | hs
      · obtain ⟨_, hv, hw⟩ := (mem_jointActiveHalfspaces_iff _ _ _ _).mp hm
        rw [uVec_eq_convexComb i, map_add, map_smul, map_smul, hv, hw, smul_eq_mul, smul_eq_mul]
        ring
      · rcases Finset.mem_insert.mp hs with rfl | hmem
        · have hsl := halfspaceSlack_chshHalfspace_canonChshParam_uVec i
          rw [halfspaceSlack_apply] at hsl; linarith
        · have hm2 := (mem_jointActiveHalfspaces_iff chshHalfspaces canonV (wVec i) h).mp
            ((jointActiveHalfspaces_chshHalfspaces_canonV_wVec i).symm ▸ hmem)
          rw [uVec_eq_convexComb i, map_add, map_smul, map_smul, hm2.2.1, hm2.2.2,
            smul_eq_mul, smul_eq_mul]
          ring
  have hrank9 : jointRank (merminHalfspaces ∪ S) (uVec i) (uVec i) =
      Module.finrank ℝ NonLocalVec := by
    have hle : halfspaceLinSpan (jointActiveHalfspaces merminHalfspaces canonV (wVec i) ∪ S) ≤
        halfspaceLinSpan (jointActiveHalfspaces (merminHalfspaces ∪ S) (uVec i) (uVec i)) := by
      rw [halfspaceLinSpan_def, halfspaceLinSpan_def]
      refine iSup₂_le fun h hh => le_iSup₂_of_le h ?_ le_rfl
      rw [jointActiveHalfspaces_self]; exact hact hh
    have hlo : 9 ≤ jointRank (merminHalfspaces ∪ S) (uVec i) (uVec i) := by
      rw [← finrank_uActiveHalfspaces i, jointRank_def]
      exact Submodule.finrank_mono hle
    have hhi : jointRank (merminHalfspaces ∪ S) (uVec i) (uVec i) ≤ 9 := by
      have ht := finrank_halfspaceLinSpan_add_finrank_ker
        (jointActiveHalfspaces (merminHalfspaces ∪ S) (uVec i) (uVec i))
      rw [finrank_nonLocalVec, ← jointRank_def] at ht
      omega
    rw [finrank_nonLocalVec]; omega
  have hex : uVec i ∈ (Convex.polyhedron (merminHalfspaces ∪ S)).extremePoints ℝ :=
    (mem_extremePoints_polyhedron_iff_jointRank_self _ _).mpr ⟨hmem_poly, hrank9⟩
  have hgt : 0 < halfspaceSlack (chshHalfspace canonChshParam) (wVec i) := by
    rw [halfspaceSlack_chshHalfspace_canonChshParam_wVec i]
    fin_cases i <;> norm_num
  have heq : (chshHalfspace canonChshParam).lin
      (uWeight i • canonV + (1 - uWeight i) • wVec i) = (chshHalfspace canonChshParam).rhs := by
    rw [← uVec_eq_convexComb i]
    have hsl := halfspaceSlack_chshHalfspace_canonChshParam_uVec i
    rw [halfspaceSlack_apply] at hsl; linarith
  have hcomb := mem_extremePoints_barMPSet_of_dd_cut (wVec_mem_merminVertexFinset i)
    (uWeight_mem_Icc i) heq hgt hS (by rw [← uVec_eq_convexComb i]; exact hex)
  rwa [← uVec_eq_convexComb i] at hcomb

/-- Every local Clifford translate `cliffordActNonLocal g (uVec i)` ($g \in G$, $i \in
\mathrm{Fin}\,4$) is an extreme point of $\overline{\mathrm{MP}}$. -/
theorem cliffordActNonLocal_uVec_mem_extremePoints_barMPSet
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) (i : Fin 4) :
    cliffordActNonLocal g (uVec i) ∈ barMPSet.extremePoints ℝ :=
  (cliffordActNonLocal_mem_extremePoints_barMPSet_iff hg _).mpr
    (uVec_mem_extremePoints_barMPSet i)

/-! ### 4. Erratum #3 (`uVecPrinted` vs `uVec`) -/

/-- Erratum #3: the printed formula $u_i = p v + (p - 1) w_i$ (`uVecPrinted i`) differs from
`uVec i` for every $i \in \mathrm{Fin}\,4$. -/
theorem uVecPrinted_ne_uVec (i : Fin 4) : uVecPrinted i ≠ uVec i := by
  intro h
  have h1 := congrFun h (jointNonLocal 0 0)
  rw [uVecPrinted_def, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · rw [uWeight_zero, canonV_def, wVec_zero, uVec_zero, mkNonLocalVec_jointNonLocal,
      mkNonLocalVec_jointNonLocal, mkNonLocalVec_jointNonLocal] at h1
    norm_num at h1
  · rw [uWeight_one, canonV_def, wVec_one, uVec_one, mkNonLocalVec_jointNonLocal,
      mkNonLocalVec_jointNonLocal, mkNonLocalVec_jointNonLocal] at h1
    norm_num at h1
  · have h2 := congrFun h (jointNonLocal 1 1)
    rw [uVecPrinted_def, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      uWeight_two, canonV_def, wVec_two, uVec_two, mkNonLocalVec_jointNonLocal,
      mkNonLocalVec_jointNonLocal, mkNonLocalVec_jointNonLocal] at h2
    norm_num at h2
  · have h3 := congrFun h (jointNonLocal 0 1)
    rw [uVecPrinted_def, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      uWeight_three, canonV_def, wVec_three, uVec_three, mkNonLocalVec_jointNonLocal,
      mkNonLocalVec_jointNonLocal, mkNonLocalVec_jointNonLocal] at h3
    norm_num at h3

/-- Erratum #3: for $i \in \{0, 1, 3\}$, `uVecPrinted i` violates a Mermin inequality and
therefore does not belong to $\overline{\mathrm{MP}}$. -/
theorem uVecPrinted_notMem_barMPSet {i : Fin 4} (hi : i ≠ 2) :
    uVecPrinted i ∉ barMPSet := by
  intro hmem
  have hmp : uVecPrinted i ∈ Convex.polyhedron merminHalfspaces :=
    merminPolytopeSet_def ▸ ((mem_barMPSet_iff _).mp hmem).1
  rw [Convex.mem_polyhedron_iff] at hmp
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl
  · have hge := hmp (merminHalfspace (nonLocalStabParamOf 3 1 1))
      ((mem_merminHalfspaces_iff _).mpr ⟨_, rfl⟩)
    rw [merminHalfspace_rhs, merminHalfspace_lin_eq_linOfIntRow, linOfIntRow_apply,
      show merminRowInt 3 1 1 = ![0, -1, 0, 0, 0, -1, -1, 0, 0] by decide] at hge
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, nlAt_eq_jointNonLocal_div_mod,
      uVecPrinted_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uWeight_zero, canonV_def,
      wVec_zero, mkNonLocalVec_jointNonLocal] at hge
    norm_num at hge
  · have hge := hmp (merminHalfspace (nonLocalStabParamOf 0 1 1))
      ((mem_merminHalfspaces_iff _).mpr ⟨_, rfl⟩)
    rw [merminHalfspace_rhs, merminHalfspace_lin_eq_linOfIntRow, linOfIntRow_apply,
      show merminRowInt 0 1 1 = ![0, -1, 0, -1, 0, 0, 0, 0, 1] by decide] at hge
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, nlAt_eq_jointNonLocal_div_mod,
      uVecPrinted_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uWeight_one, canonV_def,
      wVec_one, mkNonLocalVec_jointNonLocal] at hge
    norm_num at hge
  · exact absurd rfl hi
  · have hge := hmp (merminHalfspace (nonLocalStabParamOf 0 1 1))
      ((mem_merminHalfspaces_iff _).mpr ⟨_, rfl⟩)
    rw [merminHalfspace_rhs, merminHalfspace_lin_eq_linOfIntRow, linOfIntRow_apply,
      show merminRowInt 0 1 1 = ![0, -1, 0, -1, 0, 0, 0, 0, 1] by decide] at hge
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, nlAt_eq_jointNonLocal_div_mod,
      uVecPrinted_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uWeight_three, canonV_def,
      wVec_three, mkNonLocalVec_jointNonLocal] at hge
    norm_num at hge

/-- Erratum #3 nuance: at $i = 2$, the printed vector `uVecPrinted 2` (despite differing from
`uVec 2`) actually lies inside $\overline{\mathrm{MP}}$ as the average of four deterministic
vertices. -/
theorem uVecPrinted_two_mem_barMPSet : uVecPrinted 2 ∈ barMPSet := by
  refine (mem_barMPSet_iff _).mpr ⟨?_, ?_⟩
  · let nw2 : NonLocalVec := vecOfIntRow (rawMerminVecInt (Sum.inl 4, (0, 0, 0)))
    have hnw2_eq : nw2 = -wVec 2 := by
      ext a
      obtain ⟨k, rfl⟩ := nlAt_surjective a
      dsimp only [nw2]
      rw [Pi.neg_apply, wVec_eq_vecOfIntRow 2, vecOfIntRow_nlAt, vecOfIntRow_nlAt]
      have hdec : rawMerminVecInt (Sum.inl 4, (0, 0, 0)) = fun j => -wInt 2 j := by decide
      rw [hdec]
      dsimp only
      rw [Int.cast_neg]
    have hnw2_mem : nw2 ∈ merminPolytopeSet := by
      dsimp only [nw2]
      rw [← merminVertex_eq_vecOfIntRow (Sum.inl 4, (0, 0, 0))]
      exact merminVertex_mem_merminPolytopeSet _
    have hcv : canonV ∈ merminPolytopeSet := by
      rw [← merminVertex_canonVParam]; exact merminVertex_mem_merminPolytopeSet _
    have hu2 : uVecPrinted 2 = (1 / 2 : ℝ) • canonV + (1 / 2 : ℝ) • nw2 := by
      rw [uVecPrinted_def, uWeight_two, hnw2_eq]
      ext a; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hconv : Convex ℝ merminPolytopeSet := by
      rw [merminPolytopeSet_def]; exact Convex.convex_polyhedron _
    rw [hu2]
    exact hconv hcv hnw2_mem (by norm_num) (by norm_num) (by norm_num)
  · rw [barCLSet_eq_convexHull]
    let d0 := piProj (detVertexOfVec6 ![0, 0, 0, 0, 0, 0])
    let d1 := piProj (detVertexOfVec6 ![0, 0, 0, 0, 0, 1])
    let d2 := piProj (detVertexOfVec6 ![0, 1, 0, 1, 0, 0])
    let d3 := piProj (detVertexOfVec6 ![0, 1, 1, 0, 0, 1])
    have hd_mem (z : Fin 6 → ZMod 2) :
        piProj (detVertexOfVec6 z) ∈ (detProjVertexFinset : Set NonLocalVec) :=
      Finset.mem_coe.mpr (piProj_detVertexOfVec6_mem_detProjVertexFinset z)
    have hsum_mem :
        ((1 / 4 : ℝ) • d0 + (1 / 4 : ℝ) • d1 + (1 / 4 : ℝ) • d2 + (1 / 4 : ℝ) • d3) ∈
          convexHull ℝ (detProjVertexFinset : Set NonLocalVec) := by
      have hconv := convex_convexHull ℝ (detProjVertexFinset : Set NonLocalVec)
      have hm0 := subset_convexHull ℝ _ (hd_mem ![0, 0, 0, 0, 0, 0])
      have hm1 := subset_convexHull ℝ _ (hd_mem ![0, 0, 0, 0, 0, 1])
      have hm2 := subset_convexHull ℝ _ (hd_mem ![0, 1, 0, 1, 0, 0])
      have hm3 := subset_convexHull ℝ _ (hd_mem ![0, 1, 1, 0, 0, 1])
      have h01 : ((1 / 2 : ℝ) • d0 + (1 / 2 : ℝ) • d1) ∈
          convexHull ℝ (detProjVertexFinset : Set NonLocalVec) :=
        hconv hm0 hm1 (by norm_num) (by norm_num) (by norm_num)
      have h23 : ((1 / 2 : ℝ) • d2 + (1 / 2 : ℝ) • d3) ∈
          convexHull ℝ (detProjVertexFinset : Set NonLocalVec) :=
        hconv hm2 hm3 (by norm_num) (by norm_num) (by norm_num)
      have hall :
          (1 / 2 : ℝ) • ((1 / 2 : ℝ) • d0 + (1 / 2 : ℝ) • d1) +
            (1 / 2 : ℝ) • ((1 / 2 : ℝ) • d2 + (1 / 2 : ℝ) • d3) ∈
          convexHull ℝ (detProjVertexFinset : Set NonLocalVec) :=
        hconv h01 h23 (by norm_num) (by norm_num) (by norm_num)
      convert hall using 1; module
    have heq : uVecPrinted 2 =
        (1 / 4 : ℝ) • d0 + (1 / 4 : ℝ) • d1 + (1 / 4 : ℝ) • d2 + (1 / 4 : ℝ) • d3 := by
      ext a
      obtain ⟨⟨r, c⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
      have hsymm : nonLocalPauliEquiv.symm (r, c) = jointNonLocal r c := rfl
      have hdet (z : Fin 6 → ZMod 2) (i j : Fin 3) :
          piProj (detVertexOfVec6 z) (jointNonLocal i j) =
            (-1 : ℝ) ^ (z (Fin.castAdd 3 i) + z (Fin.natAdd 3 j)).val := by
        rw [piProj_apply,
          show (jointNonLocal i j).toNonZeroPauli = jointNonLocalPauli i j from rfl,
          detVertexOfVec6_joint]
      have hpow (a b : ZMod 2) : (-1 : ℝ) ^ (a + b).val = if a = b then 1 else -1 := by
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
          simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]
      rw [hsymm]
      simp only [uVecPrinted_def, uWeight_two, canonV_def, wVec_two, d0, d1, d2, d3, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mkNonLocalVec_jointNonLocal, hdet, hpow]
      fin_cases r <;> fin_cases c <;> simp [Fin.castAdd, Fin.natAdd] <;> norm_num
    rwa [heq]

end Papers.arxiv_2312_10734
