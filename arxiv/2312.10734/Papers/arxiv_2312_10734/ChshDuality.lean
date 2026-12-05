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

public import PaperLib.Geometry.Convex.DoubleDescription
public import Papers.arxiv_2312_10734.ChshHalfspaces

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $H$-Representation of $\overline{\mathrm{CL}}$ and CHSH–$\bar T_2$ Duality

This module establishes the complete affine halfspace descriptions of the projected classical
polytope $\overline{\mathrm{CL}}$ and the intersection polytope
$\overline{\mathrm{MP}} = \mathrm{MP} \cap \overline{\mathrm{CL}}$, together with the boundary
intersection cardinalities, CHSH slack evaluations on $\bar T_1$ and $\bar T_2$ Mermin vertices,
unique outcome-assignment extension $\tilde\gamma$, canonical duality bijection
$\phi : H'_2 \to V'_1$, single-vertex violation property, and exact tightness counts ($8$ of type
$\bar T_1$ and $16$ of type $\bar T_2$), under standard Lean axioms.

## Main declarations

- `barCLSet_subset_polyhedron`, `barCLSet_eq_polyhedron`,
  `merminPolytopeSet_subset_polyhedron_nnHalfspaces`, `barMPSet_eq_polyhedron`,
  `barMPSet_eq_polyhedron_chsh`:
  constructive $H$-descriptions $\overline{\mathrm{CL}} = P(H_{\mathrm{CHSH}} \cup H_{\mathrm{NN}})$
  and $\overline{\mathrm{MP}} = P(H_{\mathrm{MP}} \cup H_{\mathrm{CHSH}} \cup H_{\mathrm{NN}})
  = P(H_{\mathrm{MP}} \cup H_{\mathrm{CHSH}})$.
- `halfspaceSlack_chshHalfspace_merminVertex`, `card_inter_cncBoundary_of_mem_t1BarCncFinset`,
  `card_inter_cncBoundary_of_mem_t2BarCncFinset`:
  homogenized CHSH evaluation $h \cdot v$ on Mermin vertices and intersection cardinalities
  $|\Omega \cap \partial\Omega'| \in \{0, 2\}$ ($\bar T_1$) and $\{2, 4\}$ ($\bar T_2$).
- `merminVertex_mem_merminPolytopeSet`, `halfspaceSlack_chshHalfspace_mem_of_t1Bar`,
  `merminT1VertexFinset_subset_barCLSet`:
  feasibility of all $120$ Mermin vertices in $\mathrm{MP}$ and containment of all $48$ $\bar T_1$
  vertices in $\overline{\mathrm{CL}}$.
- `halfspaceSlack_chshHalfspace_eq_neg_two_iff_of_t2Bar`,
  `halfspaceSlack_chshHalfspace_eq_zero_iff_of_t2Bar`,
  `halfspaceSlack_chshHalfspace_mem_pos_of_t2Bar`,
  `existsUnique_merminVertexParam_extending_chshParam`, `chshDualEquiv`, `chshDualHalfspaceMap`,
  `bijOn_chshDualHalfspaceMap_and_cut`, `halfspaceSlack_nonneg_of_mem_sdiff`,
  `halfspaceSlack_chshHalfspace_lt_zero_iff`, `card_merminT1VertexFinset_tight_chsh`,
  `card_merminT2VertexFinset_tight_chsh`:
  CHSH slack trichotomy on $\bar T_2$ vertices, unique outcome extension $\tilde\gamma$, duality
  bijection $\phi : H'_2 \to V'_1$, single-vertex cut property, and tightness counts ($8$ and $16$).

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 2.2 (lines 532–538): $H$-representation of $\overline{\mathrm{CL}}$ by $72$ CHSH and
    $18$ NN inequalities, and $\overline{\mathrm{MP}} = \mathrm{MP} \cap \overline{\mathrm{CL}}$.
  - Section 4.1 (lines 812–950), Equation (20), Lemma 4.2, and Proposition 4.3
    (`\label{pro:type1-classical}`, first claim): CHSH evaluation on Mermin vertices, boundary
    intersection sizes, and classicality of $\bar T_1$ vertices.
  - Section 4.2 (lines 953–1058), Lemma 4.4, Lemma 4.5, Proposition 4.6, and Lemma 4.7: $\bar
    T_2$ CHSH duality, unique extension, single-vertex cut
    bijection, and tight vertex counts.
-/

public section

namespace Papers.arxiv_2312_10734

private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := by rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := by rfl

private lemma neg_one_pow_real_zmod2_add_one (s : ZMod 2) :
    (-1 : ℝ) ^ (s + 1).val = -((-1 : ℝ) ^ s.val) := by
  rcases zmod2_cases s with rfl | rfl <;> simp [show (1 + 1 : ZMod 2) = 0 from rfl]

private lemma zmod2_eq_add_one_iff (x y : ZMod 2) : x = y + 1 ↔ x + y = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide

/-! ### 1. Constructive $H$-Representation of $\overline{\mathrm{CL}}$ and
$\overline{\mathrm{MP}}$ -/

private lemma four_pm_one_odd_prod_ge_neg_two {x1 x2 x3 x4 : ℝ}
    (h1 : x1 = 1 ∨ x1 = -1) (h2 : x2 = 1 ∨ x2 = -1)
    (h3 : x3 = 1 ∨ x3 = -1) (h4 : x4 = 1 ∨ x4 = -1)
    (hprod : x1 * x2 * x3 * x4 = -1) :
    -2 ≤ x1 + x2 + x3 + x4 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;>
    (ring_nf at hprod; linarith)

private lemma neg_one_pow_zmod2_eq_one_or_neg_one (a : ZMod 2) :
    (-1 : ℝ) ^ a.val = 1 ∨ (-1 : ℝ) ^ a.val = -1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

private lemma filter_cncBoundary_nonLocal (p : ChshParam) :
    ∀ a ∈ cncBoundary p.Ω, IsNonLocalPauli a := by
  obtain ⟨i, j, hΩ⟩ := (mem_t2BarCncFinset_iff_exists p.Ω).mp p.hΩ
  rw [← hΩ]
  have hd : ∀ i j : Fin 3, ∀ a ∈ cncBoundary (t2BarCncOf i j), IsNonLocalPauli a := by decide
  exact hd i j

private lemma chshHalfspace_lin_eq_sum_boundary (p : ChshParam) (y : NonLocalVec) :
    (chshHalfspace p).lin y =
      ∑ a ∈ (cncBoundary p.Ω).attach,
        (-1 : ℝ) ^ (p.γ a.1).val * y ⟨a.1, filter_cncBoundary_nonLocal p a.1 a.2⟩ := by
  rw [chshHalfspace_lin_apply]
  have hsub :
      (∑ b : NonLocalPauli,
          (if b.1 ∈ cncBoundary p.Ω then (-1 : ℝ) ^ (p.γ b.1).val else 0) * y b) =
        ∑ b ∈ Finset.univ.filter (fun b : NonLocalPauli => b.1 ∈ cncBoundary p.Ω),
          (-1 : ℝ) ^ (p.γ b.1).val * y b := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b.1 ∈ cncBoundary p.Ω <;> simp [hb]
  rw [hsub]
  refine Finset.sum_bij
    (fun (b : NonLocalPauli) (hb : b ∈ Finset.univ.filter (fun b => b.1 ∈ cncBoundary p.Ω)) =>
      ⟨b.1, (Finset.mem_filter.mp hb).2⟩)
    (fun _ _ => Finset.mem_attach _ _)
    (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
    (fun a _ =>
      let b : NonLocalPauli := ⟨a.1, filter_cncBoundary_nonLocal p a.1 a.2⟩
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, a.2⟩, rfl⟩)
    (fun _ _ => rfl)

private lemma sum_cncBoundary_t2Bar_eq {α : Type*} [AddCommMonoid α]
    (i0 j0 : Fin 3) (f : PauliIdx → α) :
    (∑ a ∈ (cncBoundary (t2BarCncOf i0 j0)).attach, f a.1) =
      f (jointNonLocal (fin3OtherTwo i0).1 (fin3OtherTwo j0).1).1 +
      f (jointNonLocal (fin3OtherTwo i0).1 (fin3OtherTwo j0).2).1 +
      f (jointNonLocal (fin3OtherTwo i0).2 (fin3OtherTwo j0).1).1 +
      f (jointNonLocal (fin3OtherTwo i0).2 (fin3OtherTwo j0).2).1 := by
  let pts : Fin 3 → Fin 3 → PauliIdx × PauliIdx × PauliIdx × PauliIdx := fun i j =>
    ((jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1,
     (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1,
     (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).1).1,
     (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).2).1)
  have hd : ∀ i j : Fin 3,
      cncBoundary (t2BarCncOf i j) =
        ({(pts i j).1, (pts i j).2.1, (pts i j).2.2.1, (pts i j).2.2.2} : Finset PauliIdx) ∧
      (pts i j).1 ≠ (pts i j).2.1 ∧ (pts i j).1 ≠ (pts i j).2.2.1 ∧
      (pts i j).1 ≠ (pts i j).2.2.2 ∧ (pts i j).2.1 ≠ (pts i j).2.2.1 ∧
      (pts i j).2.1 ≠ (pts i j).2.2.2 ∧ (pts i j).2.2.1 ≠ (pts i j).2.2.2 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  rcases hd i0 j0 with ⟨hb, h12, h13, h14, h23, h24, h34⟩
  rw [Finset.sum_attach (cncBoundary (t2BarCncOf i0 j0)) f, hb,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [pts, add_assoc]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

private lemma chshHalfspace_lin_t2Bar_eq (p : ChshParam) (i0 j0 : Fin 3)
    (hpΩ : p.Ω = t2BarCncOf i0 j0) (y : NonLocalVec) :
    (chshHalfspace p).lin y =
      (-1 : ℝ) ^ (p.γ (jointNonLocal (fin3OtherTwo i0).1 (fin3OtherTwo j0).1).1).val *
        y (jointNonLocal (fin3OtherTwo i0).1 (fin3OtherTwo j0).1) +
      (-1 : ℝ) ^ (p.γ (jointNonLocal (fin3OtherTwo i0).1 (fin3OtherTwo j0).2).1).val *
        y (jointNonLocal (fin3OtherTwo i0).1 (fin3OtherTwo j0).2) +
      (-1 : ℝ) ^ (p.γ (jointNonLocal (fin3OtherTwo i0).2 (fin3OtherTwo j0).1).1).val *
        y (jointNonLocal (fin3OtherTwo i0).2 (fin3OtherTwo j0).1) +
      (-1 : ℝ) ^ (p.γ (jointNonLocal (fin3OtherTwo i0).2 (fin3OtherTwo j0).2).1).val *
        y (jointNonLocal (fin3OtherTwo i0).2 (fin3OtherTwo j0).2) := by
  let f : PauliIdx → ℝ := fun a =>
    if ha : IsNonLocalPauli a then (-1 : ℝ) ^ (p.γ a).val * y ⟨a, ha⟩ else 0
  have h1 : (chshHalfspace p).lin y = ∑ a ∈ (cncBoundary p.Ω).attach, f a.1 := by
    rw [chshHalfspace_lin_eq_sum_boundary]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [f, filter_cncBoundary_nonLocal p a.1 a.2, ↓reduceDIte]
  have hf : ∀ u v : Fin 3,
      f (jointNonLocal u v).1 =
        (-1 : ℝ) ^ (p.γ (jointNonLocal u v).1).val * y (jointNonLocal u v) :=
    fun u v => by simp only [f, (jointNonLocal u v).2, ↓reduceDIte, Subtype.coe_eta]
  rw [h1, hpΩ, sum_cncBoundary_t2Bar_eq, hf, hf, hf, hf]

private lemma detProjVertexFinset_subset_polyhedron_barCLHalfspaces :
    (detProjVertexFinset : Set NonLocalVec) ⊆ Convex.polyhedron barCLHalfspaces := by
  intro y hy
  obtain ⟨r, s, rfl⟩ := (mem_detProjVertexFinset_iff y).mp (Finset.mem_coe.mp hy)
  rw [Convex.mem_polyhedron_iff]
  intro h hh
  rcases (mem_barCLHalfspaces_iff h).mp hh with hchsh | hnn
  · obtain ⟨p, rfl⟩ := (mem_chshHalfspaces_iff h).mp hchsh
    obtain ⟨i, j, hpΩ⟩ := (mem_t2BarCncFinset_iff_exists p.Ω).mp p.hΩ
    rw [chshHalfspace_rhs, chshHalfspace_lin_t2Bar_eq p i j hpΩ.symm]
    set r2 := fin3OtherTwo i; set c2 := fin3OtherTwo j
    simp only [piProj_apply, jointNonLocal_toNonZeroPauli, detVertexOfBits_joint,
      ← neg_one_pow_real_zmod2_add]
    set b1 := (jointNonLocal r2.1 c2.1).1; set b2 := (jointNonLocal r2.1 c2.2).1
    set d1 := (jointNonLocal r2.2 c2.1).1; set d2 := (jointNonLocal r2.2 c2.2).1
    have hodd_sum : p.γ b1 + p.γ b2 + p.γ d1 + p.γ d2 = 1 := by
      have ho := p.hodd
      rw [← hpΩ, ← Finset.sum_attach (cncBoundary (t2BarCncOf i j)) p.γ,
        sum_cncBoundary_t2Bar_eq] at ho
      exact ho
    have h20 : (2 : ZMod 2) = 0 := rfl
    have hexp :
        (p.γ b1 + (r r2.1 + s c2.1)) + (p.γ b2 + (r r2.1 + s c2.2)) +
          (p.γ d1 + (r r2.2 + s c2.1)) + (p.γ d2 + (r r2.2 + s c2.2)) = 1 := by
      calc (p.γ b1 + (r r2.1 + s c2.1)) + (p.γ b2 + (r r2.1 + s c2.2)) +
            (p.γ d1 + (r r2.2 + s c2.1)) + (p.γ d2 + (r r2.2 + s c2.2))
          = (p.γ b1 + p.γ b2 + p.γ d1 + p.γ d2) +
              2 * (r r2.1 + r r2.2 + s c2.1 + s c2.2) := by ring
        _ = 1 := by rw [hodd_sum, h20, zero_mul, add_zero]
    refine four_pm_one_odd_prod_ge_neg_two
      (neg_one_pow_zmod2_eq_one_or_neg_one _)
      (neg_one_pow_zmod2_eq_one_or_neg_one _)
      (neg_one_pow_zmod2_eq_one_or_neg_one _)
      (neg_one_pow_zmod2_eq_one_or_neg_one _) ?_
    rw [← neg_one_pow_real_zmod2_add, ← neg_one_pow_real_zmod2_add,
      ← neg_one_pow_real_zmod2_add, hexp]
    norm_num
  · obtain ⟨a, t, rfl⟩ := (mem_nnHalfspaces_iff h).mp hnn
    rw [nnHalfspace_rhs, nnHalfspace_lin_apply]
    obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    change -1 ≤ (-1 : ℝ) ^ t.val * detVertexOfBits r s (jointNonLocalPauli i j)
    rw [detVertexOfBits_joint, ← neg_one_pow_real_zmod2_add]
    rcases neg_one_pow_zmod2_eq_one_or_neg_one (t + (r i + s j)) with h1 | h1 <;> linarith

/-- Every point of $\overline{\mathrm{CL}}$ satisfies all $90$ halfspaces in `barCLHalfspaces`. -/
theorem barCLSet_subset_polyhedron : barCLSet ⊆ Convex.polyhedron barCLHalfspaces := by
  rw [barCLSet_eq_convexHull]
  exact convexHull_min detProjVertexFinset_subset_polyhedron_barCLHalfspaces
    (Convex.convex_polyhedron barCLHalfspaces)

private lemma abs_apply_le_one_of_mem_polyhedron_nnHalfspaces {y : NonLocalVec}
    (hy : y ∈ Convex.polyhedron nnHalfspaces) (a : NonLocalPauli) :
    |y a| ≤ 1 := by
  rw [Convex.mem_polyhedron_iff] at hy
  have h0 := hy (nnHalfspace a 0) ((mem_nnHalfspaces_iff _).mpr ⟨a, 0, rfl⟩)
  have h1 := hy (nnHalfspace a 1) ((mem_nnHalfspaces_iff _).mpr ⟨a, 1, rfl⟩)
  simp only [nnHalfspace_rhs, nnHalfspace_lin_apply, zmod2_val_zero, zmod2_val_one, pow_zero,
    pow_one] at h0 h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma chsh_ordered_minor_ge_neg_two {y : NonLocalVec}
    (hy : y ∈ Convex.polyhedron chshHalfspaces) (i0 j0 : Fin 3)
    (c1 c2 c3 : ZMod 2) :
    -2 ≤ (-1 : ℝ) ^ c1.val * y (jointNonLocal (fin3OtherTwo i0).1 (fin3OtherTwo j0).1) +
      (-1 : ℝ) ^ c2.val * y (jointNonLocal (fin3OtherTwo i0).1 (fin3OtherTwo j0).2) +
      (-1 : ℝ) ^ c3.val * y (jointNonLocal (fin3OtherTwo i0).2 (fin3OtherTwo j0).1) +
      (-1 : ℝ) ^ (c1 + c2 + c3 + 1).val *
        y (jointNonLocal (fin3OtherTwo i0).2 (fin3OtherTwo j0).2) := by
  let p : ChshParam := chshParamEquiv.symm ((i0, j0), (c1, c2, c3))
  have hmem := Convex.mem_polyhedron_iff.mp hy (chshHalfspace p)
    ((mem_chshHalfspaces_iff _).mpr ⟨p, rfl⟩)
  rw [chshHalfspace_rhs, chshHalfspace_lin_t2Bar_eq p i0 j0
    (chshParamEquiv_symm_Ω (i0, j0) (c1, c2, c3)),
    chshParamEquiv_symm_γ (i0, j0) (c1, c2, c3)] at hmem
  have hvals : ∀ (i j : Fin 3) (x1 x2 x3 : ZMod 2),
      mkChshGamma i j (x1, x2, x3) (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1 =
        x1 ∧
      mkChshGamma i j (x1, x2, x3) (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1 =
        x2 ∧
      mkChshGamma i j (x1, x2, x3) (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).1).1 =
        x3 ∧
      mkChshGamma i j (x1, x2, x3) (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).2).1 =
        x1 + x2 + x3 + 1 := by
    decide
  have hv := hvals i0 j0 c1 c2 c3
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2] at hmem
  linarith

private lemma chsh_abs_add_abs_sub_le_two {y : NonLocalVec}
    (hy : y ∈ Convex.polyhedron barCLHalfspaces) (i1 i2 : Fin 3) {j1 j2 : Fin 3}
    (hj : j1 ≠ j2) :
    |y (jointNonLocal i1 j1) + y (jointNonLocal i1 j2)| +
      |y (jointNonLocal i2 j1) - y (jointNonLocal i2 j2)| ≤ 2 := by
  have hy_chsh : y ∈ Convex.polyhedron chshHalfspaces :=
    Convex.polyhedron_anti (by intro h hh; exact (mem_barCLHalfspaces_iff h).mpr (Or.inl hh)) hy
  have hy_nn : y ∈ Convex.polyhedron nnHalfspaces :=
    Convex.polyhedron_anti (by intro h hh; exact (mem_barCLHalfspaces_iff h).mpr (Or.inr hh)) hy
  by_cases hi : i1 = i2
  · subst hi
    have hb1 := abs_le.mp (abs_apply_le_one_of_mem_polyhedron_nnHalfspaces hy_nn
      (jointNonLocal i1 j1))
    have hb2 := abs_le.mp (abs_apply_le_one_of_mem_polyhedron_nnHalfspaces hy_nn
      (jointNonLocal i1 j2))
    rcases le_total 0 (y (jointNonLocal i1 j1) + y (jointNonLocal i1 j2)) with h1 | h1 <;>
      rcases le_total 0 (y (jointNonLocal i1 j1) - y (jointNonLocal i1 j2)) with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
    · rw [abs_of_nonneg h1, abs_of_nonpos h2]; linarith
    · rw [abs_of_nonpos h1, abs_of_nonneg h2]; linarith
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith
  · have hex_i : ∃ i0 : Fin 3,
        (fin3OtherTwo i0 = (i1, i2) ∨ fin3OtherTwo i0 = (i2, i1)) := by
      fin_cases i1 <;> fin_cases i2
      all_goals first | exact absurd rfl hi | decide
    have hex_j : ∃ j0 : Fin 3,
        (fin3OtherTwo j0 = (j1, j2) ∨ fin3OtherTwo j0 = (j2, j1)) := by
      fin_cases j1 <;> fin_cases j2
      all_goals first | exact absurd rfl hj | decide
    obtain ⟨i0, hi0⟩ := hex_i
    obtain ⟨j0, hj0⟩ := hex_j
    have hsign : ∀ s1 s2 : ZMod 2,
        (-1 : ℝ) ^ s1.val * (y (jointNonLocal i1 j1) + y (jointNonLocal i1 j2)) +
          (-1 : ℝ) ^ s2.val * (y (jointNonLocal i2 j1) - y (jointNonLocal i2 j2)) ≤ 2 := by
      intro s1 s2
      rcases hi0 with hi_ord | hi_rev <;> rcases hj0 with hj_ord | hj_rev
      · have hm := chsh_ordered_minor_ge_neg_two hy_chsh i0 j0 (s1 + 1) (s1 + 1) (s2 + 1)
        have heq : (s1 + 1) + (s1 + 1) + (s2 + 1) + 1 = s2 := by
          rcases zmod2_cases s1 with rfl | rfl <;> rcases zmod2_cases s2 with rfl | rfl <;> decide
        simp only [hi_ord, hj_ord, heq, neg_one_pow_real_zmod2_add_one] at hm
        linarith
      · have hm := chsh_ordered_minor_ge_neg_two hy_chsh i0 j0 (s1 + 1) (s1 + 1) s2
        have heq : (s1 + 1) + (s1 + 1) + s2 + 1 = s2 + 1 := by
          rcases zmod2_cases s1 with rfl | rfl <;> rcases zmod2_cases s2 with rfl | rfl <;> decide
        simp only [hi_ord, hj_rev, heq, neg_one_pow_real_zmod2_add_one] at hm
        linarith
      · have hm := chsh_ordered_minor_ge_neg_two hy_chsh i0 j0 (s2 + 1) s2 (s1 + 1)
        have heq : (s2 + 1) + s2 + (s1 + 1) + 1 = s1 + 1 := by
          rcases zmod2_cases s1 with rfl | rfl <;> rcases zmod2_cases s2 with rfl | rfl <;> decide
        simp only [hi_rev, hj_ord, heq, neg_one_pow_real_zmod2_add_one] at hm
        linarith
      · have hm := chsh_ordered_minor_ge_neg_two hy_chsh i0 j0 s2 (s2 + 1) (s1 + 1)
        have heq : s2 + (s2 + 1) + (s1 + 1) + 1 = s1 + 1 := by
          rcases zmod2_cases s1 with rfl | rfl <;> rcases zmod2_cases s2 with rfl | rfl <;> decide
        simp only [hi_rev, hj_rev, heq, neg_one_pow_real_zmod2_add_one] at hm
        linarith
    rcases le_total 0 (y (jointNonLocal i1 j1) + y (jointNonLocal i1 j2)) with h1 | h1 <;>
      rcases le_total 0 (y (jointNonLocal i2 j1) - y (jointNonLocal i2 j2)) with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]; simpa using hsign 0 0
    · rw [abs_of_nonneg h1, abs_of_nonpos h2]; simpa using hsign 0 1
    · rw [abs_of_nonpos h1, abs_of_nonneg h2]; simpa using hsign 1 0
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]; simpa using hsign 1 1

private def bobSignClass : Fin 4 → Fin 3 → ZMod 2
  | 0 => ![0, 0, 0]
  | 1 => ![0, 0, 1]
  | 2 => ![0, 1, 0]
  | 3 => ![1, 0, 0]

private lemma cube_sum_weights_eq_one (c : Fin 3 → ℝ) :
    (∑ r : Fin 3 → ZMod 2, ∏ i : Fin 3, ((1 + (-1 : ℝ) ^ (r i).val * c i) / 2)) = 1 := by
  have hps := Fintype.prod_sum (fun i (b : ZMod 2) => ((1 + (-1 : ℝ) ^ b.val * c i) / 2))
  rw [← hps]
  refine Finset.prod_eq_one fun i _ => ?_
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [zmod2_val_zero, zmod2_val_one, pow_zero, pow_one]
  ring

private lemma cube_sum_coord_eq (c : Fin 3 → ℝ) (i0 : Fin 3) :
    (∑ r : Fin 3 → ZMod 2,
        (∏ i : Fin 3, ((1 + (-1 : ℝ) ^ (r i).val * c i) / 2)) * (-1 : ℝ) ^ (r i0).val) =
      c i0 := by
  let f : Fin 3 → ZMod 2 → ℝ := fun i b =>
    ((1 + (-1 : ℝ) ^ b.val * c i) / 2) * if i = i0 then (-1 : ℝ) ^ b.val else 1
  have hterm : ∀ r : Fin 3 → ZMod 2,
      (∏ i : Fin 3, ((1 + (-1 : ℝ) ^ (r i).val * c i) / 2)) * (-1 : ℝ) ^ (r i0).val =
        ∏ i : Fin 3, f i (r i) := by
    intro r
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq']
    simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum f]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have hi0 : (∑ b : ZMod 2, f i0 b) = c i0 := by
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [f, ↓reduceIte, zmod2_val_zero, zmod2_val_one, pow_zero, pow_one]
    ring
  have hrest : (∏ i ∈ Finset.univ.erase i0, ∑ b : ZMod 2, f i b) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [f, hne, ↓reduceIte, mul_one, zmod2_val_zero, zmod2_val_one, pow_zero, pow_one]
    ring
  rw [hi0, hrest, mul_one]

private noncomputable def max3 (f : Fin 3 → ℝ) : ℝ := max (f 0) (max (f 1) (f 2))

private lemma le_max3 (f : Fin 3 → ℝ) (i : Fin 3) : f i ≤ max3 f := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma max3_le {f : Fin 3 → ℝ} {B : ℝ} (hB : ∀ i : Fin 3, f i ≤ B) : max3 f ≤ B :=
  max_le (hB 0) (max_le (hB 1) (hB 2))

private lemma max3_nonneg {f : Fin 3 → ℝ} (hf : ∀ i : Fin 3, 0 ≤ f i) : 0 ≤ max3 f :=
  le_trans (hf 0) (le_max3 f 0)

private lemma max3_add2_le {a b : Fin 3 → ℝ} {B : ℝ}
    (h : ∀ i1 i2 : Fin 3, a i1 + b i2 ≤ B) : max3 a + max3 b ≤ B := by
  suffices max3 a ≤ B - max3 b by linarith
  apply max3_le; intro i1
  suffices max3 b ≤ B - a i1 by linarith
  apply max3_le; intro i2
  linarith [h i1 i2]

private lemma max3_add3_le {a b c : Fin 3 → ℝ} {B : ℝ}
    (h : ∀ i1 i2 i3 : Fin 3, a i1 + b i2 + c i3 ≤ B) : max3 a + max3 b + max3 c ≤ B := by
  suffices max3 a ≤ B - max3 b - max3 c by linarith
  apply max3_le; intro i1
  suffices max3 b ≤ B - a i1 - max3 c by linarith
  apply max3_le; intro i2
  suffices max3 c ≤ B - a i1 - b i2 by linarith
  apply max3_le; intro i3
  linarith [h i1 i2 i3]

private lemma polyhedron_barCLHalfspaces_subset_barCLSet :
    Convex.polyhedron barCLHalfspaces ⊆ barCLSet := by
  intro y hy
  let Y : Fin 3 → Fin 3 → ℝ := fun i j => y (jointNonLocal i j)
  let p1 := max3 (fun i => |Y i 0 + Y i 1| / 2)
  let m1 := max3 (fun i => |Y i 0 - Y i 1| / 2)
  let p2 := max3 (fun i => |Y i 0 + Y i 2| / 2)
  let m2 := max3 (fun i => |Y i 0 - Y i 2| / 2)
  let p3 := max3 (fun i => |Y i 1 + Y i 2| / 2)
  let m3 := max3 (fun i => |Y i 1 - Y i 2| / 2)
  have hpm : ∀ {j1 j2 : Fin 3}, j1 ≠ j2 →
      max3 (fun i => |Y i j1 + Y i j2| / 2) +
        max3 (fun i => |Y i j1 - Y i j2| / 2) ≤ 1 := fun hj =>
    max3_add2_le fun i1 i2 => by
      have hc := chsh_abs_add_abs_sub_le_two hy i1 i2 hj
      dsimp only [Y]; linarith
  have hpm1 : p1 + m1 ≤ 1 := hpm (by decide)
  have hpm2 : p2 + m2 ≤ 1 := hpm (by decide)
  have hpm3 : p3 + m3 ≤ 1 := hpm (by decide)
  have hp1_nn : 0 ≤ p1 := max3_nonneg fun _ => by positivity
  have hm1_nn : 0 ≤ m1 := max3_nonneg fun _ => by positivity
  have hp2_nn : 0 ≤ p2 := max3_nonneg fun _ => by positivity
  have hm2_nn : 0 ≤ m2 := max3_nonneg fun _ => by positivity
  have hp3_nn : 0 ≤ p3 := max3_nonneg fun _ => by positivity
  have hm3_nn : 0 ≤ m3 := max3_nonneg fun _ => by positivity
  have htri_mmm : m1 + m2 + m3 ≤ 2 := max3_add3_le fun i1 i2 i3 => by
    have hc1 := chsh_abs_add_abs_sub_le_two hy i1 i2 (by decide : (0 : Fin 3) ≠ 2)
    have hc2 := chsh_abs_add_abs_sub_le_two hy i1 i3 (by decide : (1 : Fin 3) ≠ 2)
    have habs : |Y i1 0 - Y i1 1| ≤ |Y i1 0 + Y i1 2| + |Y i1 1 + Y i1 2| := by
      rw [show Y i1 0 - Y i1 1 = (Y i1 0 + Y i1 2) - (Y i1 1 + Y i1 2) by ring]
      exact abs_sub _ _
    dsimp only [Y] at habs ⊢; linarith
  have htri_ppm : p1 + p2 + m3 ≤ 2 := max3_add3_le fun i1 i2 i3 => by
    have hc1 := chsh_abs_add_abs_sub_le_two hy i2 i1 (by decide : (0 : Fin 3) ≠ 2)
    have hc2 := chsh_abs_add_abs_sub_le_two hy i1 i3 (by decide : (1 : Fin 3) ≠ 2)
    have habs : |Y i1 0 + Y i1 1| ≤ |Y i1 0 - Y i1 2| + |Y i1 1 + Y i1 2| := by
      rw [show Y i1 0 + Y i1 1 = (Y i1 0 - Y i1 2) + (Y i1 1 + Y i1 2) by ring]
      exact abs_add_le _ _
    dsimp only [Y] at habs ⊢; linarith
  have htri_pmp : p1 + m2 + p3 ≤ 2 := max3_add3_le fun i1 i2 i3 => by
    have hc1 := chsh_abs_add_abs_sub_le_two hy i1 i2 (by decide : (0 : Fin 3) ≠ 2)
    have hc2 := chsh_abs_add_abs_sub_le_two hy i3 i1 (by decide : (1 : Fin 3) ≠ 2)
    have habs : |Y i1 0 + Y i1 1| ≤ |Y i1 0 + Y i1 2| + |Y i1 1 - Y i1 2| := by
      rw [show Y i1 0 + Y i1 1 = (Y i1 0 + Y i1 2) + (Y i1 1 - Y i1 2) by ring]
      exact abs_add_le _ _
    dsimp only [Y] at habs ⊢; linarith
  have htri_mpp : m1 + p2 + p3 ≤ 2 := max3_add3_le fun i1 i2 i3 => by
    have hc1 := chsh_abs_add_abs_sub_le_two hy i2 i1 (by decide : (0 : Fin 3) ≠ 2)
    have hc2 := chsh_abs_add_abs_sub_le_two hy i3 i1 (by decide : (1 : Fin 3) ≠ 2)
    have habs : |Y i1 0 - Y i1 1| ≤ |Y i1 0 - Y i1 2| + |Y i1 1 - Y i1 2| := by
      rw [show Y i1 0 - Y i1 1 = (Y i1 0 - Y i1 2) - (Y i1 1 - Y i1 2) by ring]
      exact abs_sub _ _
    dsimp only [Y] at habs ⊢; linarith
  let u1 := max p1 (max (p2 + p3 - 1) (m2 + m3 - 1))
  have hu1_lo1 : p1 ≤ u1 := le_max_left _ _
  have hu1_lo2 : p2 + p3 - 1 ≤ u1 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hu1_lo3 : m2 + m3 - 1 ≤ u1 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hu1_hi1 : u1 ≤ 1 - m1 := max_le (by linarith) (max_le (by linarith) (by linarith))
  have hu1_hi2 : u1 ≤ 2 - p2 - m3 := max_le (by linarith) (max_le (by linarith) (by linarith))
  have hu1_hi3 : u1 ≤ 2 - m2 - p3 := max_le (by linarith) (max_le (by linarith) (by linarith))
  let u2 := max p2 (max (m3 - u1) (u1 - (1 - p3)))
  have hu2_lo1 : p2 ≤ u2 := le_max_left _ _
  have hu2_lo2 : m3 - u1 ≤ u2 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hu2_lo3 : u1 - (1 - p3) ≤ u2 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hu2_hi1 : u2 ≤ 1 - m2 := max_le (by linarith) (max_le (by linarith) (by linarith))
  have hu2_hi2 : u2 ≤ 2 - m3 - u1 := max_le (by linarith) (max_le (by linarith) (by linarith))
  have hu2_hi3 : u2 ≤ u1 + (1 - p3) := max_le (by linarith) (max_le (by linarith) (by linarith))
  let u3 := max p3 (max (1 - u1 - u2) (u1 + u2 - 1))
  have hu3_lo1 : p3 ≤ u3 := le_max_left _ _
  have hu3_lo2 : 1 - u1 - u2 ≤ u3 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hu3_lo3 : u1 + u2 - 1 ≤ u3 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hu3_hi1 : u3 ≤ 1 - m3 := max_le (by linarith) (max_le (by linarith) (by linarith))
  have hu3_hi2 : u3 ≤ 1 + u1 - u2 := max_le (by linarith) (max_le (by linarith) (by linarith))
  have hu3_hi3 : u3 ≤ 1 - u1 + u2 := max_le (by linarith) (max_le (by linarith) (by linarith))
  let w : Fin 4 → ℝ
    | 0 => (u1 + u2 + u3 - 1) / 2
    | 1 => (1 + u1 - u2 - u3) / 2
    | 2 => (1 - u1 + u2 - u3) / 2
    | 3 => (1 - u1 - u2 + u3) / 2
  have hw_nn : ∀ k : Fin 4, 0 ≤ w k := fun k => by fin_cases k <;> dsimp only [w] <;> linarith
  let t : Fin 3 → ℝ := fun i =>
    max (-w 0)
      (max ((Y i 0 + Y i 1) / 2 - w 1)
        (max ((Y i 0 + Y i 2) / 2 - w 2) ((Y i 1 + Y i 2) / 2 - w 3)))
  let v : Fin 4 → Fin 3 → ℝ
    | 0, i => t i
    | 1, i => (Y i 0 + Y i 1) / 2 - t i
    | 2, i => (Y i 0 + Y i 2) / 2 - t i
    | 3, i => (Y i 1 + Y i 2) / 2 - t i
  have hv_abs : ∀ (k : Fin 4) (i : Fin 3), |v k i| ≤ w k := by
    intro k i
    have hp1i : |Y i 0 + Y i 1| / 2 ≤ p1 := le_max3 (fun j => |Y j 0 + Y j 1| / 2) i
    have hm1i : |Y i 0 - Y i 1| / 2 ≤ m1 := le_max3 (fun j => |Y j 0 - Y j 1| / 2) i
    have hp2i : |Y i 0 + Y i 2| / 2 ≤ p2 := le_max3 (fun j => |Y j 0 + Y j 2| / 2) i
    have hm2i : |Y i 0 - Y i 2| / 2 ≤ m2 := le_max3 (fun j => |Y j 0 - Y j 2| / 2) i
    have hp3i : |Y i 1 + Y i 2| / 2 ≤ p3 := le_max3 (fun j => |Y j 1 + Y j 2| / 2) i
    have hm3i : |Y i 1 - Y i 2| / 2 ≤ m3 := le_max3 (fun j => |Y j 1 - Y j 2| / 2) i
    have ha01 := abs_le.mp (by linarith : |Y i 0 + Y i 1| ≤ 2 * p1)
    have hs01 := abs_le.mp (by linarith : |Y i 0 - Y i 1| ≤ 2 * m1)
    have ha02 := abs_le.mp (by linarith : |Y i 0 + Y i 2| ≤ 2 * p2)
    have hs02 := abs_le.mp (by linarith : |Y i 0 - Y i 2| ≤ 2 * m2)
    have ha12 := abs_le.mp (by linarith : |Y i 1 + Y i 2| ≤ 2 * p3)
    have hs12 := abs_le.mp (by linarith : |Y i 1 - Y i 2| ≤ 2 * m3)
    have ht_lo0 : -w 0 ≤ t i := le_max_left _ _
    have ht_lo1 : (Y i 0 + Y i 1) / 2 - w 1 ≤ t i :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have ht_lo2 : (Y i 0 + Y i 2) / 2 - w 2 ≤ t i :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have ht_lo3 : (Y i 1 + Y i 2) / 2 - w 3 ≤ t i :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have ht_hi0 : t i ≤ w 0 := by
      dsimp only [t, w]; refine max_le ?_ (max_le ?_ (max_le ?_ ?_)) <;> linarith
    have ht_hi1 : t i ≤ (Y i 0 + Y i 1) / 2 + w 1 := by
      dsimp only [t, w]; refine max_le ?_ (max_le ?_ (max_le ?_ ?_)) <;> linarith
    have ht_hi2 : t i ≤ (Y i 0 + Y i 2) / 2 + w 2 := by
      dsimp only [t, w]; refine max_le ?_ (max_le ?_ (max_le ?_ ?_)) <;> linarith
    have ht_hi3 : t i ≤ (Y i 1 + Y i 2) / 2 + w 3 := by
      dsimp only [t, w]; refine max_le ?_ (max_le ?_ (max_le ?_ ?_)) <;> linarith
    fin_cases k <;> exact abs_le.mpr ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith⟩
  let c : Fin 4 → Fin 3 → ℝ := fun k i => if w k = 0 then 0 else v k i / w k
  have hc_abs : ∀ (k : Fin 4) (i : Fin 3), |c k i| ≤ 1 := by
    intro k i
    dsimp only [c]
    split_ifs with h0
    · norm_num
    · have hw_pos : 0 < w k := lt_of_le_of_ne (hw_nn k) (Ne.symm h0)
      rw [abs_div, abs_of_pos hw_pos]
      exact (div_le_one hw_pos).mpr (hv_abs k i)
  have hwc : ∀ (k : Fin 4) (i : Fin 3), w k * c k i = v k i := by
    intro k i
    dsimp only [c]
    split_ifs with h0
    · have hv0 : |v k i| ≤ 0 := h0 ▸ hv_abs k i
      rw [h0, zero_mul, abs_nonpos_iff.mp hv0]
    · exact mul_div_cancel₀ (v k i) h0
  let idxType := Fin 4 × (Fin 3 → ZMod 2)
  let wt : idxType → ℝ := fun kr =>
    w kr.1 * ∏ i : Fin 3, ((1 + (-1 : ℝ) ^ (kr.2 i).val * c kr.1 i) / 2)
  let pt : idxType → NonLocalVec := fun kr =>
    piProj (detVertexOfBits kr.2 (bobSignClass kr.1))
  have hwt_nn : ∀ kr ∈ (Finset.univ : Finset idxType), 0 ≤ wt kr := by
    intro kr _
    refine mul_nonneg (hw_nn kr.1) (Finset.prod_nonneg fun i _ => ?_)
    have hci := abs_le.mp (hc_abs kr.1 i)
    rcases zmod2_cases (kr.2 i) with hr | hr <;>
      simp only [hr, zmod2_val_zero, zmod2_val_one, pow_zero, pow_one] <;> linarith
  have hwt_sum : ∑ kr ∈ (Finset.univ : Finset idxType), wt kr = 1 := by
    rw [Fintype.sum_prod_type]
    have hk : ∀ k : Fin 4, (∑ r : Fin 3 → ZMod 2, wt (k, r)) = w k := by
      intro k
      dsimp only [wt]
      rw [← Finset.mul_sum, cube_sum_weights_eq_one (c k), mul_one]
    simp_rw [hk]
    rw [Fin.sum_univ_four]
    dsimp only [w]; ring
  have hpt_mem : ∀ kr ∈ (Finset.univ : Finset idxType),
      pt kr ∈ (detProjVertexFinset : Set NonLocalVec) := fun kr _ =>
    Finset.mem_coe.mpr ((mem_detProjVertexFinset_iff _).mpr ⟨kr.2, bobSignClass kr.1, rfl⟩)
  have hcomb : ∑ kr ∈ (Finset.univ : Finset idxType), wt kr • pt kr = y := by
    ext a
    obtain ⟨⟨i0, j0⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    change (∑ kr ∈ Finset.univ, wt kr • pt kr) (jointNonLocal i0 j0) = y (jointNonLocal i0 j0)
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    have hk_eval : ∀ k : Fin 4,
        (∑ r : Fin 3 → ZMod 2, (wt (k, r) • pt (k, r)) (jointNonLocal i0 j0)) =
          v k i0 * (-1 : ℝ) ^ (bobSignClass k j0).val := by
      intro k
      have hterm : ∀ r : Fin 3 → ZMod 2,
          (wt (k, r) • pt (k, r)) (jointNonLocal i0 j0) =
            w k * (((∏ i : Fin 3, ((1 + (-1 : ℝ) ^ (r i).val * c k i) / 2)) *
              (-1 : ℝ) ^ (r i0).val) * (-1 : ℝ) ^ (bobSignClass k j0).val) := by
        intro r
        simp only [Pi.smul_apply, smul_eq_mul, wt, pt, piProj_apply, jointNonLocal_toNonZeroPauli,
          detVertexOfBits_joint, neg_one_pow_real_zmod2_add]
        ring
      have hsum_k :
          (∑ r : Fin 3 → ZMod 2, (wt (k, r) • pt (k, r)) (jointNonLocal i0 j0)) =
            ∑ r : Fin 3 → ZMod 2,
              w k * (((∏ i : Fin 3, ((1 + (-1 : ℝ) ^ (r i).val * c k i) / 2)) *
                (-1 : ℝ) ^ (r i0).val) * (-1 : ℝ) ^ (bobSignClass k j0).val) :=
        Finset.sum_congr rfl fun r _ => hterm r
      rw [hsum_k, ← Finset.mul_sum, ← Finset.sum_mul, cube_sum_coord_eq (c k) i0,
        ← mul_assoc, hwc k i0]
    simp_rw [hk_eval]
    rw [Fin.sum_univ_four]
    have hj0 : j0 = 0 ∨ j0 = 1 ∨ j0 = 2 := by fin_cases j0 <;> simp
    have hbob : ∀ (k : Fin 4) (j : Fin 3),
        (bobSignClass k j).val =
          if (k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1) ∨ (k = 3 ∧ j = 0) then 1 else 0 := by
      intro k j; fin_cases k <;> fin_cases j <;> decide
    rcases hj0 with rfl | rfl | rfl <;>
      (dsimp only [v, Y]; rw [hbob 0, hbob 1, hbob 2, hbob 3]; norm_num; ring)
  rw [barCLSet_eq_convexHull, ← hcomb]
  exact (convex_convexHull ℝ (detProjVertexFinset : Set NonLocalVec)).sum_mem
    hwt_nn hwt_sum fun kr hkr => subset_convexHull ℝ _ (hpt_mem kr hkr)

/-- Complete $H$-representation of the projected classical polytope:
$\overline{\mathrm{CL}} = \mathrm{Convex.polyhedron}\,\mathrm{barCLHalfspaces}$. -/
theorem barCLSet_eq_polyhedron : barCLSet = Convex.polyhedron barCLHalfspaces :=
  Set.Subset.antisymm barCLSet_subset_polyhedron polyhedron_barCLHalfspaces_subset_barCLSet

/-- Every point of $\mathrm{MP}$ satisfies the $18$ non-negativity box halfspaces
`nnHalfspaces`. -/
lemma merminPolytopeSet_subset_polyhedron_nnHalfspaces :
    merminPolytopeSet ⊆ Convex.polyhedron nnHalfspaces := by
  intro y hy
  rw [Convex.mem_polyhedron_iff]
  intro h hh
  obtain ⟨a, s, rfl⟩ := (mem_nnHalfspaces_iff h).mp hh
  rw [nnHalfspace_rhs, nnHalfspace_lin_apply]
  have habs := abs_le.mp (abs_apply_le_one_of_mem_merminPolytopeSet hy a)
  rcases zmod2_cases s with rfl | rfl <;>
    simp only [zmod2_val_zero, zmod2_val_one, pow_zero, pow_one] <;> linarith

/-- Complete $H$-representation of $\overline{\mathrm{MP}}$ by Mermin, CHSH, and NN halfspaces:
$\overline{\mathrm{MP}} = \mathrm{Convex.polyhedron}\,(\mathrm{merminHalfspaces} \cup
\mathrm{barCLHalfspaces})$. -/
theorem barMPSet_eq_polyhedron [DecidableEq (Convex.AffineHalfspace ℝ NonLocalVec)] :
    barMPSet = Convex.polyhedron (merminHalfspaces ∪ barCLHalfspaces) := by
  rw [barMPSet_def, merminPolytopeSet_def, barCLSet_eq_polyhedron, Convex.polyhedron_union]

/-- Reduced $H$-representation of $\overline{\mathrm{MP}}$ omitting redundant box halfspaces:
$\overline{\mathrm{MP}} = \mathrm{Convex.polyhedron}\,(\mathrm{merminHalfspaces} \cup
\mathrm{chshHalfspaces})$. -/
theorem barMPSet_eq_polyhedron_chsh [DecidableEq (Convex.AffineHalfspace ℝ NonLocalVec)] :
    barMPSet = Convex.polyhedron (merminHalfspaces ∪ chshHalfspaces) := by
  rw [barMPSet_eq_polyhedron, Convex.polyhedron_union, Convex.polyhedron_union]
  ext y
  simp only [Set.mem_inter_iff, Convex.mem_polyhedron_iff, mem_barCLHalfspaces_iff]
  constructor
  · rintro ⟨hmp, hcl⟩
    exact ⟨hmp, fun h hh => hcl h (Or.inl hh)⟩
  · rintro ⟨hmp, hchsh⟩
    refine ⟨hmp, fun h hh => ?_⟩
    rcases hh with hh1 | hh2
    · exact hchsh h hh1
    · exact Convex.mem_polyhedron_iff.mp
        (merminPolytopeSet_subset_polyhedron_nnHalfspaces
          (by rwa [merminPolytopeSet_def, Convex.mem_polyhedron_iff])) h hh2

/-! ### 2. CHSH–Mermin Inner Product, Boundary Intersections, and $\bar T_1$ Classicality -/

/-- Homogenized evaluation of a CHSH halfspace on a Mermin vertex:
$h \cdot v = 2 + \sum_{a \in \Omega \cap \partial\Omega'} (-1)^{\gamma(a) + \gamma'(a)}$. -/
theorem halfspaceSlack_chshHalfspace_merminVertex (h : ChshParam) (p : MerminVertexParam) :
    halfspaceSlack (chshHalfspace h) (merminVertex p) =
      2 + ∑ a ∈ p.Ω ∩ cncBoundary h.Ω, (-1 : ℝ) ^ (p.γ a + h.γ a).val := by
  rw [halfspaceSlack_apply, chshHalfspace_rhs, sub_neg_eq_add, add_comm _ 2,
    chshHalfspace_lin_eq_sum_boundary]
  congr 1
  let f : PauliIdx → ℝ := fun a =>
    if a ∈ p.Ω then (-1 : ℝ) ^ (p.γ a + h.γ a).val else 0
  have h1 :
      (∑ a ∈ (cncBoundary h.Ω).attach,
          (-1 : ℝ) ^ (h.γ a.1).val *
            merminVertex p ⟨a.1, filter_cncBoundary_nonLocal h a.1 a.2⟩) =
        ∑ a ∈ cncBoundary h.Ω, f a := by
    rw [← Finset.sum_attach (cncBoundary h.Ω) f]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [merminVertex_apply]
    by_cases ha : a.1 ∈ p.Ω
    · simp only [f, ha, ↓reduceIte, ← neg_one_pow_real_zmod2_add, add_comm (h.γ a.1)]
    · simp [f, ha]
  rw [h1, ← Finset.sum_filter]
  have hfilt : (cncBoundary h.Ω).filter (fun a => a ∈ p.Ω) = p.Ω ∩ cncBoundary h.Ω := by
    ext a; simp [and_comm]
  rw [hfilt]

/-- For any $\bar T_1$ cnc set $\Omega$ and $\bar T_2$ cnc set $\Omega'$, the intersection
$|\Omega \cap \partial\Omega'|$ has cardinality $0$ or $2$. -/
theorem card_inter_cncBoundary_of_mem_t1BarCncFinset {Ω Ω' : Finset PauliIdx}
    (hΩ : Ω ∈ t1BarCncFinset) (hΩ' : Ω' ∈ t2BarCncFinset) :
    (Ω ∩ cncBoundary Ω').card ∈ ({0, 2} : Set ℕ) := by
  obtain ⟨k, rfl⟩ := (mem_t1BarCncFinset_iff_exists Ω).mp hΩ
  obtain ⟨i, j, rfl⟩ := (mem_t2BarCncFinset_iff_exists Ω').mp hΩ'
  have hd : ∀ (k : Fin 6) (i j : Fin 3),
      (t1BarCncOf k ∩ cncBoundary (t2BarCncOf i j)).card = 0 ∨
        (t1BarCncOf k ∩ cncBoundary (t2BarCncOf i j)).card = 2 := by decide
  exact hd k i j

/-- For any two $\bar T_2$ cnc sets $\Omega, \Omega'$, the intersection
$|\Omega \cap \partial\Omega'|$ has cardinality $2$ or $4$, and equals $4$ iff
$\Omega = \Omega'$. -/
theorem card_inter_cncBoundary_of_mem_t2BarCncFinset {Ω Ω' : Finset PauliIdx}
    (hΩ : Ω ∈ t2BarCncFinset) (hΩ' : Ω' ∈ t2BarCncFinset) :
    (Ω ∩ cncBoundary Ω').card ∈ ({2, 4} : Set ℕ) ∧
      ((Ω ∩ cncBoundary Ω').card = 4 ↔ Ω = Ω') := by
  obtain ⟨i1, j1, rfl⟩ := (mem_t2BarCncFinset_iff_exists Ω).mp hΩ
  obtain ⟨i2, j2, rfl⟩ := (mem_t2BarCncFinset_iff_exists Ω').mp hΩ'
  have hd : ∀ i1 j1 i2 j2 : Fin 3,
      ((t2BarCncOf i1 j1 ∩ cncBoundary (t2BarCncOf i2 j2)).card = 2 ∨
        (t2BarCncOf i1 j1 ∩ cncBoundary (t2BarCncOf i2 j2)).card = 4) ∧
      ((t2BarCncOf i1 j1 ∩ cncBoundary (t2BarCncOf i2 j2)).card = 4 ↔ (i1, j1) = (i2, j2)) := by
    decide
  refine ⟨(hd i1 j1 i2 j2).1, (hd i1 j1 i2 j2).2.trans ?_⟩
  exact ⟨fun h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl,
    fun h => t2BarCncOf_injective h⟩

private def mkNonLocalStabGamma (k : Fin 6) (c1 c2 : ZMod 2) (a : PauliIdx) : ZMod 2 :=
  let g := nonLocalIsoGen k
  if a = g.1 then c1
  else if a = g.2 then c2
  else if a = g.1 + g.2 then c1 + c2 + pauliBeta g.1 g.2
  else 0

private lemma mkStabilizerGamma_nonLocal_eq (k : Fin 6) (c1 c2 : ZMod 2) :
    mkStabilizerGamma (nonLocalIsoSubspace k) c1 c2 = mkNonLocalStabGamma k c1 c2 := by
  ext a
  have hmax := isMaxIsotropic_nonLocalIsoSubspace k
  have hspec := mkStabilizerGamma_spec hmax c1 c2
  obtain ⟨hiso, hg1, hg2, hg12, hsum0, hsum1, hsum2, _⟩ := isoSubspaceGens_spec hmax
  rw [isoSubspaceGens_nonLocal k] at hiso hspec hg1 hg2 hg12 hsum0 hsum1 hsum2
  by_cases ha : a ∈ nonLocalIsoSubspace k
  · have ha4 : a ∈ ({0, (nonLocalIsoGen k).1, (nonLocalIsoGen k).2,
        (nonLocalIsoGen k).1 + (nonLocalIsoGen k).2} : Finset PauliIdx) := by rwa [← hiso]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha4
    rcases ha4 with rfl | rfl | rfl | rfl
    · rw [hspec.1]; simp [mkNonLocalStabGamma, hg1.symm, hg2.symm, hsum0.symm]
    · rw [hspec.2.1]; simp [mkNonLocalStabGamma]
    · rw [hspec.2.2.1]; simp [mkNonLocalStabGamma, hg12.symm]
    · rw [hspec.2.2.2.1]; simp [mkNonLocalStabGamma, hsum1, hsum2]
  · rw [hspec.2.2.2.2.2 a ha]
    have ha4 : a ∉ ({0, (nonLocalIsoGen k).1, (nonLocalIsoGen k).2,
        (nonLocalIsoGen k).1 + (nonLocalIsoGen k).2} : Finset PauliIdx) := by rwa [← hiso]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha4
    simp [mkNonLocalStabGamma, ha4.2.1, ha4.2.2.1, ha4.2.2.2]

private noncomputable def nonLocalStabParamOf (k : Fin 6) (c1 c2 : ZMod 2) :
    {s : StabilizerParam // IsNonLocalMaxIsotropic s.I} :=
  let hmax := isMaxIsotropic_nonLocalIsoSubspace k
  let hspec := mkStabilizerGamma_spec hmax c1 c2
  ⟨⟨nonLocalIsoSubspace k, mkStabilizerGamma (nonLocalIsoSubspace k) c1 c2,
      hmax, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩,
    isNonLocalMaxIsotropic_nonLocalIsoSubspace k⟩

private lemma nonLocalStabParamOf_surjective :
    Function.Surjective (fun p : Fin 6 × ZMod 2 × ZMod 2 =>
      nonLocalStabParamOf p.1 p.2.1 p.2.2) := by
  rintro ⟨s, hs⟩
  obtain ⟨k, hk⟩ := (mem_nonLocalMaxIsotropicFinset_iff s.I).mp
    ((isNonLocalMaxIsotropic_iff_mem s.I).mp hs)
  refine ⟨(k, s.γ (isoSubspaceGens s.I).1, s.γ (isoSubspaceGens s.I).2), Subtype.ext ?_⟩
  refine StabilizerParam.ext hk (funext fun a => ?_)
  obtain ⟨heq, _, _, _, _, _, _, hω⟩ := isoSubspaceGens_spec s.hI
  set g := isoSubspaceGens s.I
  have h0 : s.γ 0 = 0 := s.hγ.map_zero s.hI.1
  have hg1I : g.1 ∈ s.I := by rw [heq]; simp
  have hg2I : g.2 ∈ s.I := by rw [heq]; simp
  have hsum : s.γ (g.1 + g.2) = s.γ g.1 + s.γ g.2 + pauliBeta g.1 g.2 := by
    have h20 : (2 : ZMod 2) = 0 := rfl
    have h := s.hγ g.1 hg1I g.2 hg2I hω
    rw [h]; ring_nf; simp [h20]
  have hspec := mkStabilizerGamma_spec s.hI (s.γ g.1) (s.γ g.2)
  dsimp only [nonLocalStabParamOf]
  rw [hk]
  by_cases ha : a ∈ s.I
  · have ha4 : a ∈ ({0, g.1, g.2, g.1 + g.2} : Finset PauliIdx) := by simpa [heq] using ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha4
    rcases ha4 with rfl | rfl | rfl | rfl
    · exact hspec.1.trans h0.symm
    · exact hspec.2.1
    · exact hspec.2.2.1
    · exact hspec.2.2.2.1.trans hsum.symm
  · exact (hspec.2.2.2.2.2 a ha).trans (s.hsupp a ha).symm

private def nlPairAt : Fin 9 → Fin 3 × Fin 3
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2)
  | 3 => (1, 0) | 4 => (1, 1) | 5 => (1, 2)
  | 6 => (2, 0) | 7 => (2, 1) | 8 => (2, 2)

private lemma nlPairAt_bijective : Function.Bijective nlPairAt := by decide

private def dot9Fast (r z : Fin 9 → ℤ) : ℤ :=
  r 0 * z 0 + r 1 * z 1 + r 2 * z 2 +
  r 3 * z 3 + r 4 * z 4 + r 5 * z 5 +
  r 6 * z 6 + r 7 * z 7 + r 8 * z 8

private def stabRowInt9 (k : Fin 6) (c1 c2 : ZMod 2) (idx : Fin 9) : ℤ :=
  let ij := nlPairAt idx
  let a := (jointNonLocal ij.1 ij.2).1
  if a ∈ nonLocalIsoSubspace k then (-1 : ℤ) ^ (mkNonLocalStabGamma k c1 c2 a).val else 0

private def merminVecInt9 :
    (Fin 6 ⊕ (Fin 3 × Fin 3)) × (ZMod 2 × ZMod 2 × ZMod 2) → Fin 9 → ℤ
  | (Sum.inl k, c), idx =>
    let ij := nlPairAt idx; let a := (jointNonLocal ij.1 ij.2).1
    if a ∈ t1BarCncOf k then (-1 : ℤ) ^ (mkT1BarGamma k c a).val else 0
  | (Sum.inr q, c), idx =>
    let ij := nlPairAt idx; let a := (jointNonLocal ij.1 ij.2).1
    if a ∈ t2BarCncOf q.1 q.2 then (-1 : ℤ) ^ (mkT2BarGamma q.1 q.2 c a).val else 0

/-- Every Mermin vertex $v_{(\Omega, \gamma)}$ belongs to the Mermin polytope $\mathrm{MP}$. -/
theorem merminVertex_mem_merminPolytopeSet (p : MerminVertexParam) :
    merminVertex p ∈ merminPolytopeSet := by
  have hd : ∀ (r : (Fin 6 ⊕ (Fin 3 × Fin 3)) × (ZMod 2 × ZMod 2 × ZMod 2))
      (k : Fin 6) (c1 c2 : ZMod 2),
      -1 ≤ dot9Fast (stabRowInt9 k c1 c2) (merminVecInt9 r) := by
    rintro ⟨k0 | ⟨i0, j0⟩, ⟨g1, g2, g3⟩⟩
    · fin_cases k0 <;> fin_cases g1 <;> fin_cases g2 <;> fin_cases g3 <;> decide
    · fin_cases i0 <;> fin_cases j0 <;> fin_cases g1 <;> fin_cases g2 <;> fin_cases g3 <;> decide
  rw [← merminVertexParamEquiv.symm_apply_apply p, merminPolytopeSet_def,
    Convex.mem_polyhedron_iff]
  intro h hh
  obtain ⟨s, rfl⟩ := (mem_merminHalfspaces_iff h).mp hh
  obtain ⟨⟨k, c1, c2⟩, rfl⟩ := nonLocalStabParamOf_surjective s
  rw [merminHalfspace_rhs, merminHalfspace_lin_apply]
  set r := merminVertexParamEquiv p
  have hsum :
      (∑ b : NonLocalPauli,
          stabilizerCoeff (nonLocalStabParamOf k c1 c2).1 b.1 *
            merminVertex (merminVertexParamEquiv.symm r) b) =
        (dot9Fast (stabRowInt9 k c1 c2) (merminVecInt9 r) : ℝ) := by
    let e : Fin 9 ≃ NonLocalPauli :=
      (Equiv.ofBijective nlPairAt nlPairAt_bijective).trans nonLocalPauliEquiv.symm
    rw [← Equiv.sum_comp e]
    have hterm : ∀ idx : Fin 9,
        stabilizerCoeff (nonLocalStabParamOf k c1 c2).1 (e idx).1 *
            merminVertex (merminVertexParamEquiv.symm r) (e idx) =
          ((stabRowInt9 k c1 c2 idx * merminVecInt9 r idx : ℤ) : ℝ) := by
      intro idx
      have he : e idx = jointNonLocal (nlPairAt idx).1 (nlPairAt idx).2 := rfl
      rw [he, merminVertex_apply, Int.cast_mul]
      congr 1
      · rw [stabilizerCoeff_def]
        dsimp only [nonLocalStabParamOf, stabRowInt9]
        rw [mkStabilizerGamma_nonLocal_eq]
        by_cases hm :
            (jointNonLocal (nlPairAt idx).1 (nlPairAt idx).2).1 ∈ nonLocalIsoSubspace k <;>
          simp [hm]
      · rcases r with ⟨k0 | q0, c0⟩
        · simp only [merminVertexParamEquiv_symm_inl_Ω, merminVertexParamEquiv_symm_inl_γ,
            merminVecInt9]
          split_ifs <;> simp
        · simp only [merminVertexParamEquiv_symm_inr_Ω, merminVertexParamEquiv_symm_inr_γ,
            merminVecInt9]
          split_ifs <;> simp
    simp_rw [hterm]
    have hsum9 : ∀ f : Fin 9 → ℝ,
        (∑ idx : Fin 9, f idx) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
      intro f
      simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        Fin.reduceSucc, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      ring
    rw [hsum9, dot9Fast]; push_cast; ring
  rw [hsum]
  exact_mod_cast hd r k c1 c2

/-- For every $\bar T_1$ vertex $v$ and CHSH parameter $h$, the homogenized evaluation $h \cdot v$
takes values in $\{0, 2, 4\}$, and equals $0$ iff $|\Omega \cap \partial\Omega'| = 2$ and
$\gamma(a) = \gamma'(a) + 1$ on $\Omega \cap \partial\Omega'$. -/
theorem halfspaceSlack_chshHalfspace_mem_of_t1Bar {p : MerminVertexParam}
    (hp : p.Ω ∈ t1BarCncFinset) (h : ChshParam) :
    halfspaceSlack (chshHalfspace h) (merminVertex p) ∈ ({0, 2, 4} : Set ℝ) ∧
      (halfspaceSlack (chshHalfspace h) (merminVertex p) = 0 ↔
        (p.Ω ∩ cncBoundary h.Ω).card = 2 ∧
          ∀ a ∈ p.Ω ∩ cncBoundary h.Ω, p.γ a = h.γ a + 1) := by
  rw [halfspaceSlack_chshHalfspace_merminVertex]
  rcases card_inter_cncBoundary_of_mem_t1BarCncFinset hp h.hΩ with hc0 | hc2
  · have hc0' : (p.Ω ∩ cncBoundary h.Ω).card = 0 := hc0
    rw [hc0', Finset.card_eq_zero.mp hc0', Finset.sum_empty, add_zero]; simp
  · have hc2' : (p.Ω ∩ cncBoundary h.Ω).card = 2 := hc2
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hc2'
    rw [hc2', heq, Finset.sum_pair hab]
    simp only [true_and, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      zmod2_eq_add_one_iff]
    rcases zmod2_cases (p.γ a + h.γ a) with ha | ha <;>
      rcases zmod2_cases (p.γ b + h.γ b) with hb | hb <;>
      simp [ha, hb] <;> norm_num

/-- All $48$ $\bar T_1$ vertices of $\mathrm{MP}$ belong to the projected classical polytope
$\overline{\mathrm{CL}}$. -/
theorem merminT1VertexFinset_subset_barCLSet :
    (merminT1VertexFinset : Set NonLocalVec) ⊆ barCLSet := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := (mem_merminT1VertexFinset_iff v).mp (Finset.mem_coe.mp hv)
  rw [barCLSet_eq_polyhedron, Convex.mem_polyhedron_iff]
  intro h hh
  rcases (mem_barCLHalfspaces_iff h).mp hh with hchsh | hnn
  · obtain ⟨q, rfl⟩ := (mem_chshHalfspaces_iff h).mp hchsh
    have hm := (halfspaceSlack_chshHalfspace_mem_of_t1Bar hp q).1
    rw [halfspaceSlack_apply] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h0 | h2 | h4 <;> linarith
  · exact Convex.mem_polyhedron_iff.mp
      (merminPolytopeSet_subset_polyhedron_nnHalfspaces (merminVertex_mem_merminPolytopeSet p))
      h hnn

/-! ### 3. $\bar T_2$ CHSH Duality, Violation Bijection, and Tight Vertex Counts -/

private lemma chshParam_eq_symm (h : ChshParam) :
    ∃ i j c, chshParamEquiv h = ((i, j), c) ∧
      h.Ω = t2BarCncOf i j ∧ h.γ = mkChshGamma i j c := by
  rcases hm : chshParamEquiv h with ⟨⟨i, j⟩, c⟩
  have heq : chshParamEquiv.symm ((i, j), c) = h := by
    rw [← hm, chshParamEquiv.symm_apply_apply]
  exact ⟨i, j, c, rfl, by rw [← heq, chshParamEquiv_symm_Ω],
    by rw [← heq, chshParamEquiv_symm_γ]⟩

private lemma merminVertexParam_t1_eq_symm {p : MerminVertexParam}
    (hp : p.Ω ∈ t1BarCncFinset) :
    ∃ k d, merminVertexParamEquiv p = (Sum.inl k, d) ∧
      p.Ω = t1BarCncOf k ∧ p.γ = mkT1BarGamma k d := by
  rcases hm : merminVertexParamEquiv p with ⟨k | ⟨i, j⟩, d⟩
  · have heq : merminVertexParamEquiv.symm (Sum.inl k, d) = p := by
      rw [← hm, merminVertexParamEquiv.symm_apply_apply]
    exact ⟨k, d, rfl, by rw [← heq, merminVertexParamEquiv_symm_inl_Ω],
      by rw [← heq, merminVertexParamEquiv_symm_inl_γ]⟩
  · exfalso
    have heq : merminVertexParamEquiv.symm (Sum.inr (i, j), d) = p := by
      rw [← hm, merminVertexParamEquiv.symm_apply_apply]
    have hΩ : p.Ω = t2BarCncOf i j := by rw [← heq, merminVertexParamEquiv_symm_inr_Ω]
    exact Finset.disjoint_left.mp disjoint_t1BarCncFinset_t2BarCncFinset hp
      (hΩ ▸ (mem_t2BarCncFinset_iff_exists _).mpr ⟨i, j, rfl⟩)

private lemma merminVertexParam_t2_eq_symm {p : MerminVertexParam}
    (hp : p.Ω ∈ t2BarCncFinset) :
    ∃ i j d, merminVertexParamEquiv p = (Sum.inr (i, j), d) ∧
      p.Ω = t2BarCncOf i j ∧ p.γ = mkT2BarGamma i j d := by
  rcases hm : merminVertexParamEquiv p with ⟨k | ⟨i, j⟩, d⟩
  · exfalso
    have heq : merminVertexParamEquiv.symm (Sum.inl k, d) = p := by
      rw [← hm, merminVertexParamEquiv.symm_apply_apply]
    have hΩ : p.Ω = t1BarCncOf k := by rw [← heq, merminVertexParamEquiv_symm_inl_Ω]
    exact Finset.disjoint_right.mp disjoint_t1BarCncFinset_t2BarCncFinset hp
      (hΩ ▸ (mem_t1BarCncFinset_iff_exists _).mpr ⟨k, rfl⟩)
  · have heq : merminVertexParamEquiv.symm (Sum.inr (i, j), d) = p := by
      rw [← hm, merminVertexParamEquiv.symm_apply_apply]
    exact ⟨i, j, d, rfl, by rw [← heq, merminVertexParamEquiv_symm_inr_Ω],
      by rw [← heq, merminVertexParamEquiv_symm_inr_γ]⟩

private lemma sum_cncBoundary_gamma_eq_one_of_t2Bar {p : MerminVertexParam}
    (hp : p.Ω ∈ t2BarCncFinset) :
    ∑ a ∈ cncBoundary p.Ω, p.γ a = 1 := by
  have hd : ∀ (i j : Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2),
      ∑ a ∈ cncBoundary (t2BarCncOf i j), mkT2BarGamma i j c a = 1 := by
    rintro i j ⟨c1, c2, c3⟩
    fin_cases i <;> fin_cases j <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide
  obtain ⟨i, j, c, _, hΩ, hγ⟩ := merminVertexParam_t2_eq_symm hp
  rw [hΩ, hγ]; exact hd i j c

private lemma exists_cncBoundary_eq_insert4 (h : ChshParam) :
    ∃ a1 a2 a3 a4 : PauliIdx,
      cncBoundary h.Ω = insert a1 (insert a2 {a3, a4}) ∧
        a1 ∉ insert a2 ({a3, a4} : Finset PauliIdx) ∧
        a2 ∉ ({a3, a4} : Finset PauliIdx) ∧
        a3 ≠ a4 := by
  obtain ⟨i, j, hhΩ⟩ := (mem_t2BarCncFinset_iff_exists h.Ω).mp h.hΩ
  have hbnd4 : (cncBoundary h.Ω).card = 4 := by
    rw [← hhΩ, (cncBoundary_t2BarCncOf i j).1]; exact (cncBoundary_t2BarCncOf i j).2
  obtain ⟨a1, S1, ha1, hS1_eq, hS1⟩ := Finset.card_eq_succ.mp hbnd4
  obtain ⟨a2, S2, ha2, hS2_eq, hS2⟩ := Finset.card_eq_succ.mp hS1
  obtain ⟨a3, a4, ha34, hS3_eq⟩ := Finset.card_eq_two.mp hS2
  refine ⟨a1, a2, a3, a4, ?_, ?_, ?_, ha34⟩
  · rw [← hS1_eq, ← hS2_eq, hS3_eq]
  · rw [← hS2_eq, hS3_eq] at ha1; exact ha1
  · rw [hS3_eq] at ha2; exact ha2

private lemma sum_cncBoundary_pm_one_mem_of_t2Bar_eq {p : MerminVertexParam}
    (hp : p.Ω ∈ t2BarCncFinset) (h : ChshParam) (hΩeq : p.Ω = h.Ω) :
    (∑ a ∈ cncBoundary h.Ω, (-1 : ℝ) ^ (p.γ a + h.γ a).val) = -4 ∨
      (∑ a ∈ cncBoundary h.Ω, (-1 : ℝ) ^ (p.γ a + h.γ a).val) = 0 ∨
      (∑ a ∈ cncBoundary h.Ω, (-1 : ℝ) ^ (p.γ a + h.γ a).val) = 4 := by
  have hsump : ∑ a ∈ cncBoundary h.Ω, p.γ a = 1 := by
    rw [← hΩeq]; exact sum_cncBoundary_gamma_eq_one_of_t2Bar hp
  have heven : ∑ a ∈ cncBoundary h.Ω, (p.γ a + h.γ a) = 0 := by
    rw [Finset.sum_add_distrib, hsump, h.hodd]; decide
  obtain ⟨a1, a2, a3, a4, hbnd_eq, ha1', ha2', ha34⟩ := exists_cncBoundary_eq_insert4 h
  rw [hbnd_eq, Finset.sum_insert ha1', Finset.sum_insert ha2', Finset.sum_pair ha34] at heven ⊢
  rcases zmod2_cases (p.γ a1 + h.γ a1) with s1 | s1 <;>
    rcases zmod2_cases (p.γ a2 + h.γ a2) with s2 | s2 <;>
    rcases zmod2_cases (p.γ a3 + h.γ a3) with s3 | s3 <;>
    rcases zmod2_cases (p.γ a4 + h.γ a4) with s4 | s4
  all_goals
    rw [s1, s2, s3, s4] at heven ⊢
    try rw [zmod2_val_zero]
    try rw [zmod2_val_one]
    first | (exfalso; revert heven; decide) | norm_num

/-- Complete characterization of $h \cdot v = -2$ for a $\bar T_2$ vertex $v$ and CHSH halfspace
$h$: holds iff $\Omega = \Omega'$ and $\gamma(a) = \gamma'(a) + 1$ for all
$a \in \partial\Omega'$. -/
theorem halfspaceSlack_chshHalfspace_eq_neg_two_iff_of_t2Bar {p : MerminVertexParam}
    (hp : p.Ω ∈ t2BarCncFinset) (h : ChshParam) :
    halfspaceSlack (chshHalfspace h) (merminVertex p) = -2 ↔
      p.Ω = h.Ω ∧ ∀ a ∈ cncBoundary h.Ω, p.γ a = h.γ a + 1 := by
  rw [halfspaceSlack_chshHalfspace_merminVertex]
  have hcard_info := card_inter_cncBoundary_of_mem_t2BarCncFinset hp h.hΩ
  rcases hcard_info.1 with hc2 | hc4
  · have hc2' : (p.Ω ∩ cncBoundary h.Ω).card = 2 := hc2
    have hne : p.Ω ≠ h.Ω := fun heq => by
      have hc4 := hcard_info.2.mpr heq; rw [hc2'] at hc4; exact absurd hc4 (by decide)
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hc2'
    rw [heq, Finset.sum_pair hab]
    simp only [hne, false_and, iff_false]
    rcases zmod2_cases (p.γ a + h.γ a) with ha | ha <;>
      rcases zmod2_cases (p.γ b + h.γ b) with hb | hb <;> simp [ha, hb] <;> norm_num
  · have hc4' : (p.Ω ∩ cncBoundary h.Ω).card = 4 := hc4
    have hΩeq : p.Ω = h.Ω := hcard_info.2.mp hc4'
    have hinter : p.Ω ∩ cncBoundary h.Ω = cncBoundary h.Ω :=
      Finset.inter_eq_right.mpr (hΩeq ▸ Finset.filter_subset _ _)
    rw [hinter]
    obtain ⟨a1, a2, a3, a4, hbnd_eq, ha1', ha2', ha34⟩ := exists_cncBoundary_eq_insert4 h
    simp only [hΩeq, true_and]
    rw [hbnd_eq, Finset.sum_insert ha1', Finset.sum_insert ha2', Finset.sum_pair ha34]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      zmod2_eq_add_one_iff]
    rcases zmod2_cases (p.γ a1 + h.γ a1) with s1 | s1 <;>
      rcases zmod2_cases (p.γ a2 + h.γ a2) with s2 | s2 <;>
      rcases zmod2_cases (p.γ a3 + h.γ a3) with s3 | s3 <;>
      rcases zmod2_cases (p.γ a4 + h.γ a4) with s4 | s4 <;>
      simp [s1, s2, s3, s4] <;> norm_num

/-- Complete characterization of $h \cdot v = 0$ for a $\bar T_2$ vertex $v$ and CHSH halfspace
$h$: holds iff $|\Omega \cap \partial\Omega'| = 2$ and $\gamma(a) = \gamma'(a) + 1$ on
$\Omega \cap \partial\Omega'$. -/
theorem halfspaceSlack_chshHalfspace_eq_zero_iff_of_t2Bar {p : MerminVertexParam}
    (hp : p.Ω ∈ t2BarCncFinset) (h : ChshParam) :
    halfspaceSlack (chshHalfspace h) (merminVertex p) = 0 ↔
      (p.Ω ∩ cncBoundary h.Ω).card = 2 ∧
        ∀ a ∈ p.Ω ∩ cncBoundary h.Ω, p.γ a = h.γ a + 1 := by
  rw [halfspaceSlack_chshHalfspace_merminVertex]
  have hcard_info := card_inter_cncBoundary_of_mem_t2BarCncFinset hp h.hΩ
  rcases hcard_info.1 with hc2 | hc4
  · have hc2' : (p.Ω ∩ cncBoundary h.Ω).card = 2 := hc2
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hc2'
    simp only [hc2', true_and]
    rw [heq, Finset.sum_pair hab]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      zmod2_eq_add_one_iff]
    rcases zmod2_cases (p.γ a + h.γ a) with s1 | s1 <;>
      rcases zmod2_cases (p.γ b + h.γ b) with s2 | s2 <;>
      simp [s1, s2] <;> norm_num
  · have hc4' : (p.Ω ∩ cncBoundary h.Ω).card = 4 := hc4
    have hΩeq : p.Ω = h.Ω := hcard_info.2.mp hc4'
    have hinter : p.Ω ∩ cncBoundary h.Ω = cncBoundary h.Ω :=
      Finset.inter_eq_right.mpr (hΩeq ▸ Finset.filter_subset _ _)
    simp only [hc4', show (4 : ℕ) ≠ 2 by decide, false_and, iff_false]
    rw [hinter]
    rcases sum_cncBoundary_pm_one_mem_of_t2Bar_eq hp h hΩeq with hm | hm | hm <;> linarith

/-- Positive evaluation values on $\bar T_2$ vertices: whenever $h \cdot v \ne -2$ and
$h \cdot v \ne 0$, one has $h \cdot v \in \{2, 4, 6\}$. -/
theorem halfspaceSlack_chshHalfspace_mem_pos_of_t2Bar {p : MerminVertexParam}
    (hp : p.Ω ∈ t2BarCncFinset) (h : ChshParam)
    (hne_neg : halfspaceSlack (chshHalfspace h) (merminVertex p) ≠ -2)
    (hne_zero : halfspaceSlack (chshHalfspace h) (merminVertex p) ≠ 0) :
    halfspaceSlack (chshHalfspace h) (merminVertex p) ∈ ({2, 4, 6} : Set ℝ) := by
  rw [halfspaceSlack_chshHalfspace_merminVertex] at hne_neg hne_zero ⊢
  have hcard_info := card_inter_cncBoundary_of_mem_t2BarCncFinset hp h.hΩ
  rcases hcard_info.1 with hc2 | hc4
  · obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hc2
    rw [heq, Finset.sum_pair hab] at hne_zero ⊢
    rcases zmod2_cases (p.γ a + h.γ a) with s1 | s1 <;>
      rcases zmod2_cases (p.γ b + h.γ b) with s2 | s2
    all_goals
      rw [s1, s2] at hne_zero ⊢
      try rw [zmod2_val_zero] at hne_zero ⊢
      try rw [zmod2_val_one] at hne_zero ⊢
      first | (exfalso; apply hne_zero; norm_num; done) | norm_num
  · have hΩeq : p.Ω = h.Ω := hcard_info.2.mp hc4
    have hinter : p.Ω ∩ cncBoundary h.Ω = cncBoundary h.Ω :=
      Finset.inter_eq_right.mpr (hΩeq ▸ Finset.filter_subset _ _)
    rw [hinter] at hne_neg hne_zero ⊢
    rcases sum_cncBoundary_pm_one_mem_of_t2Bar_eq hp h hΩeq with hm | hm | hm
    · exact absurd (by linarith) hne_neg
    · rw [hm]; norm_num
    · rw [hm]; norm_num

private def extendChshTuple (i j : Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    ZMod 2 × ZMod 2 × ZMod 2 :=
  let r := fin3OtherTwo i; let col := fin3OtherTwo j
  (c.1 + (c.1 + c.2.1 + c.2.2 + 1) +
    pauliBeta (jointNonLocal r.1 col.1).1 (jointNonLocal r.2 col.2).1, c.1, c.2.1)

private def dualChshTuple (i j : Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    ZMod 2 × ZMod 2 × ZMod 2 :=
  let e := extendChshTuple i j c; (e.1, e.2.1 + 1, e.2.2 + 1)

private lemma mkT2BarGamma_extendChshTuple_eq_on_boundary (i j : Fin 3)
    (c : ZMod 2 × ZMod 2 × ZMod 2) :
    ∀ a ∈ cncBoundary (t2BarCncOf i j),
      mkT2BarGamma i j (extendChshTuple i j c) a = mkChshGamma i j c a := by
  rcases c with ⟨c1, c2, c3⟩
  fin_cases i <;> fin_cases j <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide

private lemma extendChshTuple_unique (i j : Fin 3) (c d : ZMod 2 × ZMod 2 × ZMod 2) :
    (∀ a ∈ cncBoundary (t2BarCncOf i j), mkT2BarGamma i j d a = mkChshGamma i j c a) ↔
      d = extendChshTuple i j c := by
  rcases c with ⟨c1, c2, c3⟩; rcases d with ⟨d1, d2, d3⟩
  fin_cases i <;> fin_cases j <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;>
    fin_cases d1 <;> fin_cases d2 <;> fin_cases d3 <;> decide

private lemma mkT2BarGamma_dualChshTuple_eq_on_boundary (i j : Fin 3)
    (c : ZMod 2 × ZMod 2 × ZMod 2) :
    ∀ a ∈ cncBoundary (t2BarCncOf i j),
      mkT2BarGamma i j (dualChshTuple i j c) a = mkChshGamma i j c a + 1 := by
  rcases c with ⟨c1, c2, c3⟩
  fin_cases i <;> fin_cases j <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide

/-- Unique outcome-assignment extension of a CHSH boundary sign function: for every
`h : ChshParam`, there exists a unique `q : MerminVertexParam` with `q.Ω = h.Ω` agreeing with
`h.γ` on `cncBoundary h.Ω`. -/
theorem existsUnique_merminVertexParam_extending_chshParam (h : ChshParam) :
    ∃! q : MerminVertexParam, q.Ω = h.Ω ∧ ∀ a ∈ cncBoundary h.Ω, q.γ a = h.γ a := by
  obtain ⟨i, j, c, _, hhΩ, hhγ⟩ := chshParam_eq_symm h
  let q0 : MerminVertexParam :=
    merminVertexParamEquiv.symm (Sum.inr (i, j), extendChshTuple i j c)
  refine ⟨q0, ⟨by simp [q0, hhΩ], fun a ha => ?_⟩, fun q ⟨hqΩ, hqγ⟩ => ?_⟩
  · rw [hhΩ] at ha; simp only [q0, merminVertexParamEquiv_symm_inr_γ, hhγ]
    exact mkT2BarGamma_extendChshTuple_eq_on_boundary i j c a ha
  · obtain ⟨i', j', d, hmq, hΩq, hγq⟩ := merminVertexParam_t2_eq_symm (hqΩ ▸ h.hΩ)
    rcases Prod.mk.inj (t2BarCncOf_injective (hΩq.symm.trans (hqΩ.trans hhΩ))) with ⟨rfl, rfl⟩
    have hd : d = extendChshTuple i' j' c := by
      rw [← extendChshTuple_unique]; intro a ha; rw [← hγq, hqγ a (hhΩ ▸ ha), hhγ]
    rw [← merminVertexParamEquiv.symm_apply_apply q, hmq, hd]

/-- Canonical duality bijection between the $72$ CHSH parameters and the $72$ $\bar T_2$ Mermin
vertex parameters, sending $(\partial\Omega, \gamma)$ to $(\Omega, \bar\gamma)$ where
$\bar\gamma(a) = \gamma(a) + 1$ on $\partial\Omega$. -/
noncomputable def chshDualEquiv :
    ChshParam ≃ {p : MerminVertexParam // p.Ω ∈ t2BarCncFinset} where
  toFun h :=
    let qc := chshParamEquiv h
    ⟨merminVertexParamEquiv.symm (Sum.inr qc.1, dualChshTuple qc.1.1 qc.1.2 qc.2),
      (mem_t2BarCncFinset_iff_exists _).mpr ⟨qc.1.1, qc.1.2, by simp⟩⟩
  invFun p :=
    let γ' : PauliIdx → ZMod 2 := fun a => if a ∈ cncBoundary p.1.Ω then p.1.γ a + 1 else 0
    have hodd' : ∑ a ∈ cncBoundary p.1.Ω, γ' a = 1 := by
      have hcongr : ∑ a ∈ cncBoundary p.1.Ω, γ' a =
          (∑ a ∈ cncBoundary p.1.Ω, p.1.γ a) + ∑ _a ∈ cncBoundary p.1.Ω, (1 : ZMod 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a ha => by simp only [γ', ha, ↓reduceIte]
      obtain ⟨i, j, hpΩ⟩ := (mem_t2BarCncFinset_iff_exists p.1.Ω).mp p.2
      have hcard4 : (cncBoundary p.1.Ω).card = 4 := by
        rw [← hpΩ, (cncBoundary_t2BarCncOf i j).1]; exact (cncBoundary_t2BarCncOf i j).2
      rw [hcongr, sum_cncBoundary_gamma_eq_one_of_t2Bar p.2, Finset.sum_const, hcard4]; decide
    ⟨p.1.Ω, γ', p.2, hodd', fun a ha => by simp only [γ', ha, ↓reduceIte]⟩
  left_inv h := by
    obtain ⟨i, j, c, hm, hhΩ, hhγ⟩ := chshParam_eq_symm h
    dsimp only; rw [hm]
    refine ChshParam.ext (by simp [hhΩ]) (funext fun a => ?_)
    simp only [merminVertexParamEquiv_symm_inr_Ω, merminVertexParamEquiv_symm_inr_γ]
    by_cases ha : a ∈ cncBoundary (t2BarCncOf i j)
    · simp only [ha, ↓reduceIte, mkT2BarGamma_dualChshTuple_eq_on_boundary i j c a ha, hhγ]
      rcases zmod2_cases (mkChshGamma i j c a) with h0 | h0 <;> rw [h0] <;> decide
    · simp only [ha, ↓reduceIte, h.hsupp a (hhΩ ▸ ha)]
  right_inv := by
    rintro ⟨p, hp⟩; apply Subtype.ext
    obtain ⟨i, j, d, hmp, hpΩ, hpγ⟩ := merminVertexParam_t2_eq_symm hp
    dsimp only
    set h0 : ChshParam :=
      ⟨p.Ω, fun a => if a ∈ cncBoundary p.Ω then p.γ a + 1 else 0, hp, _, _⟩
    obtain ⟨i', j', c, hmh0, hh0Ω, hh0γ⟩ := chshParam_eq_symm h0
    rcases Prod.mk.inj (t2BarCncOf_injective (hh0Ω.symm.trans hpΩ)) with ⟨rfl, rfl⟩
    have hc_eq : ∀ a ∈ cncBoundary (t2BarCncOf i' j'),
        mkChshGamma i' j' c a = mkT2BarGamma i' j' d a + 1 := fun a ha => by
      simpa [h0, hpΩ, hpγ, ha] using congrFun hh0γ.symm a
    have hd_eq : dualChshTuple i' j' c = d := by
      have hchk : ∀ (i0 j0 : Fin 3) (c0 d0 : ZMod 2 × ZMod 2 × ZMod 2),
          (∀ a ∈ cncBoundary (t2BarCncOf i0 j0),
            mkChshGamma i0 j0 c0 a = mkT2BarGamma i0 j0 d0 a + 1) →
          dualChshTuple i0 j0 c0 = d0 := by
        rintro i0 j0 ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩
        fin_cases i0 <;> fin_cases j0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;>
          fin_cases d1 <;> fin_cases d2 <;> fin_cases d3 <;> decide
      exact hchk i' j' c d hc_eq
    rw [hmh0, hd_eq, ← hmp, merminVertexParamEquiv.symm_apply_apply]

/-- Underlying cnc set of `(chshDualEquiv h).1` equals `h.Ω`. -/
@[simp]
lemma chshDualEquiv_Ω (h : ChshParam) : (chshDualEquiv h).1.Ω = h.Ω := by
  obtain ⟨i, j, c, hm, hhΩ, _⟩ := chshParam_eq_symm h
  simp [chshDualEquiv, hm, hhΩ]

/-- On `cncBoundary h.Ω`, the dual outcome assignment `(chshDualEquiv h).1.γ` flips `h.γ`. -/
lemma chshDualEquiv_γ_of_mem_cncBoundary (h : ChshParam) {a : PauliIdx}
    (ha : a ∈ cncBoundary h.Ω) :
    (chshDualEquiv h).1.γ a = h.γ a + 1 := by
  obtain ⟨i, j, c, hm, hhΩ, hhγ⟩ := chshParam_eq_symm h
  rw [hhΩ] at ha; dsimp only [chshDualEquiv, Equiv.coe_fn_mk]
  rw [hm, merminVertexParamEquiv_symm_inr_γ, hhγ]
  exact mkT2BarGamma_dualChshTuple_eq_on_boundary i j c a ha

/-- `barCLHalfspaces \ chshHalfspaces` equals `nnHalfspaces`. -/
lemma barCLHalfspaces_sdiff_chshHalfspaces [DecidableEq (Convex.AffineHalfspace ℝ NonLocalVec)] :
    barCLHalfspaces \ chshHalfspaces = nnHalfspaces := by
  ext h
  simp only [Finset.mem_sdiff, mem_barCLHalfspaces_iff]
  exact ⟨fun ⟨hor, hnot⟩ => hor.resolve_left hnot,
    fun hnn => ⟨Or.inr hnn, Finset.disjoint_right.mp disjoint_chshHalfspaces_nnHalfspaces hnn⟩⟩

/-- Every box halfspace in `barCLHalfspaces \ chshHalfspaces` has non-negative slack on all $120$
Mermin vertices. -/
theorem halfspaceSlack_nonneg_of_mem_sdiff [DecidableEq (Convex.AffineHalfspace ℝ NonLocalVec)]
    {h : Convex.AffineHalfspace ℝ NonLocalVec}
    (hh : h ∈ barCLHalfspaces \ chshHalfspaces) {v : NonLocalVec} (hv : v ∈ merminVertexFinset) :
    0 ≤ halfspaceSlack h v := by
  rw [barCLHalfspaces_sdiff_chshHalfspaces] at hh
  obtain ⟨p, rfl⟩ := (mem_merminVertexFinset_iff v).mp hv
  rw [halfspaceSlack_apply, sub_nonneg]
  exact Convex.mem_polyhedron_iff.mp
    (merminPolytopeSet_subset_polyhedron_nnHalfspaces (merminVertex_mem_merminPolytopeSet p))
    h hh

/-- Single-vertex cut characterization on `ChshParam` and `MerminVertexParam`: a CHSH halfspace
`h` is violated by `merminVertex p` (`halfspaceSlack < 0`) iff `p = (chshDualEquiv h).1`, where the
slack equals `-2`. -/
theorem halfspaceSlack_chshHalfspace_lt_zero_iff (h : ChshParam) (p : MerminVertexParam) :
    halfspaceSlack (chshHalfspace h) (merminVertex p) < 0 ↔ p = (chshDualEquiv h).1 := by
  rcases (mem_maxNonLocalCncFinset_iff p.Ω).mp p.hΩ with ht1 | ht2
  · have hp1 := (mem_t1BarCncFinset_iff p.Ω).mpr ht1
    have hnot : p ≠ (chshDualEquiv h).1 := fun heq =>
      Finset.disjoint_left.mp disjoint_t1BarCncFinset_t2BarCncFinset hp1 (heq ▸ (chshDualEquiv h).2)
    simp only [hnot, iff_false, not_lt]
    have hm := (halfspaceSlack_chshHalfspace_mem_of_t1Bar hp1 h).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h0 | h2 | h4 <;> linarith
  · have hp2 := (mem_t2BarCncFinset_iff p.Ω).mpr ht2
    constructor
    · intro hlt
      have heq_neg2 : halfspaceSlack (chshHalfspace h) (merminVertex p) = -2 := by
        by_contra hne
        by_cases hz : halfspaceSlack (chshHalfspace h) (merminVertex p) = 0
        · linarith
        · have hpos := halfspaceSlack_chshHalfspace_mem_pos_of_t2Bar hp2 h hne hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpos
          rcases hpos with h2 | h4 | h6 <;> linarith
      obtain ⟨hΩ, hγ⟩ := (halfspaceSlack_chshHalfspace_eq_neg_two_iff_of_t2Bar hp2 h).mp heq_neg2
      have hdual := chshDualEquiv.left_inv h
      have hp_inv : chshDualEquiv.symm ⟨p, hp2⟩ = h := by
        refine ChshParam.ext hΩ (funext fun a => ?_)
        by_cases ha : a ∈ cncBoundary h.Ω
        · have ha' : a ∈ cncBoundary p.Ω := hΩ.symm ▸ ha
          change (if a ∈ cncBoundary p.Ω then p.γ a + 1 else 0) = h.γ a
          simp only [ha', ↓reduceIte, hγ a ha]
          rcases zmod2_cases (h.γ a) with h0 | h0 <;> rw [h0] <;> decide
        · have ha' : a ∉ cncBoundary p.Ω := hΩ.symm ▸ ha
          change (if a ∈ cncBoundary p.Ω then p.γ a + 1 else 0) = h.γ a
          simp [ha', h.hsupp a ha]
      exact congrArg Subtype.val (chshDualEquiv.symm.injective (hp_inv.trans hdual.symm))
    · rintro rfl
      have hneg2 :
          halfspaceSlack (chshHalfspace h) (merminVertex (chshDualEquiv h).1) = -2 :=
        (halfspaceSlack_chshHalfspace_eq_neg_two_iff_of_t2Bar (chshDualEquiv h).2 h).mpr
          ⟨chshDualEquiv_Ω h, fun a ha => chshDualEquiv_γ_of_mem_cncBoundary h ha⟩
      linarith

/-- Dual slack identity: `(chshHalfspace h) · v_h = -2` for the dual $\bar T_2$ vertex
`v_h = merminVertex (chshDualEquiv h).1`. -/
lemma halfspaceSlack_chshHalfspace_dual_eq_neg_two (h : ChshParam) :
    halfspaceSlack (chshHalfspace h) (merminVertex (chshDualEquiv h).1) = -2 :=
  (halfspaceSlack_chshHalfspace_eq_neg_two_iff_of_t2Bar (chshDualEquiv h).2 h).mpr
    ⟨chshDualEquiv_Ω h, fun _ ha => chshDualEquiv_γ_of_mem_cncBoundary h ha⟩

/-- Map $\phi : \mathrm{AffineHalfspace}\,\mathbb{R}\,\mathrm{NonLocalVec} \to \mathrm{NonLocalVec}$
sending each CHSH halfspace in `chshHalfspaces` to its dual $\bar T_2$ Mermin vertex. -/
noncomputable def chshDualHalfspaceMap
    (h : Convex.AffineHalfspace ℝ NonLocalVec) : NonLocalVec := by
  classical
  exact if hh : h ∈ chshHalfspaces then
    merminVertex (chshDualEquiv (Classical.choose ((mem_chshHalfspaces_iff h).mp hh))).1
  else 0

/-- Evaluation of `chshDualHalfspaceMap` on `chshHalfspace p`. -/
@[simp]
lemma chshDualHalfspaceMap_chshHalfspace (p : ChshParam) :
    chshDualHalfspaceMap (chshHalfspace p) = merminVertex (chshDualEquiv p).1 := by
  classical
  have hh : chshHalfspace p ∈ chshHalfspaces := (mem_chshHalfspaces_iff _).mpr ⟨p, rfl⟩
  simp only [chshDualHalfspaceMap, hh, ↓reduceDIte]
  have hp : Classical.choose ((mem_chshHalfspaces_iff (chshHalfspace p)).mp hh) = p :=
    chshHalfspace_injective
      (Classical.choose_spec ((mem_chshHalfspaces_iff (chshHalfspace p)).mp hh))
  rw [hp]

/-- `chshDualHalfspaceMap` restricts to a bijection from `chshHalfspaces` onto
`merminT2VertexFinset`, satisfying the single-vertex cut characterization on
`merminVertexFinset`. -/
theorem bijOn_chshDualHalfspaceMap_and_cut :
    Set.BijOn chshDualHalfspaceMap (chshHalfspaces : Set (Convex.AffineHalfspace ℝ NonLocalVec))
      (merminT2VertexFinset : Set NonLocalVec) ∧
      ∀ h ∈ chshHalfspaces, ∀ v ∈ merminVertexFinset,
        halfspaceSlack h v < 0 ↔ v = chshDualHalfspaceMap h := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro h hh
    obtain ⟨p, rfl⟩ := (mem_chshHalfspaces_iff h).mp (Finset.mem_coe.mp hh)
    rw [chshDualHalfspaceMap_chshHalfspace]
    exact Finset.mem_coe.mpr
      ((mem_merminT2VertexFinset_iff _).mpr ⟨(chshDualEquiv p).1, (chshDualEquiv p).2, rfl⟩)
  · intro h1 hh1 h2 hh2 heq
    obtain ⟨p1, rfl⟩ := (mem_chshHalfspaces_iff h1).mp (Finset.mem_coe.mp hh1)
    obtain ⟨p2, rfl⟩ := (mem_chshHalfspaces_iff h2).mp (Finset.mem_coe.mp hh2)
    rw [chshDualHalfspaceMap_chshHalfspace, chshDualHalfspaceMap_chshHalfspace] at heq
    have hsub : chshDualEquiv p1 = chshDualEquiv p2 := Subtype.ext (merminVertex_injective heq)
    rw [chshDualEquiv.injective hsub]
  · intro v hv
    obtain ⟨q, hq, rfl⟩ := (mem_merminT2VertexFinset_iff v).mp (Finset.mem_coe.mp hv)
    let p := chshDualEquiv.symm ⟨q, hq⟩
    refine ⟨chshHalfspace p, Finset.mem_coe.mpr ((mem_chshHalfspaces_iff _).mpr ⟨p, rfl⟩), ?_⟩
    rw [chshDualHalfspaceMap_chshHalfspace]
    exact congrArg (fun x => merminVertex x.1) (chshDualEquiv.apply_symm_apply ⟨q, hq⟩)
  · intro h hh v hv
    obtain ⟨p, rfl⟩ := (mem_chshHalfspaces_iff h).mp hh
    obtain ⟨q, rfl⟩ := (mem_merminVertexFinset_iff v).mp hv
    rw [chshDualHalfspaceMap_chshHalfspace, halfspaceSlack_chshHalfspace_lt_zero_iff]
    exact ⟨fun hq => congrArg merminVertex hq, fun hv' => merminVertex_injective hv'⟩

/-- Exactly $8$ $\bar T_1$ vertices of $\mathrm{MP}$ are tight at each CHSH halfspace. -/
theorem card_merminT1VertexFinset_tight_chsh (h : ChshParam) :
    (merminT1VertexFinset.filter (fun v => halfspaceSlack (chshHalfspace h) v = 0)).card = 8 := by
  classical
  obtain ⟨i, j, c, _, hhΩ, hhγ⟩ := chshParam_eq_symm h
  let f : Fin 6 × (ZMod 2 × ZMod 2 × ZMod 2) → NonLocalVec :=
    fun kc => merminVertex (merminVertexParamEquiv.symm (Sum.inl kc.1, kc.2))
  have hf_inj : Function.Injective f := fun p1 p2 heq => by
    have h1 := merminVertexParamEquiv.symm.injective (merminVertex_injective heq)
    exact Prod.ext (Sum.inl.inj (Prod.ext_iff.mp h1).1) (Prod.ext_iff.mp h1).2
  have himg : merminT1VertexFinset = Finset.univ.image f := by
    ext v
    simp only [mem_merminT1VertexFinset_iff, Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨k, d, hmp, _, _⟩ := merminVertexParam_t1_eq_symm hp
      exact ⟨(k, d), by rw [← hmp, merminVertexParamEquiv.symm_apply_apply]⟩
    · rintro ⟨⟨k, d⟩, rfl⟩; exact ⟨_, (mem_t1BarCncFinset_iff_exists _).mpr ⟨k, by simp⟩, rfl⟩
  rw [himg, Finset.filter_image, Finset.card_image_of_injective _ hf_inj]
  have hpred :
      Finset.univ.filter (fun kc : Fin 6 × (ZMod 2 × ZMod 2 × ZMod 2) =>
        halfspaceSlack (chshHalfspace h) (f kc) = 0) =
      Finset.univ.filter (fun kc : Fin 6 × (ZMod 2 × ZMod 2 × ZMod 2) =>
        (t1BarCncOf kc.1 ∩ t2BarBoundary i j).card = 2 ∧
          ∀ a ∈ t1BarCncOf kc.1 ∩ t2BarBoundary i j,
            mkT1BarGamma kc.1 kc.2 a = mkChshGamma i j (c.1, c.2.1, c.2.2) a + 1) := by
    ext kc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    have hp1 : (merminVertexParamEquiv.symm (Sum.inl kc.1, kc.2)).Ω ∈ t1BarCncFinset :=
      (mem_t1BarCncFinset_iff_exists _).mpr ⟨kc.1, by simp⟩
    rw [(halfspaceSlack_chshHalfspace_mem_of_t1Bar hp1 h).2]
    simp [hhΩ, hhγ, (cncBoundary_t2BarCncOf i j).1]
  rw [hpred]
  have hcount : ∀ (i0 j0 : Fin 3) (c1 c2 c3 : ZMod 2),
      (Finset.univ.filter (fun kc : Fin 6 × (ZMod 2 × ZMod 2 × ZMod 2) =>
        (t1BarCncOf kc.1 ∩ t2BarBoundary i0 j0).card = 2 ∧
          ∀ a ∈ t1BarCncOf kc.1 ∩ t2BarBoundary i0 j0,
            mkT1BarGamma kc.1 kc.2 a = mkChshGamma i0 j0 (c1, c2, c3) a + 1)).card = 8 := by
    intro i0 j0 c1 c2 c3
    fin_cases i0 <;> fin_cases j0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide
  exact hcount i j c.1 c.2.1 c.2.2

private def t2BarInterPair (i0 j0 q1 q2 : Fin 3) : PauliIdx × PauliIdx :=
  let r0 := fin3OtherTwo i0; let c0 := fin3OtherTwo j0
  let q1' := if q1 = r0.1 then r0.2 else r0.1
  let q2' := if q2 = c0.1 then c0.2 else c0.1
  if q1 = i0 then ((jointNonLocal r0.1 q2').1, (jointNonLocal r0.2 q2').1)
  else if q2 = j0 then ((jointNonLocal q1' c0.1).1, (jointNonLocal q1' c0.2).1)
  else ((jointNonLocal q1 q2).1, (jointNonLocal q1' q2').1)

private lemma t2BarCncOf_inter_t2BarBoundary_spec (i0 j0 q1 q2 : Fin 3)
    (hne : (q1, q2) ≠ (i0, j0)) :
    let p := t2BarInterPair i0 j0 q1 q2
    t2BarCncOf q1 q2 ∩ t2BarBoundary i0 j0 = {p.1, p.2} ∧
      p.1 ∈ t2BarCncOf q1 q2 ∧ p.1 ≠ 0 ∧ p.2 ∈ t2BarCncOf q1 q2 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
  have hd : ∀ a b c d : Fin 3, (c, d) ≠ (a, b) →
      let p := t2BarInterPair a b c d
      t2BarCncOf c d ∩ t2BarBoundary a b = {p.1, p.2} ∧
        p.1 ∈ t2BarCncOf c d ∧ p.1 ≠ 0 ∧ p.2 ∈ t2BarCncOf c d ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
    intro a b c d h
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
    all_goals first | exact absurd rfl h | decide
  exact hd i0 j0 q1 q2 hne

private lemma card_t2BarGamma_pair_eq_two (q1 q2 : Fin 3) {a1 a2 : PauliIdx}
    (ha1 : a1 ∈ t2BarCncOf q1 q2) (ha10 : a1 ≠ 0)
    (ha2 : a2 ∈ t2BarCncOf q1 q2) (ha20 : a2 ≠ 0) (hne : a1 ≠ a2) (x1 x2 : ZMod 2) :
    (Finset.univ.filter (fun d : ZMod 2 × ZMod 2 × ZMod 2 =>
      mkT2BarGamma q1 q2 d a1 = x1 ∧ mkT2BarGamma q1 q2 d a2 = x2)).card = 2 := by
  have hd : ∀ (c d : Fin 3), ∀ u1 ∈ t2BarCncOf c d, ∀ u2 ∈ t2BarCncOf c d,
      u1 ≠ 0 → u2 ≠ 0 → u1 ≠ u2 → ∀ y1 y2 : ZMod 2,
      (Finset.univ.filter (fun e : ZMod 2 × ZMod 2 × ZMod 2 =>
        mkT2BarGamma c d e u1 = y1 ∧ mkT2BarGamma c d e u2 = y2)).card = 2 := by
    intro c d; fin_cases c <;> fin_cases d <;> decide
  exact hd q1 q2 a1 ha1 a2 ha2 ha10 ha20 hne x1 x2

/-- Exactly $16$ $\bar T_2$ vertices of $\mathrm{MP}$ are tight at each CHSH halfspace. -/
theorem card_merminT2VertexFinset_tight_chsh (h : ChshParam) :
    (merminT2VertexFinset.filter (fun v => halfspaceSlack (chshHalfspace h) v = 0)).card = 16 := by
  classical
  obtain ⟨i, j, c, _, hhΩ, hhγ⟩ := chshParam_eq_symm h
  let f : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2) → NonLocalVec :=
    fun qc => merminVertex (merminVertexParamEquiv.symm (Sum.inr qc.1, qc.2))
  have hf_inj : Function.Injective f := fun p1 p2 heq => by
    have h1 := merminVertexParamEquiv.symm.injective (merminVertex_injective heq)
    exact Prod.ext (Sum.inr.inj (Prod.ext_iff.mp h1).1) (Prod.ext_iff.mp h1).2
  have himg : merminT2VertexFinset = Finset.univ.image f := by
    ext v
    simp only [mem_merminT2VertexFinset_iff, Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q1, q2, d, hmp, _, _⟩ := merminVertexParam_t2_eq_symm hp
      exact ⟨((q1, q2), d), by rw [← hmp, merminVertexParamEquiv.symm_apply_apply]⟩
    · rintro ⟨⟨q, d⟩, rfl⟩
      exact ⟨_, (mem_t2BarCncFinset_iff_exists _).mpr ⟨q.1, q.2, by simp⟩, rfl⟩
  rw [himg, Finset.filter_image, Finset.card_image_of_injective _ hf_inj]
  have hpred :
      Finset.univ.filter (fun qc : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2) =>
        halfspaceSlack (chshHalfspace h) (f qc) = 0) =
      Finset.univ.filter (fun qc : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2) =>
        (t2BarCncOf qc.1.1 qc.1.2 ∩ t2BarBoundary i j).card = 2 ∧
          ∀ a ∈ t2BarCncOf qc.1.1 qc.1.2 ∩ t2BarBoundary i j,
            mkT2BarGamma qc.1.1 qc.1.2 qc.2 a = mkChshGamma i j c a + 1) := by
    ext qc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    have hp2 : (merminVertexParamEquiv.symm (Sum.inr qc.1, qc.2)).Ω ∈ t2BarCncFinset :=
      (mem_t2BarCncFinset_iff_exists _).mpr ⟨qc.1.1, qc.1.2, by simp⟩
    rw [halfspaceSlack_chshHalfspace_eq_zero_iff_of_t2Bar hp2 h]
    simp [hhΩ, hhγ, (cncBoundary_t2BarCncOf i j).1]
  have hsplit :
      (Finset.univ.filter (fun qc : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2) =>
        (t2BarCncOf qc.1.1 qc.1.2 ∩ t2BarBoundary i j).card = 2 ∧
          ∀ a ∈ t2BarCncOf qc.1.1 qc.1.2 ∩ t2BarBoundary i j,
            mkT2BarGamma qc.1.1 qc.1.2 qc.2 a = mkChshGamma i j c a + 1)).card =
        ∑ q : Fin 3 × Fin 3, if q = (i, j) then 0 else 2 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.card_filter]
    by_cases hq : q = (i, j)
    · subst hq
      have hcard4 : (t2BarCncOf i j ∩ t2BarBoundary i j).card = 4 := by
        have hs : t2BarCncOf i j ∩ t2BarBoundary i j = t2BarBoundary i j := by
          rw [← (cncBoundary_t2BarCncOf i j).1]
          exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
        rw [hs]; exact (cncBoundary_t2BarCncOf i j).2
      simp [hcard4]
    · obtain ⟨hinter, hp1, hp10, hp2, hp20, hp12⟩ :=
        t2BarCncOf_inter_t2BarBoundary_spec i j q.1 q.2 hq
      have hcard2 : (t2BarCncOf q.1 q.2 ∩ t2BarBoundary i j).card = 2 := by
        rw [hinter, Finset.card_pair hp12]
      simp only [hq, ↓reduceIte, hcard2, true_and]
      simp only [hinter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact card_t2BarGamma_pair_eq_two q.1 q.2 hp1 hp10 hp2 hp20 hp12 _ _
  have hcard_ne : (Finset.univ.filter (fun q : Fin 3 × Fin 3 => q ≠ (i, j))).card = 8 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    decide
  rw [hpred, hsplit, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    smul_eq_mul, hcard_ne]

end Papers.arxiv_2312_10734
