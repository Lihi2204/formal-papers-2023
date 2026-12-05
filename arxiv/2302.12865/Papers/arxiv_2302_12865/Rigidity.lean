module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikhrov A. Anton, "Density of generic
   metric spaces in the Gromov--Hausdorff class", arXiv:2302.12865,
   https://arxiv.org/abs/2302.12865. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2302_12865.Subdivision

/-!
# Rigidity of Subdivided Ladder Spaces and Well-Order Automorphism Rigidity

This module formalizes the rigidity machinery of Section 3 of Vikhrov A. Anton's preprint
*Density of generic metric spaces in the Gromov--Hausdorff class* (`arXiv:2302.12865`):
the $\varepsilon$-ladder distance discretization, uniqueness of order-preserving bijections on
well-ordered sets, the $\#I = 1$ metric subdivision $Z(X, \varepsilon)$ along a well-order of
$l_\varepsilon(X)$, the 7-class distance classification, preservation of $\varepsilon/4$-neighbor
cardinalities and $\underline{\mathrm{left}} / \underline{\mathrm{right}}$ roles under
small-distortion bijections, and the quantitative bounds $\mathrm{s}(Z) \ge \varepsilon / 4$,
$\mathrm{e}(Z) \ge \varepsilon / 4$, and $\mathrm{ed}_{\mathrm{GH}}(X, Z) \le 3\varepsilon / 4$.

## Main declarations

- `Papers.arxiv_2302_12865.ladder_eq_mul_of_mem_Ioc`,
  `Papers.arxiv_2302_12865.exists_pos_nat_dist_ladder`: exact interval evaluation and
  positive integer-multiple representation of distances in $l_\varepsilon(X)$.
- `Papers.arxiv_2302_12865.perm_eq_one_of_wellFoundedLT`,
  `Papers.arxiv_2302_12865.perm_eq_one_of_isWellOrder`: order-preserving bijections on
  well-ordered sets are trivial.
- `Papers.arxiv_2302_12865.RigidSubdiv`,
  `Papers.arxiv_2302_12865.instMetricSpaceRigidSubdiv`,
  `Papers.arxiv_2302_12865.RigidSubdiv.rigidSubdiv_dist_far`,
  `Papers.arxiv_2302_12865.RigidSubdiv.rigidSubdiv_dist_new_new`,
  `Papers.arxiv_2302_12865.RigidSubdiv.rigidSubdiv_card_quarter_eq`,
  `Papers.arxiv_2302_12865.RigidSubdiv.rigidSubdiv_map_new_and_rightPt`,
  `Papers.arxiv_2302_12865.RigidSubdiv.rigidSubdiv_map_leftPt`,
  `Papers.arxiv_2302_12865.RigidSubdiv.le_sepRadius_rigidSubdiv`,
  `Papers.arxiv_2302_12865.RigidSubdiv.le_autDistortion_rigidSubdiv`,
  `Papers.arxiv_2302_12865.RigidSubdiv.correspondenceEGHDist_rigidSubdiv_le`: construction of
  $Z = Z(X, \varepsilon)$ and proof of its rigidity and Gromov–Hausdorff proximity to $X$.

## Source correspondence

- Section 3 (`comm_metr_space_dense_eng.tex`, lines 303–470):
  - Definition of $l_\varepsilon$ (lines 304–312): `ladder_eq_mul_of_mem_Ioc`,
    `exists_pos_nat_dist_ladder`.
  - Lemma `\label{lemma:sohr_poradok}` (lines 344–346):
    `perm_eq_one_of_wellFoundedLT`, `perm_eq_one_of_isWellOrder`.
  - Rigid subdivision $Z = \pi(G)$ of $Z' = l_\varepsilon(X)$ (lines 358–377):
    `RigidSubdiv`, `instMetricSpaceRigidSubdiv`, `RigidSubdiv.old`, `RigidSubdiv.new`,
    `RigidSubdiv.leftPt`, `RigidSubdiv.rightPt`.
  - Distance formulas to $\underline{\mathrm{far}}(z_3)$ and between added vertices (lines
    378–422): `RigidSubdiv.rigidSubdiv_dist_far`, `RigidSubdiv.rigidSubdiv_dist_far_cases`,
    `RigidSubdiv.rigidSubdiv_dist_new_new`, `RigidSubdiv.rigidSubdiv_dist_new_new_form`.
  - 7-class distance partition and Lemmas `\label{sent:class}`,
    `\label{sent:kol_blizh}` (lines 423–450): `RigidSubdiv.rigidSubdiv_dist_eq_nat_mul`,
    `RigidSubdiv.rigidSubdiv_dist_eq_quarter_iff`, `RigidSubdiv.rigidSubdiv_map_dist_quarter`,
    `RigidSubdiv.rigidSubdiv_map_dist_mod_three`, `RigidSubdiv.rigidSubdiv_le_dist_of_mod_three`,
    `RigidSubdiv.rigidSubdiv_dist_leftPt_lt_farLeft`, `RigidSubdiv.rigidSubdiv_card_quarter_eq`.
  - Automorphism rigidity and Gromov–Hausdorff bound (lines 451–470):
    `RigidSubdiv.rigidSubdiv_map_new_and_rightPt`, `RigidSubdiv.rigidSubdiv_map_leftPt`,
    `RigidSubdiv.rigidSubdiv_perm_eq_one_of_mapEDistortion_lt`,
    `RigidSubdiv.rigidSubdiv_isometryEquiv_eq_refl`, `RigidSubdiv.le_sepRadius_rigidSubdiv`,
    `RigidSubdiv.le_autDistortion_rigidSubdiv`,
    `RigidSubdiv.correspondenceEGHDist_rigidSubdiv_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal NNReal

universe u

namespace Papers.arxiv_2302_12865

section LadderAndWellOrder

/-- On each half-open interval `((k - 1) * ε, k * ε]` (`k ≥ 1`), the `ε`-ladder takes the value
`k * ε`. -/
theorem ladder_eq_mul_of_mem_Ioc {ε r : ℝ≥0} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hr : (r : ℝ) ∈ Set.Ioc (((k - 1 : ℕ) : ℝ) * (ε : ℝ)) ((k : ℝ) * (ε : ℝ))) :
    (Metric.ladder ε r : ℝ) = (k : ℝ) * (ε : ℝ) := by
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  rw [Metric.ladder_def, NNReal.coe_mul, NNReal.coe_natCast]
  congr 1
  have hk1 : (k - 1 : ℕ) < Nat.ceil ((r : ℝ) / (ε : ℝ)) :=
    Nat.lt_ceil.mpr ((lt_div_iff₀ hεR).mpr hr.1)
  have hk2 : Nat.ceil ((r : ℝ) / (ε : ℝ)) ≤ k :=
    Nat.ceil_le.mpr ((div_le_iff₀ hεR).mpr hr.2)
  exact congrArg Nat.cast (by omega : Nat.ceil ((r : ℝ) / (ε : ℝ)) = k)

/-- In `Metric.MetricallyConvexSpace (Metric.ladder ε) X` (`ε > 0`), the distance between any two
distinct points is a positive natural multiple of `ε`. -/
theorem exists_pos_nat_dist_ladder {X : Type u} [MetricSpace X] (ε : ℝ≥0) [NeZero ε]
    {x y : Metric.MetricallyConvexSpace (Metric.ladder ε) X} (hxy : x ≠ y) :
    ∃ k : ℕ, 1 ≤ k ∧ dist x y = (k : ℝ) * (ε : ℝ) := by
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (NeZero.pos ε)
  have hne : x.val ≠ y.val := fun h ↦ hxy (Metric.MetricallyConvexSpace.ext h)
  have hpos : (0 : ℝ) < dist x.val y.val := dist_pos.mpr hne
  let k : ℕ := Nat.ceil (dist x.val y.val / (ε : ℝ))
  have hk : 1 ≤ k := Nat.ceil_pos.mpr (div_pos hpos hεR)
  refine ⟨k, hk, ?_⟩
  rw [Metric.dist_metricallyConvexSpace, Metric.ladder_def, NNReal.coe_mul, NNReal.coe_natCast,
    coe_nndist]

/-- Every order-preserving bijection of a well-ordered set onto itself is the identity
mapping. -/
theorem perm_eq_one_of_wellFoundedLT {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (φ : Equiv.Perm α) (hφ : ∀ ⦃x y : α⦄, x < y → φ x < φ y) :
    φ = 1 := by
  have hstrict : StrictMono φ := fun _ _ h ↦ hφ h
  have hfix : ∀ x : α, φ x = x := by
    intro x
    refine wellFounded_lt.induction (C := fun y ↦ φ y = y) x fun a ih ↦ ?_
    rcases lt_trichotomy (φ a) a with hlt | heq | hgt
    · exact absurd (ih (φ a) hlt) (hstrict hlt).ne
    · exact heq
    · have hlt' : φ.symm a < a := hstrict.lt_iff_lt.mp (by simpa using hgt)
      have hfix' : φ (φ.symm a) = φ.symm a := ih (φ.symm a) hlt'
      rw [Equiv.apply_symm_apply] at hfix'
      exact absurd hfix'.symm hlt'.ne
  exact Equiv.Perm.ext hfix

/-- Relation form of order-automorphism rigidity for any strict well-order `r` on `α`. -/
theorem perm_eq_one_of_isWellOrder {α : Type*} (r : α → α → Prop) [IsWellOrder α r]
    (φ : Equiv.Perm α) (hφ : ∀ ⦃x y : α⦄, r x y → r (φ x) (φ y)) :
    φ = 1 := by
  have hfix : ∀ x : α, φ x = x := by
    intro x
    refine (IsWellOrder.wf (r := r)).induction (C := fun y ↦ φ y = y) x fun a ih ↦ ?_
    rcases trichotomous_of r (φ a) a with hlt | heq | hgt
    · exact absurd (ih (φ a) hlt) (ne_of_irrefl (hφ hlt))
    · exact heq
    · have hlt' : r (φ.symm a) a := by
        rcases trichotomous_of r (φ.symm a) a with h | heq | h
        · exact h
        · have ha : φ a = a := by
            have h' := congrArg φ heq
            rw [Equiv.apply_symm_apply] at h'
            exact h'.symm
          rw [ha] at hgt
          exact absurd hgt (irrefl_of r a)
        · have h1 : r (φ a) a := by simpa using hφ h
          exact absurd (trans_of r hgt h1) (irrefl_of r a)
      have hfix' : φ (φ.symm a) = φ.symm a := ih (φ.symm a) hlt'
      rw [Equiv.apply_symm_apply] at hfix'
      exact absurd hfix'.symm (ne_of_irrefl hlt')
  exact Equiv.Perm.ext hfix

end LadderAndWellOrder

section RigidSubdivision

/-- Left ($\prec$-smaller) endpoint of an unordered distinct pair `e` in `Z'` with respect to
`WellOrderingRel`. -/
noncomputable def leftZ' {Z' : Type u} (e : OffDiagPair Z') : Z' := by
  classical
  exact if WellOrderingRel e.fst e.snd then e.fst else e.snd

/-- Right ($\prec$-larger) endpoint of an unordered distinct pair `e` in `Z'` with respect to
`WellOrderingRel`. -/
noncomputable def rightZ' {Z' : Type u} (e : OffDiagPair Z') : Z' := by
  classical
  exact if WellOrderingRel e.fst e.snd then e.snd else e.fst

theorem wellOrderingRel_leftZ'_rightZ' {Z' : Type u} (e : OffDiagPair Z') :
    WellOrderingRel (leftZ' e) (rightZ' e) := by
  classical
  simp only [leftZ', rightZ']
  split_ifs with h
  · exact h
  · exact (trichotomous_of WellOrderingRel e.fst e.snd).resolve_left
      (fun h' ↦ h h') |>.resolve_left e.fst_ne_snd

theorem leftZ'_ne_rightZ' {Z' : Type u} (e : OffDiagPair Z') : leftZ' e ≠ rightZ' e :=
  ne_of_irrefl (wellOrderingRel_leftZ'_rightZ' e)

theorem leftZ'_mem {Z' : Type u} (e : OffDiagPair Z') : leftZ' e ∈ e.1 := by
  classical
  simp only [leftZ']
  split_ifs
  · exact e.fst_mem
  · exact e.snd_mem

theorem rightZ'_mem {Z' : Type u} (e : OffDiagPair Z') : rightZ' e ∈ e.1 := by
  classical
  simp only [rightZ']
  split_ifs
  · exact e.snd_mem
  · exact e.fst_mem

theorem mk_leftZ'_rightZ' {Z' : Type u} (e : OffDiagPair Z') :
    s(leftZ' e, rightZ' e) = e.1 :=
  ((Sym2.mem_and_mem_iff (leftZ'_ne_rightZ' e)).mp ⟨leftZ'_mem e, rightZ'_mem e⟩).symm

theorem leftZ'_mk_of_rel {Z' : Type u} {u v : Z'} (h : WellOrderingRel u v) :
    leftZ' (OffDiagPair.mk u v (ne_of_irrefl h)) = u := by
  classical
  set e := OffDiagPair.mk u v (ne_of_irrefl h)
  rcases (OffDiagPair.mem_iff_eq_fst_or_eq_snd e u).mp (Sym2.mem_mk_left u v) with hu1 | hu2
  · have hv2 : v = e.snd := (OffDiagPair.mem_iff_eq_fst_or_eq_snd e v).mp
      (Sym2.mem_mk_right u v) |>.resolve_left
      (fun hve ↦ (ne_of_irrefl h) (hu1.trans hve.symm))
    rw [leftZ', ← hu1, ← hv2]
    split_ifs
    rfl
  · have hv1 : v = e.fst := (OffDiagPair.mem_iff_eq_fst_or_eq_snd e v).mp
      (Sym2.mem_mk_right u v) |>.resolve_right
      (fun hve ↦ (ne_of_irrefl h) (hu2.trans hve.symm))
    rw [leftZ', ← hv1, ← hu2]
    split_ifs with hvu
    · exact absurd hvu (asymm_of WellOrderingRel h)
    · rfl

theorem rightZ'_mk_of_rel {Z' : Type u} {u v : Z'} (h : WellOrderingRel u v) :
    rightZ' (OffDiagPair.mk u v (ne_of_irrefl h)) = v := by
  classical
  set e := OffDiagPair.mk u v (ne_of_irrefl h)
  rcases (OffDiagPair.mem_iff_eq_fst_or_eq_snd e u).mp (Sym2.mem_mk_left u v) with hu1 | hu2
  · have hv2 : v = e.snd := (OffDiagPair.mem_iff_eq_fst_or_eq_snd e v).mp
      (Sym2.mem_mk_right u v) |>.resolve_left
      (fun hve ↦ (ne_of_irrefl h) (hu1.trans hve.symm))
    rw [rightZ', ← hu1, ← hv2]
    split_ifs
    rfl
  · have hv1 : v = e.fst := (OffDiagPair.mem_iff_eq_fst_or_eq_snd e v).mp
      (Sym2.mem_mk_right u v) |>.resolve_right
      (fun hve ↦ (ne_of_irrefl h) (hu2.trans hve.symm))
    rw [rightZ', ← hv1, ← hu2]
    split_ifs with hvu
    · exact absurd hvu (asymm_of WellOrderingRel h)
    · rfl

/-- Raw cell weight function for the `#I = 1` rigid subdivision of `Z' = l_ε(X)`. -/
noncomputable def rigidCellWeightFun {X : Type u} [MetricSpace X] (ε : ℝ≥0) [NeZero ε]
    (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)) :
    CellVertex e (fun _ : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X) ↦
      PUnit.{u + 1}) →
    CellVertex e (fun _ : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X) ↦
      PUnit.{u + 1}) → ℝ := by
  classical
  exact fun p q ↦
    let d : ℝ := dist (leftZ' e) (rightZ' e)
    let rightBool : Bool := if WellOrderingRel e.fst e.snd then true else false
    match p, q with
    | .inl b₁, .inl b₂ => if b₁ = b₂ then 0 else dist e.fst e.snd
    | .inr _, .inr _ => 0
    | .inr _, .inl b => if b = rightBool then (ε : ℝ) / 4 else d - (ε : ℝ) / 4
    | .inl b, .inr _ => if b = rightBool then (ε : ℝ) / 4 else d - (ε : ℝ) / 4

/-- `SubdivCellMetric` for the `#I = 1` subdivision of `Z' = l_ε(X)` (`ε > 0`). -/
noncomputable def rigidSubdivCellMetric {X : Type u} [MetricSpace X] (ε : ℝ≥0) [NeZero ε] :
    SubdivCellMetric (Metric.MetricallyConvexSpace (Metric.ladder ε) X)
      (fun _ : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X) ↦ PUnit.{u + 1}) where
  cellWeight := rigidCellWeightFun ε
  cellWeight_self e p := by
    rcases p with b | ⟨⟩
    · simp [rigidCellWeightFun]
    · simp [rigidCellWeightFun]
  cellWeight_nonneg e p q := by
    have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (NeZero.pos ε)
    obtain ⟨k, hk, hdist⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e)
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hd_ge : (ε : ℝ) ≤ dist (leftZ' e) (rightZ' e) := by
      rw [hdist]
      nlinarith
    rcases p with b₁ | ⟨⟩ <;> rcases q with b₂ | ⟨⟩
    · simp only [rigidCellWeightFun]
      split_ifs
      · exact le_rfl
      · exact dist_nonneg
    · dsimp only [rigidCellWeightFun]
      split_ifs <;> linarith
    · dsimp only [rigidCellWeightFun]
      split_ifs <;> linarith
    · simp [rigidCellWeightFun]
  cellWeight_symm e p q := by
    rcases p with b₁ | ⟨⟩ <;> rcases q with b₂ | ⟨⟩
    · simp only [rigidCellWeightFun]
      by_cases h : b₁ = b₂
      · subst h; simp
      · simp [h, Ne.symm h]
    · rfl
    · rfl
    · rfl
  cellWeight_base e := by
    simp [rigidCellWeightFun]
  cellWeight_triangle e p q r := by
    have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (NeZero.pos ε)
    obtain ⟨k, hk, hdist⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e)
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hd_ge : (ε : ℝ) ≤ dist (leftZ' e) (rightZ' e) := by
      rw [hdist]
      nlinarith
    have hd_eq : dist e.fst e.snd = dist (leftZ' e) (rightZ' e) := by
      classical
      simp only [leftZ', rightZ']
      split_ifs
      · rfl
      · exact dist_comm _ _
    have hd_fst : (ε : ℝ) ≤ dist e.fst e.snd := hd_eq.symm ▸ hd_ge
    dsimp only [rigidCellWeightFun]
    split_ifs with hwo
    · have hd1 : dist (leftZ' e) (rightZ' e) = dist e.fst e.snd := hd_eq.symm
      rw [hd1]
      rcases p with b₁ | ⟨⟩ <;> rcases q with b₂ | ⟨⟩ <;> rcases r with b₃ | ⟨⟩
      · cases b₁ <;> cases b₂ <;> cases b₃ <;>
          simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> linarith
      · cases b₁ <;> cases b₂ <;>
          simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> linarith
      · cases b₁ <;> cases b₃ <;>
          simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> linarith
      · cases b₁ <;>
          simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
      · cases b₂ <;> cases b₃ <;>
          simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> linarith
      · cases b₂ <;>
          simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
      · cases b₃ <;>
          simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
      · linarith
    · have hd1 : dist (leftZ' e) (rightZ' e) = dist e.fst e.snd := hd_eq.symm
      rw [hd1]
      rcases p with b₁ | ⟨⟩ <;> rcases q with b₂ | ⟨⟩ <;> rcases r with b₃ | ⟨⟩
      · cases b₁ <;> cases b₂ <;> cases b₃ <;>
          simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> linarith
      · cases b₁ <;> cases b₂ <;>
          simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> linarith
      · cases b₁ <;> cases b₃ <;>
          simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> linarith
      · cases b₁ <;>
          simp only [↓reduceIte, Bool.true_eq_false] <;> linarith
      · cases b₂ <;> cases b₃ <;>
          simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;> linarith
      · cases b₂ <;>
          simp only [↓reduceIte, Bool.true_eq_false] <;> linarith
      · cases b₃ <;>
          simp only [↓reduceIte, Bool.true_eq_false] <;> linarith
      · linarith

/-- The subdivided metric space $Z = Z(X, \varepsilon)$ obtained by subdividing every distinct pair
in $Z' = l_\varepsilon(X)$ with one new point at distances $\varepsilon / 4$ and
$d_{Z'}(z_1, z_2) - \varepsilon / 4$. -/
@[ext]
structure RigidSubdiv (X : Type u) [MetricSpace X] [Nonempty X] (ε : ℝ≥0) [NeZero ε] :
    Type u where
  /-- Underlying point in the canonical projection of the subdivision graph. -/
  val : SubdivSpace (Metric.MetricallyConvexSpace (Metric.ladder ε) X)
    (fun _ : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X) ↦ PUnit.{u + 1})
    (rigidSubdivCellMetric ε)

theorem rigidSubdivCellMetric_posBound {X : Type u} [MetricSpace X] (ε : ℝ≥0) [NeZero ε] :
    ∀ ⦃x y : SubdivVertex (Metric.MetricallyConvexSpace (Metric.ladder ε) X)
        (fun _ ↦ PUnit.{u + 1})⦄,
      (subdivGraph (Metric.MetricallyConvexSpace (Metric.ladder ε) X)
        (fun _ ↦ PUnit.{u + 1})).Adj x y →
      (ε : ℝ) / 4 ≤ subdivWeight (rigidSubdivCellMetric ε) x y := by
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (NeZero.pos ε)
  intro x y hadj
  rcases x with a | ⟨e, ⟨⟩⟩ <;> rcases y with b | ⟨e', ⟨⟩⟩
  · rw [subdivGraph_adj_old_old] at hadj
    obtain ⟨k, hk, hdist⟩ := exists_pos_nat_dist_ladder ε hadj
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    rw [subdivWeight_old_old, hdist]
    nlinarith
  · obtain ⟨k, hk, hdist⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e')
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hd_ge : (ε : ℝ) ≤ dist (leftZ' e') (rightZ' e') := by
      rw [hdist]; nlinarith
    rw [subdivWeight_old_new, toCellVertex_def]
    simp only [rigidSubdivCellMetric, rigidCellWeightFun]
    split_ifs <;> linarith
  · obtain ⟨k, hk, hdist⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e)
    have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hd_ge : (ε : ℝ) ≤ dist (leftZ' e) (rightZ' e) := by
      rw [hdist]; nlinarith
    rw [subdivWeight_new_old, toCellVertex_def]
    simp only [rigidSubdivCellMetric, rigidCellWeightFun]
    split_ifs <;> linarith
  · rcases hadj with ⟨rfl, hij⟩
    exact absurd rfl hij

/-- Nonemptiness of `RigidSubdiv X ε`. -/
instance instNonemptyRigidSubdiv (X : Type u) [MetricSpace X] [Nonempty X]
    (ε : ℝ≥0) [NeZero ε] :
    Nonempty (RigidSubdiv X ε) :=
  ⟨⟨⟨SubdivVertex.old ⟨Classical.arbitrary X⟩⟩⟩⟩

/-- Metric space structure on `RigidSubdiv X ε` for `ε > 0`. -/
@[instance_reducible]
noncomputable instance instMetricSpaceRigidSubdiv (X : Type u) [MetricSpace X] [Nonempty X]
    (ε : ℝ≥0) [NeZero ε] :
    MetricSpace (RigidSubdiv X ε) where
  dist x y := canonicalProjDist
    (subdivGraph (Metric.MetricallyConvexSpace (Metric.ladder ε) X)
      (fun _ : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X) ↦ PUnit.{u + 1}))
    (subdivWeight (rigidSubdivCellMetric ε)) x.val.val y.val.val
  dist_self x := canonicalProjDist_self _ _ _
  dist_comm x y :=
    @dist_comm (CanonicalProj _ _ _ _ _) (instPseudoMetricSpaceCanonicalProj _ _ _) x.val y.val
  dist_triangle x y z :=
    @dist_triangle (CanonicalProj _ _ _ _ _) (instPseudoMetricSpaceCanonicalProj _ _ _)
      x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := RigidSubdiv.ext <|
    (metricSpaceCanonicalProjOfPosBound (subdivGraph_connected _ _)
      (fun _ _ _ ↦ subdivWeight_nonneg _ _ _) (subdivWeight_symm _)
      (div_pos (NNReal.coe_pos.mpr (NeZero.pos ε)) zero_lt_four)
      (rigidSubdivCellMetric_posBound ε)).eq_of_dist_eq_zero h

namespace RigidSubdiv

variable {X : Type u} [MetricSpace X] [Nonempty X] {ε : ℝ≥0} [NeZero ε]

private lemma dist_eq_canonicalProjDist (x y : RigidSubdiv X ε) :
    dist x y = canonicalProjDist
      (subdivGraph (Metric.MetricallyConvexSpace (Metric.ladder ε) X)
        (fun _ : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X) ↦ PUnit.{u + 1}))
      (subdivWeight (rigidSubdivCellMetric ε)) x.val.val y.val.val := rfl

/-- Embed an original point $z \in Z' = l_\varepsilon(X)$ into `RigidSubdiv X ε`. -/
noncomputable def old (z : Metric.MetricallyConvexSpace (Metric.ladder ε) X) : RigidSubdiv X ε :=
  ⟨⟨SubdivVertex.old z⟩⟩

/-- Embed the added point $z_3$ corresponding to an unordered pair $\{z_1, z_2\}$ ($z_1 \prec z_2$)
into `RigidSubdiv X ε`. -/
noncomputable def new (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)) :
    RigidSubdiv X ε :=
  ⟨⟨SubdivVertex.new e PUnit.unit⟩⟩

/-- The $\prec$-smaller endpoint $\underline{\mathrm{left}}(z_3) \in Z'$ of an added point
`new e`. -/
noncomputable def leftPt (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)) :
    Metric.MetricallyConvexSpace (Metric.ladder ε) X :=
  leftZ' e

/-- The $\prec$-larger endpoint $\underline{\mathrm{right}}(z_3) \in Z'$ of an added point
`new e`. -/
noncomputable def rightPt (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)) :
    Metric.MetricallyConvexSpace (Metric.ladder ε) X :=
  rightZ' e

private lemma cases_vertex (P : RigidSubdiv X ε → Prop)
    (hold : ∀ a, P (old a)) (hnew : ∀ e, P (new e)) (x : RigidSubdiv X ε) : P x := by
  rcases x with ⟨⟨a | ⟨e, ⟨⟩⟩⟩⟩
  · exact hold a
  · exact hnew e

theorem old_injective : Function.Injective (old (X := X) (ε := ε)) := by
  intro a b h
  exact SubdivVertex.old.inj (congrArg CanonicalProj.val (congrArg RigidSubdiv.val h))

theorem new_injective : Function.Injective (new (X := X) (ε := ε)) := by
  intro e₁ e₂ h
  have h1 := SubdivVertex.new.inj (congrArg CanonicalProj.val (congrArg RigidSubdiv.val h))
  exact h1.1

theorem old_ne_new (z : Metric.MetricallyConvexSpace (Metric.ladder ε) X)
    (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)) :
    old z ≠ new e := by
  intro h
  have hv : (SubdivVertex.old z : SubdivVertex _ (fun _ ↦ PUnit.{u + 1})) =
      SubdivVertex.new e PUnit.unit :=
    congrArg CanonicalProj.val (congrArg RigidSubdiv.val h)
  cases hv

@[simp]
theorem dist_old_old (a b : Metric.MetricallyConvexSpace (Metric.ladder ε) X) :
    dist (old a) (old b) = dist a b := by
  rw [dist_eq_canonicalProjDist]
  exact subdiv_dist_old_old _ _ a b

@[simp]
theorem dist_new_rightPt (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)) :
    dist (new e) (old (rightPt e)) = (ε : ℝ) / 4 := by
  classical
  let I : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X) → Type u :=
    fun _ ↦ PUnit.{u + 1}
  have hmem : rightPt e ∈ e.1 := rightZ'_mem e
  rw [dist_eq_canonicalProjDist]
  change canonicalProjDist (subdivGraph _ I) (subdivWeight (rigidSubdivCellMetric ε))
    (SubdivVertex.new e PUnit.unit) (SubdivVertex.old (rightPt e)) = _
  rw [subdiv_dist_new_old_of_mem I _ PUnit.unit hmem, subdivWeight_new_old]
  by_cases h : WellOrderingRel e.fst e.snd
  · simp only [rigidSubdivCellMetric, rigidCellWeightFun, toCellVertex_def, rightPt, rightZ', h,
      ↓reduceIte, e.fst_ne_snd.symm]
  · simp only [rigidSubdivCellMetric, rigidCellWeightFun, toCellVertex_def, rightPt, rightZ', h,
      ↓reduceIte]

@[simp]
theorem dist_new_leftPt (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)) :
    dist (new e) (old (leftPt e)) = dist (leftPt e) (rightPt e) - (ε : ℝ) / 4 := by
  classical
  let I : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X) → Type u :=
    fun _ ↦ PUnit.{u + 1}
  have hmem : leftPt e ∈ e.1 := leftZ'_mem e
  rw [dist_eq_canonicalProjDist]
  change canonicalProjDist (subdivGraph _ I) (subdivWeight (rigidSubdivCellMetric ε))
    (SubdivVertex.new e PUnit.unit) (SubdivVertex.old (leftPt e)) = _
  rw [subdiv_dist_new_old_of_mem I _ PUnit.unit hmem, subdivWeight_new_old]
  by_cases h : WellOrderingRel e.fst e.snd
  · simp only [rigidSubdivCellMetric, rigidCellWeightFun, toCellVertex_def, leftPt, rightPt, leftZ',
      rightZ', h, ↓reduceIte, Bool.false_eq_true]
  · simp only [rigidSubdivCellMetric, rigidCellWeightFun, toCellVertex_def, leftPt, rightPt, leftZ',
      rightZ', h, ↓reduceIte, e.fst_ne_snd.symm, Bool.true_eq_false, dist_comm]

/-- Distance from `new e` to any original point `old y` ($y \in Z'$): equals the minimum of the
two two-step walk lengths through `leftPt e` and `rightPt e`. -/
theorem rigidSubdiv_dist_far (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X))
    (y : Metric.MetricallyConvexSpace (Metric.ladder ε) X) :
    dist (new e) (old y) =
      min
        (dist (new e) (old (leftPt e)) + dist (leftPt e) y)
        (dist (new e) (old (rightPt e)) + dist (rightPt e) y) := by
  let I : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X) → Type u :=
    fun _ ↦ PUnit.{u + 1}
  have h1 := subdiv_dist_new_old I (rigidSubdivCellMetric ε) PUnit.unit
    (leftZ'_mem e) (rightZ'_mem e) (leftZ'_ne_rightZ' e) (u' := y)
  have hL : subdivWeight (rigidSubdivCellMetric ε)
      (.new e PUnit.unit) (.old (leftPt e)) = dist (new e) (old (leftPt e)) := by
    rw [dist_eq_canonicalProjDist]
    exact (subdiv_dist_new_old_of_mem I _ PUnit.unit (leftZ'_mem e)).symm
  have hR : subdivWeight (rigidSubdivCellMetric ε)
      (.new e PUnit.unit) (.old (rightPt e)) = dist (new e) (old (rightPt e)) := by
    rw [dist_eq_canonicalProjDist]
    exact (subdiv_dist_new_old_of_mem I _ PUnit.unit (rightZ'_mem e)).symm
  rw [dist_eq_canonicalProjDist]
  change canonicalProjDist (subdivGraph _ I) (subdivWeight (rigidSubdivCellMetric ε))
    (SubdivVertex.new e PUnit.unit) (SubdivVertex.old y) = _
  change canonicalProjDist (subdivGraph _ I) (subdivWeight (rigidSubdivCellMetric ε))
    (SubdivVertex.new e PUnit.unit) (SubdivVertex.old y) =
    min
      (subdivWeight (rigidSubdivCellMetric ε) (.new e PUnit.unit) (.old (leftPt e)) +
        dist (leftPt e) y)
      (subdivWeight (rigidSubdivCellMetric ε) (.new e PUnit.unit) (.old (rightPt e)) +
        dist (rightPt e) y) at h1
  rw [h1, hL, hR]

/-- Normal form of the distance from `new e` to a point
$y \in Z' \setminus \{\mathrm{left}(e), \mathrm{right}(e)\}$: either $(4k - 1)(\varepsilon / 4)$
(`k ≥ 2`) or $(4k + 1)(\varepsilon / 4)$ (`k ≥ 1`). -/
theorem rigidSubdiv_dist_far_cases
    (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X))
    {y : Metric.MetricallyConvexSpace (Metric.ladder ε) X}
    (hy1 : y ≠ leftPt e) (hy2 : y ≠ rightPt e) :
    (∃ k : ℕ, 2 ≤ k ∧
        dist (new e) (old y) = ((4 * k - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4) ∧
        dist (new e) (old (leftPt e)) < dist (new e) (old y)) ∨
      (∃ k : ℕ, 1 ≤ k ∧
        dist (new e) (old y) = ((4 * k + 1 : ℕ) : ℝ) * ((ε : ℝ) / 4)) := by
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (NeZero.pos ε)
  obtain ⟨k, hk, hdz⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e)
  obtain ⟨m₁, hm₁, hd1⟩ := exists_pos_nat_dist_ladder ε (Ne.symm hy1)
  obtain ⟨m₂, hm₂, hd2⟩ := exists_pos_nat_dist_ladder ε (Ne.symm hy2)
  rw [rigidSubdiv_dist_far e y, dist_new_leftPt, dist_new_rightPt, hd1, hd2]
  simp only [leftPt, rightPt] at *
  rw [hdz]
  rcases min_cases
      (((k : ℝ) * (ε : ℝ) - (ε : ℝ) / 4) + (m₁ : ℝ) * (ε : ℝ))
      ((ε : ℝ) / 4 + (m₂ : ℝ) * (ε : ℝ)) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin]
  · refine Or.inl ⟨k + m₁, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    · have hm1R : (1 : ℝ) ≤ (m₁ : ℝ) := Nat.one_le_cast.mpr hm₁
      nlinarith
  · refine Or.inr ⟨m₂, hm₂, ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

/-- Distance between two distinct added vertices `new e` and `new e'`. -/
theorem rigidSubdiv_dist_new_new
    {e e' : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)} (hee' : e ≠ e') :
    dist (new e) (new e') =
      min
        (min
          (dist (new e) (old (leftPt e)) + dist (leftPt e) (leftPt e') +
            dist (old (leftPt e')) (new e'))
          (dist (new e) (old (leftPt e)) + dist (leftPt e) (rightPt e') +
            dist (old (rightPt e')) (new e')))
        (min
          (dist (new e) (old (rightPt e)) + dist (rightPt e) (leftPt e') +
            dist (old (leftPt e')) (new e'))
          (dist (new e) (old (rightPt e)) + dist (rightPt e) (rightPt e') +
            dist (old (rightPt e')) (new e'))) := by
  let I : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X) → Type u :=
    fun _ ↦ PUnit.{u + 1}
  have h2 := subdiv_dist_new_new_of_ne I (rigidSubdivCellMetric ε) hee' PUnit.unit PUnit.unit
    (leftZ'_mem e) (rightZ'_mem e) (leftZ'_ne_rightZ' e)
    (leftZ'_mem e') (rightZ'_mem e') (leftZ'_ne_rightZ' e')
  have hLe : subdivWeight (rigidSubdivCellMetric ε)
      (.new e PUnit.unit) (.old (leftPt e)) = dist (new e) (old (leftPt e)) := by
    rw [dist_eq_canonicalProjDist]
    exact (subdiv_dist_new_old_of_mem I _ PUnit.unit (leftZ'_mem e)).symm
  have hRe : subdivWeight (rigidSubdivCellMetric ε)
      (.new e PUnit.unit) (.old (rightPt e)) = dist (new e) (old (rightPt e)) := by
    rw [dist_eq_canonicalProjDist]
    exact (subdiv_dist_new_old_of_mem I _ PUnit.unit (rightZ'_mem e)).symm
  have hLe' : subdivWeight (rigidSubdivCellMetric ε)
      (.old (leftPt e')) (.new e' PUnit.unit) = dist (old (leftPt e')) (new e') := by
    rw [subdivWeight_symm, dist_comm, dist_eq_canonicalProjDist]
    exact (subdiv_dist_new_old_of_mem I _ PUnit.unit (leftZ'_mem e')).symm
  have hRe' : subdivWeight (rigidSubdivCellMetric ε)
      (.old (rightPt e')) (.new e' PUnit.unit) = dist (old (rightPt e')) (new e') := by
    rw [subdivWeight_symm, dist_comm, dist_eq_canonicalProjDist]
    exact (subdiv_dist_new_old_of_mem I _ PUnit.unit (rightZ'_mem e')).symm
  rw [dist_eq_canonicalProjDist]
  change canonicalProjDist (subdivGraph _ I) (subdivWeight (rigidSubdivCellMetric ε))
    (SubdivVertex.new e PUnit.unit) (SubdivVertex.new e' PUnit.unit) = _
  change canonicalProjDist (subdivGraph _ I) (subdivWeight (rigidSubdivCellMetric ε))
    (SubdivVertex.new e PUnit.unit) (SubdivVertex.new e' PUnit.unit) =
    min
      (min
        (subdivWeight (rigidSubdivCellMetric ε) (.new e PUnit.unit) (.old (leftPt e)) +
          dist (leftPt e) (leftPt e') +
          subdivWeight (rigidSubdivCellMetric ε) (.old (leftPt e')) (.new e' PUnit.unit))
        (subdivWeight (rigidSubdivCellMetric ε) (.new e PUnit.unit) (.old (leftPt e)) +
          dist (leftPt e) (rightPt e') +
          subdivWeight (rigidSubdivCellMetric ε) (.old (rightPt e')) (.new e' PUnit.unit)))
      (min
        (subdivWeight (rigidSubdivCellMetric ε) (.new e PUnit.unit) (.old (rightPt e)) +
          dist (rightPt e) (leftPt e') +
          subdivWeight (rigidSubdivCellMetric ε) (.old (leftPt e')) (.new e' PUnit.unit))
        (subdivWeight (rigidSubdivCellMetric ε) (.new e PUnit.unit) (.old (rightPt e)) +
          dist (rightPt e) (rightPt e') +
          subdivWeight (rigidSubdivCellMetric ε) (.old (rightPt e')) (.new e' PUnit.unit))) at h2
  rw [h2, hLe, hRe, hLe', hRe']

omit [Nonempty X] in
private lemma exists_nat_dist_old_eq {a b : Metric.MetricallyConvexSpace (Metric.ladder ε) X} :
    ∃ m : ℕ, dist a b = (4 * m : ℕ) * ((ε : ℝ) / 4) := by
  by_cases hab : a = b
  · subst hab
    exact ⟨0, by simp⟩
  · obtain ⟨k, _, hdist⟩ := exists_pos_nat_dist_ladder ε hab
    refine ⟨k, ?_⟩
    rw [hdist, Nat.cast_mul, Nat.cast_ofNat]
    ring

private lemma rigidSubdiv_dist_new_old_cases
    (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X))
    (b : Metric.MetricallyConvexSpace (Metric.ladder ε) X) :
    (b = rightPt e ∧ dist (new e) (old b) = (ε : ℝ) / 4) ∨
    (b = leftPt e ∧ ∃ k : ℕ, 1 ≤ k ∧
      dist (new e) (old b) = ((4 * k - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4)) ∨
    (b ≠ leftPt e ∧ b ≠ rightPt e ∧
      ((∃ k : ℕ, 2 ≤ k ∧ dist (new e) (old b) = ((4 * k - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4) ∧
          dist (new e) (old (leftPt e)) < dist (new e) (old b)) ∨
       (∃ m : ℕ, 1 ≤ m ∧ dist (new e) (old b) = ((4 * m + 1 : ℕ) : ℝ) * ((ε : ℝ) / 4)))) := by
  obtain ⟨k, hk, hdz⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e)
  by_cases hbR : b = rightPt e
  · subst hbR
    exact Or.inl ⟨rfl, dist_new_rightPt e⟩
  · by_cases hbL : b = leftPt e
    · subst hbL
      refine Or.inr (Or.inl ⟨rfl, k, hk, ?_⟩)
      rw [dist_new_leftPt, leftPt, rightPt, hdz, Nat.cast_sub (by omega), Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      ring
    · exact Or.inr (Or.inr ⟨hbL, hbR, rigidSubdiv_dist_far_cases e hbL hbR⟩)

/-- Modular representation of the distance between two distinct added vertices `new e` and
`new e'`: `(4 * k - 2) * (ε / 4)` or `(4 * k) * (ε / 4)` (`k ≥ 1`). -/
theorem rigidSubdiv_dist_new_new_form
    {e e' : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)} (hee' : e ≠ e') :
    ∃ n : ℕ, 1 ≤ n ∧ (n % 4 = 0 ∨ n % 4 = 2) ∧
      dist (new e) (new e') = (n : ℝ) * ((ε : ℝ) / 4) := by
  obtain ⟨kz, hkz, hdz⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e)
  obtain ⟨ky, hky, hdy⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e')
  obtain ⟨mLL, hmLL⟩ := exists_nat_dist_old_eq (a := leftPt e) (b := leftPt e')
  obtain ⟨mLR, hmLR⟩ := exists_nat_dist_old_eq (a := leftPt e) (b := rightPt e')
  obtain ⟨mRL, hmRL⟩ := exists_nat_dist_old_eq (a := rightPt e) (b := leftPt e')
  obtain ⟨mRR, hmRR⟩ := exists_nat_dist_old_eq (a := rightPt e) (b := rightPt e')
  rw [rigidSubdiv_dist_new_new hee',
    dist_comm (old (leftPt e')) (new e'),
    dist_comm (old (rightPt e')) (new e'),
    dist_new_leftPt, dist_new_rightPt, dist_new_leftPt, dist_new_rightPt,
    hmLL, hmLR, hmRL, hmRR]
  simp only [leftPt, rightPt, hdz, hdy]
  rcases min_cases
      (min
        (((kz : ℝ) * (ε : ℝ) - (ε : ℝ) / 4) +
          ((4 * mLL : ℕ) : ℝ) * ((ε : ℝ) / 4) + ((ky : ℝ) * (ε : ℝ) - (ε : ℝ) / 4))
        (((kz : ℝ) * (ε : ℝ) - (ε : ℝ) / 4) +
          ((4 * mLR : ℕ) : ℝ) * ((ε : ℝ) / 4) + (ε : ℝ) / 4))
      (min
        ((ε : ℝ) / 4 + ((4 * mRL : ℕ) : ℝ) * ((ε : ℝ) / 4) +
          ((ky : ℝ) * (ε : ℝ) - (ε : ℝ) / 4))
        ((ε : ℝ) / 4 + ((4 * mRR : ℕ) : ℝ) * ((ε : ℝ) / 4) + (ε : ℝ) / 4))
    with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
  · rcases min_cases
        (((kz : ℝ) * (ε : ℝ) - (ε : ℝ) / 4) +
          ((4 * mLL : ℕ) : ℝ) * ((ε : ℝ) / 4) + ((ky : ℝ) * (ε : ℝ) - (ε : ℝ) / 4))
        (((kz : ℝ) * (ε : ℝ) - (ε : ℝ) / 4) +
          ((4 * mLR : ℕ) : ℝ) * ((ε : ℝ) / 4) + (ε : ℝ) / 4)
      with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2]
    · refine ⟨4 * (kz + mLL + ky) - 2, by omega, Or.inr (by omega), ?_⟩
      push_cast [Nat.cast_sub (by omega : 2 ≤ 4 * (kz + mLL + ky))]
      ring
    · refine ⟨4 * (kz + mLR), by omega, Or.inl (by omega), ?_⟩
      push_cast
      ring
  · rcases min_cases
        ((ε : ℝ) / 4 + ((4 * mRL : ℕ) : ℝ) * ((ε : ℝ) / 4) +
          ((ky : ℝ) * (ε : ℝ) - (ε : ℝ) / 4))
        ((ε : ℝ) / 4 + ((4 * mRR : ℕ) : ℝ) * ((ε : ℝ) / 4) + (ε : ℝ) / 4)
      with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2]
    · refine ⟨4 * (mRL + ky), by omega, Or.inl (by omega), ?_⟩
      push_cast
      ring
    · refine ⟨4 * mRR + 2, by omega, Or.inr (by omega), ?_⟩
      push_cast
      ring

/-- Every pair of distinct points in `RigidSubdiv X ε` has distance equal to a positive integer
multiple of `ε / 4`. -/
theorem rigidSubdiv_dist_eq_nat_mul {x y : RigidSubdiv X ε} (hxy : x ≠ y) :
    ∃ n : ℕ, 1 ≤ n ∧ dist x y = (n : ℝ) * ((ε : ℝ) / 4) := by
  induction x using cases_vertex with
  | hold a =>
    induction y using cases_vertex with
    | hold b =>
      have hab : a ≠ b := fun h ↦ hxy (congrArg old h)
      obtain ⟨k, hk, hdist⟩ := exists_pos_nat_dist_ladder ε hab
      refine ⟨4 * k, by omega, ?_⟩
      rw [dist_old_old, hdist, Nat.cast_mul, Nat.cast_ofNat]
      ring
    | hnew e' =>
      rw [dist_comm]
      rcases rigidSubdiv_dist_new_old_cases e' a with
        ⟨_, hd⟩ | ⟨_, k, hk, hd⟩ | ⟨_, _, ⟨k, hk, hd, _⟩ | ⟨m, hm, hd⟩⟩
      · exact ⟨1, le_rfl, by simpa using hd⟩
      · exact ⟨4 * k - 1, by omega, hd⟩
      · exact ⟨4 * k - 1, by omega, hd⟩
      · exact ⟨4 * m + 1, by omega, hd⟩
  | hnew e =>
    induction y using cases_vertex with
    | hold b =>
      rcases rigidSubdiv_dist_new_old_cases e b with
        ⟨_, hd⟩ | ⟨_, k, hk, hd⟩ | ⟨_, _, ⟨k, hk, hd, _⟩ | ⟨m, hm, hd⟩⟩
      · exact ⟨1, le_rfl, by simpa using hd⟩
      · exact ⟨4 * k - 1, by omega, hd⟩
      · exact ⟨4 * k - 1, by omega, hd⟩
      · exact ⟨4 * m + 1, by omega, hd⟩
    | hnew e' =>
      have hee' : e ≠ e' := fun h ↦ hxy (congrArg new h)
      obtain ⟨n, hn, _, hd⟩ := rigidSubdiv_dist_new_new_form hee'
      exact ⟨n, hn, hd⟩

/-- Separation radius of `RigidSubdiv X ε` is at least `ε / 4`. -/
theorem le_sepRadius_rigidSubdiv :
    ENNReal.ofReal ((ε : ℝ) / 4) ≤ Metric.sepRadius (RigidSubdiv X ε) := by
  have hεpos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr (NeZero.pos ε)
  refine Metric.le_sepRadius_iff.mpr fun x y hxy ↦ ?_
  have hv : x.val.val ≠ y.val.val := fun h ↦
    hxy (RigidSubdiv.ext (CanonicalProj.ext h))
  rw [edist_dist, dist_eq_canonicalProjDist]
  exact ENNReal.ofReal_le_ofReal
    (le_canonicalProjDist_of_posBound (subdivGraph_connected _ _) (by positivity)
      (rigidSubdivCellMetric_posBound ε) hv)

private lemma nat_mul_quarter_inj {n m : ℕ}
    (h : (n : ℝ) * ((ε : ℝ) / 4) = (m : ℝ) * ((ε : ℝ) / 4)) : n = m := by
  have hεpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (NeZero.pos ε)
  have hεR : (0 : ℝ) < (ε : ℝ) / 4 := by positivity
  have hcast : (n : ℝ) = (m : ℝ) := mul_right_cancel₀ hεR.ne' h
  exact Nat.cast_injective hcast

/-- Class 1 characterization: two points of `RigidSubdiv X ε` lie at distance `ε / 4` if and only
if one is `new e` and the other is `old (rightPt e)`. -/
theorem rigidSubdiv_dist_eq_quarter_iff (x y : RigidSubdiv X ε) :
    dist x y = (ε : ℝ) / 4 ↔
      (∃ e, x = new e ∧ y = old (rightPt e)) ∨
        (∃ e, y = new e ∧ x = old (rightPt e)) := by
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (NeZero.pos ε)
  constructor
  · intro hdist
    have h1eq : (ε : ℝ) / 4 = (1 : ℕ) * ((ε : ℝ) / 4) := by simp
    induction x using cases_vertex with
    | hold a =>
      induction y using cases_vertex with
      | hold b =>
        by_cases hab : a = b
        · subst hab
          rw [dist_self] at hdist
          linarith
        · obtain ⟨k, hk, hd⟩ := exists_pos_nat_dist_ladder ε hab
          rw [dist_old_old, hd, h1eq] at hdist
          have h1 : (4 * k : ℕ) * ((ε : ℝ) / 4) = (1 : ℕ) * ((ε : ℝ) / 4) := by
            rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
          have hnat := nat_mul_quarter_inj h1
          omega
      | hnew e' =>
        refine Or.inr ⟨e', rfl, ?_⟩
        rw [dist_comm] at hdist
        rcases rigidSubdiv_dist_new_old_cases e' a with
          ⟨haR, _⟩ | ⟨_, k, hk, hd⟩ | ⟨_, _, ⟨k, hk, hd, _⟩ | ⟨m, hm, hd⟩⟩
        · rw [haR]
        · exfalso
          have hnat := nat_mul_quarter_inj (hd.symm.trans (hdist.trans h1eq))
          omega
        · exfalso
          have hnat := nat_mul_quarter_inj (hd.symm.trans (hdist.trans h1eq))
          omega
        · exfalso
          have hnat := nat_mul_quarter_inj (hd.symm.trans (hdist.trans h1eq))
          omega
    | hnew e =>
      induction y using cases_vertex with
      | hold b =>
        refine Or.inl ⟨e, rfl, ?_⟩
        rcases rigidSubdiv_dist_new_old_cases e b with
          ⟨hbR, _⟩ | ⟨_, k, hk, hd⟩ | ⟨_, _, ⟨k, hk, hd, _⟩ | ⟨m, hm, hd⟩⟩
        · rw [hbR]
        · exfalso
          have hnat := nat_mul_quarter_inj (hd.symm.trans (hdist.trans h1eq))
          omega
        · exfalso
          have hnat := nat_mul_quarter_inj (hd.symm.trans (hdist.trans h1eq))
          omega
        · exfalso
          have hnat := nat_mul_quarter_inj (hd.symm.trans (hdist.trans h1eq))
          omega
      | hnew e' =>
        exfalso
        by_cases hee' : e = e'
        · subst hee'
          rw [dist_self] at hdist
          linarith
        · obtain ⟨n, _, hmod, hd⟩ := rigidSubdiv_dist_new_new_form hee'
          have hnat := nat_mul_quarter_inj (hd.symm.trans (hdist.trans h1eq))
          omega
  · rintro (⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
    · exact dist_new_rightPt e
    · rw [dist_comm]
      exact dist_new_rightPt e

/-- Combined characterization of Class 3 and Class 5 distances: if the distance from `new e` to `y`
has the form `(4 * k - 1) * (ε / 4)` (`k ≥ 1`), then
`dist (new e) (old (leftPt e)) ≤ dist (new e) y`, with equality if and only if
`y = old (leftPt e)`. -/
theorem rigidSubdiv_le_dist_of_mod_three
    (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X))
    {y : RigidSubdiv X ε} {k : ℕ} (hk : 1 ≤ k)
    (hdist : dist (new e) y = ((4 * k - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4)) :
    dist (new e) (old (leftPt e)) ≤ dist (new e) y ∧
      (dist (new e) y = dist (new e) (old (leftPt e)) ↔ y = old (leftPt e)) := by
  induction y using cases_vertex with
  | hold b =>
    rcases rigidSubdiv_dist_new_old_cases e b with
      ⟨_, hd⟩ | ⟨hbL, _⟩ | ⟨hbL, _, ⟨k', hk', hd, hlt⟩ | ⟨m, hm, hd⟩⟩
    · exfalso
      have h1 : ((4 * k - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4) = (1 : ℕ) * ((ε : ℝ) / 4) := by
        rw [← hdist, hd, Nat.cast_one, one_mul]
      have hnat := nat_mul_quarter_inj h1
      omega
    · subst hbL
      exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    · exact ⟨hlt.le, ⟨fun h ↦ absurd h hlt.ne', fun h ↦ absurd (old_injective h) hbL⟩⟩
    · exfalso
      have hnat := nat_mul_quarter_inj (hdist.symm.trans hd)
      omega
  | hnew e' =>
    exfalso
    by_cases hee' : e = e'
    · subst hee'
      rw [dist_self] at hdist
      have h1 : ((4 * k - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4) = (0 : ℕ) * ((ε : ℝ) / 4) := by
        rw [← hdist, Nat.cast_zero, zero_mul]
      have hnat := nat_mul_quarter_inj h1
      omega
    · obtain ⟨n, _, hmod, hd⟩ := rigidSubdiv_dist_new_new_form hee'
      have hnat := nat_mul_quarter_inj (hdist.symm.trans hd)
      omega

/-- Closest left-neighbor inequality: if `y ≠ leftPt e` and `dist (new e) (old y)` has the form
`(4 * k - 1) * (ε / 4)` (`k ≥ 1`, i.e., $y = \underline{\mathrm{far\, left}}(z_3)$), then
`dist (new e) (old (leftPt e)) < dist (new e) (old y)`. -/
theorem rigidSubdiv_dist_leftPt_lt_farLeft
    (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X))
    {y : Metric.MetricallyConvexSpace (Metric.ladder ε) X} (hy : y ≠ leftPt e)
    {k : ℕ} (hk : 1 ≤ k)
    (hdist : dist (new e) (old y) = ((4 * k - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4)) :
    dist (new e) (old (leftPt e)) < dist (new e) (old y) := by
  obtain ⟨hle, hiff⟩ := rigidSubdiv_le_dist_of_mod_three e hk hdist
  refine lt_of_le_of_ne hle fun heq ↦ hy (old_injective (hiff.mp heq.symm))

private def isometryEquiv_of_perm_mapEDistortion_lt (φ : Equiv.Perm (RigidSubdiv X ε))
    (hφ : Metric.mapEDistortion φ < ENNReal.ofReal ((ε : ℝ) / 4)) :
    RigidSubdiv X ε ≃ᵢ RigidSubdiv X ε where
  toEquiv := φ
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    dsimp only [Equiv.toFun_as_coe]
    have hεpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (NeZero.pos ε)
    have hεR : (0 : ℝ) < (ε : ℝ) / 4 := by positivity
    by_cases hxy : x = y
    · subst hxy; simp
    · have hφxy : φ x ≠ φ y := φ.injective.ne hxy
      obtain ⟨n₁, _, hn₁⟩ := rigidSubdiv_dist_eq_nat_mul hxy
      obtain ⟨n₂, _, hn₂⟩ := rigidSubdiv_dist_eq_nat_mul hφxy
      have hed : edist (dist x y) (dist (φ x) (φ y)) < ENNReal.ofReal ((ε : ℝ) / 4) :=
        (Metric.edist_dist_le_mapEDistortion φ x y).trans_lt hφ
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff hεR] at hed
      rw [hn₁, hn₂] at hed
      have habs : |(n₁ : ℝ) - (n₂ : ℝ)| * ((ε : ℝ) / 4) < 1 * ((ε : ℝ) / 4) := by
        nth_rw 1 [← abs_of_pos hεR]
        rw [← abs_mul, sub_mul, one_mul]
        exact hed
      have hlt1 : |(n₁ : ℤ) - (n₂ : ℤ)| < (1 : ℤ) := by
        exact_mod_cast lt_of_mul_lt_mul_right habs hεR.le
      have hlt_pair := abs_lt.mp hlt1
      have heq : n₁ = n₂ := by omega
      rw [hn₁, hn₂, heq]

/-- Class 1 preservation: any bijection `φ` of `RigidSubdiv X ε` with
`mapEDistortion φ < ENNReal.ofReal (ε / 4)` preserves pairs at distance `ε / 4`. -/
theorem rigidSubdiv_map_dist_quarter (φ : Equiv.Perm (RigidSubdiv X ε))
    (hφ : Metric.mapEDistortion φ < ENNReal.ofReal ((ε : ℝ) / 4))
    (x y : RigidSubdiv X ε) :
    dist (φ x) (φ y) = (ε : ℝ) / 4 ↔ dist x y = (ε : ℝ) / 4 := by
  let ψ := isometryEquiv_of_perm_mapEDistortion_lt φ hφ
  change dist (ψ x) (ψ y) = (ε : ℝ) / 4 ↔ dist x y = (ε : ℝ) / 4
  rw [ψ.dist_eq x y]

/-- Class 3 / Class 5 preservation: any bijection `φ` of `RigidSubdiv X ε` with
`mapEDistortion φ < ENNReal.ofReal (ε / 4)` preserves pairs at distance
`(4 * k - 1) * (ε / 4)`. -/
theorem rigidSubdiv_map_dist_mod_three (φ : Equiv.Perm (RigidSubdiv X ε))
    (hφ : Metric.mapEDistortion φ < ENNReal.ofReal ((ε : ℝ) / 4))
    (x y : RigidSubdiv X ε) (k : ℕ) :
    dist (φ x) (φ y) = ((4 * k - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4) ↔
      dist x y = ((4 * k - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4) := by
  let ψ := isometryEquiv_of_perm_mapEDistortion_lt φ hφ
  change dist (ψ x) (ψ y) = ((4 * k - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4) ↔
    dist x y = ((4 * k - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4)
  rw [ψ.dist_eq x y]

/-- Cardinality invariance of `ε / 4`-spheres: for any bijection `φ` of `RigidSubdiv X ε` with
`mapEDistortion φ < ENNReal.ofReal (ε / 4)`, the cardinal number of points at distance `ε / 4`
from `φ x` equals the cardinal number of points at distance `ε / 4` from `x`. -/
theorem rigidSubdiv_card_quarter_eq (φ : Equiv.Perm (RigidSubdiv X ε))
    (hφ : Metric.mapEDistortion φ < ENNReal.ofReal ((ε : ℝ) / 4))
    (x : RigidSubdiv X ε) :
    Cardinal.mk {w : RigidSubdiv X ε // dist (φ x) w = (ε : ℝ) / 4} =
      Cardinal.mk {w : RigidSubdiv X ε // dist x w = (ε : ℝ) / 4} := by
  let ψ := isometryEquiv_of_perm_mapEDistortion_lt φ hφ
  have hψ : ∀ u v : RigidSubdiv X ε, dist (ψ u) (ψ v) = dist u v := ψ.dist_eq
  refine Cardinal.mk_congr ⟨fun w ↦ ⟨ψ.symm w.1, ?_⟩, fun w ↦ ⟨ψ w.1, ?_⟩,
    fun w ↦ Subtype.ext (ψ.apply_symm_apply w.1), fun w ↦ Subtype.ext (ψ.symm_apply_apply w.1)⟩
  · have h : dist (ψ x) w.1 = (ε : ℝ) / 4 := w.2
    rwa [← hψ x (ψ.symm w.1), ψ.apply_symm_apply]
  · have h : dist x w.1 = (ε : ℝ) / 4 := w.2
    change dist (ψ x) (ψ w.1) = (ε : ℝ) / 4
    rwa [hψ x w.1]

private lemma quarter_nbr_empty_iff (a₁ : Metric.MetricallyConvexSpace (Metric.ladder ε) X)
    (ha₁ : ∀ y : Metric.MetricallyConvexSpace (Metric.ladder ε) X, ¬ WellOrderingRel y a₁)
    (x : RigidSubdiv X ε) :
    (∀ w : RigidSubdiv X ε, dist x w ≠ (ε : ℝ) / 4) ↔ x = old a₁ := by
  constructor
  · intro hno
    induction x using cases_vertex with
    | hold a =>
      congr 1
      by_contra hne
      rcases trichotomous_of WellOrderingRel a a₁ with ha_lt | rfl | ha_gt
      · exact absurd ha_lt (ha₁ a)
      · exact hne rfl
      · let e := OffDiagPair.mk a₁ a (ne_of_irrefl ha_gt)
        have hd : dist (old a) (new e) = (ε : ℝ) / 4 := by
          rw [dist_comm, ← rightZ'_mk_of_rel ha_gt]
          exact dist_new_rightPt e
        exact hno (new e) hd
    | hnew e =>
      exact absurd (dist_new_rightPt e) (hno (old (rightPt e)))
  · rintro rfl w hw
    rcases ((rigidSubdiv_dist_eq_quarter_iff (old a₁) w).mp hw) with
      ⟨e, h1, _⟩ | ⟨e, _, h2⟩
    · exact old_ne_new a₁ e h1
    · obtain rfl : a₁ = rightPt e := old_injective h2
      exact ha₁ (leftPt e) (wellOrderingRel_leftZ'_rightZ' e)

private lemma quarter_nbr_unique_iff (a₁ : Metric.MetricallyConvexSpace (Metric.ladder ε) X)
    (ha₁ : ∀ y : Metric.MetricallyConvexSpace (Metric.ladder ε) X, ¬ WellOrderingRel y a₁)
    (y₂ : Metric.MetricallyConvexSpace (Metric.ladder ε) X)
    (e' : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X))
    (he' : rightPt e' = y₂) :
    (∀ w : RigidSubdiv X ε, dist (old y₂) w = (ε : ℝ) / 4 → w = new e') →
      leftPt e' = a₁ := by
  intro huniq
  by_contra hne
  have hlt : WellOrderingRel a₁ y₂ := by
    have hy2_ne : y₂ ≠ a₁ := fun h ↦ by
      have hrel := wellOrderingRel_leftZ'_rightZ' e'
      change WellOrderingRel (leftZ' e') (rightPt e') at hrel
      rw [he', h] at hrel
      exact ha₁ (leftZ' e') hrel
    rcases trichotomous_of WellOrderingRel a₁ y₂ with h | rfl | h
    · exact h
    · exact absurd rfl hy2_ne
    · exact absurd h (ha₁ y₂)
  let e₀ := OffDiagPair.mk a₁ y₂ (ne_of_irrefl hlt)
  have hd : dist (old y₂) (new e₀) = (ε : ℝ) / 4 := by
    rw [dist_comm, ← rightZ'_mk_of_rel hlt]
    exact dist_new_rightPt e₀
  have heq : new e₀ = new e' := huniq (new e₀) hd
  have he_eq : e₀ = e' := new_injective heq
  have hl : leftPt e₀ = leftPt e' := congrArg leftPt he_eq
  rw [leftPt, leftZ'_mk_of_rel hlt] at hl
  exact hne hl.symm

private lemma map_new_eq (ψ : RigidSubdiv X ε ≃ᵢ RigidSubdiv X ε)
    (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)) :
    ∃ e', ψ (new e) = new e' ∧ ψ (old (rightPt e)) = old (rightPt e') := by
  let Z' := Metric.MetricallyConvexSpace (Metric.ladder ε) X
  let hw : IsWellOrder Z' WellOrderingRel := inferInstance
  let a₁ : Z' := hw.wf.min Set.univ Set.univ_nonempty
  have ha₁ : ∀ y : Z', ¬ WellOrderingRel y a₁ :=
    fun y hy ↦ hw.wf.not_lt_min Set.univ (Set.mem_univ y) hy
  have hfix_a1 : ψ (old a₁) = old a₁ := by
    rw [← quarter_nbr_empty_iff a₁ ha₁]
    intro w hdist
    have hw' : dist (old a₁) (ψ.symm w) = (ε : ℝ) / 4 := by
      rw [← ψ.dist_eq, ψ.apply_symm_apply]
      exact hdist
    exact (quarter_nbr_empty_iff a₁ ha₁ (old a₁)).mpr rfl (ψ.symm w) hw'
  have hd : dist (ψ (new e)) (ψ (old (rightPt e))) = (ε : ℝ) / 4 := by
    rw [ψ.dist_eq, dist_new_rightPt]
  rcases ((rigidSubdiv_dist_eq_quarter_iff _ _).mp hd) with
    ⟨e', h1, h2⟩ | ⟨e', h1, h2⟩
  · exact ⟨e', h1, h2⟩
  · exfalso
    have hleft_e' : leftPt e' = a₁ := by
      refine quarter_nbr_unique_iff a₁ ha₁ (rightPt e') e' rfl fun w hdist ↦ ?_
      have hw' : dist (new e) (ψ.symm w) = (ε : ℝ) / 4 := by
        rw [← ψ.dist_eq, ψ.apply_symm_apply, h2]
        exact hdist
      rcases ((rigidSubdiv_dist_eq_quarter_iff (new e) (ψ.symm w)).mp hw') with
        ⟨e'', he1, he2⟩ | ⟨e'', _, he2⟩
      · obtain rfl : e'' = e := new_injective he1.symm
        exact (ψ.symm_apply_eq.mp he2).trans h1
      · exact absurd he2.symm (old_ne_new _ _)
    have hleft_e : leftPt e = a₁ := by
      refine quarter_nbr_unique_iff a₁ ha₁ (rightPt e) e rfl fun w hdist ↦ ?_
      have hw' : dist (new e') (ψ w) = (ε : ℝ) / 4 := by
        rw [← h1, ψ.dist_eq]
        exact hdist
      rcases ((rigidSubdiv_dist_eq_quarter_iff (new e') (ψ w)).mp hw') with
        ⟨e'', he1, he2⟩ | ⟨e'', _, he2⟩
      · obtain rfl : e'' = e' := new_injective he1.symm
        exact ψ.injective (he2.trans h2.symm)
      · exact absurd he2.symm (old_ne_new _ _)
    have hfix_left : ψ (old (leftPt e)) = old (leftPt e') := by
      rw [hleft_e, hleft_e', hfix_a1]
    obtain ⟨kz, hkz, hdz⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e)
    obtain ⟨ky, hky, hdy⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e')
    have hdist_eq : dist (new e) (old (leftPt e)) =
        dist (old (rightPt e')) (old (leftPt e')) := by
      rw [← ψ.dist_eq, h2, hfix_left]
    rw [dist_new_leftPt, leftPt, rightPt, hdz, dist_old_old, dist_comm, leftPt, rightPt, hdy]
      at hdist_eq
    have h1' : (4 * kz - 1 : ℕ) * ((ε : ℝ) / 4) = (4 * ky : ℕ) * ((ε : ℝ) / 4) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith
    have hnat := nat_mul_quarter_inj h1'
    omega

/-- Under any bijection `φ` of `RigidSubdiv X ε` with
`mapEDistortion φ < ENNReal.ofReal (ε / 4)`, every added point `new e` maps to some `new e'` and
`old (rightPt e)` maps to `old (rightPt e')`. -/
theorem rigidSubdiv_map_new_and_rightPt (φ : Equiv.Perm (RigidSubdiv X ε))
    (hφ : Metric.mapEDistortion φ < ENNReal.ofReal ((ε : ℝ) / 4))
    (e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)) :
    ∃ e', φ (new e) = new e' ∧ φ (old (rightPt e)) = old (rightPt e') :=
  map_new_eq (isometryEquiv_of_perm_mapEDistortion_lt φ hφ) e

private lemma map_leftPt_eq (ψ : RigidSubdiv X ε ≃ᵢ RigidSubdiv X ε)
    {e e' : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)}
    (hnew : ψ (new e) = new e') :
    ψ (old (leftPt e)) = old (leftPt e') := by
  obtain ⟨kz, hkz, hdz⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e)
  obtain ⟨ky, hky, hdy⟩ := exists_pos_nat_dist_ladder ε (leftZ'_ne_rightZ' e')
  have hdl : dist (new e) (old (leftPt e)) =
      ((4 * kz - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4) := by
    rw [dist_new_leftPt, leftPt, rightPt, hdz, Nat.cast_sub (by omega), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  have hdr : dist (new e') (old (leftPt e')) =
      ((4 * ky - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4) := by
    rw [dist_new_leftPt, leftPt, rightPt, hdy, Nat.cast_sub (by omega), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  have h1 : dist (new e') (ψ (old (leftPt e))) =
      ((4 * kz - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4) := by
    rw [← hnew, ψ.dist_eq, hdl]
  have h2 : dist (new e) (ψ.symm (old (leftPt e'))) =
      ((4 * ky - 1 : ℕ) : ℝ) * ((ε : ℝ) / 4) := by
    have hsym : ψ.symm (new e') = new e := ψ.symm_apply_eq.mpr hnew.symm
    rw [← hsym, ψ.symm.dist_eq, hdr]
  have hmod1 := rigidSubdiv_le_dist_of_mod_three e' hkz h1
  have hmod2 := rigidSubdiv_le_dist_of_mod_three e hky h2
  have heq : dist (new e') (ψ (old (leftPt e))) =
      dist (new e') (old (leftPt e')) := by
    have hsym_dist : dist (new e) (ψ.symm (old (leftPt e'))) =
        dist (new e') (old (leftPt e')) := by
      have hsym : ψ.symm (new e') = new e := ψ.symm_apply_eq.mpr hnew.symm
      rw [← hsym, ψ.symm.dist_eq]
    have hfwd_dist : dist (new e') (ψ (old (leftPt e))) =
        dist (new e) (old (leftPt e)) := by
      rw [← hnew, ψ.dist_eq]
    linarith [hmod1.1, hmod2.1]
  exact hmod1.2.mp heq

/-- Under any bijection `φ` of `RigidSubdiv X ε` with
`mapEDistortion φ < ENNReal.ofReal (ε / 4)`, if `φ (new e) = new e'`, then
`φ (old (leftPt e)) = old (leftPt e')`. -/
theorem rigidSubdiv_map_leftPt (φ : Equiv.Perm (RigidSubdiv X ε))
    (hφ : Metric.mapEDistortion φ < ENNReal.ofReal ((ε : ℝ) / 4))
    {e e' : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X)}
    (hnew : φ (new e) = new e') :
    φ (old (leftPt e)) = old (leftPt e') :=
  map_leftPt_eq (isometryEquiv_of_perm_mapEDistortion_lt φ hφ) hnew

private lemma exists_old_map_of_isometryEquiv [Nontrivial X]
    (ψ : RigidSubdiv X ε ≃ᵢ RigidSubdiv X ε)
    (x : Metric.MetricallyConvexSpace (Metric.ladder ε) X) :
    ∃ x' : Metric.MetricallyConvexSpace (Metric.ladder ε) X, ψ (old x) = old x' := by
  obtain ⟨w, hwx⟩ := exists_ne x
  rcases trichotomous_of WellOrderingRel x w with hlt | rfl | hgt
  · let e := OffDiagPair.mk x w (ne_of_irrefl hlt)
    obtain ⟨e', hnew, _⟩ := map_new_eq ψ e
    have hL := map_leftPt_eq ψ hnew
    rw [leftPt, leftZ'_mk_of_rel hlt] at hL
    exact ⟨leftPt e', hL⟩
  · exact absurd rfl hwx
  · let e := OffDiagPair.mk w x (ne_of_irrefl hgt)
    obtain ⟨e', _, hR⟩ := map_new_eq ψ e
    rw [rightPt, rightZ'_mk_of_rel hgt] at hR
    exact ⟨rightPt e', hR⟩

/-- Any isometric self-equivalence of `RigidSubdiv X ε` (`Nontrivial X`, `ε > 0`) is the
identity. -/
theorem rigidSubdiv_isometryEquiv_eq_refl [Nontrivial X]
    (ψ : RigidSubdiv X ε ≃ᵢ RigidSubdiv X ε) :
    ψ = IsometryEquiv.refl (RigidSubdiv X ε) := by
  let Z' := Metric.MetricallyConvexSpace (Metric.ladder ε) X
  choose f hf using exists_old_map_of_isometryEquiv ψ
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply old_injective
    apply ψ.injective
    rw [hf x, hf y, hxy]
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨y', hy'⟩ := exists_old_map_of_isometryEquiv ψ.symm y
    refine ⟨y', old_injective ?_⟩
    rw [← hf y', ← hy', ψ.apply_symm_apply]
  let φZ' : Equiv.Perm Z' := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hmono : ∀ ⦃x y : Z'⦄, WellOrderingRel x y → WellOrderingRel (φZ' x) (φZ' y) := by
    intro x y hxy
    let e := OffDiagPair.mk x y (ne_of_irrefl hxy)
    obtain ⟨e', hnew, hR⟩ := map_new_eq ψ e
    have hL := map_leftPt_eq ψ hnew
    have hx' : φZ' x = leftPt e' := by
      apply old_injective
      change old (f x) = old (leftPt e')
      rw [← hf x, ← hL, leftPt, leftZ'_mk_of_rel hxy]
    have hy' : φZ' y = rightPt e' := by
      apply old_injective
      change old (f y) = old (rightPt e')
      rw [← hf y, ← hR, rightPt, rightZ'_mk_of_rel hxy]
    rw [hx', hy']
    exact wellOrderingRel_leftZ'_rightZ' e'
  have hperm1 : φZ' = 1 := perm_eq_one_of_isWellOrder WellOrderingRel φZ' hmono
  have hfix_old : ∀ x : Z', ψ (old x) = old x := by
    intro x
    have hx : f x = x := Equiv.Perm.congr_fun hperm1 x
    rw [hf x, hx]
  refine IsometryEquiv.ext fun z ↦ ?_
  induction z using cases_vertex with
  | hold x => exact hfix_old x
  | hnew e =>
    obtain ⟨e', hnew, hR⟩ := map_new_eq ψ e
    have hL := map_leftPt_eq ψ hnew
    have hLeq : leftPt e' = leftPt e := old_injective (by rw [← hL, hfix_old])
    have hReq : rightPt e' = rightPt e := old_injective (by rw [← hR, hfix_old])
    have hee' : e' = e := by
      apply Subtype.ext
      rw [← mk_leftZ'_rightZ' e', ← mk_leftZ'_rightZ' e]
      exact congrArg₂ Sym2.mk hLeq hReq
    exact hnew.trans (congrArg new hee')

/-- Every bijection `φ` of `RigidSubdiv X ε` (`Nontrivial X`, `ε > 0`) with
`mapEDistortion φ < ENNReal.ofReal (ε / 4)` is the identity mapping. -/
theorem rigidSubdiv_perm_eq_one_of_mapEDistortion_lt [Nontrivial X]
    (φ : Equiv.Perm (RigidSubdiv X ε))
    (hφ : Metric.mapEDistortion φ < ENNReal.ofReal ((ε : ℝ) / 4)) :
    φ = 1 := by
  have hrefl := rigidSubdiv_isometryEquiv_eq_refl (isometryEquiv_of_perm_mapEDistortion_lt φ hφ)
  exact Equiv.Perm.ext fun x ↦ DFunLike.congr_fun hrefl x

/-- Automorphism distortion of `RigidSubdiv X ε` (`Nontrivial X`, `ε > 0`) is at least
`ε / 4`. -/
theorem le_autDistortion_rigidSubdiv [Nontrivial X] :
    ENNReal.ofReal ((ε : ℝ) / 4) ≤ Metric.autDistortion (RigidSubdiv X ε) := by
  rw [Metric.le_autDistortion_iff]
  intro φ hφ
  by_contra! hlt
  exact hφ (rigidSubdiv_perm_eq_one_of_mapEDistortion_lt φ hlt)

/-- Extended Gromov–Hausdorff distance between `X` and `RigidSubdiv X ε` is at most
`3 * ε / 4`. -/
theorem correspondenceEGHDist_rigidSubdiv_le :
    Metric.correspondenceEGHDist X (RigidSubdiv X ε) ≤
      ENNReal.ofReal (3 * (ε : ℝ) / 4) := by
  have hεpos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr (NeZero.pos ε)
  let Z' := Metric.MetricallyConvexSpace (Metric.ladder ε) X
  have h1 : Metric.correspondenceEGHDist X Z' ≤ ENNReal.ofReal ((ε : ℝ) / 2) := by
    have h2 := Metric.correspondenceEGHDist_metricallyConvexSpace_ladder_le ε X
    have hε2 : ENNReal.ofReal ((ε : ℝ) / 2) * 2 = (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [mul_comm, ← hε2] at h2
    exact (ENNReal.mul_le_mul_iff_left two_ne_zero ENNReal.ofNat_ne_top).mp h2
  let R : Set (Z' × RigidSubdiv X ε) :=
    {p | p.2 = old p.1 ∨ ∃ e, p.2 = new e ∧ p.1 = rightPt e}
  have hR : Metric.IsCorrespondence R := by
    refine ⟨fun z ↦ ⟨old z, Or.inl rfl⟩, ?_⟩
    intro v
    induction v using cases_vertex with
    | hold a => exact ⟨a, Or.inl rfl⟩
    | hnew e => exact ⟨rightPt e, Or.inr ⟨e, rfl, rfl⟩⟩
  have hnear : ∀ p ∈ R, dist p.2 (old p.1) ≤ (ε : ℝ) / 4 := by
    rintro ⟨z, v⟩ (h | ⟨e, rfl, rfl⟩)
    · rw [h, dist_self]
      positivity
    · exact (dist_new_rightPt e).le
  have hed : Metric.edistortion R ≤ ENNReal.ofReal ((ε : ℝ) / 2) := by
    rw [Metric.edistortion_le_iff]
    intro p hp q hq
    have hp' := hnear p hp
    have hq' := hnear q hq
    have h4 := dist_triangle4 (old p.1) p.2 q.2 (old q.1)
    have h4' := dist_triangle4 p.2 (old p.1) (old q.1) q.2
    rw [dist_old_old, dist_comm (old p.1) p.2] at h4
    rw [dist_old_old, dist_comm (old q.1) q.2] at h4'
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  have h2 : Metric.correspondenceEGHDist Z' (RigidSubdiv X ε) ≤ ENNReal.ofReal ((ε : ℝ) / 4) := by
    have hle : Metric.correspondenceEGHDist Z' (RigidSubdiv X ε) * 2 ≤
        ENNReal.ofReal ((ε : ℝ) / 2) := by
      rw [Metric.correspondenceEGHDist_def,
        ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
      exact (iInf₂_le R hR).trans hed
    have hε4 : ENNReal.ofReal ((ε : ℝ) / 4) * 2 = ENNReal.ofReal ((ε : ℝ) / 2) := by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [← hε4] at hle
    exact (ENNReal.mul_le_mul_iff_left two_ne_zero ENNReal.ofNat_ne_top).mp hle
  calc
    Metric.correspondenceEGHDist X (RigidSubdiv X ε)
      ≤ Metric.correspondenceEGHDist X Z' + Metric.correspondenceEGHDist Z' (RigidSubdiv X ε) :=
        Metric.correspondenceEGHDist_triangle X Z' (RigidSubdiv X ε)
    _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 4) := add_le_add h1 h2
    _ = ENNReal.ofReal (3 * (ε : ℝ) / 4) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end RigidSubdiv

end RigidSubdivision

end Papers.arxiv_2302_12865
